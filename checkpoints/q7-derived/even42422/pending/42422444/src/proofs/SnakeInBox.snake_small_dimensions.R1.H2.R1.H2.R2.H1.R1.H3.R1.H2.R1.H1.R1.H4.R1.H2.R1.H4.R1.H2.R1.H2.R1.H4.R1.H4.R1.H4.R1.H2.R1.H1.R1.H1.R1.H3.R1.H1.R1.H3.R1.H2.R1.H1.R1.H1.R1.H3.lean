import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s41512 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 774708756306296856) (lf 137447141163044) (lf 1138821)) (node (lf 130853696299150) (lf 7822131139562495524888) (lf 130853696299150) (lf 130853696299150)) (node (lf 61028197556295) (lf 127550328414230) (lf 61028197556295) (lf 61028197556295)) (node (lf 8322121772) (lf 693632410490978318) (lf 8322121772) (lf 8322121772))) (node (node (lf 113811198713999) (lf 1135014319085289502) (lf 909834881834975282) (lf 113811198713999)) (node (lf 93696104730989123407855638) (lf 8043618171436002656284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929206034056162730178) (lf 945864784204152902) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130775) (lf 909808493555531796) (lf 16712130775) (lf 16712130775))) (node (node (lf 972878685320454292) (lf 954870335466537012) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 16980091067) (lf 8855355976573503766558) (lf 16980091067) (lf 16980091067)) (node (lf 8120901717) (lf 84665750994952) (lf 8120901717) (lf 8120901717)) (node (lf 137455464202462) (lf 84665750994966) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 29140078370853) (lf 1117010366271782998) (lf 29140078370853) (lf 29140078370853)) (node (lf 47284235075655) (lf 8657354760) (lf 47284235075655) (lf 47284235075655)) (node (lf 14967070927) (lf 8781289767206029213708) (lf 14967070927) (lf 14967070927)) (node (lf 3359063) (lf 1108013059601661974) (lf 3359063) (lf 3359063)))) (node (node (node (lf 581641) (lf 963859940656201752) (lf 1108000964973576228) (lf 581641)) (node (lf 11879702673) (lf 7379508360984463310872) (lf 11879702673) (lf 11879702673)) (node (lf 131405532717255) (lf 1044923634571608090) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584161841) (lf 1044913185855143950) (lf 7584161841) (lf 7584161841))) (node (node (lf 114910844559503) (lf 954870334661230632) (lf 1107996566926999602) (lf 114910844559503)) (node (lf 8120639529) (lf 6715371534432717832222) (lf 8120639529) (lf 8120639529)) (node (lf 102762974726248130400632852) (lf 76969169485832) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775554777) (lf 909808493555646484) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8043618172539944263826) (lf 981891933365026870) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12819325087) (lf 7822230227550390878248) (lf 12819325087) (lf 12819325087)) (node (lf 1794139) (lf 3355754504) (lf 1794139) (lf 1794139)) (node (lf 3522833) (lf 127550328438806) (lf 3522833) (lf 3522833))) (node (node (lf 26940786647049) (lf 6346382602065745772560) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614661) (lf 88520081571852) (lf 114912455614661) (lf 114912455614661)) (node (lf 1827025) (lf 7748326142271943819276) (lf 1827025) (lf 1827025)) (node (lf 3408241) (lf 882790193923670042) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10403029131) (lf 900809546141335580) (lf 909834881834975270) (lf 10403029131)) (node (lf 33538661834773) (lf 7526983236581629083676) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436465229) (lf 134151224066084) (lf 5436465229) (lf 5436465229)) (node (lf 2007157) (lf 909805195020877838) (lf 2007157) (lf 2007157))) (node (node (lf 46182978256917) (lf 918841537910636588) (lf 9224281871739832057924) (lf 46182978256917)) (node (lf 67624059232283) (lf 8855220868584682405918) (lf 67624059232283) (lf 67624059232283)) (node (lf 1761367) (lf 945833992576417800) (lf 1761367) (lf 1761367)) (node (lf 68177976049722) (lf 882786895388885012) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 720662262378037388) (lf 918844288233209928) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564849) (lf 8043618181331607306286) (lf 1564849) (lf 1564849)) (node (lf 138003676356819) (lf 134148203626504) (lf 138003676356819) (lf 138003676356819)) (node (lf 3490079) (lf 108856349179926) (lf 3490079) (lf 3490079))) (node (node (lf 475182) (lf 9150296708473952649232) (lf 475182) (lf 475182)) (node (lf 5235114059) (lf 909815644944941070) (lf 5235114059) (lf 5235114059)) (node (lf 15638241477) (lf 1044912086343532556) (lf 15638241477) (lf 15638241477)) (node (lf 3473789) (lf 7453367395972985421850) (lf 3473789) (lf 3473789)))) (node (node (node (lf 112711552966797) (lf 810737553727979550) (lf 1044950569250865190) (lf 112711552966797)) (node (lf 134153036538004) (lf 9297933718055750565916) (lf 134153036538004) (lf 134153036538004)) (node (lf 16174948553) (lf 135250735710246) (lf 16174948553) (lf 16174948553)) (node (lf 139104664461525) (lf 8560199055398266290190) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 47832447000599) (lf 927837191689322542) (lf 8781695125257353756746) (lf 47832447000599)) (node (lf 137451571470490) (lf 8043600158137004769310) (lf 137451571470490) (lf 137451571470490)) (node (lf 122609976631495) (lf 1107966880112607240) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566525) (lf 9002902902068126203924) (lf 8389566525) (lf 8389566525))) (node (node (lf 105014032031887) (lf 1117004868713644108) (lf 105014032031887) (lf 105014032031887)) (node (lf 5100863557) (lf 8855355999663247949896) (lf 5100863557) (lf 5100863557)) (node (lf 8389369947) (lf 1071967769371164680) (lf 8389369947) (lf 8389369947)) (node (lf 3408193) (lf 945864778902454294) (lf 3408193) (lf 3408193))) (node (node (lf 12617883788) (lf 7822320286348798918672) (lf 12617883788) (lf 12617883788)) (node (lf 51132458688525) (lf 1044923634168954900) (lf 51132458688525) (lf 51132458688525)) (node (lf 132506789159081) (lf 9002677718788222386190) (lf 132506789159081) (lf 132506789159081)) (node (lf 900809545336029200) (lf 3355754532) (lf 900809545336029200) (lf 900809545336029200))))) (node (node (node (node (lf 1204363) (lf 810737553325326360) (lf 1098986069003108388) (lf 1204363)) (node (lf 3288719405) (lf 9297870665461944008728) (lf 3288719405) (lf 3288719405)) (node (lf 61028197556239) (lf 135248588226582) (lf 61028197556239) (lf 61028197556239)) (node (lf 7517102126) (lf 7453178238191565750286) (lf 7517102126) (lf 7517102126))) (node (node (lf 927837190414786698) (lf 810740302842593320) (lf 1126007667169984562) (lf 927837190414786698)) (node (lf 135252682408119) (lf 7822320292945868685340) (lf 135252682408119) (lf 135252682408119)) (node (lf 8929206034056095482002) (lf 1044946175029739594) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 1098959680723664916) (lf 16577650871) (lf 16577650871))) (node (node (lf 50029859676187) (lf 981891933230809140) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 9150512888952648220702) (lf 12684992669) (lf 12684992669)) (node (lf 8120901657) (lf 1044919782924828680) (lf 8120901657) (lf 8120901657)) (node (lf 135255903944894) (lf 945840589646282774) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 3490021413) (lf 1135026963804553306) (lf 3490021413) (lf 3490021413)) (node (lf 117661167575234) (lf 111061479538696) (lf 117661167575234) (lf 117661167575234)) (node (lf 1827031) (lf 666609713080860684) (lf 1827031) (lf 1827031)) (node (lf 3391835) (lf 1126034055449444374) (lf 3391835) (lf 3391835)))) (node (node (node (lf 319511) (lf 1116982327987077144) (lf 1126034055449444388) (lf 319511)) (node (lf 16174686381) (lf 7527109335172172431384) (lf 16174686381) (lf 16174686381)) (node (lf 131405532717199) (lf 1125988427864424474) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507191877809) (lf 78068681326606) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 936845490254913678) (lf 1080956280485314600) (lf 1098993765584617522) (lf 936845490254913678)) (node (lf 12416639129) (lf 6420241643651337650206) (lf 12416639129) (lf 12416639129)) (node (lf 119311307530389) (lf 1071933684510195720) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775325369) (lf 1098959680723779604) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1286173) (lf 900822190994817082) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 7896107275837910876200) (lf 1564855) (lf 1564855)) (node (lf 67626206978075) (lf 115454224154632) (lf 67626206978075) (lf 67626206978075)) (node (lf 3473689) (lf 137447141048342) (lf 3473689) (lf 3473689))) (node (node (lf 57728185999369) (lf 7600761199080276983824) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107668906183) (lf 891801246301208588) (lf 128107668906183) (lf 128107668906183)) (node (lf 1712289) (lf 882782497342259212) (lf 1712289) (lf 1712289)) (node (lf 3539313) (lf 1044919782924927002) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13624369291) (lf 954870333855924252) (lf 1098986069003108390) (lf 13624369291)) (node (lf 31339638464533) (lf 8043492070646436053020) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448841) (lf 107762944606246) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 1098956382189010958) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108525670533) (lf 963864889196724268) (lf 7748542346939895201862) (lf 117108525670533)) (node (lf 67624193450011) (lf 6862999530218191224862) (lf 67624193450011) (lf 67624193450011)) (node (lf 52232641470487) (lf 81365337014280) (lf 52232641470487) (lf 52232641470487)) (node (lf 16980598971) (lf 1044916484390141972) (lf 16980598971) (lf 16980598971))) (node (node (lf 1302559) (lf 963880282359513160) (lf 1302559) (lf 1302559)) (node (lf 1548449) (lf 8043618184630142189620) (lf 1548449) (lf 1548449)) (node (lf 138003676356763) (lf 909834881834975240) (lf 138003676356763) (lf 138003676356763)) (node (lf 3359023) (lf 130849266090006) (lf 3359023) (lf 3359023))) (node (node (lf 401453) (lf 6862963493724590800912) (lf 401453) (lf 401453)) (node (lf 129207314784459) (lf 1125988427059118094) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528037642313) (lf 1098955282677383180) (lf 66528037642313) (lf 66528037642313)) (node (lf 734170311808974864) (lf 7748524308352129875994) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 7527046286980976582794) (lf 900809546275553310) (lf 1126015363751493670) (lf 7527046286980976582794)) (node (lf 31339772796951) (lf 7600842270470639566876) (lf 31339772796951) (lf 31339772796951)) (node (lf 1728595) (lf 115459526115378) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618513108) (lf 8781596013080202592270) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5838921751) (lf 1080959579020197934) (lf 9076897078030818508882) (lf 5838921751)) (node (lf 4094124077) (lf 7527109338470707314718) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002144061571270) (lf 2550317064) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105000128700) (lf 9002920916466635718676) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 999903581619609754) (lf 981897979403911246) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 125907840344261) (lf 88520619204628) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241820701) (lf 1071984262045827080) (lf 6241820701) (lf 6241820701)) (node (lf 3522881) (lf 1126008766681628694) (lf 3522881) (lf 3522881))) (node (node (lf 3288719375) (lf 5829873772398985314328) (lf 3288719375) (lf 3288719375)) (node (lf 114912724082885) (lf 1098959681596850196) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080992018976014504) (lf 78067875889166) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 927831143100301328) (lf 115454224154660) (lf 927831143100301328) (lf 927831143100301328))))) (node (node (node (node (lf 1597587) (lf 837759151089598488) (lf 1071965570347876388) (lf 1597587)) (node (lf 3288703017) (lf 7822176175558769311768) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644900102929432590) (lf 88521021112346) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194287) (lf 9002704740385986658318) (lf 16175194287) (lf 16175194287))) (node (node (lf 26939175854093) (lf 837761900606865448) (lf 1071965570347876402) (lf 26939175854093)) (node (lf 3825655861) (lf 9298077833243826683932) (lf 3825655861) (lf 3825655861)) (node (lf 51132995625029) (lf 1098993768604794962) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440393817) (lf 693635709831168020) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 49481915809819) (lf 837769597188259894) (lf 49481915809819) (lf 49481915809819)) (node (lf 4228341815) (lf 8855419026968287068190) (lf 4228341815) (lf 4228341815)) (node (lf 14564384921) (lf 108856349065224) (lf 14564384921) (lf 14564384921)) (node (lf 3449251) (lf 1107970178647539734) (lf 3449251) (lf 3449251))) (node (node (lf 3691372583) (lf 5756068777307456864272) (lf 3691372583) (lf 3691372583)) (node (lf 40136939708425) (lf 135248588226568) (lf 40136939708425) (lf 40136939708425)) (node (lf 1826975) (lf 9002677717688710758412) (lf 1826975) (lf 1826975)) (node (lf 3375457) (lf 891797393312612378) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2751602697) (lf 756694358065217564) (lf 111055640870950) (lf 2751602697)) (node (lf 8855234388183685070992) (lf 8043681219631762702360) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 131406606491791) (lf 3355738145) (lf 131406606491791) (lf 131406606491791)) (node (lf 1085498367650955440) (lf 945833992576614414) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14161240211) (lf 878297596391964716) (lf 1099005860212703282) (lf 14161240211)) (node (lf 16711622837) (lf 8043555122140730982430) (lf 16711622837) (lf 16711622837)) (node (lf 134704738771141) (lf 78066802081800) (lf 134704738771141) (lf 134704738771141)) (node (lf 136904835801273) (lf 891794094777745428) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85835946946058649289785356) (lf 954865386523361338) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516153) (lf 7379517379178834346028) (lf 516153) (lf 516153)) (node (lf 67626341195803) (lf 135247849373704) (lf 67626341195803) (lf 67626341195803)) (node (lf 3391773) (lf 111055640772630) (lf 3391773) (lf 3391773))) (node (node (lf 127555698294953) (lf 6641539514444890226704) (lf 127555698294953) (lf 127555698294953)) (node (lf 972891882211819716) (lf 88520215674894) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1876131) (lf 1044912086343516172) (lf 1876131) (lf 1876131)) (node (lf 3449251) (lf 1125984577425555482) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42334217707533) (lf 981891931620196380) (lf 1071965570347876390) (lf 42334217707533)) (node (lf 93091568025198314593337364) (lf 6641584557038233780252) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583965201) (lf 111061479538726) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028083) (lf 8781532962685419290638) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7822230220957885309074) (lf 1116987276527599660) (lf 8560235114981610897478) (lf 7822230220957885309074)) (node (lf 8254873627) (lf 7896017198347805163550) (lf 8254873627) (lf 8254873627)) (node (lf 65427317907527) (lf 81367216062472) (lf 65427317907527) (lf 65427317907527)) (node (lf 138004481663163) (lf 7305793440084505690132) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 34636696870927) (lf 1117002669690388552) (lf 34636696870927) (lf 34636696870927)) (node (lf 855787295642878112) (lf 7822338323837052616762) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 138003407790235) (lf 1098986069003108360) (lf 138003407790235) (lf 138003407790235)) (node (lf 3424565) (lf 891820483057057814) (lf 3424565) (lf 3424565))) (node (node (lf 499757) (lf 7895981161854204739600) (lf 499757) (lf 499757)) (node (lf 8634004080183119200394) (lf 88520618442772) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 65978214719560) (lf 9224317869750525509644) (lf 65978214719560) (lf 65978214719560)) (node (lf 878288798419763216) (lf 9076689881661633511450) (lf 878288798419763216) (lf 878288798419763216)))) (node (node (node (lf 2080514063) (lf 954852741804097566) (lf 1126027458379579430) (lf 2080514063)) (node (lf 34638307680279) (lf 8855247889082935050268) (lf 34638307680279) (lf 34638307680279)) (node (lf 6040485971) (lf 137449758998578) (lf 6040485971) (lf 6040485971)) (node (lf 9298262528114529304756) (lf 9003083042754686468110) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 48929945329673) (lf 878301994975412276) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074909) (lf 8043618172535514284062) (lf 4094074909) (lf 4094074909)) (node (lf 1108007568621101254) (lf 111055640641544) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 16846348511) (lf 9224317874148572020756) (lf 16846348511) (lf 16846348511))) (node (node (lf 270367) (lf 963886879429279828) (lf 270367) (lf 270367)) (node (lf 7822338331541218279556) (lf 76974471086088) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1826911) (lf 1099009158747635720) (lf 1826911) (lf 1826911)) (node (lf 3490121) (lf 1126010965704917014) (lf 3490121) (lf 3490121))) (node (node (lf 7449468967) (lf 7526974227183351070744) (lf 7449468967) (lf 7449468967)) (node (lf 114362968260804) (lf 10804822038) (lf 114362968260804) (lf 114362968260804)) (node (lf 16846250187) (lf 909805195020648462) (lf 16846250187) (lf 16846250187)) (node (lf 981874338628845584) (lf 135247849373732) (lf 981874338628845584) (lf 981874338628845584))))) (node (node (node (node (lf 13221666949) (lf 918823944382414872) (lf 1044946171204288548) (lf 13221666949)) (node (lf 7583703081) (lf 7527046284777389129752) (lf 7583703081) (lf 7583703081)) (node (lf 131405666967751) (lf 891801247240732698) (lf 131405666967751) (lf 131405666967751)) (node (lf 1080995317913600174) (lf 78068681310222) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 82209907429036952849072136) (lf 918826693899681832) (lf 945866977925742642) (lf 82209907429036952849072136)) (node (lf 3825639465) (lf 8043744272225569259548) (lf 3825639465) (lf 3825639465)) (node (lf 64327403610133) (lf 666609712007053320) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643749955258445950812216) (lf 81366410887188) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 120409073885339) (lf 927841589735833654) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309023) (lf 9298239963929923944478) (lf 4228309023) (lf 4228309023)) (node (lf 16711885001) (lf 130849265975304) (lf 16711885001) (lf 16711885001)) (node (lf 3375377) (lf 107756703219734) (lf 3375377) (lf 3375377))) (node (node (lf 31338833174565) (lf 7379382255796850196496) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 666609719321985036) (lf 57729259970569) (lf 57729259970569)) (node (lf 1056863) (lf 891789696731103244) (lf 1056863) (lf 1056863)) (node (lf 3490145) (lf 1098962979258662938) (lf 3490145) (lf 3490145)))) (node (node (node (lf 40133852274697) (lf 810737553593761820) (lf 134148203626534) (lf 40133852274697)) (node (lf 3892756531) (lf 6641539521041959993372) (lf 3892756531) (lf 3892756531)) (node (lf 8781650092566125297806) (lf 107762944606244) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662547) (lf 1107963581577871374) (lf 16443662547) (lf 16443662547))) (node (node (lf 46731190542357) (lf 837764099630121004) (lf 7748524331441874059332) (lf 46731190542357)) (node (lf 9150418326558640242840) (lf 6715398556030482104350) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1098997070630109380) (lf 78068681129992) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1121531562716496056) (lf 1071938082556919828) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 86322065875085) (lf 1080966176089964602) (lf 86322065875085) (lf 86322065875085)) (node (lf 499761) (lf 7527172396562072010796) (lf 499761) (lf 499761)) (node (lf 67626072629275) (lf 111055640870920) (lf 67626072629275) (lf 67626072629275)) (node (lf 3359007) (lf 134148203528214) (lf 3359007) (lf 3359007))) (node (node (lf 127555698294953) (lf 7526983229984559317008) (lf 127555698294953) (lf 127555698294953)) (node (lf 1044953874766045380) (lf 88520215805966) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1990819) (lf 882782497342275596) (lf 1990819) (lf 1990819)) (node (lf 3375485) (lf 945840589646479386) (lf 3375485) (lf 3375485)))) (node (node (node (lf 112711552835723) (lf 756694358199435294) (lf 1044946171204288550) (lf 112711552835723)) (node (lf 103366442524820) (lf 6862963500321660567580) (lf 103366442524820) (lf 103366442524820)) (node (lf 14027448465) (lf 130849265991713) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028053) (lf 8560181040999756775438) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 2080579607) (lf 837765199141748782) (lf 9076843028238220197958) (lf 2080579607)) (node (lf 104466222637210) (lf 9297969747952281223198) (lf 104466222637210) (lf 104466222637210)) (node (lf 103367511432038939215052822) (lf 945837291111350280) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732084797) (lf 9224254823753788719124) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 86441664234464075638292494) (lf 954875284275494988) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1728707) (lf 8043744288718243676218) (lf 1728707) (lf 1728707)) (node (lf 1126021967331803290) (lf 1098987168514752520) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3359035) (lf 1098986069003108374) (lf 3359035) (lf 3359035))) (node (node (lf 103365905588364) (lf 7527055287578597376016) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436448843) (lf 882786895388745748) (lf 5436448843) (lf 5436448843)) (node (lf 136905372803301) (lf 666610813532012558) (lf 136905372803301) (lf 136905372803301)) (node (lf 783715955024183312) (lf 9002920919765170602010) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 5301985295) (lf 1080953531370700830) (lf 1108019656671526950) (lf 5301985295)) (node (lf 65424633258007) (lf 7527109337371195686940) (lf 65424633258007) (lf 65424633258007)) (node (lf 120410819158163) (lf 1098986069003108385) (lf 120410819158163) (lf 120410819158163)) (node (lf 8054038614) (lf 81366410772500) (lf 8054038614) (lf 8054038614))) (node (node (lf 84628054252200188107194376) (lf 918833290969448500) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107741) (lf 7896107270340352737310) (lf 8389107741) (lf 8389107741)) (node (lf 5973401673) (lf 134148203397128) (lf 5973401673) (lf 5973401673)) (node (lf 16846151871) (lf 9076897043945958047764) (lf 16846151871) (lf 16846151871))) (node (node (lf 1319071) (lf 1135023665269669972) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 88521021014024) (lf 1630279) (lf 1630279)) (node (lf 6376054863) (lf 639588115450806284) (lf 6376054863) (lf 6376054863)) (node (lf 3539279) (lf 1108000964973576214) (lf 3539279) (lf 3539279))) (node (node (lf 91277957943850287122137102) (lf 6641539518842936737816) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114362968211596) (lf 107762944606230) (lf 114362968211596) (lf 114362968211596)) (node (lf 8389238829) (lf 1098956382188781582) (lf 8389238829) (lf 8389238829)) (node (lf 734172511369134104) (lf 115454224252964) (lf 734172511369134104) (lf 734172511369134104)))))) (node (node (node (node (node (lf 1204357) (lf 878296495538143256) (lf 891820483057057828) (lf 1204357)) (node (lf 1071961176731410574) (lf 8043492068447412797464) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 43435743043599) (lf 127554154201110) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 693632411296284686) (lf 1957999) (lf 1957999))) (node (node (lf 113811198828687) (lf 774711505823563816) (lf 1044942872669356082) (lf 113811198828687)) (node (lf 93696104730989123407757334) (lf 8855274910680699322396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8043744303020015894674) (lf 1044943972181000225) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130743) (lf 945837291111366676) (lf 16712130743) (lf 16712130743))) (node (node (lf 118759605141657) (lf 963869287243235380) (lf 118759605141657) (lf 118759605141657)) (node (lf 12685058221) (lf 7896134291938117009438) (lf 12685058221) (lf 12685058221)) (node (lf 5973385241) (lf 882790193923571720) (lf 5973385241) (lf 5973385241)) (node (lf 137455464202430) (lf 882790193923571734) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 28590255439909) (lf 1135024764781297750) (lf 28590255439909) (lf 28590255439909)) (node (lf 118211393167559) (lf 10804936712) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827035) (lf 9002650696090946486284) (lf 1827035) (lf 1827035)) (node (lf 3424599) (lf 1099009158747635734) (lf 3424599) (lf 3424599)))) (node (node (node (lf 188431) (lf 963877532842246168) (lf 1126015363751493668) (lf 188431)) (node (lf 16174686383) (lf 7896017195049270280216) (lf 16174686383) (lf 16174686383)) (node (lf 113813078204559) (lf 1071945232335880218) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991730552880) (lf 1071934784022020110) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 792721505079378060) (lf 963862690173468712) (lf 1126010965704917042) (lf 792721505079378060)) (node (lf 8120639513) (lf 6862945487022662680606) (lf 8120639513) (lf 8120639513)) (node (lf 102762974726248130400518164) (lf 909804095508938760) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775554745) (lf 945837291111481364) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8043618172539944263818) (lf 1080963977066709046) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564859) (lf 7896026211044618059816) (lf 1564859) (lf 1564859)) (node (lf 51133398278219) (lf 107756703236104) (lf 51133398278219) (lf 51133398278219)) (node (lf 3375385) (lf 130849265975318) (lf 3375385) (lf 3375385))) (node (node (lf 57727649128485) (lf 6420169578360718196752) (lf 57727649128485) (lf 57727649128485)) (node (lf 119310502125765) (lf 88520081588236) (lf 119310502125765) (lf 119310502125765)) (node (lf 1826977) (lf 9224065668171392303116) (lf 1826977) (lf 1826977)) (node (lf 3457393) (lf 891797393312628762) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13624254603) (lf 918823944650850332) (lf 945863679390810150) (lf 13624254603)) (node (lf 29140480991253) (lf 7600770212876601507868) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465225) (lf 3355754529) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867093) (lf 945833992576712718) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 99516339658901) (lf 927836092177694764) (lf 9002956971651933814852) (lf 99516339658901)) (node (lf 4228341811) (lf 9150368773764572102686) (lf 4228341811) (lf 4228341811)) (node (lf 65426915254355) (lf 1044913185854963720) (lf 65426915254355) (lf 65426915254355)) (node (lf 8255127610) (lf 891794094777843732) (lf 8255127610) (lf 8255127610))) (node (node (lf 846764701413228692) (lf 927851485340483656) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1564833) (lf 7896026217641687826484) (lf 1564833) (lf 1564833)) (node (lf 122610245066907) (lf 135247849472008) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522847) (lf 111055640870934) (lf 3522847) (lf 3522847))) (node (node (lf 1417261) (lf 9297870661063897497616) (lf 1417261) (lf 1417261)) (node (lf 6040420427) (lf 945844441963970574) (lf 6040420427) (lf 6040420427)) (node (lf 16443547845) (lf 1071933684510408716) (lf 16443547845) (lf 16443547845)) (node (lf 3506557) (lf 7748515301152875118618) (lf 3506557) (lf 3506557)))) (node (node (node (lf 6346382602072256233604) (lf 819744752982736926) (lf 1071972167417741350) (lf 6346382602072256233604)) (node (lf 1098981675520925844) (lf 6715398554930970476572) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14027399313) (lf 137449758998566) (lf 14027399313) (lf 14027399313)) (node (lf 139104664461493) (lf 8781559984283183562766) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3691241495) (lf 954858789453594670) (lf 8781695129655400267858) (lf 3691241495)) (node (lf 137451705688218) (lf 8855256897381701435422) (lf 137451705688218) (lf 137451705688218)) (node (lf 135804653068499) (lf 1125981278890524680) (lf 135804653068499) (lf 135804653068499)) (node (lf 114852675792889672658288700) (lf 9076689878363098628116) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122606218076303) (lf 1135019267223158860) (lf 122606218076303) (lf 122606218076303)) (node (lf 5637734469) (lf 9298077857433082495048) (lf 5637734469) (lf 5637734469)) (node (lf 6241869853) (lf 1098989367538040840) (lf 6241869853) (lf 6241869853)) (node (lf 3440961) (lf 1044943972181000214) (lf 3440961) (lf 3440961))) (node (node (lf 103365905588364) (lf 7896107262643771342864) (lf 103365905588364) (lf 103365905588364)) (node (lf 5167996941) (lf 1071945231933227028) (lf 5167996941) (lf 5167996941)) (node (lf 136904835670185) (lf 9076464695083194810382) (lf 136904835670185) (lf 136904835670185)) (node (lf 900827137522073616) (lf 107756703236132) (lf 900827137522073616) (lf 900827137522073616))))) (node (node (node (node (lf 1335435) (lf 878300893584719896) (lf 909835981346619428) (lf 1335435)) (node (lf 3288719401) (lf 6641584554839210524696) (lf 3288719401) (lf 3288719401)) (node (lf 61028197523471) (lf 137449758998550) (lf 61028197523471) (lf 61028197523471)) (node (lf 61580100878382) (lf 7748326143371455447054) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 927837191354318991) (lf 878300894658461736) (lf 909835981346619442) (lf 927837191354318991)) (node (lf 16510288055) (lf 8043681221830785957916) (lf 16510288055) (lf 16510288055)) (node (lf 1744981) (lf 1044950569250865185) (lf 1744981) (lf 1744981)) (node (lf 1117028513516011702) (lf 1107966880112623636) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 50031738724379) (lf 1080962877555081268) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091053) (lf 9298086841542593069086) (lf 16980091053) (lf 16980091053)) (node (lf 14564384981) (lf 2550431752) (lf 14564384981) (lf 14564384981)) (node (lf 1056893) (lf 1044919782924828694) (lf 1056893) (lf 1056893))) (node (node (lf 30239724216359) (lf 1117024659922944112) (lf 30239724216359) (lf 30239724216359)) (node (lf 117661570228418) (lf 115459526115336) (lf 117661570228418) (lf 117661570228418)) (node (lf 14967038111) (lf 666609713215078412) (lf 14967038111) (lf 14967038111)) (node (lf 3440987) (lf 1126035154961088534) (lf 3440987) (lf 3440987)))) (node (node (node (lf 581655) (lf 1134996726496591896) (lf 1126035154961088548) (lf 581655)) (node (lf 11879653521) (lf 8043618169236979400728) (lf 11879653521) (lf 11879653521)) (node (lf 131406606491847) (lf 2550431777) (lf 131406606491847) (lf 131406606491847)) (node (lf 132506789224625) (lf 882783596853903374) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 936845490254913676) (lf 1116985077504344104) (lf 1108000964973576242) (lf 936845490254913676)) (node (lf 16711622839) (lf 6862963501421172195358) (lf 16711622839) (lf 16711622839)) (node (lf 134704470319301) (lf 1098955282677071880) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641238745) (lf 1125981278890655764) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15944730714125) (lf 900827140340645946) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819226783) (lf 7527055302971760164908) (lf 12819226783) (lf 12819226783)) (node (lf 52232909905995) (lf 127550328455176) (lf 52232909905995) (lf 52232909905995)) (node (lf 3490073) (lf 3355754518) (lf 3490073) (lf 3490073))) (node (node (lf 89464347826477860678582280) (lf 8043483056850111528976) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035269) (lf 1098966829160628236) (lf 128107132035269) (lf 128107132035269)) (node (lf 122060287901856) (lf 891789696731217932) (lf 122060287901856) (lf 122060287901856)) (node (lf 3375481) (lf 1071941381091803162) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1155085) (lf 963859940924637212) (lf 909835981346619430) (lf 1155085)) (node (lf 64324987297813) (lf 8855148809891132719132) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448785) (lf 108856349081633) (lf 5436448785) (lf 5436448785)) (node (lf 68177774944340) (lf 1125977980355887118) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 117110136348821) (lf 963877534184423468) (lf 8560199086184591867974) (lf 117110136348821)) (node (lf 3959840795) (lf 7527082316872943042590) (lf 3959840795) (lf 3959840795)) (node (lf 65426781003847) (lf 693635708220506120) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067032763) (lf 1098959680723894292) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 17044242358287) (lf 963880284506996808) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515697) (lf 8043618185729653817398) (lf 1515697) (lf 1515697)) (node (lf 138003407855819) (lf 945863679390810120) (lf 138003407855819) (lf 138003407855819)) (node (lf 3457327) (lf 134148203626518) (lf 3457327) (lf 3457327))) (node (node (lf 4094009381) (lf 7527046280379342618640) (lf 4094009381) (lf 4094009381)) (node (lf 129207314800843) (lf 88520618328084) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642281) (lf 1107962482066341900) (lf 66528037642281) (lf 66528037642281)) (node (lf 878285499884830736) (lf 8560181047596826542106) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 7527046286980775231620) (lf 918823944785068062) (lf 1071984262045827110) (lf 7527046286980775231620)) (node (lf 65424767508519) (lf 8043564128240474112028) (lf 65424767508519) (lf 65424767508519)) (node (lf 50033618231379) (lf 127554154201138) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298276040563618513076) (lf 9224317870850037137422) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1253401) (lf 1116988376039227438) (lf 9003083092232709718120) (lf 1253401)) (node (lf 4094124061) (lf 7600896314765679738910) (lf 4094124061) (lf 4094124061)) (node (lf 999917878962176198) (lf 3355623432) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16980590780) (lf 9076707892761608142868) (lf 16980590780) (lf 16980590780))) (node (node (lf 8191210140627843104910) (lf 1080977171206242382) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377215173) (lf 88521021857818) (lf 125908377215173) (lf 125908377215173)) (node (lf 8389369933) (lf 1099005860212703240) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 945866977925742614) (lf 3547567) (lf 3547567))) (node (node (lf 7449485359) (lf 6346382606463792283672) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082829) (lf 1107974028952256532) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117020815994978472) (lf 78068681195534) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 954852740864573456) (lf 127550328455204) (lf 954852740864573456) (lf 954852740864573456))))) (node (node (node (node (lf 873787397950750852) (lf 878304192119652376) (lf 1098987168514752548) (lf 873787397950750852)) (node (lf 3288702993) (lf 7895963151853741735960) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300615) (lf 88521021210650) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191861423) (lf 9076491716680959082510) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 44531361898509) (lf 878304193193394216) (lf 1098987168514752562) (lf 44531361898509)) (node (lf 3825655849) (lf 8043708243428550230044) (lf 3825655849) (lf 3825655849)) (node (lf 64327135158341) (lf 1126015366369067090) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393785) (lf 7305604288900155785236) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 102815008792731) (lf 900819991971561526) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341807) (lf 9150566932148176764958) (lf 4228341807) (lf 4228341807)) (node (lf 14564368585) (lf 111055640756232) (lf 14564368585) (lf 14564368585)) (node (lf 3482023) (lf 1125984577425457174) (lf 3482023) (lf 3482023))) (node (node (lf 29689901285415) (lf 5829855753602429288464) (lf 29689901285415) (lf 29689901285415)) (node (lf 57730333745223) (lf 137449758998536) (lf 57730333745223) (lf 57730333745223)) (node (lf 778333) (lf 9076464693983683182604) (lf 778333) (lf 778333)) (node (lf 3408225) (lf 909811792090529818) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2751668233) (lf 878294296783290396) (lf 115454224252966) (lf 2751668233)) (node (lf 32439284441139) (lf 6198817663272125448220) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092566125297862) (lf 10804936740) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132506722107568) (lf 1044913185855160334) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 115459056894099) (lf 810742501865848876) (lf 1108013059601662002) (lf 115459056894099)) (node (lf 12416524441) (lf 9150359766565317345310) (lf 12416524441) (lf 12416524441)) (node (lf 119311307415701) (lf 693632409685573640) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121531563521933528) (lf 909808493555662868) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 85837127663781805736280084) (lf 963872585778118714) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516145) (lf 8855256905078282829868) (lf 516145) (lf 516145)) (node (lf 67626072694859) (lf 137447141064712) (lf 67626072694859) (lf 67626072694859)) (node (lf 3473693) (lf 115454224154646) (lf 3473693) (lf 3473693))) (node (node (lf 15570698409) (lf 6715326490739862650896) (lf 15570698409) (lf 15570698409)) (node (lf 1044949476249747652) (lf 725164211931660302) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1990891) (lf 1071933684510392332) (lf 1990891) (lf 1990891)) (node (lf 3473785) (lf 882790193923768346) (lf 3473785) (lf 3473785)))) (node (node (node (lf 42334217805837) (lf 1080953531236483100) (lf 1098987168514752550) (lf 42334217805837)) (node (lf 93091568025198314593222676) (lf 6715371533333206204444) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027448525) (lf 115454224154657) (lf 14027448525) (lf 14027448525)) (node (lf 139104664576213) (lf 9224254820455253835790) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7822230218758660702340) (lf 1135001675037114412) (lf 9224317901636362715206) (lf 7822230218758660702340)) (node (lf 94905178124558541550665754) (lf 8043591150937750011934) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 65426780905495) (lf 882786895388639240) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298289549712696230074) (lf 8560172037099036901396) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 52228882915343) (lf 1135017068199903304) (lf 52228882915343) (lf 52228882915343)) (node (lf 1614019) (lf 8043699252721969889338) (lf 1614019) (lf 1614019)) (node (lf 1126021967331868874) (lf 909835981346619400) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3359031) (lf 909834881834975254) (lf 3359031) (lf 3359031))) (node (node (lf 368653) (lf 8043555114444149587984) (lf 368653) (lf 368653)) (node (lf 8634058123378647646346) (lf 81366410862612) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 65978214719528) (lf 666610811652964366) (lf 65978214719528) (lf 65978214719528)) (node (lf 756694357259911184) (lf 9224263834251578359834) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 25840603766799) (lf 963859941058854942) (lf 1099009158747635750) (lf 25840603766799)) (node (lf 65425170161715) (lf 6863008536317934354460) (lf 65425170161715) (lf 65425170161715)) (node (lf 6040502355) (lf 891820489163980868) (lf 6040502355) (lf 6040502355)) (node (lf 9298276040562678857908) (lf 9224443971639603740686) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 48932092846101) (lf 837768497676632116) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389107765) (lf 8855274911780210950174) (lf 8389107765) (lf 8389107765)) (node (lf 1108007568553951430) (lf 115454224023560) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846348479) (lf 8781695095570539806740) (lf 16846348479) (lf 16846348479))) (node (node (lf 270365) (lf 981901277938794580) (lf 270365) (lf 270365)) (node (lf 8412634141899923931268) (lf 88520215609352) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376087639) (lf 1126034055449444360) (lf 6376087639) (lf 6376087639)) (node (lf 3539273) (lf 1044950569250865174) (lf 3539273) (lf 3539273))) (node (node (lf 7449600047) (lf 8043483061248158040088) (lf 7449600047) (lf 7449600047)) (node (lf 936861435992506508) (lf 10804838422) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8389533773) (lf 945833992576483342) (lf 8389533773) (lf 8389533773)) (node (lf 1080953530431176720) (lf 137447141064740) (lf 1080953530431176720) (lf 1080953530431176720))))) (node (node (node (node (lf 122889) (lf 927831143637172248) (lf 1071967769371164708) (lf 122889)) (node (lf 7583703057) (lf 7600842268271616311320) (lf 7583703057) (lf 7583703057)) (node (lf 114912858267791) (lf 891797397272313882) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 882783596853886990) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849055752) (lf 918841537642201128) (lf 1044946171204288562) (lf 82209907429036952849055752)) (node (lf 3825639449) (lf 8855419025868775440412) (lf 3825639449) (lf 3825639449)) (node (lf 64327672045589) (lf 76967290437640) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955258445145505848) (lf 81367216193556) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120409073901723) (lf 954863187500105782) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228243487) (lf 9298275992726942973982) (lf 4228243487) (lf 4228243487)) (node (lf 14564270233) (lf 134148203511816) (lf 14564270233) (lf 14564270233)) (node (lf 3440913) (lf 108856349065238) (lf 3440913) (lf 3440913))) (node (node (lf 22542605918217) (lf 7526956208386795044880) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135164195684672269221896) (lf 88520081457164) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 778273) (lf 1107962482066112524) (lf 778273) (lf 778273)) (node (lf 3514795) (lf 1107970178647621658) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926016521) (lf 819744752848519196) (lf 135247849472038) (lf 40134926016521)) (node (lf 1482805) (lf 6715326497336932417564) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125265038) (lf 107760797122596) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846348531) (lf 1125977980355788814) (lf 16846348531) (lf 16846348531))) (node (node (lf 46732801155093) (lf 900814494413422636) (lf 8560181070686570725444) (lf 46732801155093)) (node (lf 1531963) (lf 6862972508620426952734) (lf 1531963) (lf 1531963)) (node (lf 972894631594852500) (lf 882783596853706760) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1121530463204868280) (lf 1098959680723795988) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 103914386186389) (lf 1116994973108994106) (lf 103914386186389) (lf 103914386186389)) (node (lf 96718788214909369626001440) (lf 8043699245025388494892) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 104576584825608357357961242) (lf 115454224252936) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3408159) (lf 135247849373718) (lf 3408159) (lf 3408159))) (node (node (lf 3959808045) (lf 7600770206279531741200) (lf 3959808045) (lf 3959808045)) (node (lf 1663051) (lf 88520215904270) (lf 1663051) (lf 1663051)) (node (lf 1597603) (lf 891789696731234316) (lf 1597603) (lf 1597603)) (node (lf 3391869) (lf 1044919782925025306) (lf 3391869) (lf 3391869)))) (node (node (node (lf 95118293082253) (lf 774708756708950046) (lf 1071967769371164710) (lf 95118293082253)) (node (lf 134153036562613) (lf 7379472334386467536924) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027432137) (lf 130852689133606) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028021) (lf 8781541969884674048014) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 30238650343447) (lf 900815593925050414) (lf 9003083073541012045894) (lf 30238650343447)) (node (lf 137451705696443) (lf 6863008537417445982238) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311441748167) (lf 1044916484389896200) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615709) (lf 7453376399873705295892) (lf 8389615709) (lf 8389615709))) (node (node (lf 86441664369572614550798358) (lf 963882481382768716) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1613893) (lf 8855419042361449857082) (lf 1613893) (lf 1613893)) (node (lf 1126020317460381850) (lf 1107994367903711240) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3391803) (lf 1107993268392067094) (lf 3391803) (lf 3391803))) (node (node (lf 12617908397) (lf 7527109330774125920272) (lf 12617908397) (lf 12617908397)) (node (lf 5167996997) (lf 882794047583322132) (lf 5167996997) (lf 5167996997)) (node (lf 136904835899593) (lf 7748299121773691174926) (lf 136904835899593) (lf 136904835899593)) (node (lf 810737552788455440) (lf 9076707896060143026202) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 43433863667727) (lf 1080971123556745246) (lf 1126034055449444390) (lf 43433863667727)) (node (lf 34638307581975) (lf 7600896313666168111132) (lf 34638307581975) (lf 34638307581975)) (node (lf 133605361377491) (lf 1098986072023400516) (lf 133605361377491) (lf 133605361377491)) (node (lf 8054038582) (lf 81367216078868) (lf 8054038582) (lf 8054038582))) (node (node (lf 119309428007061) (lf 918841538447507508) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685107381) (lf 8043681222930297585694) (lf 12685107381) (lf 12685107381)) (node (lf 8120901719) (lf 135247849242632) (lf 8120901719) (lf 8120901719)) (node (lf 16577847519) (lf 9224470996535902896148) (lf 16577847519) (lf 16577847519))) (node (node (lf 1319069) (lf 981902377450422358) (lf 1319069) (lf 1319069)) (node (lf 47834058006599) (lf 10804822024) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376054815) (lf 639588116256112652) (lf 6376054815) (lf 6376054815)) (node (lf 3375445) (lf 1126015363751493654) (lf 3375445) (lf 3375445))) (node (node (lf 131403519221903) (lf 6862900447727854010392) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 108862456250390) (lf 1695823) (lf 1695823)) (node (lf 8322416716) (lf 1107963581577740302) (lf 8322416716) (lf 8322416716)) (node (lf 734173610880778264) (lf 127550328553508) (lf 734173610880778264) (lf 734173610880778264)))))) (node (node (node (node (node (lf 1335429) (lf 783715955561054232) (lf 945863679390810148) (lf 1335429)) (node (lf 130854635823246) (lf 8855148807692109463576) (lf 130854635823246) (lf 130854635823246)) (node (lf 61029271330891) (lf 130852689133590) (lf 61029271330891) (lf 61029271330891)) (node (lf 62129856700463) (lf 7231817309306648477710) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 783713206245908618) (lf 783718705078321192) (lf 1071964470836232242) (lf 783713206245908618)) (node (lf 12752191671) (lf 9150422815860589019164) (lf 12752191671) (lf 12752191671)) (node (lf 8929188018558074372242) (lf 1126008769299300422) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775308983) (lf 1044916484389912596) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1269787) (lf 963877534721294388) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 8043708244528061857822) (lf 12685058205) (lf 12685058205)) (node (lf 8120901705) (lf 891797393312530440) (lf 8120901705) (lf 8120901705)) (node (lf 137455464071358) (lf 891797393312530454) (lf 137455464071358) (lf 137455464071358))) (node (node (lf 2953117733) (lf 1080983768276009050) (lf 2953117733) (lf 2953117733)) (node (lf 963883583378350274) (lf 107762944606216) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14967070879) (lf 9076437672385918910476) (lf 14967070879) (lf 14967070879)) (node (lf 3539287) (lf 1108016358136594454) (lf 3539287) (lf 3539287)))) (node (node (node (lf 319503) (lf 981874339165716504) (lf 1071984262045827108) (lf 319503)) (node (lf 11879686313) (lf 7896026202248525037592) (lf 11879686313) (lf 11879686313)) (node (lf 131406606491851) (lf 1098966830100152346) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507192074449) (lf 1098956382188896270) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 936836693155233932) (lf 963877533915988008) (lf 1044950569250865202) (lf 936836693155233932)) (node (lf 12416639157) (lf 7895963155152276619294) (lf 12416639157) (lf 12416639157)) (node (lf 119311307530437) (lf 945832893064773640) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775456473) (lf 1044916484390027284) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8043618171440365453450) (lf 1116992774085738550) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819292335) (lf 9150404808059149271080) (lf 12819292335) (lf 12819292335)) (node (lf 67626206978123) (lf 108856349081608) (lf 67626206978123) (lf 67626206978123)) (node (lf 3408153) (lf 134148203511830) (lf 3408153) (lf 3408153))) (node (node (lf 57728185999397) (lf 6862891436130552741904) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147973) (lf 88520081686540) (lf 128106595147973) (lf 128106595147973)) (node (lf 1777873) (lf 76968364376076) (lf 1777873) (lf 1777873)) (node (lf 3482023) (lf 909811792090546202) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10403045515) (lf 927831143905607708) (lf 1044942872669356070) (lf 10403045515)) (node (lf 64324987412517) (lf 7822131141761518780444) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965263) (lf 10804936742) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867061) (lf 1044913185855258638) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 117108525703317) (lf 954857689941966892) (lf 9224317900536851087428) (lf 117108525703317)) (node (lf 4228341787) (lf 9297942726354516951070) (lf 4228341787) (lf 4228341787)) (node (lf 48934106587159) (lf 1098956382188716040) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980599019) (lf 909808493555761172) (lf 16980599019) (lf 16980599019))) (node (node (lf 846764701413228684) (lf 954873083104755784) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1548473) (lf 7822257255745224917044) (lf 1548473) (lf 1548473)) (node (lf 138003676356811) (lf 137447141163016) (lf 138003676356811) (lf 138003676356811)) (node (lf 3457321) (lf 115454224252950) (lf 3457321) (lf 3457321))) (node (node (lf 3288703013) (lf 6420241635954756255760) (lf 3288703013) (lf 3288703013)) (node (lf 6040436811) (lf 1098966829294845966) (lf 6040436811) (lf 6040436811)) (node (lf 134155989721284) (lf 1098955282677284876) (lf 134155989721284) (lf 134155989721284)) (node (lf 3539325) (lf 9224254827052323602458) (lf 3539325) (lf 3539325)))) (node (node (node (lf 7526974222789667537028) (lf 837759151492251678) (lf 1098993765584617510) (lf 7526974222789667537028)) (node (lf 1499191) (lf 6862972507520915324956) (lf 1499191) (lf 1499191)) (node (lf 16174948497) (lf 107762944606258) (lf 16174948497) (lf 16174948497)) (node (lf 139104664330421) (lf 9224281842053018107918) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5838725143) (lf 963865988708352046) (lf 9003056058540317540434) (lf 5838725143)) (node (lf 1548349) (lf 9297978755151535980574) (lf 1548349) (lf 1548349)) (node (lf 135804116164807) (lf 84664140349448) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067245757) (lf 7748542319452104507412) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 855771900802187406) (lf 954876381639639118) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 5637767237) (lf 9298113888429124780108) (lf 5637767237) (lf 5637767237)) (node (lf 6241820749) (lf 1126010965704917000) (lf 6241820749) (lf 6241820749)) (node (lf 3473729) (lf 1098987168514752534) (lf 3473729) (lf 3473729))) (node (node (lf 1433647) (lf 8043681215233716191248) (lf 1433647) (lf 1433647)) (node (lf 5436448837) (lf 1098959680723755028) (lf 5436448837) (lf 5436448837)) (node (lf 1117024664621449416) (lf 693632409685639182) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 918823943845543952) (lf 108856349081636) (lf 918823943845543952) (lf 918823943845543952))))) (node (node (node (node (lf 1597579) (lf 819744752580083736) (lf 945864778902454308) (lf 1597579)) (node (lf 3288719377) (lf 6715371531134182948888) (lf 3288719377) (lf 3288719377)) (node (lf 100948774286038799349235726) (lf 84664811528218) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194347) (lf 8559982882616152113166) (lf 16175194347) (lf 16175194347))) (node (node (lf 927837191354310794) (lf 819747502097350696) (lf 945864778902454322) (lf 927837191354310794)) (node (lf 16510337207) (lf 7822338307344378200092) (lf 16510337207) (lf 16510337207)) (node (lf 48933972369477) (lf 1071972167417741345) (lf 48933972369477) (lf 48933972369477)) (node (lf 2039929) (lf 693635708891643924) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 1116991674574110772) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091037) (lf 8043735266125826129950) (lf 16980091037) (lf 16980091037)) (node (lf 14564384969) (lf 3355738120) (lf 14564384969) (lf 14564384969)) (node (lf 1056889) (lf 1071941381091704854) (lf 1056889) (lf 1056889))) (node (node (lf 3154452519) (lf 1135039058432458864) (lf 3154452519) (lf 3154452519)) (node (lf 1646665) (lf 127550328414216) (lf 1646665) (lf 1646665)) (node (lf 1827023) (lf 666609714020384780) (lf 1827023) (lf 1827023)) (node (lf 3490139) (lf 84664945770522) (lf 3490139) (lf 3490139)))) (node (node (node (lf 581671) (lf 734173611149213724) (lf 107756703334438) (lf 581671)) (node (lf 16174686377) (lf 7822320290746845429784) (lf 16174686377) (lf 16174686377)) (node (lf 122609439662223) (lf 10804838436) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507124957392) (lf 891790796242862094) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10403094675) (lf 1134999476013858856) (lf 1126015363751493682) (lf 10403094675)) (node (lf 12416622761) (lf 7379472335485979164702) (lf 12416622761) (lf 12416622761)) (node (lf 117112149942421) (lf 1107962482066030600) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641238713) (lf 81367216209940) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51129237069845) (lf 918836589504331834) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564847) (lf 6862999537914772619308) (lf 1564847) (lf 1564847)) (node (lf 52232909905947) (lf 130849265991688) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522841) (lf 107756703236118) (lf 3522841) (lf 3522841))) (node (node (lf 89464347826477860678565896) (lf 6346391609265000529936) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107668906181) (lf 1125988426924900364) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925349) (lf 909804095509135372) (lf 1925349) (lf 1925349)) (node (lf 3408249) (lf 1098962979258679322) (lf 3408249) (lf 3408249)))) (node (node (node (lf 24740957921293) (lf 963877533110681628) (lf 945864778902454310) (lf 24740957921293)) (node (lf 93089501971846011145191444) (lf 9150296715071022415900) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7583965257) (lf 108862456250406) (lf 7583965257) (lf 7583965257)) (node (lf 65978550091828) (lf 7453367389375915655182) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 6641530511650192507012) (lf 981879287706239020) (lf 9076707920249398837318) (lf 6641530511650192507012)) (node (lf 8254873651) (lf 7600869293167915466782) (lf 8254873651) (lf 8254873651)) (node (lf 47834326425623) (lf 81366276538376) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846250203) (lf 1107966880112853012) (lf 16846250203) (lf 16846250203))) (node (node (lf 34636696870935) (lf 981894680869027912) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515681) (lf 7896107283534492270646) (lf 1515681) (lf 1515681)) (node (lf 120410684874907) (lf 1044942872669356040) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375413) (lf 135247849472022) (lf 3375413) (lf 3375413))) (node (node (lf 3020201997) (lf 7600833256674315042832) (lf 3020201997) (lf 3020201997)) (node (lf 8634058124478226456770) (lf 725164212334313492) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129453998121) (lf 1125976880844259340) (lf 62129453998121) (lf 62129453998121)) (node (lf 734172510832263184) (lf 8781541976481743814682) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 7527046286980976582788) (lf 927831144039825438) (lf 1099005860212703270) (lf 7527046286980976582788)) (node (lf 65424767508503) (lf 6862999529118679597084) (lf 65424767508503) (lf 65424767508503)) (node (lf 49483795300435) (lf 134151224066098) (lf 49483795300435) (lf 49483795300435)) (node (lf 9298276040563618382004) (lf 8781695092272004923406) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 13745439023113) (lf 1135002774548742190) (lf 9224480056511715786868) (lf 13745439023113)) (node (lf 8389107771) (lf 7822257243650597011486) (lf 8389107771) (lf 8389107771)) (node (lf 1108007568621101266) (lf 107756703105032) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16980541628) (lf 9224281845351552991252) (lf 16980541628) (lf 16980541628))) (node (node (lf 999903581619609742) (lf 1117005968225271886) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 125907571875973) (lf 137449759055994) (lf 125907571875973) (lf 125907571875973)) (node (lf 6241755165) (lf 1108013059601661960) (lf 6241755165) (lf 6241755165)) (node (lf 3424585) (lf 1098989367538040854) (lf 3424585) (lf 3424585))) (node (node (lf 4228243495) (lf 6862891440528599253016) (lf 4228243495) (lf 4228243495)) (node (lf 112713566560397) (lf 1125988427461771284) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846282987) (lf 882783596853772302) (lf 16846282987) (lf 16846282987)) (node (lf 954870333050617872) (lf 130849265991716) (lf 954870333050617872) (lf 954870333050617872))))) (node (node (node (node (lf 10000375941) (lf 900809545872900120) (lf 1107994367903711268) (lf 10000375941)) (node (lf 7583703085) (lf 6862963498122637312024) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967755) (lf 882794047985975322) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943791) (lf 9224065669270903930894) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509398537) (lf 900812295390167080) (lf 1107994367903711282) (lf 44533509398537)) (node (lf 3825655833) (lf 8043735265026314502172) (lf 3825655833) (lf 3825655833)) (node (lf 46734814781461) (lf 1108013059601661985) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440295513) (lf 7453178241490100633620) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 120407194837147) (lf 900827140072210486) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341791) (lf 9298140884738121613342) (lf 4228341791) (lf 4228341791)) (node (lf 16711885013) (lf 115454224138248) (lf 16711885013) (lf 16711885013)) (node (lf 3514795) (lf 2550431766) (lf 3514795) (lf 3514795))) (node (node (lf 1384489) (lf 6346364587667236257808) (lf 1384489) (lf 1384489)) (node (lf 48933166964745) (lf 725157614727577612) (lf 48933166964745) (lf 48933166964745)) (node (lf 778329) (lf 76968230043660) (lf 778329) (lf 778329)) (node (lf 3440993) (lf 945840589646364698) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4899151881) (lf 774708756574732316) (lf 127550328553510) (lf 4899151881)) (node (lf 3624304691) (lf 6346391615862070296604) (lf 3624304691) (lf 3624304691)) (node (lf 8191291231262545068174) (lf 8657453092) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 1071934784022036494) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 819749701120606252) (lf 1108019656671526962) (lf 1220629)) (node (lf 16711622825) (lf 9297933719155262193694) (lf 16711622825) (lf 16711622825)) (node (lf 134704738771093) (lf 78067741605896) (lf 134704738771093) (lf 134704738771093)) (node (lf 1121531563521933496) (lf 945837291111497748) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 85837127663781805736280076) (lf 981886984287633466) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1056831) (lf 7527109346167288709164) (lf 1056831) (lf 1056831)) (node (lf 50033349713947) (lf 107756703334408) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490077) (lf 127550328455190) (lf 3490077) (lf 3490077))) (node (node (lf 15570763945) (lf 6862900443329807499280) (lf 15570763945) (lf 15570763945)) (node (lf 1044953874296258756) (lf 693632416597884942) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1925283) (lf 1098955282677268492) (lf 1925283) (lf 1925283)) (node (lf 3506553) (lf 891797393312727066) (lf 3506553) (lf 3506553)))) (node (node (node (lf 41784394776589) (lf 1116982328255512604) (lf 1107994367903711270) (lf 41784394776589)) (node (lf 134702591025301) (lf 7379454319987958022172) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027448521) (lf 127550328455201) (lf 14027448521) (lf 14027448521)) (node (lf 139104664576181) (lf 7453376396575170412558) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7822230220957683957892) (lf 810743601377476654) (lf 8781695123058330501190) (lf 7822230220957683957892)) (node (lf 138001394393243) (lf 8855247890182446678046) (lf 138001394393243) (lf 138001394393243)) (node (lf 103366625961301253300994070) (lf 891794094777597960) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2072701) (lf 8781532965983954173972) (lf 2072701) (lf 2072701))) (node (node (lf 52231030431771) (lf 927853684363739212) (lf 52231030431771) (lf 52231030431771)) (node (lf 1630403) (lf 8043708259921224646714) (lf 1630403) (lf 1630403)) (node (lf 999919527894007962) (lf 1044943972181000200) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424567) (lf 945863679390810134) (lf 3424567) (lf 3424567))) (node (node (lf 4094009381) (lf 9297933711458680799248) (lf 4094009381) (lf 4094009381)) (node (lf 8634058124478159274122) (lf 88520618459156) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61579698176040) (lf 666610812592488462) (lf 61579698176040) (lf 61579698176040)) (node (lf 878294295977984016) (lf 7748542322750639390746) (lf 878294295977984016) (lf 878294295977984016)))) (node (node (node (lf 43432789811215) (lf 981874339568369694) (lf 1108016358136594470) (lf 43432789811215)) (node (lf 30239992635415) (lf 8043600157037493141532) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410953392339) (lf 945863679390810145) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 693635708220522516) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252200188107210772) (lf 900818892459933748) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094009373) (lf 9150422816960100646942) (lf 4094009373) (lf 4094009373)) (node (lf 1777753) (lf 127550328324104) (lf 1777753) (lf 1777753)) (node (lf 16846282975) (lf 9003056024455457079316) (lf 16846282975) (lf 16846282975))) (node (node (lf 270361) (lf 1080980469741125716) (lf 270361) (lf 270361)) (node (lf 8412670170696942895236) (lf 88520618311688) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376087631) (lf 5682236762817187397644) (lf 6376087631) (lf 6376087631)) (node (lf 3359055) (lf 1071972167417741334) (lf 3359055) (lf 3359055))) (node (node (lf 7449468943) (lf 6198817661073102192664) (lf 7449468943) (lf 7449468943)) (node (lf 114362968260748) (lf 8657354774) (lf 114362968260748) (lf 114362968260748)) (node (lf 8389533741) (lf 1044913185855029262) (lf 8389533741) (lf 8389533741)) (node (lf 1116982327450206224) (lf 108856349179940) (lf 1116982327450206224) (lf 1116982327450206224))))) (node (node (node (node (lf 188425) (lf 954852741401444376) (lf 1126010965704917028) (lf 188425)) (node (lf 11879702701) (lf 6715425574329711493144) (lf 11879702701) (lf 11879702701)) (node (lf 131405666967695) (lf 909815645750247450) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211049) (lf 891790796242845710) (lf 7584211049) (lf 7584211049))) (node (node (lf 97316511015053) (lf 927833893154439208) (lf 1071967769371164722) (lf 97316511015053)) (node (lf 8120639541) (lf 9150566931048665137180) (lf 8120639541) (lf 8120639541)) (node (lf 64327135043605) (lf 76968229961736) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955257345633878072) (lf 882786895388770324) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6862900449933387776138) (lf 963870386754863158) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325111) (lf 6715398561528040243240) (lf 12819325111) (lf 12819325111)) (node (lf 16711884953) (lf 135247849357320) (lf 16711884953) (lf 16711884953)) (node (lf 3457297) (lf 111055640756246) (lf 3457297) (lf 3457297))) (node (node (lf 57727112241189) (lf 7600743184681767469072) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 725164211797442572) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 106390194915959185433296928) (lf 1125976880844029964) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3539297) (lf 1125984577425539098) (lf 3539297) (lf 3539297)))) (node (node (node (lf 40134926082057) (lf 837759151358033948) (lf 137447141163046) (lf 40134926082057)) (node (lf 31339638579237) (lf 6862900449926877265948) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092016033906830) (lf 127554154201124) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 882783596854001678) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801187861) (lf 900827139401121836) (lf 8781541999571487998020) (lf 46732801187861)) (node (lf 4094124083) (lf 7600842271570151194654) (lf 4094124083) (lf 4094124083)) (node (lf 1098997070630109332) (lf 891790796242665480) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2056315) (lf 1107966880112754708) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186381) (lf 1135009371618508858) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564861) (lf 9298077842039919706156) (lf 1564861) (lf 1564861)) (node (lf 104576584825608357357895706) (lf 127550328553480) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3440927) (lf 137447141064726) (lf 3440927) (lf 3440927))) (node (node (lf 376876) (lf 8043492064049366286352) (lf 376876) (lf 376876)) (node (lf 50033081294923) (lf 882794047180668942) (lf 50033081294923) (lf 50033081294923)) (node (lf 1089999767986520226) (lf 909804095509151756) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3416479) (lf 1098962979258777626) (lf 3416479) (lf 3416479)))) (node (node (node (lf 112710479126669) (lf 783715955963707422) (lf 1107996566926999590) (lf 112710479126669)) (node (lf 1098981675520925844) (lf 7527046286976412385308) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 16174948557) (lf 134148203528225) (lf 16174948557) (lf 16174948557)) (node (lf 136905641205973) (lf 9076689875064563744782) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 47830836387863) (lf 900827139535339566) (lf 9076897071433748742214) (lf 47830836387863)) (node (lf 1126004373065261210) (lf 7379517371482252951582) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804250415315) (lf 1071938082556772360) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615677) (lf 7748524305053594992660) (lf 8389615677) (lf 8389615677))) (node (node (lf 86441664369572614550798350) (lf 981896879892283468) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 46734412161093) (lf 9150566947541339553850) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241869909) (lf 1126008766681628680) (lf 6241869909) (lf 6241869909)) (node (lf 3522875) (lf 1126007667169984534) (lf 3522875) (lf 3522875))) (node (node (lf 11812577420) (lf 7822257235954015617040) (lf 11812577420) (lf 11812577420)) (node (lf 42336231399437) (lf 945837291111456788) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803273) (lf 8559955861018387841038) (lf 136905372803273) (lf 136905372803273)) (node (lf 819744752043212816) (lf 9224281848650087874586) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 96217938927759) (lf 1116982328389730334) (lf 1126035154961088550) (lf 96217938927759)) (node (lf 65425170161703) (lf 7822257242551085383708) (lf 65425170161703) (lf 65425170161703)) (node (lf 120410953375891) (lf 1126007669787672644) (lf 120410953375891) (lf 120410953375891)) (node (lf 65978684325942) (lf 882786895388655636) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 101165808427156) (lf 927840490224205876) (lf 101165808427156) (lf 101165808427156)) (node (lf 12685107373) (lf 7600977379558972555294) (lf 12685107373) (lf 12685107373)) (node (lf 5973401625) (lf 137447140933640) (lf 5973401625) (lf 5973401625)) (node (lf 16577847487) (lf 84664811470870) (lf 16577847487) (lf 16577847487))) (node (node (lf 1319065) (lf 981902379597906006) (lf 1319065) (lf 1319065)) (node (lf 5839069255) (lf 2550407176) (lf 5839069255) (lf 5839069255)) (node (lf 6375989279) (lf 7231763265011608305676) (lf 6375989279) (lf 6375989279)) (node (lf 3391829) (lf 1071984262045827094) (lf 3391829) (lf 3391829))) (node (node (lf 104465417232526) (lf 7379409281792660979736) (lf 104465417232526) (lf 104465417232526)) (node (lf 44535523139655) (lf 111061479538710) (lf 44535523139655) (lf 44535523139655)) (node (lf 8322416684) (lf 1125977980355657742) (lf 8322416684) (lf 8322416684)) (node (lf 756694357796782104) (lf 130849266090020) (lf 756694357796782104) (lf 756694357796782104)))))) (node (node (node (node (node (lf 1597573) (lf 878297595049787416) (lf 1044942872669356068) (lf 1597573)) (node (lf 1450033) (lf 9150296712871999160344) (lf 1450033) (lf 1450033)) (node (lf 52232104534031) (lf 134151224066070) (lf 52232104534031) (lf 52232104534031)) (node (lf 7517102158) (lf 7305604285601620901902) (lf 7517102158) (lf 7517102158))) (node (node (lf 927828394321764490) (lf 878297596123529256) (lf 1098986069003108402) (lf 927828394321764490)) (node (lf 135252682408119) (lf 9297996768450533867548) (lf 135252682408119) (lf 135252682408119)) (node (lf 8929206032956583854226) (lf 945866983227408458) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880279) (lf 1071938082556788756) (lf 16577880279) (lf 16577880279))) (node (node (lf 32437673631771) (lf 981883685752750132) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091061) (lf 8855364983772758523934) (lf 16980091061) (lf 16980091061)) (node (lf 5973286937) (lf 909811792090447880) (lf 5973286937) (lf 5973286937)) (node (lf 137454927200446) (lf 909811792090447894) (lf 137454927200446) (lf 137454927200446))) (node (node (lf 3489988645) (lf 1117012565295038554) (lf 3489988645) (lf 3489988645)) (node (lf 113263121064130) (lf 108860308766728) (lf 113263121064130) (lf 113263121064130)) (node (lf 14967038159) (lf 5682263784414951669772) (lf 14967038159) (lf 14967038159)) (node (lf 3359067) (lf 1108019656671526934) (lf 3359067) (lf 3359067)))) (node (node (node (lf 581647) (lf 1080953530968047640) (lf 1108013059601661988) (lf 581647)) (node (lf 11879686289) (lf 7379535382582227583000) (lf 11879686289) (lf 11879686289)) (node (lf 122609439694991) (lf 1107974029354909722) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507192074417) (lf 1107963581577854990) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7674638256168252850316) (lf 981877088682983464) (lf 1071972167417741362) (lf 7674638256168252850316)) (node (lf 12416639145) (lf 8043537107742221467678) (lf 12416639145) (lf 12416639145)) (node (lf 134704738771155) (lf 1044912086343319560) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775456441) (lf 1071938082556903444) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8043618172539877081226) (lf 1135007172595253302) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819292319) (lf 8043618178033072422952) (lf 12819292319) (lf 12819292319)) (node (lf 51133398212635) (lf 111055640772616) (lf 51133398212635) (lf 51133398212635)) (node (lf 3424537) (lf 135247849357334) (lf 3424537) (lf 3424537))) (node (node (lf 57727112224777) (lf 7379400270195359711248) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035271) (lf 882794047046451212) (lf 128107132035271) (lf 128107132035271)) (node (lf 1777825) (lf 76969169682444) (lf 1777825) (lf 1777825)) (node (lf 3506545) (lf 945840589646381082) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13624270987) (lf 954852741669879836) (lf 1071964470836232230) (lf 13624270987)) (node (lf 64324987412501) (lf 7895918118056491204636) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436465169) (lf 107756703236129) (lf 5436465169) (lf 5436465169)) (node (lf 66528305913909) (lf 1071934784022134798) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117110136316053) (lf 954870334929666092) (lf 8781695121958818873412) (lf 117110136316053)) (node (lf 8254906427) (lf 6715425577628246376478) (lf 8254906427) (lf 8254906427)) (node (lf 65427317907539) (lf 1125977980355592200) (lf 65427317907539) (lf 65427317907539)) (node (lf 16980599003) (lf 945837291111596052) (lf 16980599003) (lf 16980599003))) (node (node (lf 846764701413179532) (lf 954873085252239432) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1548465) (lf 7896044232040197341236) (lf 1548465) (lf 1548465)) (node (lf 122610245001371) (lf 891820483057057800) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522857) (lf 127550328553494) (lf 3522857) (lf 3522857))) (node (node (lf 3288702989) (lf 6641602564839673528336) (lf 3288702989) (lf 3288702989)) (node (lf 120410416455883) (lf 1107974028549603342) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908841) (lf 1107962482066243596) (lf 1908841) (lf 1908841)) (node (lf 3383707) (lf 7453376403172240179226) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7527046280383705464964) (lf 878304192522305566) (lf 1108000964973576230) (lf 7527046280383705464964)) (node (lf 31339772796967) (lf 7527055294175667142684) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855378520966094717072) (lf 108862456250418) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 134705544077493) (lf 8560235084195285319694) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47832447049751) (lf 981880387217866798) (lf 9003083080138081812562) (lf 47832447049751)) (node (lf 4094124085) (lf 7379535385880762466334) (lf 4094124085) (lf 4094124085)) (node (lf 135804653068487) (lf 2416099336) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980590836) (lf 8560199058696801173524) (lf 16980590836) (lf 16980590836))) (node (node (lf 999887088878043278) (lf 963883580894396494) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 117111747322053) (lf 88520216551438) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369941) (lf 1044950569250865160) (lf 8389369941) (lf 8389369941)) (node (lf 3506497) (lf 1107994367903711254) (lf 3506497) (lf 3506497))) (node (node (lf 3288719399) (lf 7600977371862391160848) (lf 3288719399) (lf 3288719399)) (node (lf 5167947789) (lf 1098966829697499156) (lf 5167947789) (lf 5167947789)) (node (lf 1117024664621449384) (lf 78067741671438) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 918841536031588368) (lf 111055640772644) (lf 918841536031588368) (lf 918841536031588368))))) (node (node (node (node (lf 1335443) (lf 878301993096364056) (lf 1044943972181000228) (lf 1335443)) (node (lf 7583703087) (lf 7379454317788934766616) (lf 7583703087) (lf 7583703087)) (node (lf 100949364644900102929465358) (lf 88521021095962) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194319) (lf 8781343811501069385742) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 878301994170105896) (lf 1044943972181000242) (lf 1187857)) (node (lf 1515577) (lf 8043699236229295472668) (lf 1515577) (lf 1515577)) (node (lf 48933972369429) (lf 1098993765584617505) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528440393833) (lf 693635709025861652) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 49481915793435) (lf 1135006073083625524) (lf 49481915793435) (lf 49481915793435)) (node (lf 9298010295745849426076) (lf 8043744273325080887326) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16711885015) (lf 107756703219720) (lf 16711885015) (lf 16711885015)) (node (lf 1056881) (lf 1098962979258581014) (lf 1056881) (lf 1056881))) (node (node (lf 3691323431) (lf 1135043456478969976) (lf 3691323431) (lf 3691323431)) (node (lf 57729259987013) (lf 127554154201096) (lf 57729259987013) (lf 57729259987013)) (node (lf 14966972575) (lf 7305577262904345001996) (lf 14966972575) (lf 14966972575)) (node (lf 3539291) (lf 84665751076890) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1677860873) (lf 878288799225069596) (lf 108856349179942) (lf 1677860873)) (node (lf 16174686353) (lf 7896107267041817853976) (lf 16174686353) (lf 16174686353)) (node (lf 131405532684431) (lf 8657354788) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507124760752) (lf 909805195020779534) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14161191059) (lf 783720904101576748) (lf 1071984262045827122) (lf 14161191059)) (node (lf 12416622745) (lf 7527046288075924013086) (lf 12416622745) (lf 12416622745)) (node (lf 134704470319253) (lf 666610811518697480) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641107641) (lf 882786895388786708) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 51129237069837) (lf 927843788759089210) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564831) (lf 7379508371979579588652) (lf 1564831) (lf 1564831)) (node (lf 52232909840411) (lf 134148203528200) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 108856349081622) (lf 3375389) (lf 3375389))) (node (node (lf 12349472937) (lf 6420178585559972954128) (lf 12349472937) (lf 12349472937)) (node (lf 8560262142083443769540) (lf 725160913396727822) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1990885) (lf 945832893064970252) (lf 1990885) (lf 1990885)) (node (lf 3424633) (lf 1107970178647638042) (lf 3424633) (lf 3424633)))) (node (node (node (lf 42333143965709) (lf 981874339434151964) (lf 1044943972181000230) (lf 42333143965709)) (node (lf 93091568025198314593337380) (lf 9297870667660967264284) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436416017) (lf 108860308766758) (lf 5436416017) (lf 5436416017)) (node (lf 68177573347380) (lf 7748515294555805351950) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 7822122132367603810436) (lf 1080958479508570156) (lf 9224281872839343685702) (lf 7822122132367603810436)) (node (lf 67623924949019) (lf 7822230222052832739358) (lf 67623924949019) (lf 67623924949019)) (node (lf 65426781003799) (lf 81366410756104) (lf 65426781003799) (lf 65426781003799)) (node (lf 16846119099) (lf 1125981278890770452) (lf 16846119099) (lf 16846119099))) (node (node (lf 52228882915351) (lf 1080973872671359048) (lf 52228882915351) (lf 52228882915351)) (node (lf 1450145) (lf 8043681238323460374586) (lf 1450145) (lf 1450145)) (node (lf 138003407855771) (lf 1071964470836232200) (lf 138003407855771) (lf 138003407855771)) (node (lf 3391797) (lf 137447141163030) (lf 3391797) (lf 3391797))) (node (node (lf 368677) (lf 7822194185559232315408) (lf 368677) (lf 368677)) (node (lf 8043708269824413548682) (lf 81366276644884) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66527500509225) (lf 9002902897670079692812) (lf 66527500509225) (lf 66527500509225)) (node (lf 734173610343907344) (lf 9002902905366661087258) (lf 734173610343907344) (lf 734173610343907344)))) (node (node (node (lf 1171471) (lf 927848736225869854) (lf 1108013059601661990) (lf 1171471)) (node (lf 34638307680295) (lf 8043591149838238384156) (lf 34638307680295) (lf 34638307680295)) (node (lf 5772050515) (lf 135250735710258) (lf 5772050515) (lf 5772050515)) (node (lf 9150688575524852891828) (lf 9003056021156922195982) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 31337759285257) (lf 819754099167117364) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074925) (lf 7896044219945569435678) (lf 4094074925) (lf 4094074925)) (node (lf 1108004270019068102) (lf 108856348950536) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16846348527) (lf 9002956945263654748180) (lf 16846348527) (lf 16846348527))) (node (node (lf 1318945) (lf 1135020366734786638) (lf 1318945) (lf 1318945)) (node (lf 8412670172896167502018) (lf 88520081375240) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8389369885) (lf 1126027458379579400) (lf 8389369885) (lf 8389369885)) (node (lf 3457353) (lf 1107996566926999574) (lf 3457353) (lf 3457353))) (node (node (lf 3154436111) (lf 7379400274593406222360) (lf 3154436111) (lf 3154436111)) (node (lf 114912724033677) (lf 88521021014038) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943819) (lf 891790796242731022) (lf 16040943819) (lf 16040943819)) (node (lf 963859940119330832) (lf 134148203528228) (lf 963859940119330832) (lf 963859940119330832))))) (node (node (node (node (lf 13221601413) (lf 900827138058944536) (lf 945866977925742628) (lf 13221601413)) (node (lf 3288670225) (lf 7379472332187444281368) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300559) (lf 891797393312587802) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040714415) (lf 78067876003854) (lf 16040714415) (lf 16040714415))) (node (node (lf 82209907429036952849072140) (lf 900827139132686376) (lf 1126008766681628722) (lf 82209907429036952849072140)) (node (lf 8120639543) (lf 9298113862040845713436) (lf 8120639543) (lf 8120639543)) (node (lf 64327135158293) (lf 639588113840177160) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440295481) (lf 9002704743684521541652) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 120407060603027) (lf 918834390481076278) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228309039) (lf 9150666011339979096094) (lf 4228309039) (lf 4228309039)) (node (lf 14564368537) (lf 127550328438792) (lf 14564368537) (lf 14564368537)) (node (lf 3547567) (lf 3355738134) (lf 3547567) (lf 3547567))) (node (node (lf 26940786663461) (lf 6420151563962208682000) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259986953) (lf 725160913262510092) (lf 57729259986953) (lf 57729259986953)) (node (lf 778321) (lf 76968364261388) (lf 778321) (lf 778321)) (node (lf 3473761) (lf 1071941381091786778) (lf 3473761) (lf 3473761)))) (node (node (node (lf 22541666230281) (lf 783715955829489692) (lf 130849266090022) (lf 22541666230281)) (node (lf 3892740147) (lf 6420178592157042720796) (lf 3892740147) (lf 3892740147)) (node (lf 8781587041621250719886) (lf 107756703219745) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16846332147) (lf 1098956382188912654) (lf 16846332147) (lf 16846332147))) (node (node (lf 29139004497941) (lf 878301994438541356) (lf 1126034055449444402) (lf 29139004497941)) (node (lf 16711622809) (lf 6641611579735509680158) (lf 16711622809) (lf 16711622809)) (node (lf 134704470204565) (lf 78067875823624) (lf 134704470204565) (lf 134704470204565)) (node (lf 1121531563521802424) (lf 1044916484390043668) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 85837127663781805736230924) (lf 981891933633462330) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499769) (lf 8043618180232095678508) (lf 499769) (lf 499769)) (node (lf 67626072694811) (lf 108856349179912) (lf 67626072694811) (lf 67626072694811)) (node (lf 3522845) (lf 130849265991702) (lf 3522845) (lf 3522845))) (node (node (lf 127555698294953) (lf 7379409277394614468624) (lf 127555698294953) (lf 127555698294953)) (node (lf 1044953874766045382) (lf 88520215789582) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1990851) (lf 76969169698828) (lf 1990851) (lf 1990851)) (node (lf 3539321) (lf 909811792090644506) (lf 3539321) (lf 3539321)))) (node (node (node (lf 41784394874893) (lf 1134996726765027356) (lf 945866977925742630) (lf 41784394874893)) (node (lf 134702859460757) (lf 8043537106642709839900) (lf 134702859460757) (lf 134702859460757)) (node (lf 16174948559) (lf 127554154201126) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028069) (lf 7748524301755060109326) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7822230220957885309060) (lf 819750800632234030) (lf 9003056051943247773766) (lf 7822230220957885309060)) (node (lf 138001528610971) (lf 9150395795362336374814) (lf 138001528610971) (lf 138001528610971)) (node (lf 103367511432038939215151126) (lf 909808493555515400) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615733) (lf 9002893894868871446548) (lf 8389615733) (lf 8389615733))) (node (node (lf 86440483642843358226989070) (lf 954875282128011340) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1663171) (lf 8043735281518988918842) (lf 1663171) (lf 1663171)) (node (lf 1126021967331868826) (lf 1071965570347876360) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3522871) (lf 1044942872669356054) (lf 3522871) (lf 3522871))) (node (node (lf 3020201997) (lf 6715398548333900709904) (lf 3020201997) (lf 3020201997)) (node (lf 1679437) (lf 88520618557460) (lf 1679437) (lf 1679437)) (node (lf 65977744687144) (lf 666610812726706190) (lf 65977744687144) (lf 65977744687144)) (node (lf 774708755769425936) (lf 8560199061995336056858) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 43433863553039) (lf 981891931754414110) (lf 1126030756914511910) (lf 43433863553039)) (node (lf 65424633258023) (lf 7379535384781250838556) (lf 65424633258023) (lf 65424633258023)) (node (lf 133605361361107) (lf 945863684692525124) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528440148023) (lf 81366276554772) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 84628054252200188107210760) (lf 900827139937992756) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107757) (lf 9297996769550045495326) (lf 8389107757) (lf 8389107757)) (node (lf 5973401685) (lf 130849265860616) (lf 5973401685) (lf 5973401685)) (node (lf 16846282943) (lf 9076870022348193775636) (lf 16846282943) (lf 16846282943))) (node (node (lf 270353) (lf 1117009266760155220) (lf 270353) (lf 270353)) (node (lf 8412670172895966150788) (lf 10804707336) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6376087583) (lf 639588115316588556) (lf 6376087583) (lf 6376087583)) (node (lf 3457359) (lf 1098993765584617494) (lf 3457359) (lf 3457359))) (node (node (lf 61026049777679) (lf 6420178589958019465240) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713499443340) (lf 10804936726) (lf 112713499443340) (lf 112713499443340)) (node (lf 7583932461) (lf 1071934784021905422) (lf 7583932461) (lf 7583932461)) (node (lf 1134996725959720976) (lf 111055640870948) (lf 1134996725959720976) (lf 1134996725959720976))))) (node (node (node (node (lf 319497) (lf 954870333587488792) (lf 1098993765584617508) (lf 319497)) (node (lf 11879702697) (lf 6862999526919656341528) (lf 11879702697) (lf 11879702697)) (node (lf 122609439695047) (lf 945844442769276954) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584161873) (lf 909805195020763150) (lf 7584161873) (lf 7584161873))) (node (node (lf 114908697059469) (lf 954855490918711336) (lf 1098989367538040882) (lf 114908697059469)) (node (lf 3825541145) (lf 9298140883638609985564) (lf 3825541145) (lf 3825541145)) (node (lf 102762089264516544363790356) (lf 76968364179464) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905775554793) (lf 891794094777729044) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8043492070650799079562) (lf 981884785264377910) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325103) (lf 6715425583125804515368) (lf 12819325103) (lf 12819325103)) (node (lf 9150562459341049888920) (lf 137447141048328) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3490065) (lf 115454224138262) (lf 3490065) (lf 3490065))) (node (node (lf 57727112241161) (lf 5829873768000938803216) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 76968230133772) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1827033) (lf 693631311784656908) (lf 1827033) (lf 1827033)) (node (lf 3375473) (lf 84665751093274) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9597722763) (lf 878304192388087836) (lf 891820483057057830) (lf 9597722763)) (node (lf 33538661834789) (lf 7379409283991684235292) (lf 33538661834789) (lf 33538661834789)) (node (lf 1712209) (lf 130852689133604) (lf 1712209) (lf 1712209)) (node (lf 16846315731) (lf 891790796242960398) (lf 16846315731) (lf 16846315731))) (node (node (lf 46182978224149) (lf 918828892922937388) (lf 7748542345840383574084) (lf 46182978224149)) (node (lf 8254890043) (lf 8043564129339985739806) (lf 8254890043) (lf 8254890043)) (node (lf 1098997070629994644) (lf 909805195020582920) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 68727731871803) (lf 1125981278890672148) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 103914386137229) (lf 918844286085726280) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564857) (lf 7600878309163263246382) (lf 1564857) (lf 1564857)) (node (lf 122610245066955) (lf 130849266089992) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473695) (lf 107756703334422) (lf 3473695) (lf 3473695))) (node (node (lf 475180) (lf 8855148803294062952464) (lf 475180) (lf 475180)) (node (lf 49483258363979) (lf 891801246435426318) (lf 49483258363979) (lf 49483258363979)) (node (lf 16443580645) (lf 945832893064986636) (lf 16443580645) (lf 16443580645)) (node (lf 3441021) (lf 1107970178647736346) (lf 3441021) (lf 3441021)))) (node (node (node (lf 112711552868493) (lf 878297595452440606) (lf 1126010965704917030) (lf 112711552868493)) (node (lf 134152768102548) (lf 8043555121041219354652) (lf 134152768102548) (lf 134152768102548)) (node (lf 14027432081) (lf 134151224066086) (lf 14027432081) (lf 14027432081)) (node (lf 136905641074869) (lf 7748542316153569624078) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3691192343) (lf 918829992434565166) (lf 9224471024023693590598) (lf 3691192343)) (node (lf 1126004373065261210) (lf 7600878300367170224158) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804250415303) (lf 1098959680723648520) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566557) (lf 8560181044298291658772) (lf 8389566557) (lf 8389566557))) (node (node (lf 86441664369572614550765582) (lf 1080976071694614604) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 46184589230149) (lf 9298140900131284402234) (lf 46184589230149) (lf 46184589230149)) (node (lf 6241869901) (lf 1044946171204288520) (lf 6241869901) (lf 6241869901)) (node (lf 3375425) (lf 909835981346619414) (lf 3375425) (lf 3375425))) (node (node (lf 103365905588364) (lf 8043618164838932889616) (lf 103365905588364) (lf 103365905588364)) (node (lf 6241755211) (lf 945844442366623764) (lf 6241755211) (lf 6241755211)) (node (lf 136905372803241) (lf 8781316789903305113614) (lf 136905372803241) (lf 136905372803241)) (node (lf 837759150552727568) (lf 9224317877447106904090) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 113810124972175) (lf 1134996726899245086) (lf 891820483057057842) (lf 113810124972175)) (node (lf 65424633159703) (lf 7896044218846057807900) (lf 65424633159703) (lf 65424633159703)) (node (lf 133605092909203) (lf 909835985037639750) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986659382) (lf 891794094777614356) (lf 7986659382) (lf 7986659382))) (node (node (lf 118757994471572) (lf 954862087988478004) (lf 118757994471572) (lf 118757994471572)) (node (lf 12685107357) (lf 8043699237328807100446) (lf 12685107357) (lf 12685107357)) (node (lf 5973385289) (lf 84664945688584) (lf 5973385289) (lf 5973385289)) (node (lf 16577716415) (lf 84664945688598) (lf 16577716415) (lf 16577716415))) (node (node (lf 1319057) (lf 1080981569252753494) (lf 1319057) (lf 1319057)) (node (lf 5839118407) (lf 10804838408) (lf 5839118407) (lf 5839118407)) (node (lf 14967070935) (lf 8559928838321111941132) (lf 14967070935) (lf 14967070935)) (node (lf 3424597) (lf 1099005860212703254) (lf 3424597) (lf 3424597))) (node (node (lf 130854635831471) (lf 7600770210677578252312) (lf 130854635831471) (lf 130854635831471)) (node (lf 61028331806795) (lf 115459526115350) (lf 61028331806795) (lf 61028331806795)) (node (lf 7516815404) (lf 693632410356760590) (lf 7516815404) (lf 7516815404)) (node (lf 878294296514854936) (lf 135247849472036) (lf 878294296514854936) (lf 878294296514854936)))))))
set_option maxRecDepth 524288 in
private def p41512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf641ed8bd30ed30cec2ce87af0ed12f4e6238c5d17a6170c25b919e8ef71c342909053189618dc19d86d30ed21b543b586010f3a0f648bd438b8bda38dc5dc8e2d0c6e0d541c486d307161b548a8860107b638aa03cc3c500f21dea7fed2191e5d30d67f08c3504f23c5261ac67f1863133c78a47598eb230c484d920f1fed30c613b8c31245230c413b901b2032064c016819f004a4872618d21103de09dc80d90171c3e19fc26084cb2432402a3acd2210eb242949078ff88eb348ac3ac875f839e06f23accffd186230d40de81c103920744918827d04d60cec3af87690f8e1dac3ac879d05a614d423984710786131c261856507b21672918c02d004a007c90ec029243948ae908922aa45f062c0c25211839e4842915c1ef1ffa3864915867f04fe3c5a916c75f067548ae26084cb24323fd2914c193037a060411a522786761dac3b45225833a440c0dd8184a44700a478f522184ee48540168025003e00a4791921da43a19fa90fc0291e4548762608cb51e3648661aa9218a437186c30c5219885e0e2a90bc0291e4148560e79213837a48460c681848ef70f0c23983c52422110426384cb08221dd43bd5211878611cc23883df07b6130c251520f833a10f60e78184886f14cc1e24205887a168421b420184020d04102520d8f3e1d263e38748830709140c1520b8d1e19f2904c6d70c95481e0e781bea40b148423952038dae1b02900c53708e547fe13a8238a3fb0b440e051fb87ae0f024f3c38f06c127664ec89e700f626e25b1c07500ee2afa5b0c53907852ce65b18b390bea2d823b9c17301720a7c07c472d81f20e743b9872ca3f300e4109804d236d194e32986610b7947de2c18708a3eb162427443b588ca08bc05443b3876616941da51f3861a1baa8f8c45b0b55188e3878622a3df118c053414782f6051a06bc7390e45034606b800301a147b62d083f4a3d714342c384550b5547a60b8844100f6468e2ce91a302bd479e0b982eb021604ca8f2c4fd01ba03d28f1c17305ea013409b51e1848a092c761471d854614242ce871d01e9477e02183cea3bb0a840d651db835e179a8ecc3ed00860192390c7210ee71dac3b951d78f4e1c7e3cd871ea3ab086c2288096a30f01048c351d38c6a47462df85bca39f05d4151850901ea46b434e51cd8f861cd63cd8734a397170c2de51c986aa16f23a1c36707f11c5e38b8742a38f0b440df51c58a0205cc15180b901f21cc409947bf85f215bc37187bf0d31470e23a84baa38305d42b780b7235146fe0ed806c8e8b1e943a2519d82ea46728dec217236d1c9e3d88726a377005405680128ec71d8c19d51b98b8217928bbd177067546de0ba80f9013646d639387b10e351d5e38b87568ea71f1c3a951b382e604242bb91b1a29204d28d7c2a30d3203e48d6c7b50e571e6c39551ab808e004a8bfc0ad22fd46a617c8136a34f02bc24251a58b3a025c3898796a3471ce43c8471d8e4e1ec43ca47138e261c728d0c79f0e731f1c39c519f80320dda8b7c01922dd467607c8731026d466e260846e8ea31d44128519989160d8a8cbc53308e546560658668a3271c5c390519184de447a398c7310f7a1c923d1c7130f451dbe3d986738f4a1dba336c6730b5e19b28c7c0b5097d1d1e38b8746a31b010c009518b8092004a3dfc7ad0f771ef43dd44a189421df43d647518ea21ec43df51898e2e1cb28c3c0b1002546160228126a307052c5785181816245fe0228012a2fb092c0c44a618b1a16aa52cca5905da0ba45304a5994b20bdc543517b8e1a13ec2b9859ca2f30cec34d91778e221d8a8bac355071545ce8a48136a2e307bc6dc516f8b820dda8b6c04100cd1e662ce8799094545568aa8554a2d70d2c8b4c33f03f9459e03b807513ed048e31b85bc8243048c0048120a2cb0d4c22a858122a216ac1e3851306ed458e2308632a2c309e413f8db6a2bf0d9c1f9515d97a20d428adc0ad0199286e4ff807314351d863b0833aa2b310ac2d551578c3a182a8a8c45522a216aa8aac483090a18fc2ac5153878e0fd21bac35306e945461d18434a29f0d54009514d84ea3af28a5c04100c51ebe38b879c8e231c443d751498b3a1cc43de8792a28f15748a3512fa25e04c28a3c573228d0936188824ca28f13dc235859d093e1e663c9877d8f7a1df238ac7150f3216728a2d015099a40828a0c59f08694076811853520390936173829104660cec8a0824c8e9f1ef43a7514384a60cec8a0c74f0f7a1d8289fc5190d7144f62e08374a277178c35d4ba197420d4289cc367097144de31d85bca26b0c0c12d40fd82fa03f20b2c17902c944ce289913188b60d9c1dc512f8e6a0cec38a8766a25b2f541a849f582f205f44fa512b859640b2894c517224d040e0be851b0205449e0be8102a24b1f1c3ac51238bda16f21c2c355070944863de8730a23f1c3c311833b0f461e943b2511d8e161c3c2fe511b801a0e2a3c0c7c70f011dd63e38774a2330fec1e2511788060f1288ac2450311444e1eb8364a2230d5c00b83ed06ed443e095810ea21b1304239510b8c9211c2884c3a50bc9441e1659102a20b124c1b240c182560302881c277047144061228236a1ff091c11b50fd807e022287dc3d7078543e620083c4a1ef005c87950f5859608e2879c03f002543c60f881c0a1df113410c85cd0c45) (ReplayFast.packedGroup 6 0x11b493e8029251a4a1c94781d10392373c35e81c1004a4a248b9928b070e0e3433f827704fa09ac1699125034630de61d8c3724594a366e784cb098200949468f1aa50f00a494352918e820cea943cdcf250e07bc26084cb251a48ba947c0291b9e17b45e983db1e314a368ba928b87f610bc8f48e1aa4fb49c4236802924fa373c944c02d1e354a1e33f928584ee3c5a93ecdcf074a131c1c3858707f610642178025176e49f43ae8d76a45f007c6884dcf839e06f46e79115a45e19fa6e7c1cf037a07bc26084cb099e47146e78f51098245d4217801f1975373e2f681cf17a60f8c1eb85c1098e44541b98005002e00640c491cb1b9e092c6c75115875a0eac37a9114a5031ddc3ca5115898e2fec2d544c7874a0e22236d271098e4454236927f9fca00ac78a446d8bda073c2369285243747a48ea446da4fe073c2f685c122de0fec90d83d7077a11b41b7527f839e17b41c6927f25024a161fd921b25070ef42395281870247a481f527f839e0eec8b981bf1ffa00840c4867f046634827fecfa31ffa40ba88ac4c724e2445493f838707f647a47f1927f070e0fec2e0916ea4ff0e341d281a31fc544560e79173037e06f488e867f0cf20a5c18986bd0312061417382330416310e1698c43222949f600b87af24f7142c2d552658a1e1ada8b7c3c107ae495c1b751158eb61d82627c4890dc61eec3d044c7a4e217b426584c3099e131c93d8fe5039e471481f8c4f0c6e414e817911520a5313e2e081cf037e0eec93c8005205e313c7fe837506e6122c1eb84710a4249927fed16f1ff949ee260838922ea0e9493bc3fb24ee073c1e283c1238a06fc0de911d0312061429183d9188e0b9c189820b05321da293cc3530b8216f27fed2211d6202b400c83ab046a08ec1229053096e3ff406a813907e949de8f48fe2a4eb3cac1658efea4e704940bd85aaa4e3180c03c8603077611a4937c6bd0eb149b60e983e324d74994934c5210785499e0e7818888db122c2365265837e180415d823ca4c70f6c930c3c107f6497e1c3838d034549761cc8d04a4b71a3c326524fa496493a92cc3db2209495e245846ea4ab1e8c311525387b6494629a83c2a4970b54925524f8c6e17b436986f70dca0d42926c2470469492e16b8350a49314740695247861a051a3d6c7ad0f761b8a922c1cf246d490e11d8236a48308ec337523f8996133c78d523d845a18ca91dc3db247312541b25237834e06128e2c3db238a0d9291ad173239f0f1426091cea23344641c35233870e48c61c68360a45710bc1c34bd3837a0f042ff81e517a548a618586eca443090c11a521d892e11ba90dc1bd0bfe079490d5211892a11ba8fcc245046947be1578350a3d30f6c1e051e78082005c1a98012a3970d4c31b91caa3cb124c2374c4f9f46313c29a82cb07860f1408881c107be477e18d91e8a3b30e341c351d5a07e00ac79651cf87f645d28e2c46b078546ee1ed8364986b074c1f186008c971a3c32585f30ba101e603c8c34a36745d48d7c3fb078146a61c083c1071a0f5c1b951a784f23cd28cfc041015a04e4092475d87c60f020d1c3db06c101e603c86bd039e467c0de81bf223a0c5c3ae9173206a310c0c4831705220b9c1699125245a068c0c2475d8996130c26784c71e5e13043ae519f80f219fc26584cf1e5e131c26184c1039e06f40df8313223a1d760c486bd05ce310c8ba83fb078a0f0429a852307b20b4c3ae859ca2f708ec0c451738a6a11ca03cc079039e06fc8b7c233031101e60e783bb00f206f2396c5070e59459e0b99172a25f05cc897515f889e47e23dfc70b0f7d1c760ba871c94371c348d747c78ac646ca3dec56923891ec68b38a1a8ee7140c3b947a58e1a473a3cec17523c91e6e0b991a88f2f01048dd476b854e0a1234ec70d0d391a6e386869a826b05cc09a413382e604ca098c173026104de0b981368d331c3434c409b82ee026a04bc177012d03e60ba80f881eb05d407a40f782ea03da371c70b0dc51d763b5875c8e6f1dac39b478d8f361e323b8c79b0ee11d063cd87408eef1e943bb474b8f4a1d2a3c1c7b10f051dfe3d8877e8edb1ec43b647558f621d523c4c7bd0f111d6e3de875a8f0f1f1c3c3459d8f3a16723cac7970b391e4e3ca859c8f231e4c2ce47678f22167219dc76706751d963b2833aa1ef0d4c87b415982e205620adc17102b505760b8815c82af05c40ab409982ee02620afc17102bd44f60bf91eea1df005c8ec50a586ae477a80dc17723a940662b191e69ffb0d4c8b74c5d86b2469a625c45b22bd1ebe1a9913c8ef70ab489a40ab82fe02aa052c17f0149028e0bf80a2815305fc054414382f6050a1b9c35306e5029e0bf80a6828305ec0a0414582f605121e8c35707a105b60bc816c82d305e40b4437186a60dc21bbc35306ed12161ac848489070d64241448186b21202244c70f21dd0dbe1a9836e87130d541c4438786aa0e1a243c359090d0f561ac8488879b0d5c1e643d386ae0f5207fc17d01fd04060be8100879f0d5c1e743b586ae0f4a0b3c17902cd05ae0bc816a871705fc1da423d8daa1b4a03cc239057a0b0c11a823d048a090c03c867f099e3cda03cc2bb03ca073c2f6867f0982131c26584c3099e3ff403c85210a461bd433d870d071607a43bd83550f5e17fc1e08bd38c360fec30c47af87ae)) (q (ReplayFast.packedGroup 6 0xf041eb83e30cf235f48308dbf0d1e005c832864b8b860dca27bc1cf22ea0e2422a84f7098e3bca27bc389071a45d41fd83df039e06f41e083c50a4213dc3c5863f18be120462c917d0c9513de1fd83c50a42073c0de81bf05760d542f6867909ee18fc24f84810da6003c05785130ca616f41b584be89ef10bc21583fb078a148415d845500f20eec64683a3210a13dc3478e6703de4182842c2bb0d7a002c0078759206649cc1658fa687bf073c26083df098e45d41c484551de70ea48428ef30379421682386951a9d3bce215842f189207bc34a8cba989331242d54c8da08607bc72743df89820f7c8d9464b891612b43254c5fa08e483c8634c5389561dfe242800306ed0f7e1dd8079098245d41fd83c50a420e240e781bf0d7a0f7c3bf800f093e1d647d382cb20651dfe1fd83c50a420e341ec81cf223a130403c877f22fa314c62f863f09020f54057848b0c97192c7794c5fa1c6323462f4c538c8214841c684c106aa17b42178c530c7e12042de836b0b89314e0e7917d07b206f403c8c531afb07bc9078e6698a741846298c5fa28e192a3bfc3fb078a14840e781bf057606f403c84f70efe1e2c62cc48118b212ac6b8924521d531668429047244a431a3c5c07920c6483c871477f8c7e18dc87344f787f60f142908355039e0eec2f6842b085e1dfc34a81ef198a18dc8e586d309ee393a3bfc77f18be4544824477f8c6e472c369904309ef194c240449f8c7e0f521efc3bb00f213048ba83fb078a14841c48455039e06fc15d86bd07be002c00785b9024e0f542c7875924e60e8c82143df8d7a0eec03c84c122ea0fec1e28573039e06fc0de83df020a14ec3c5877f0a420e2422a838d07c60aec6be842b085e316437b917d222a35fc32584f7093d35fe6bf81ef1b8144560b691149afb01e41dd86751afa163421c918502c21c226bec6bd01621d648314c59877601e4260917507f60f142908389039e06f40df82bb0bda10ac21786f702da445462c91cb22e235f288ac12102f61af4020812722a202c43ac904298b337140f78d82986f02740314c0d84aa19ba5e7c041015a04e400a919f023e033c06a82d505ae05e48f74b9f84f208e234bc1d31b4d17ee2f681a28ba70f6c78c8523803a343a261c4010781123e78d8405803a344213ec4570c5d09ae0158f2084933c8400e8d16835318742ea41a38c6e474203cc405035201e412486bd0346487c0f8848f22e60f0c0de81c10a4207240e981d105761824387867f04ee09f413582d3224a30dc9169211181a2e7c8cf8bce891f13048d99294880b01e40d4824907b609b600f8d0e849301e40e781bd222a01e412483c1039e0fec0de81f10352068c26084cb238a45d485e4249839e01e40de81f10d2a06a40d183db1a9d01e60d481a30d7a01e47f68c2b185e3f8c1ed91e9080a0ffc1e18f150a46133c237848d09261e4c38a87110f86092430e867f0cf209b434e42498bfe17ec0e886e280f306a40d181cf00f206f494783db049240fc200921a8493073c0de83db188e0f8c6dc83d907be06fc15d81eb03e6447434b84c322e63e841248eaf240a467a124c46f0312123c12482e70ed1130e34b84c1098649dc8ba4079839e01e462c90470b8e0f6c90381bd062606240c283610bfe0b9c14c820b089a447a0d4c1a30352174c8b7926f247e49c494ac3c1080248ba91fd26f247d4a4e30e8608a51b0a8c3b4528387420e1a937d26f03e249c41e083fb0c12187433f827f1e4249f61d28386a4e307c40de85f72506182a937c4c103e2131c304861d242d45be2e9916f005a40428b7c5d308d20e042e083a5070e0fec1e083d707c60dcc00b8db28ba7073c0de81f10ba61a547fec02d1aad32a62e083d707c60dcc618c01719511a560cd81848ba7073c0de81f108d2174c2e083a5070e0fec1e083d707c60dcc00b8185033632a22e9c1cf037a07c41c0c3bb24dd06a60d18381035249fa1fec3f506dd0e6e1eb83e306e6005c6d241a983460e04618837906b606a49498fea8353068c7f68697185e30ac30e85d30d2a0ff41cd81c903a20f041e183ff0a4606a234bc52b080a0f1234ac6950ba213fc237439b8c3a0ff42e981c903a20f7c1cd45d383e618221fec61d037e06f42fe85ff062607ac2b582ed07370f640d4c7690f2a1a5c33985d10ba606a41cd4381839e0ff42d6916f037e06f4189928d0b8e49c48b98381251e0eec1eb83e324fa36ec00b8ffd06e54a360e781bd00f249c494783e3252e49f620091a9002e008464f52718996133c797516f87fa16b493e916f24fa073c03c81bd251e0f5c1f19271003a11bc64f848b250f005c1bb520d9b82491464f43fda50e073c94681bf037a0c4c94d85c70b820e0494783d707c611bc245837706de005c1c692951b750e06828847307020f042ff802707fa083c311920d03f10e0694583bd071a0e0294dd297253300ac0108ce8a52f413c9228d24a52b10041c0528da50e4a34949c5c122df0e941c383fb22dd4a360e781bd00f24a34947c3c10c0a17fa946c079039e06fc15d83d707c649c423784730916148400e8d2b193e187400b85fd06ee1b542d786d2a5170f5c1f183732513005c6e1526b839e49aa943c4cf09963cbc93ec4cf0982131c938cf351b9f49146744c3b9f52491467f446d9c66491465b41a3a4e2) (q (ReplayFast.packedGroup 6 0xe1a2a0c5c1074a431c1c3428d8c7e0014007837506ee121c242850d0a810a2e146833f0515015e3ac802d00ad285e77e91071e2d1e2e243836f0a4243ea136c30903b5015e3ac826d00ae48ba3bfc2cb21fd1d66136805724fd1a561e18521090e122c1b245418a8247c21efc0b11f1a3c547f082bd84f243d2136d263057a015c136438189560dd21b4cf73142e127a136c381243e09b431f85ed24da0d541ef83c107860fec290838722ea0e8c1d084e10eb21a541b483670b7a003c24347598052365234ac017191a16aa1efc63f0bda49b41eb8695004a0e1c2178bb71aee005c1ef46958c7e17b493690e307ae485c1c6869522ea130433c868f0eb217dc2ea819f1a3632742e184ab250d1d662f681bd03ca186430d867f0316175234ac5ed07f60e0c1e285210f150e0603c900507761af41c083c107f60e1c1d28758870301e41eb83e31b5e005c1c085c1074a0dca15ec0571fda0af49318fe2857b01e47f48c2d0c7e17b415e8feb24da369400b86950efe0f041fd838722ea0e8c1d08a1789c216aa3bfcc2d07ae17dc1ef838d0ba21a3c7f787718b8612ac1bb43df870e10ac1ef469580f23fa4616863f0bda49b46d2801717a60f5c37a83df0bfb0e8c1d085aa89ef1a3c33c43df86e20e1c25284190b550f6631f80af095a3174243837109b60e847b942bd8b820e9493c800506ea0e1c252841922b1015e35e81cf00ae0f6c1e186010bfe0d841b28189030a15741798649189d06668368189048a40d202bc07907be066427b81cf0cea0af40df81bd0626079c02b877f07b200b485e43d9839e06fc0de81e705761a5431f85ed24d60f6461885fd0a9e451c68145fd8bda18fc1ac85c70cea1b4c37b86d50bfa188c3d3872b0ee2445c24f800f015e068c14684bf0dda13d42898517060e0c34185839f142e296c5978b31052a02dc07c4c31839e06f40f781e5037e18fc61885210a9e15041e283fb0dee44ac0048169011a38f2618c63f1be91dfe0e786950c7e17043bf8c31188e0f5c1e185ff0a42186c6248367094a12ac655c5e90bca0ad435b4c478b820ddc25684ab19ba45f46b8477f8b82073c34a863f06b217b493585bd07ae00141b9837707560eb425684ab195632347b98d7e857b01e41ef819909ee18fc2e381cf0efe411c62385ed037e06f493582bb06260f646be8fa1093e1b4c26086d50cf219fc2fe8297041e447c15e902c9f43073c0df854f1f4135f60588fa08eff18fc0e785c10efe35f40df9115090e14841e183d707c64a241bb4ffd8b820ddc25590528eff170431f83590bda16f4002926b24da0f5c1b983ab075a1bd42d58c8d174513de90a846da09a0084694419987be073c27b846d0d2a1dfc7fe4057839e0f8c02b8055186a06141e085ff02e60be4223819d0332447a624c4870902000c2c48c4906e91dfe0e781bd03de06fc15d863f0bda49ac93683d70efe454271ece05059638f28a8c1cf0d2a483c6a65147859634d2895c485098219fc13b8d349beb1204260867f04fe09dc79f477f8bda079434a8df50a420f141fd877f0c3132be65790f719551dfe3bf912b06e20dbc00180190b864472895c4ad095611e488eccaf1956005c87b85b106e532ae64c917d195532be662917d195d1dfe2a7863f22c611841a3834f045e3dcc252850d18ba1dfc242814306da00240328089192d37d62f6863f0da61b542fe861b0bda18fc36981e50d2a18646fa91178982064433f4df58c7e127c24080090006129425586ed06920c341858a6100d6107464b446d88da37d26bec4ad095635f288ac0b11f560b2c81b4f738a8216aa6bfc78b18771624278446d87be13dc8ea81cf0bda18fc9368ca924d60f5c0de81e5037e0aec61d837306e216c42e184a508da1b4c7b986f50daa1bb426085fd06920c3418586790c3616ac0c28619083a11642e5806d1afd11b62908479078a4a5c201846d21ee48327b9c2bb0c7e1b4c24f86ed001202c4186830b24ea01ac00e8c9e9953005c0c28dc1034e327a646c34f069205ec0bf91be987717b431f81cf037e06f40f282bb191a186430d916308c21bd42fe834f045e1b5436985210a9e16ac252850d252e30ec2429117059600240448e28991b17b433a83fb078a148437a878b18931434278478b8c7e0d6424f8481001e0dac2de44f787be01e462c920f21a200ac7b943df89ee0f7c0e780790f1631246469215208d32362e083a5070e0fec1e08ca90d2a4a2a624cc491919439e00e8d22a1c717041d29279070e0014863c3fb23f60dca624c1cf037e312434a867f04fe352e13b8cea98930aec27084db0bda352c1c38419218e31227d0d12b1f41431e27084db0c7e49e400287af08ea12ac36986ed069216aa6a5c4e109b60e9c1d28c48991b17b40e781bd17a60f5c1f186790d1a399c34a8d4b070e10bc30791b91919352e1d28d4a9ccf410c6df85c1074a005c1b9478b8f16399c6fa50858da61bb4779c33d0e11399e0e78695241e35a26fad06b248a34b26bed07322fa3ae23c5c4f707be1e2c1c3850d0bda073c0de81e50c32458c23086f5069e16aa62fc67509d9316683092451a511e2e21784190b0e0e0c1fd85ed0f16136c31f81cf037e0aec0de83c50a421b4c36a85fd0cfe19e462c81ef04fe483c6fa4c59830a172c62b85aa8f17073c0de8079191a) (ReplayFast.packedGroup 6 0x142407b91b5013113be279859f09dd4c5e28684e8a62b01cc18d815ea6270a9c10f81b6a6230a8c34c530f8b2205b21b4c02506d14c3629b8470a617144c2858388a61313848ba5307865216243448708a60b011c21183d0a13b17bc21483d0a1230ee41c44e3f9c7e4244204840b2115424684e8403212105961978164a60711640554e418c8a3d2a71fce471c7e100472053018442020405352ff8b061b3c38252fd865a46a297dc3290e094be61118632a5ef0e1c8ba92df8afe4b7a97ac2a905094bce1cc8360a5e311843185083a11e0e4484152ef88a610e2976c58d0e0d4bae1c88360a35316348d452e98bc606e2973c5810b0e0f52972c5830e094b8e2a5849ea5c30f441c392df8a1a47c296ec32102d92f56608812b17a94b6e16d811ca5b3006406752d788ae184c1118630a5ab162c0b352d38a164b462c385aaa59f152c1da52cd808e17c41da52cb8a1e1ae2964c50b08ea13b289dc2b522754b1e05b84fd01e94b1618882910ec14b0e14e86450d314b062c483290d121c1295fc30b0dd54af628e82b702014aee37585ed2573068c37652b7827e2c8600a80cc94a3147435d4a0b94162c8405c8a508cab195418385bd256b17b437552b3875a17aa958c5b10bcd4abe06a80cf055e449a171cf4509263cfa170c2cd05a23a42130c2e1067a0b8a12fc261068a097a0c1c1cf03054ab60848a86a5570f5c30052a9859a08da886c52122194a9e00b83f096a722b445485f511052bfe24b8470951f2a3c57f810716a54a96058854f023d4a8e51a8ab102162aaa950c4750aa94a7e08c82d8a53b2abc06c8a18a53701d41e052978ade04da94ac13520361cce3898732a5270a8c284869b2517188c944c7a30f654a1e1df83fb221a45d2360c1bf0bf21b02591c62323ae0262550caa116460374506527f96be041c54f47218e420e7293bc53508e149d63888792a4e717e40c441d583aa489a8ecd1d906c549c6020813900d549be2e68184a4db005409c80ad01a949ae023808ca4bf076c034523f809215341da4adb95de2b6c07089faa46b010c1f683d0a44b00e48db521f83b6018a370c6e10ed1486e265846ea42f09e433e520f81860962902c2cd038147ee0e6917ca3df11d42a951e987ae0d828eac475097147463d18732a38b0f1c2a951bf83e206f28dcc1cd030946ce1668238a353185c38451878282051418280d2a3030cac0b551718c3a17fa8b7c63f0a9e02c42435159811a021c8a8c2210155285e00f8a16a28f007c681512b8b1213b288ed23b1cf144662c68432a22f0e341c44c0398060d4288ac01d1a5143f67a3801d1a7943d617686e30f761d82871c4cf08dd431e0e981bea17b3d240149036a17700b485d50538a9e02c424f5003805a41fa7fec2fb05b13e8631983470dd93bce1ac91869d630d648c04e6782d2023271ec303043a0d426fac3870a1a13b26e2cc1f06a1175e34785d69b7718dc33286d29b7309dc11a4d958926466a6bfc277032535f622e8632995f074c0de4ca989263aea646c3e307b636e262ec5170201313e114862e988f1b842b0876898630e446844a17805233ba3c5c0291ea1174e1cc8cee8a83007c677448f88ae0e1a236c53524690f7e30c822f01110e6e7d180ad1d610dae290847086d3006c69242499a4a00747974199893a46ea03cc1d300a901b6237838d09820e2202bc06d00ae092403c863f03320da41e083c30802148480191bb09160dac243436980da0da21b5c0b1186101b602b824900f206643018675073606f40e081d305760f7c1e083c3080210242908e1d1b563f941b580b100da285a1b5d0f70b6a0daa1efc5f70c161004247439b80ae09240cc81f124fd0da60cc85d2851b130433f424980f20664124828d07820f0c1fd852107360da424f84c10cfe09fc942439ba4be3f8a146c24900ae06641ed8fe303e206f42fb860b07f645d478c84c104fe19fa124c05703320a341cd83c125260fec93e82488737015c14681bd0bee18221b4c0b10052285a146c05700f218fc0cc81e503e207d470b8c2d07be0a341e083c3251e0fec29081d3090e369425290fd013e0da2146cc2d07c6369487b85b1051a0e6c2528c4680f3066403c8fe9033201e4911419980ae06640e781bd251e0f6c0f883d9a1ce3cb20ccc46d00ae073c0de81f1037e0f642a0819886d718fc243849f0da612ac37685891de506660e781bd039e4a3c1f183d703ea07c40cc863f0b820dac20083c50a42121c24f84ad095613048d48005004232ba1b5cdbb002e3ff20ccc1cf251e0f8c1eb81f503e2073c654863f252e10041e28521090e127c25684ab098206648d4924506d644721ecc46d00ae073c0de81f1037e0f642a0c0b124ea007467f82cb1a410f660e781bd251e0f8c1eb81f10c7e073c1ec85c1074a15043c58017003212ac0c48dc50496362a1ecc1cf19520f649228c4f095a12ac667917d1a5d313e31f848506e2136c5bf8c4787420da21eccc57188e0f642558eb722fa41b2236c057039e06f40f8807908da015c0e781bd251e0f6c1f183d703e201e47338c588d2b0f6c34a4c49891646ea623c63f090e2f4c29083a1223130c678d806d9f220af47fa406980da00040344bd38c7e121c24284db1ee52ede20c928296630c1c3764b2f85561ada136c26d00c9296e20c8759874e)))) (q (q (ReplayFast.packedGroup 6 0x171c2fd869d0c5e1edc54d821b244e0ba40ed8a5e8663168c1a186c523a64cca060c17902f6292418a817f1356280c2d482ed06622a7406085c70a521424151870b02f605fc4d581791492168c0b78343244e48b43db87790f521d2434d86750e12180c99f911f1536183c3088a9314d615f403a8411005a07e2060c2a30a121c2c0bd817f1356168c0b785a9069e0d0c3198a9b04361144913833b0f6e1c7c39580c10d36447c33a86030e1103060bd834f0b5218cc54d85c915161f143db817f1356114428482a30e1605e4524809502de17cc54785310dc61674321864502a6053c80d80c101e914c628485a70b4605ec2d483430dbe159c9888a950cea0d9c38483f107f20ebc0218421160514a6109820d0436297c5358a9b0c22313a198c6d50b4e168c1a6834306621c2438286b70bda18dc369433185da1c2c0bc817b14920c540bf89ab140602540b785a9069e19d43418a7501b60a5460586ef0c5e2a6c10d82cb058348b43a98280812b168c1a186bd0e0a0b043418681012a0b440bc817d06921af4375817f02de05ec2d4834f15e2277c5af8a8114562d645a5870b0ade0be407384fd0af60a5418c86d7180e1a7c3198b5b043611443b440958d7a168c1a187050cea1c1c1a486eb02f205bc0be85290a6e14c4198833514c61c2c04a81090db62b6c57784fd0db31e4c3c184d6812b1c2c0bc817f02de05ec51e89a514e629fc06d8295063213f426b87850f021b748c4922d0ece025407b433182f205ec36c42c186921af4375817902f60b0419886d9821a042c35f8a4e86631af42d183430e0a19d4383817f02f62a1419886d90db604244d28451088e2a0c3078a7a8db30cd428482a306921af43758a630e1614c4294817f02de05ec2d4834f24ea1c542e387b50c661a6436c876913e604244d2821b150527ce0bf8179136a086c579433186921af43758a63066a168c1a187070e0a19d44f98330950b05e40bd8af502122a12531c17902f648d24f9c17f02f61b6c084831b134a2994228861115051b6e0bf8179136a11442238af30c1e2baa19ac17902f605f44f6810913f50cc619883350a6214a40b785090e2a1ed453142c18d7a168c1a187050cea0d24375817f02f205bc2d4834f02fa1b6c31989f305822bc44ef8b5f14562d745ad870b05f20a8c284821b267a464c8c4922702a20534164d01b025603d2160c17f02f205bc16082c91406041c5898b15137a4d0458849f382fe05bc0bd817d15022a7c54e89ab13e62a6c16082c926831c2c15185090436489c99ec7b714c71b5c34c46db8d7a168c1a187050cea1c1c1a486eb02f205ec2e3933d059e0b0416486db14c62a740838b1294c7280c33a817f02de05ec38682a30a121a6c3d587b30f6e1d4c3d19227268249d49a181070afa15ec0a789ab15262a64140820d0c2e1a2453153438c0605fc0bc89bd263208345888611157d4d06301817f02f24cfc08389bd2632111c588860f16094cfe301817f02f626ac98c84471536183c54946db86921af4375817902f64cfc36d8a9ea67f041c2b78b14940705e40bd817d1406041c4f952758e1a0a8c28492750d354cf6301817f02f205bc0bd817d15e2277c5af8a8114562d74385856f0546142434d87b30f6a1e8c98c8b5b0c1e2d542be84470e294cee2d4834f0bbe18ca99cc099266f1c4c3b24283a45a1d4c14152ad81b60a54948815ea46b4ab457b521f983a0f8c5ce516587da005c91a83b5260a45941b95091a61616aa804c34f069205ec0bf921e83c3078473b4c5598aa3aa424a900898ab124c24b8e9c971b4ca484840c7855e031c62e4b7d98aa2e340ce8b7c98ab066c0d38c548c1707d43055335822a0512999c7050bf61c22998c58b02d14cbe0308146a65b089c055532b896216aa994c38908aa45d2993c30304b14c8e1da845307a54a9e03492a700c54c7e22b8630a63b077445f531b8b221c12969c3ed079d470e229863f093e4b4c2434b85892a11c25bac4e522e92c0e2f783d294ab16041da4a31874a17042f44a2f80060192513c1ff010928860bc817d13fe038458149fd82fe05e404349e582fe05e44f1c423010d278660c839116f126de00a8064934f0e4401849998266056c39c872e806305fc0bc817b02fa0004001931d2636005401889a7133226dc4fe80b913c2278c8e1811f13ca042498f8c1493c705fc0bc89b702fa26640bd89a713c6037498f8bf893fb4c6c00a89fd1795283e393876293fb00c40bf8179136e05f406c899880634c6c00a803116ea00745e546d185f21b8a018d31b263a29540be817913fa05ec4f78003000200c408e8a27020e11da018c001000600540be817913fa05ec4f78007000a00c408f8a31021211de5bc801d17dd00c60be817913fa05ec4f785a7144202f451684bb097e470c23b8a2f0da2283c072803116ed1b461a6834f037216fc2de86d117092dce5b9801d17612e161a4834305b528861a6834902fa09645104a55a63a29540178b8494ab4c7c52a803702f205ec9918a3ea64b1c4438d532381b22dda52ac34d02f60d3c98f81af14a94c861fd8086a63f02e41b151c38b4e470a98ec01726372dbc00e8b9aa603116498052a1817e00d41b14e8d8afe4a820f0cdd502963a320eec1dd068e078298cc21b08a2188a8dac32b0b22184438444f38546) (q (ReplayFast.packedGroup 6 0x2b9c10b829f0ef10536060817902f604b451e856302fe26d419a8095069216a410d814d0c821bb453185f30bea2ba4951815315da0554564829b23821de4025874315cd05560bc817b147a0be41a6834902aa012c94b81e3816a098a0aac349069e078a0a9c17902f628f41a4834f01722a543cd414d82f205fc4da817b147a0d243688af70dda196432d8aed15920a6c507412d825a05fc0bd80c10212269441f883d0aee02542d3834d02f205bc2d4834f029a2a0c31786330dbe183c306812f14ca29ec045815314c60834039844717921c2c37785fb178e1adc5e28a850d221a4c370414d82f60304084883f107a0cd404a85a70b460d341a1814d02aa0b14542852914e6036c60586ef0e910b160bf817b0212269453284510e1e15dc19a816f0a120b143b3873901b24c52162c17b0692158454382c90dd50556060810902f604b42d1834302a9053609680c10212168c0bd8343029a055638487070cea055454282c50ac22a1c164c6c502a50b1606083350a120a8c0bf817b02122694228821b0e1e04b42bb816f06920d3c3b487150f6a1a6432086ed03b629620aac5a306861c240bf817b02122694228821b0e1e20fc41e8577066a0d340b78349069e14a452f8a7314fe036c14a84fd180a1874601869f0dda301c6238a62829b05fc0bd8109134a1144387883f107a15dc19a816f0c06185430b8a7b00ea054c0a68a850a52297c5398a7f01b613f48d1414d8a1205320a9c17b107e20f41a485610aba2a1c53e81518ca61bb20a6c17f02f62694228821b0e1e169c0b785a90e2a1d9c3d387750c4610442e385c906f20edc53b412d82fe05ec0608109134a20fc41e8335066605440a6831b0632299453986df0a522a0c5428451005e13ca060c17901822bc40968b5b02a60c6c36f8b4082a705ec0608a8102f22bc449b89350b520d3c0968b5b0c5e18cc097927f05f215bc0be8a2b058a2d7428482a30ec216a41a7862f02fe277c0bc8af102de1b7c3078b4116aa08342be84470ed1053e3d6869c825f0d2495d412d82fa030451582c516ba1424151876102f62a040bf89df02f22bc40b78349069e086c228815324fe1bac376812f025a0bd40ed8b36825f24d449b817d145605fc4ef817915e205440a6831b063213cc5a08b4b066200dc9898b26825b053c228821b0ed20cec096812f0e3e1cac80d814b01e9053e10d814e82a7086c28482a305f21c740a7c15502a6053c19d871f0e560b2238ec2f90ade114410d850905461da42ce8151029a464c80d812b0e390b163b080c1126a24dc0be8a2b058a0a545474761818224d449b817915e202540bd83490b520d3c387870b16da2d6c93f86c5257218ca162c0c115262a2c162817d145605ec540817f13be05e457880950b4e0d340b78349069e0cec3b0871f0e5629ac3dd8b4f14ea2c9c01b877316ae280c37686bb24fe17745ad84510bea026c59b8a958096078a53ac0c115262a2c162817f13be025499d8a7508a22d6a549c935126e05e45788319151f14a45a54a8b82f60304540817915e20d2417882f91692295c93f4a7582fa28ac0bd8a8102fe277c0bc8af10b4e05bc19d87610e561eec5358b4f2276280c5ab85690a0602e43b4814f01e929ae395871f0a0e1de2501c6410cb249fc2b786e2858b05fc4ef821704362c9c99d8b5a818305e450180c1020e21dc43a82c509fa14245878b1314bf169c2d1834d06861a043a4c6b926661ada162c1790182041c43a817f137a21dc1758a03069a05bc1a482c5154e00dc10b829f14be2c4438784510e920c4457085291626172c53591b7013602d405b871b15a61c4434e864104c529ae0bc817b06920d3c025804d03c64a8a3a4c29f042e00dc19d86dd0e3e1d2252fc17f02f226f40b785a9069e18bc30786df160a022c55f844716c60c4c5b39338858b05e4060810710ea21dc50182c5052a0a8c57085291625295e32d86ec8a53169c2d1834d06861a0c35c9333165d0b16162852893570d341a182868dbf16a41a786de8a530304083817f02f226f42d4834f0a52083410d8abf16221b7e308862e8a53030408381790a522b4c501817f137a05bc36f82eb0ec61c9c19d871f0ef22bec3c28b11069226ac3768665141e2c32294c16f0182041c36f82eb0ec61c9c50180b70a5203e2507c0b9005e03e24d5c0c1020e05e40bd8349069e2c54428c5f503b64a8a3c2c5a9069e178431947798072113c3a9c0f90e9304ac04d46df82f21c3c3868b1126762c4a294c0c102f2041c501817f005e26f2060ca03069a05fc0bc816f02f60d241a7817d149226ac18a80c1153e1bb4294865b0cb229bc0688a9505ce0a6c05d850316d21b7452b933b1536086c3b1872701f200e49748a8a8dbb00dc10b8531941e03e2294c34902f6030454f86eb0dda18dc0bc8a49062a21444278a030b520d3c54e82a30a1214a43198a9b0d8a14c41738a6f0cc616f236dc04b013514c60bd817f1356086c28482a30e1a19040b79227245a0cec3db87390e921c7c34e93110b922a2c298817b02f229242d385a90afa15ec5498a9907060eda298c5a3068619d4384860302f605fc4d5821b02f229242988a6b037a46a40e98a9300ea406a298d31500e600a40fc452982f62a7438683490dd61bb4320817914920c540bf89ab10a2213c0b785a9069e) (ReplayFast.packedGroup 6 0x2c5c28486450f222b540f1d12102a3097405a8132825b05fc0bc89af0dbe26fa060c2f9069a05fc0bc816f069205f418980771382264c15186451362097405a90190e6a07a419d4059805e05e40bd812102fe16a41a7899f00b2292c31786df0c1e054202cc17902f6292451e8121005e168c2d483430182308c0968a4f0d7e17cc2fa8c29148228d4384863b0da617c460e83f500b20f041fd840913fa2eca0a9c1e5010904b60bc817b024200bc0608c230c3a3084417882d0692185437540c182f605e40178121018204b45274151946e022c521814d80ee2eca096c3490dd617b4376817b02f220bc0be89e9105a05543298a39148a034405d8bcc8183186c0bc817b149228f4090802f0b4e0d3436a86bf0bea30a451a86ef0bda1b4c61385af0c6e1adc6128a4d0c8a1a3c51c809598421dec2f3402f83c6180c0a9817b018204b4086817f02f2042c4cf814d14961144387882f105a05bc1a482c9005e4c643d387150ac215745278a450dd61bb43628652805f0304096810d02160b240f1815302f605fc0bc899f029a292c228870f012a169c1a6816f0692171c01786750dde1bac527856105da17d43c8879325461eec38886e30c821aec52685cb258628cc3bd8a38805f171c164817b02fe05e44cf845104361c3c417817d13d220b42d385a3069a0d241a187050d7217b452682a30b9228fc0178335073e15842ae8a4f02a229121cfc2c902f605fc0bc899f08a2086c387816f0f2a1c4c0118098805f05ec0bf8179133e05f401789e8866b05ec0bf8179133e05f44f4816f0b5203dc39487270e261e4c04d855f0aba012c52087431489078e0f1817b018204b4086817902160d243768a4f029a292c1a78850859305ec0bc882f02fa27a441682c883c7054c0bd80c1025a04340bf81790216267c0a68a4b08a21c3c417817d13d220b404a816f0c82078c527856105da1b8c3e18715059313f42848a4714be29320f1c17b018204b40868179021620bc41683490dd618dc0f186630d8a16f20f1c15302f60304096810d02f2042c0a68a4b02f605e451c83490dd618dc0bf899f08a220bc0be89e9105a168c0b783430e121b1433a85bd0ca6195c52280d1149a157405d92750c3a2f8a0a9c0c1025a04340bd8179021620bc0be89e9105a168c1a483430ae614bc2968575148e290c0a987090e0e1a2434384f3147617c42de86d30dda19843318a451472034405d823317ad054e0bd80c1025a042c0868179105e20b41a4815305da0b9c5278a390dda0556331865482a704b4060810d021605e40bd85751486185c51b83130c0605f44f4882f105a15cc5238a5f149a0a8c0bf899f029a292c228821b012a05bc88f85c9147e0e0c3488c85005a318a0a6c0c1025a042c086817902f616a41a7862f029a15d43078a42829b0304096810d021605540a6817902f620bc41685a9069e18bc319812f149e0bb42b0870b0b8e05fc4cf817d13d202542d3834d02de1c542ce87930f8646243b686e30c82054c51f8039073e0d6c0f18a4d0d6e1bbc5c941e38c8205e40be817b13d2169c151864301f2463c52241538c8205540bc817b105e20b42d4834f0c5e18cc0978a4f02fe267c0be89e9069a0d240a98785149a28cc1518645006e28e40f180f882ab05e40be817b13d2141c2848a3f02a629320a6c12d02f20304086810b02f605fc4cf8447058a290a096c17f02f204b44da814d08a2111c57982c515d505360608335029a2a1428482a30cb605e40bd812d147a158c0bf89b502de16a41a781550b3a0b2431784a08593196c0608335029a2a14284817902f604b451e856302de05542ce918923261c543da82a310ca05fc4da88670b520d3c3498aeb0dc218cc36f85c7025e2aec34e8a63041a01dc3218779012e2bb41648ae68dc305e4096865b01820cd40a68a850a1205ec51e856302de05542ce82a302fe12844da46938cb6030419a814d150a14240bc817b025a28f42b1816f02aa1674151817f136a0b14250c9f3005e46248c9875282ab03040a68a8502f205ec0968a3d0ac60cd41a4834f0ae614bc296857515de2bac1628af302aa128434986910dd6214453146918dde1a42349c1790706108457385c919111a462d385a309e11286284817910ca05ec51e88670b460d241a187090e0e19d434384f30be21b4c2de86ed0cc619043308ac926222bb405b84a089e7168c2d4843309ca321a0aac12d02f203042ba8aeb058a27cc2b98aef066a05345428509054621940bf89b502f628f443385a3069216a41a185c702aa1c2438386750d0e1a6c3da8a6b15ce0e0c88c85f10667474c37686d282ab171c096817915e6030419a814d150a1424151817b147a158c432817f136a219c04a8603025e4c6453187a705f21cd40a786410c8a17d4564815525450b162d4834f0c1e18ba0a6c65b02f204b4432886701820b14279814d0ae60cca32dc179025a21944338095069216a41a7870f0e162db45798af70c66185619886ec89e705e4096886510ce030419a84fd0667297c57742c982f205fc4da817b147a16a4025804f0e862ba20a9c5a9069e054a162c17902fe26d42d4834f08a2113c5798ae702a71774319414d818205e40bd812d147a158c0bf89b5066a05bc2d4834f0e2a1e442ce87c32242464c8c4814d15e618cc99d85dd1546))) (q (ReplayFast.packedGroup 6 0x1e3c39b8133016a02dc05c89c7139e36ec12e409182fe0d243758c290d7e2752038c02f02f205ec09080590122024c60e80f3008e01c2079c3d706860ed41e785f10bde4bb2049c3d702fe05ec1dd83db243e305403480170386019401f8093176502460bc817b024200bc0a8802f02f205ec09080590b5202440798c1d07ea4a6c2508bb2825b1ccc04d407180e22eca018cc150b4e16a44f083b1006103ce0bc817b024200bc0798bb3037a011c0bf817902a503ce02c809380e606f2048c02f02f205ec090805916d605bc1a4834f02fa078c5ce81df14ba286459d8b350ac615dc18a82eb025a307416386bd259a14f45d9878f0f1202440498737244e1e440798132858f0d243758c290d7e2cf2096c3c1025a06f20f1c17f02f60d241a7925e829b0a7c36e412f8b7e1a7c2f240c18b7e1a7c2f340958a660f0a02cc02f02f205ec09080590182053404a81e306ae0cc436283490dda04bc0a885a70dde0d3435c82c7184205fc0bc8349069e076c4d68ab30b922ab41648b9d009e472c1b08c14858f05e41a4834f058d04be1a48179069e0b1c097433186921bb40bc834f184618746108331058f303c0ed81cf10b5078e0bc817b024200bc0a6809502a2078c90f839e83c70d241a781db06921bb40a886c502fe05e40bd85a910b6078c0344151839e303a04ac059012a0bac0a680c102f205ec090802f0b460d0c0a88c230e1218ec36985f1183a0b1c19985f3066a2ecc1cf84a1807e46bc4fe439f82f20d242d4834f07ea077c557433588120f02199c5a302fe05e41a485a9069e2c544e18ab50ac6077c025929500de102421c8b0a858f0bac0bf8179069e0d0c2fa81bb03a62c544e18ac50ac64a54037820282ab0a8c284917882a3016404a82eb029a03040bc817b024200bc5b585a7069a05bc0be86030dde17b461386d30b5e18fc31b86b7184a0544610868f0c42187c5898a070ac619ec27b8311052a15cc27e876882a33094175861b02fe05e40be85c70bca05540a88b13140e2b5c4e08563016e4c648e8813282ab0d341a4825a82a305fc0bc817d02a22c544e18a0915b24c6405b87a70e6a40620a8c5a702f217cc3228643159644e45674095829a030430d817902f6048401785a7069a054437785ed184e055457b86d30bea16bc31b8aab0d6e309457a86450d1e0254564415582aa05340a885ed0dde05e4432817f136a219c0608059005e05ec09085a7069a0d24376812f18421ae457a85c915ce0b245ce804f058e2ba2164c5a702fe05ec2d4804321de0f4c21083ae858f05e443285a90096472c1fc4155829a05440bc817b024200bc1a48c1d02aa1bb416482c715d10b262f6817910ca0f6c8e58c14858f17b40bc8865058b16a40f1d1cb07e10556017817902f6048460e814d02a217b437780c102fe26d4228805915e2158c0be89fb16d6169c1a6816f069216a41a7834315ee1b4c17c85f30c7e18dc5748dc50d6e0fd42958af5009614248d8415180b205e4578856310ca05fc4da8867029a03040bd8121005e168c2d4834318461c2430e8c2102a217c43628c1d15ee0be42f98ae907820fd4204804b2529054631d8349066505360bc817b024200bc614814d018217d41a4834f02a21afc0ed8ab082a305e40a680c10bea0d241a781db155505360bc817b024200bc61483490dd6030402c8b6b162a2bdc2b182eb029a0b1c0bc817f1386086c0b7833b0e6a04d4026804f0c0105360be8179141221fc440829505462b942948b1a825b07940bf817907f60532060c02f02f205ec090817f069216a41a780c10dd630a4096862f02a2270c36f860f059205345624151869e16a40bc834901821bac017817b024230a409686330c5e168c1a186d7184a0554433886502a105562d1817906861afc43b887502a31c1430691d2825b2bcc58886bf163103060bc817b024200bc060812d0dbe2c1c30b8154825b03040bc812d157a0b14560412d81820164017817902f604841a4817d03c617b40a882c9140a21e443d8b19025a1bb2164c1790b520d3c319860f10de21b40978b0a82a317b4377817902f604845b585a7069a05fc0b7834902fa1b542b782f90da618dc35b8c250592183c57589ff13762c24189820d0546191419d815115990b2617c856f069a05fc0bc816f069205f45028af3137e2c5c189820d0546191419d8ad502a31cd40a841e3818200bc0bc817b024205563038c2281830164017817902f6048406083fb02fe05e42d4834f02aa18bc31986df01162ecc0f189c300ee2b120f1c17f02f20d2437681e300ee1f3c3e8812e83c7217c42e85fa82ab0fec0bf8179137e2c64362815515820536045814c82ab0d240bc8b190dda21ec43c817d140a05ec0f28609184604b60aa865315aa034405b8bcc81830fec017817902f604842d185a9069e0d0c36a80c10c5e308c3848b110c761b4c2f88c1d077a10245808bb307ea00fc4fe40c18daa0fec017817902f604842d3834d02fe1bbc2f68c270da618dc60986b701822ecc04586df182226ac13b8ae2818305e40bd8121005e309402c8b6b02fe04b406089b515e601dc36f8aba825b05fc0bc89bd16221b7c5b140c185f215bc1a6817902de0d240be8575018204b422382c90dbe27dc56185090c8a1e440f18ab685930be42b7834d02f205bc1a4817d140a) (q (ReplayFast.packedGroup 6 0x1c540d485d10f6a06922a3c5ad001229dc1eb83d10852008c3d6411786b6171c2e28469015a045c5848b0b0aa2151c3b68349069a188412c802310dd1db6290876d0c3a181e23984c122ea0fec303476d8a4211cc26785af0b5a00243cd8ef70eda104c2d584df0d422c4e3458b1186524bb208bc0ad151e000c0048b0b022e29dc1eb83e71b1e01ac0e1923719a92c2e2d68009076a0f5c53bc1cf14ed2b5e54785ad00122b5c58585bf162230947e7802313623842588c5bf151e16b400480ad1dc22f9c3c2802313621dea587c3a9161b137c1c44b0b951e16b40048b0b18423f2c01189b11c192c2e54785ad001202b476f8be1004626c46ee4b09a61612ea4d8d305084626c2583d099015e3b12582ce7b015a3c02580cf4501623c0257fcf45015e39ea57dcec90b7e3b2a57bcfbd0b7e3eea3bfc77f15992a9e12384970b5e16b457f8aa721fd2bd60588f5495e73d540578e7c95e339e40568efe95df377c0568e0e95db2bb405780ad1f4d2bb675a80b11d1d2bae77e80b11e3d2b6680b80b11f252b5e56c80ad15ad2b6e19991ad01ed2b4e51b8adb015e2b4a574cae9015e02b47ea4ae99dca02c474a4ae79d0a02b47854ae58a6a0f141bf917295c73a040568f0695c339dc0578f1e95b739d408280b115a506960d2869895b33f642df8fd695af3ba42df8ee695ab09149334ad39d0602b47844ad18b1e05a2567c02d1e552b3678c8acb8b863c92564c3e706c12b1e24a836306fa11ba3c6c78d0f852b1611486329587090c6c841ab891206ac3a387a895830ed436a92aa957f02044f14abb8aa20f4a55bce7d003a334a55ac243030d2ace00e8d349563090c66d4aad8a42442a553c2bb047b148411e864e9547073c8e34a9f9f8a0b2c8444a9d8486499a54dc2cb037d2a661c78d3c9103124c4404a93871e345a1b5c49306d52a3e010802d151700ac6744a879ff6067c7f04a85833a348a41fc19d19d11f46249883e8f5b1f443d64a7794ee0d822ead2370baa0d82541c49506c52a0628880fe817f092c24e80be94ff092c9334a7b803a356a53cc01d1ab929de93785fe94eb12545374a73865605a21b5c0090b5a0daa2eac5f70ba929be004878494d70d2c1a281da94cb089c0ed4a638b02156252fc139019d29760218a2b0b56104c1e84a59845208bc0334a5187a615fc2ab4a4f883e28aa526c30303b5292e12d8305019d29261578a478a22449a522c17b02fe018a51fc50b097d28f617d825a94770b2c07482389473390c2498e48946f0b2c9034a33863a0d42515c3eb0b55288e20f9308943b16bc50e416f944605bc51c810b15a505be086816e944729b45a481091591287e17f8142943b136c985848494370b2c8804a0f87b6130a504c3db16c1281e1e9932325a128162d284be94072d0c56380dd143927fe5a38ac901ba287a4fdc58502cd27de4fb8ad101b6288a4fccdeb059637924fbc0e701c227e24f9c0650612019a4f4c32b02d927960be817b0199278e11080a893ab27546f082431c91278626d83a90711277e19687069103091444049d5848a092c6ec49d3859608da4e5c9cb003e27460148cb0939f00a46e949cb9bd2007465b49c7938e38d24e4c4db0711271e0168e5a9387145435947ad8f5a38b24e0c42122e926fe00a80d2937b144406949bb808610541f583d0936b466c4d249b1a5ee0f4a4d7c54b0cc2470c1e949ab805237aa4d2d11706c526860148f1291030d94939864e90f70b349034877859a4402437c17d02f603445d7485f8c9a130413288518d1a1a2a3e8c02d0fa120fe1c88362905f155c01747d1805637a23d6c0291bdd1e6e210838722ea0f4496f83d28f1f088c0fe47858b5a1de23bec0cd225203521b5c36b07a51dee24984951bc11de623883650a420f5c1da409182ea02423b9c17525591db697091748593140c164415582ea05520a6c17702991cb60ba872c89e70c44279433182ee0cc23b5c17524e91d8602191648ea70b9c96247498a0e457a3a1c17514350dc622983708947083c25147378bda44da399c29b258d1c762e092b28dc3170c62943338a120cca368c56f0da106d62e18019096e0dd20d9c1b5069606ca1b4c02706d11b7e28493108dbb011c4f146c5802a49c2349c04325a51a4615481008cc715fc96446618be24b3a32dc3250ed51956184932e8c43011c4f2461f865e4c6a30ac32f261d183628c913a8c130adc52845fb86464bfa297c459014d0dc62d2845506e60dc42e184bc8a5b0d041a582848a5714142e4869a8a5308740fe44f385ce0a443b244a38c0a188a250ce591cda1004730439f86960d1c12c433385461a6a198c2e90426489a164c0b9058f03e4251877d0e49078e31f85bc82df041c5374153839a06220a8c02b183103ce31e84e507a9024e2148b02812314249464071859a06fa02cc04d14f100be0bc817b024200bc0a88349069e076c049804b00e200bc0bc817b024201642d385a302fe05f403489951392274c4d083d7062a15dc048856305d604d435e872f0e721e1c0ae815b0a7a14ec19a80dd08d2308c4e886ef09d9024e038802f02f205ec090817f069216a41a78b9d03be074c04983f5243e272a049c17902f604840178071069e0d240ef8b9d03a605fc4e489d301221af44d082eb0ac601642bb817d132a0d341dd85f10a7a) (ReplayFast.packedGroup 6 0x2b47764c479fb202b47744c2f9fb602b4775435f985600a45a780291e2e29dc617835f1e52311629b82cf0d850d7e05f8011001e00242f885bd0c6e3c94249835e94a329448ba4c2f985629dc0148f1d07b64a1c29a8b4e985701b453b4bdf815a2f7a553c0251cbd29de5538a771e3d309e0118bc2984312ec3374aa7822e29de53b8ae114ee02bc5534c1d99ee007c79b447f8022003c21085ef08fe45d260dd1b31e252b6600e8ad888ff11fc2de4c19805241725aec2cd1f6129de53b8b5c96c73cac5abc01f19d52b660148d2094ef003c00880bf15b2078c5b18a7695b32d5c0588ad916132c245804b6196c23bfc60bc01f19c92d860148b49803a33fa56ccb5715b20f6c05880bf15d62d845a48279249a08d47cc823b23760d8431c848b071a19bc1c4868d098219e25b0c4e516c1300e00e80291a4d2f8e1948284978f3cec5e2c01f19f52ebe00e80291a612c463458b1122e92d5e9318b57167a3f9a5c2cb2f15fd2db6191870896d73a1c0148eb88edb17c43b64b699c62008c7994b6780523daa059c105016a02ca3cdc5ef0f352d8e0078011017e18f427285bd071245d41c683cb233212025b0d23107112d7e78882751f5d2d7678b801d1a192d6656b8f4296af498c7fb4a7796ae2d645758a7716b709e48d94b5985962e7c8818f1483c717c40f14b5796922cf47f84b55a0fa00a47c54b49a04202c47cd4a779f3a02c481140bf951e29dc05f8b491cfe3d040568ad51e092d265a48a8f017e29dc54e8f4096932a3c05f8a771e352d0679780251bdd2b9e123901295ab28dc78d4a7794ee02fc9318f43161637ac0128f2a94ef2d5405f8b41169229dc57385bf15aa2a0e78780ad1d1129de5aa80bf16822d242d6800906b629dc1eb83db15c62c2c0d283d107f62d5c0568dd315063a1a5abcde515063c325aac0bf16822d245a7ce77015a3bf25a4ca9d16911d5e3ab87b696970cb430b92ec969301b45a080bf15d52d1e272838896870b2c0e090f103ea385a5a0cb3d146e02fc78a4b3d859608e40c881c0967728dc78e4b37804a379a58cc1f722ad2bbe13f8ecc95d3018c1fc40bf805202fc5478fe524c6008c05f8a8f1c2e3f945858fe6950707d48ab49b18d361dbe3b7839c83331bbc8954117803a345205fc9b11506066408b80af017e21ba541c023150602fc00e8d39161632e2541c0bf15dd045e08b8b2f017f26c405f80b11436008c541801d15d2498c6834ae9961632ca05fc9b1143626c454180bf24c6045c54e8ae8817f26c40118a83022e0eec5858e0b23f22c6406f80be9507286c547801d1a0a045c54780b1015a2a7476e49b1966e498c4d88a8315ad26c659b8023150626c259bcaef150728dc5414b2f805240ca593c42d083616aa58dc4e7085a45d2541c02916362c9c7d685bf15063ea2593c117016241942df8a8320c12c6e5478b1b01623e8c7d28b0b0046380258dc117151e415c8268b0b004638c258cc0ad01623b945858dda962f3e340568e98962b0d040ed4af78aa20ed208bc11724762bda585c5ad06d70024138435f88de11c4260852107120ed41c683d706bd045e08b836b15ee0f6c74d80ad24a23e3a1b5c36b15062bda2a3c5471f692bde57b8b0b022e2b5a585c117004626c601485ad001231144d88e28961300a47cf4afb804638a257bc11715df2a3c52ec029205d1db63b6854514b921be0148eac86d7045c1b583db10de02b4928925915ed21be1b5811724b22bea1b5c11710de045c5848ad7022e2c2c577836a961716b40048c6d004626c47244b098b5a00242df909b18d6008c4d88e4495df108c4e5c023139521be54785ad10de424c24981c921152b5e00e8d3894eb008c724486f951e16fc8474547815a3b0a08bc1172476045c1ed854714ea21bc56b80291f192b5e0568aa780523a62437c11710de2a0e1ed8a768a8f21bc08b83db24a62a3c53b854690df045c92c8029022e2a9c54183db10dd2a9e08b9259005202b475b8a838b7e293a53ac535250d29be0148a4f803a34ba437d2511f51151e74f80ad1f21045e2d68009022e124c2a3836507ae2e1429083b5151e01b455390ff059a433a2a3c547022e124c4da8a8f1db602b47e387ad947611ba3c2c01d1aa51db61e98a4f0769182e0148e348c0f07f430c45d1864a07f22e2c68f099e485a2a3c117092629ba264c0231c2d124675d80251bc109c631089b084d302b47084117951e045c53a826900da402a134ca9d022d01b624a806d150507260048778822f045c0e481d1946e0b2c8ff8fe68393045c1ad85ad146e12440d284c905962a6c11c823721e207240e8827104d230ac617914289933fb416591fe89232a3c16591ff1fc90f962c88168834b000c00484210f360f442d4900907f1045e56b8117034a06a67c980ad1d4106960d280ad248a341a0d2d24519ad045e2348a8f0012045c0d28f9103523e5c30e84910c3a16b41e983fb0846182c6ff41a5951e16b400480ad1d3e2f443cd8ea70c3a124430e85ad07a60fec211860b1ba9045e08b81a507ca187458584918a42181a1f2c469035216b453b83d7260a008c57741a98b5a0024210879b035245d42d185a718bd06a62d6800908421e6c8ba8c270dde29420d2ca8f0012305c60d8b0b0a42151c7e6861d0f0a12342488473099e132453b83e506ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1eb424980e51aba438c5aa47ad81ca1eb4267920115f51eb6014907881cb494c0724405803a07460148d24825f007469940e581ca074409787ad0be2048c37784048f5b04bc3d685bf0be2048c0118029143638da3d6c12f0be20d5c89b81a9146e00a4264440580522d0c7f6427183ea21720d4c00b04e104be51b840481cb03940978d65020a11a41ab85ef0352474c0058a5114f106a653c87ad084211c423785210982446c581412f81ca06a42df812f15fe36542d783890bb62c42097ca3b025d1eb62498afa835306a46b28a790f5a008c0148e3a8f5b108c3108b1b070e2c3c1d385aa835306a43d6463586ae46aa0d4c2cf23fe122c90084c1035218d434f8cd70d1619fe1528be28353124c527412fa3ca437a091c04704e103a633f812f03522aec07484952476486c7b740e9817e004400780e90e6e04bc09181a915762b1c5718a0f19112aee0598123025e377c0d4923b1ebd06a60d4867f824604bc0598cb31bbd048e33f80b3025e048c7a0467f824604bc5674123825e19fc07481230be22b9459d41238cfe2b5451b812f01d202fc008800f1576048c7924ad5946e04bc07480bf0022003c89b8f269577132c8f24785863e023233fc0b315aa04be015812e8a8f17c457b41c98be22aea097c1c9025e02cc91d8784839302cc0e48d04825f04bc0e480b30a8e06a607485f1035104be07485f1035203a42f881c9016602fc0978d45099e09e433f41c9805603a40e485f1016600749298d52839300ac62280e9016602fc008800f0392124c09190928393003c00880bf01d244dc87180b324ee07248664c45946e02cc62282bd202930ae31b8c2a988b03a405f812f8022003c89b40e981d204bc0598c531ed104be0158ddd01d302cc0748de31e82311424a80bf001248ec7a181a90b6617bc23784710982132c290836506c63d341eb838d071e0f3c7a38b13025e1a349048f4a9bc7378c5638c449bc703a4059887b1e352976285868a81d300ac07480b314b903a6622849501d211ba622cde3188a3834659c021196538360158de3816631146ef8d05803a34140568cd49bc308b431740e981d246ca6efcf05015a39fa6a2cfd1015a3b8a622cd45016631147b4802b188a37760598a789a8b00ac6298c459a8a31145678ddb899a48026e2c1c3238d35160598d4501ca3d026a2c0b3167a2b4c7974d159a6e00747a04c53805a3cf2623c537219d30be0159054983f00746904bdf8b121c025c2c46307712da6153828696bf0cbc3844b59a5aa059c20f9174965f15540174b0997be307a583c14b02212c06284874295ff039457dc01d1ae52b4e51d9200905f0acc893447f8a66473c8cb42dd86860d2416e882e86d714d482f4269844e29320f1d1770d3106a624a81c881670dac13481a9017e00440078ad30166078c23f90bd15f6073c0df802905a240f257dcb5b1e552b5e5b480291eed2b4e1b5926316b102ce0598268834b162438340b381660692134c26901620dac2348b0884d309a41b58b2f160128e613c8b5e90ef09d413c906686d706a454e81a484d301b40d2c269034a02bc004836b08d22bfc0118dd908460e1c8ba838d08fa34521b5c269034a11a458341a584d22e145698ad706d6003c05f80110b7a09a443b81a515f607240128a3895f70dac57d4ad7834a21dc929826915ad069643b925304d23cac7a181a904d2311c1ad81a5185d311e2f78c2f9e922d6e0e791be960f498c5834a3981ca28e431b8e4a95a721dc929826915a617c45ad801d1a8a039629b82d1240203940884b5b8be209a47a7853715db0b443614ad384d22d6243bc2691b8a09a40148b0484d309a4014887684d309a40d48a3715d92b06211917490ef09a456981a88d0f00946fe42699bba09a401481a904d211a405f926315c6073c8df86868ef703445e542699bb606a4004887724c61dec4408269039121de0d481cf001e02fc0088ddb0b7a21dc004863715e209e426782350476498c5ad90e3242e314c245868d08e619b42908ac0985709e426782350476438c90b848b18552c5e0128dfa90ef377443b4a77804638e243bcddf10ee498c6178b17001209c40118a7690ef06a451b81a9001e02fc00885bd0c6a18ec93188770392003c05f80110b7a18d4004849304d309c41348023150521de6298877188d377e6ef81a9146e498c2348de10352073c8df80bf00521a1a6f0c02915c5377e6ed8ddd946e06a26edc1a924c61dec2f8887b1f6202b475f477b9d6602b47d24269892609a43bd412f8d3e04bc2f5822d04f930ae346866e962f3c440568e8a94ef378c0568e1286bf1a3492041a986be3f8478a8b17059606a45cf8ff083530d7c7f08b1705963c5405f8a7703520414008800f0cea33fc7f982610a6e357461585bd240213048ba841f08460f2c0b391831c2d2c5e1af8a7700da2c5a68fc2cd1a3d375600d8ce89ba7168422d8557079d371675680ad1f3d2a6e0e18a9a9b1f00745c44d65803a3592615cff10c6a3fba0d4cd8f1856498c0d44dbb8c6a335a6c7ca7724a60d7c7f346878022003c0048687191129462108a509abb124c9864d15a3d20f3a343c4210bde1e6c8ba85bd0b46169c34384ec99ff17c489b4cd78d3e19ba659ccc9015a3392644ce87015a3c32643c0251c11317e0128df0836f0ad40db4c539fba) (ReplayFast.packedGroup 6 0xfc19a4a2d8016001452249d382fe05ec60280690b520d3c1a185ed04060fc401f89d2938b2ddc5168bb1180a05fc0bc834f06862fcc0fe81ef138a4a6c5544b7796ee49a40174b7782fe05e41a4834305b20f040229320945b074c5cd4a2186920d0c9348efc93a7005c52240d181a208ec5fb8a2113a62fba510ca2d01a23f145d88bf7015a288415d9242969b18845bb4a2d8c820d34068834904b926ce0578b4c8ef705e40bd80491f82047a068c0d117f21dec1b280d117f20f9c4d9477b81a22fe40bd817d091612743bd49b39736190406889b317962fe424e817f02f63014889806881a33f145d880d11736005c01f9008944305e40bd8a2081a303445e591fb17e12886022811c93cb02dc51640d781ae055a068c17b06920d0c0be801901a2456c24584ad17fe11c42908ef69367169c0bd817d01a2005425c80af13c918ee31d868a83ef31bc4d989d703ee308a4d9c17f02f231bc510814b13ae01dc4d94adf80462eea131c34d02f20d240be826317ee31b46198bd7049627da534ca6915bd2cae13c8c6095fb2f545d14a6781d231a24ecc9d9185a315a4ecc19b033e30f24ebc17f02f2275a4d1c17f02f205ec4d189d915fa2cac0268a6695fb01cc03b8afc9f8315342a889cc934f169c2d483790762269a7ccc0451f312fee1228be6969b05ec0be84ad25b1290e1d287ae939b0b740bc817b06920d0c7d282db0092047216ec5a305b926a62d1817902f600bc08e915515723f042aa49a382fe05e44d489cd1346014c4d6807b1389268e0bf817902f6268c03d899e939b05e40bd805100ea013c51a49a99352013c52149a982fe05ec4e6805313512be687d806495bb2be45a680dd15b92be607080db15f12dde5bb802117f50cd619a8bfc9f8b006c5bb4fc188f6448a637c27504fe31ba626c02918993ea6628805718c12cfe55c8f991f492b7e626802b17e529a6016802917f5290e0bc817b14d201cc5214ab98b460d241a18ade93af2cfc4eb807515713e962d1834906860b6c2a9802e9f3705fc0bc842f010d2cbe2d1834906862cba7ccc17902f60d241a180b1254a4b6a56fc2df0ab200ba510c14b02f2288456f4a2f82fe05ec0048a2e9f2f06bc2f44d8f9b1e2ff2505c24b034e282a597c2d9165d3e565bb801b17613e4e00e8b829f2316a41f84c2d834e067c6164f8d96e63c6600d802316ed302e5c9801d18152e2e0748b8a9dfb0b6c0174c0586920d3c0ed4335980a0cd45d84b8b990200845c54ef785b200ba776c4b30b553bae28a92489dd31ae49658ee78a2a1212772c5110a2e121276fc22b01553b6e7178e35080238b2766c2d1059a3e3a75cc04100861562759c33f067a096274ac68b0e093a3e15780c302013a1e36487049d0b1b2430f4251852208cc128464b8976192c25e47218a0a00ec2e787210131311e7428fc7188e4322742ce8521a614e47e44e858a6a14cc7e94e8186ae462a73ac3bd0abe1e443c4853c873b0dec1ce441186f610426aecc8f100f201c6ae80129cc31d1c3db4d5d900206ec4024807900606ec4034c8f9022204c0094c8b88be0fca641c22703b11e363c686e290cf2194433801298f301740a24c7588be01741fa4be586ba38325eec4651ab92f665ec8c7517ba12746474bd997ca2f6424b8c7897cb124c24a8be49803320c60084cd1915397e0c08df49c9701741fc4e49860a0962523c2a9148d28ce18d815c94070a9451949f793ee280a71cc5c1075617a2709c5830b5538467058e5f0a7239aa706ce0d1c2214d429b90c09c23431429c90be9c1b3f147e185331f8137d66fa8f9d1f2a14cc7c94df5a03a14e429b90169bc7424421d4dbda0820f9c6de436b86d641a47d3853920ad0dae1b585370a663e921b5c36b1f61377e1e385589bbb3eac0a58f36995332a48219049092e3aba654cddd19523ad26eec49d092a41926e9cdf509dd2b460428ad10111365623286309acb030c0a14d5d845e029a6a9c639090d351628c86b29a0b18e4255848499ff142c5034cd78be6243a659c50b0afe16aa655c669060e09625a1cb4306e932264b1931d0bea257a629c5eb188b179411681ae98570c9c1434c19a64629841e94c038cd619a43458305054a032c12c4b5984c22d5616d8321023d2d0e1bb92df090d2cee15381ae962316042d54b0f8b620ab415885ea95ff23d447e837b12052bee93d837495ef075c45d4af58b6232aa572c5f512c52b8e08e858502492b561f6837295a707bc0fa9062958f23a445785f511d92aee06b815c8ee70c643b94a7b8afa477a164c569059129e657a8f02935f17c44d744a3888a128a370c6390dc1151e0248546839301240e449bb8bde26ea53bc139023929be157825a94a30a2c46b40e580560392507c35521e51326021879a81cb03949298c02880b038c11c40e581ca09c601482bd147506a600e8d2a81cb28dc202802901ca16b409184c881cb00a42028a3706ae06a467f80e500462b4c71d40e581ca0414234835b04e11eb600e8d2484e3011c2118ac1070e137c6e983b8835304142da800b03522d640148c2d1c2e1e6c0a5820104e23fb2072c02b0f5a03945d785bf185600a42679201025d1eb65078a6f09261eb4072927714a20af460c4a518926438c24985f100520d941eb930514ed28ee00e8d30941f039415e8a7a8f5b)) (q (ReplayFast.packedGroup 6 0x2c720bec0310b5216b41fe4111821e0d241a182d9005e168c2d38151069a0a240188059069e06e44c881f709da152c3318005000600041a9838706da26a4384410f868605442d1870480b30d241a18ef7068605441a6828902fa00c42d385a302f60d241a7805901b215642aa89b3132a1ae408791cb04ba06e44c881f70cc61dec1318a53164a283458f80b70221098e0688c6f165507de16f882c82570d0c2d181510e11043e01885a301b215544d9834302a20d3414480d1069e002c23c81af180a29144c88afd18de223202cc34302a20d34144803102fe03440bd85ad021e43bc31083cb0be217bc1e4820105ba0ddc4d9866316e607dc02c410f8b5a0d0c0a8834d051200c406885a302f20d242d4817d0ab215542f689b3021e0fd41bb83730ee2198c1d2825d13ee098c095824317f5043e60285ed068605441a6828901a2168c2d48a45007e274c21c810f16e631bc0f789d6932b00c4263866314850b7e16f80d0932327645c78b7b033a2dfa416c0d102f205f455042df85be039c07089f485bf03440bc817d1426036c552410f82fe05e41a7834303fe022c0878bb880b30d0c1a482df01a20d340bd834f02fa2e8c8968b7f17aa016407689ec8ef70d341a781b90692096c0bd817d170630cc6358c6d14162f5a095c34f0b5218cc1a6817b06920d0c6078c3d187e31048ae8ba10c3a091c0958a708cc3091423ec1a7030d11e6068817902f605f441d87f901b620b223bc7dd03161f620a8c0d1005605440688f8d0c4231320a8cb2f069a0d0c142803106a6168c1a4863d05b22ae4017847714d213948aa81510d9a003c8e5447786920d0c16c802f0c7a0d34142803109563a3453481518062169c1a6868b098e1aea088cbe117ce1a3c5f5410f81a205e46288c1118b610240a581f5157900c6087803081b318847c640319f2200c4068817f02f605f4602806902222e9c06c847902a2013c029899482a305fc0bd817d08f227ac0288990822300c40bf817b00d2080c5d3403181a2008c01881110a8e034423b8bb30c42054223bc11108ee011c5b9447781a200c4088866108ee2f0c3108a2c88ef044406880e514d218845dd420388ee080a23cc17b02fa27c40bf817d143201344cd447782fe05e40bd8477148201344dc447782fe05e40bd805300a2267a088cd8f02fe05ec602806901a200745b783dd03a6044219ac0472139080e0bf817902f62abc51a804f13590446068817902fa4a72087cf8d0c4229a202ccc1105a2318a018c5a7069a0d241a182db040627f4088825d097e0164018833502f605f44e2810f184a2f9c0958a7d13da02ec536410f938a043c5338bcc821f05ec0878bed0256127453e433582f631ec60a8bdb048e27140958a6c806301644fe817f02f600c45d38a21182900c602c8ab90406169c08884bf06920d3412e89fd06860b6c23c8335008e18840188477175500c60bf817b00d201940e18031238e302a23cc17f02f62f345cb8bed1b8a01a219ac0d102fe05ec4d380690386007460591c716f1016610185a7022212fc1a4834d04ba27f419a89cd06860b6c01785a302f205ec08e877b1f323ae402c8b9717562e9c23bca9b175904464fe8335139a0d241a182db005e168c0bc817b022204743bd8f991d7201644d3411193fa0d241a182db1572044423b8bad173a0b3450a802e88ef05fc0bd8043136d04464fe8ab906920d0c16d80d1138a11dc011810f179218844ee410f81a200bc290817d238e043c08880d900a628a219ac20306920d0c16d802f069a28bc4d180af016211f423c825d13b627fc6368c71174a304c5eb849d05a20cd45a849ff81a205e40be89c5155227fc5f3824517a12aa6017852101a205e40be89c513fe091c612910f1755276e1a4834d134602bc12e834305b600bc23e80b101a205e40be8c6518f62f6c4e2824713fd268e1a4834305b6169c1a682dd0972268c08280ad04ba2aa463d8c7d18ee2f6c166849713b52aa60748c9119262c2454dc2cd14cf12744edc2471689080e10189cd1f4a03444ed8621171600ac6394a2d805632024edc0d113b6008c5de49db81a203a461349a394ce3192101c34906860b6c01780d10b4605e40bd8203134604743bd8f991d72269c56f8059980a034402c8023179101660bf817b059a3c645de8bc107ba2cd402c89da934f03440118b9493470d241a182db1572268c4fe80d1138a269c00e8b78934f05fc0bd89a7174e288654d8068934f03440bf817b14422eb402180651726269c64280230c422f22510c02f02fe05ec8e381c300d228560e081e50a4203440bf8179160e2e54023808493fb3e4c06849a395720d241a182db01a2268c0118bbb0c4200ac63349a3938a268c4fe8c149347271450a8c7d1b8a268a50ac9c513fb012c1a4834f03be0f9c0e98b34934703440bc817d03a608e455580db1429080e0588203017e319460a8a371871080e0048b3f06920d0c16d802f08fa28bc007863906b203441a785bd0bde0f2c0ef89fd22ea080c51089a300562efa510c0d100562ea24eec02b1909271616582cd18510cd60bf817b13ba013c53e40d19f8a2ec45a68bfd01a20f5c0bf817b180a01a41f18b9a858b07bc45740d19f2a03445a68bfc81a30344603817f02f616a41dd8c05144227140348a2d058a17b41f88017148a) (q (ReplayFast.packedGroup 6 0x3d8a56ec4ef15ba22544a48ba31e36066c6774bbd870e13bc2d8800506e62bfc4ee884712ca2c1c56e889512922e8c5ddc19b19911036007800b023e0b64175840d15fe211c4ee8965122624a456e8bb3846639ea4b2cbb906f622744aa8bb312c92ee6451897112b62ece01e835d05912776420884b06f62112423c0bb016e211a206c175070e16c400283730b6a002c1e889dd176623f447c840d11e92ece05b899893bb3b4476e8e7f1d86039474949998b6200141b9884113ba211c5958ed085d7003c002800b101a202440c881d10421fec64787f90aca2cac18c80e705d6041c4cc4bb18d5a1abc2318bad82220edc5d5c58922e92ea602581d9028e200402987f8974f02048b54ba5911a2e5c72f891e97473cbc79d84cb1e652e8608883af165e12ea5cec7fd031620125cdcfe31d5e090c8164b97916a016c41d4b95915e016c41b4a21906a20e4418884f03022882596c2eb05ea0bc45964b73854e2dca5c9c22d0a220acc088862503612e3e387821924592e2e323829d0d312e260148bc6967f2cfc7b34991801e002c130831f13212dfe2c48b7e970709d446b4b7f805a45d40128e5c96f70ef42384b4d8b72003c5a64b798b72003c254848496ef0e7c75981fe96e70ca41434b6f8a162d668b7816896a324741bd8912969b144c2868484968b0e241c38587168710640884b3f805a3cea59ac5b9001e12142bf8486965f16e400784e122ea16041ea45e3807200dc47a88890bc606ca206c443120613e4483855f077a31fc82587670eea00942064b2b817a02ec3fc4b27800a002c2da83eb07a211640324a6194c222ca592c98f12f2191c4874b1f8b7216c412f82af19552c760078005001624d40848866962316c422d845d0bc92c260d985b10a360acc6224b079d323a746668ea50732067c44a4afd87662b7c57e8d0f1a220e3c57d4afd95be067c7f1839915f725442e5894e95bf22a445585c911292af641488150ffa173c68b803b0f912ae600285b9001e16c452681db019a0d1418581af0fee254c335890f115a00ec4034aaf92da0dec4a84aab86020b6a4dcc9b910692886007800b1bea28840924aa983a63622550cecd15412a9662a9005203e12747514aa1a0020b2c7ce4a9b8bf222ca53ed1cd026529c630792ec94db073c4594a6984963632533c1d707c64c72532c53914a5298646280bd1069294e1688934948b3a5c1218fbc948708940d74a419482090c12590b094833bd41228ec8946b02ec07c4a2f861628b611481da94573b3c1228efa9453001400582fd03ba29940324a21801e002c5ac4a1d80ca0772220c441077a103a50cc90f017a25e250ac21d03fd284e0148e88941b16e400780050b6219c406a8eba9417307c7954a07915a17d44544a0383de2b1a4ffd1cd0da127f6007800b05f62d624fac9f51b9a0b2c6d149f585a20b346cf49f1839e36a41ed8dac93db0cec4f5c73502652776423835d1085276e462805312ad27664ab80b91031275e026804f117d274e16d8c8e939b15d42208e74938b184c0ff4269800a002c032826900d526e642b85f9108526de1908ffc935f3a2475d82751d9526b64d7850f0a1a26b24d7d30b0b7223241c485190a36234440089b30cfe1a2c45a89af0cee038467d92371e4d26ce0d988831002234446285b9001e00142d888b30cde034c32380bb100e3aa40d38ef4935f146c400851911a223242dc868b116a19dc0708f80935b144426f88bb11a2200414588b50366220c2e7803d135334ac6b682771a79269e15085cb0d35268e10d8098933f01fc05444ad815e00642568000933745d4994858102212656006800b2245264608f82ff05b525061868142900f201c6868d1b048e3332416cd071a26358c50d8d38900f201c6a0824b19a1201e122824319bd1e6e6b58d17048a34f23bdc45307560dca3b6c58706e6114c2d1476194c60f52310cfdf059a3ee22fec5fd191e1e9449d45fd8bfa201c0dd87a511a117f640287a511d516ae23c83b500ba033a2d4c5f10245000600084848b4f24fc4a085bc800300045a145a380022bea264c0011dd911ee000927a88f3000467f4405800230621fec001140d0f260008e128707000465943518002280a1a7c0011bc50d360008b26869300043b64343800226ba16fc00114550b7600084c8851300043cd426380024caa12ec0010ec1080e00092de83ef00042fe41b9800238f20bfc001249d05f60008bd282f700047b941798002492a0a8c00123e104ae00091ea824300045304111800216aa087c00106a1036600091750b024ca450e85aa8127011c04940d180be4cb202cc04502c64562018c001097613949948b1122e900be12f88f2800300c40bd817f005e00040208017180a018a017c00100b200bc1eb80d102fe05e400e8f8d010e0fec06c86dd14d103661e08b8880b301147c6402f81a200745c180d1003a00040bc817b005e048415d8c0516de1014101402f8a4229a406c8f8d00020114068817f02f2007404383fb078a2e22000ca6902a200c42d385a306920d0c02c8005002e0b64017810f00020e9426384ed0cc611ec2a5817d24f10006018834d00b20d3c0dc810f06920d0c16c802f002e0064002800102a20a242d385a3132207dc27686630a9604441c1817d239604ac3bd8f9b04c607f45b98fa903de) (ReplayFast.packedGroup 6 0x240a5e8d17525062e6a396c0d10d461ab400285b1056a0ac415583870e5a0dd425b838109162fdc4898895170a2f444d48bf3033a34325fbcbf7007a00e43e94bf7870e2f445f98d431a6e486c69d4bf397e22fcc5f08243111a067466d4bf3805a34425f8c8ef111226a413b819d1a392f461c38d311a4a486c694472d870e034435186ad056a0ac4155872d0f1a2f445dc888d0fa600e454989a917ce090c5f08cce97cf34d41c78d3697c3090c13b8ce097a323bc4448b8517de2a4c5e68be11a552f360ce8d23071e34925dccb8517de2a4c1218cdb165b06746674a939a222a4c687478d8d5a0ad415882ab1226225447a8b850f1a24a41198add965a34323c6c2b111ea0ad444a86ad0d5e0d141a5833f05b20b6c3c68659128a076c5dc478d8d7a041447a86410b7216c4338895309760bcc234854f129a15843c6853a8e5b0e1c0ba80d10d461ab43578641001e001415a82b105560adc147834506960cfc05a80d3019a12bc32c8bed17e22e1456e891311ea250c4a987e10e16111c10b8bcd12520b6409c81d909de1cb25e6cbcd04992b765c28111001e001406680b5070e16e42da850717de2b745e8814500960f243698be70fbe24bc22391bc97cf2f6c1658b07033a34225e8c5b90b6a04e40ec8bd10a921b4a56ec00f000a03341c382d905b6041409c81c90226046435e81d907e626645f384ef0d962b725f8c175111a222444e8895115a1f4c28384430e160bcc01c80f90e4a1c9c3a7879304a21584448929f114d2fb6007800501a612bc05a83870c8210fc2d084e903b61cb25e5c89d112a0dec4514b85806e00f43f0476999fa33c45328ce48e5b0e1c3b48b8511ea2bfc3964b85870e2cd448988bb12921f840c080e1006e339a59ac507007a03e4392874f0e5a2ef40c082ef04a51cb601e8d111a4a06743964769870e2fb2068c6a30d5a1abc0078005056a0ac415582b7068a0d2c19f80d101a6033425784b70cb22e141c38769166a1684232845f09d2076c5e58bed911222545df8add0ba52f2e1c381db17a22fb45e58917116a17dc4914bed916623e42fb890a97970e1c2dc85b517da1b4c16c86c502262f2a5f6c5b500160f441c385550d8a04545e5c0a30d9626640378add1176254c43482ef04221c2c3b94b35970a16e42da80ab0272016c16c8bd107921b4a3b4c00f000a033440688090ffa003c002800b070e20545f78bed046602ac647813905b1034635686af001e001400582b505620aac15b8345067e03445e5838707021da440a880d10121ff459a865917da04445f78233191e0b6416d858920a52fbe5ea8bd716592fb6415846508be209c2f98818966b2f2c40a8b35103a0444232845f104e20642e6835d208a35340cd90068ed30d141a581db0ed12fae281850712891da606886af0d5a2f2c1c083870d460ad415882ab068a0cfc5e8876905b230ec8294be782ea23f447a84430a0e241c487870b1cea23e23b4c33f068a0aac15882b50d5a1a8c35780d117960e1c1c08bd10b7216d43b4854f22de19643694bd185b62f44477888911e623d401e8b07165a2f6c0ce8be184ee35b25edc2cd1a652f465e8888d112a22441198a9997ae34d454c8d3697af420c1cb839920fd2f566868ff5072e3fea5e8cbd1117224444948181007a34345e9cd1d04ee342a5e8cbd112ca00f411988bb03022a1a5e8cb07030222d45e6c233165b34840ce8d3c960f347c68647698d5e1ab40688bcb056a0ac4155834502861da44208839106220ec41e8835007a08cc0c08d0c8ed305d435786ad01a22f2c15a82b105560a3c5968b07016e02e4477888911fa23cc47a88b311fe0844188850708861964487870b0ade1da25e5c463076e2ec65978110960f0e045838bb1111223cc47a803d19960b2c6684381800a16c41c04bb197620bac8b5807d179a06044468891179621625e6c8b51172216c5e5c23301b62f260838f0097632ec40c088b5117222ec0c58233007a34825d8c88303762242175c885030222ba068c6af05d6117c088859101a1288613a82771d152596446803d1225034635782eb08be1ab419f834b056e0aac35180ab01522e6c8ba83b7001e0d1415882b501a201744b28111001616d404686cb03fe160c37a8405023e28845d8890715fe311a5d8c0b71992007c73c4b9b8b1204424b2c11110121ff440081810b12206c406917510420edc40a837b202a3c6c13c8ff485d71a8c35686af0c8216e400285b1056a0ac415582b7051e0d1419f8bb106e60e1c325867105d62f0c4b2880d1012205440c881d1042206c1ae837b17363d4413a907e9787162c2744965870e16c4002837312ca07445e0c40d11e907462e98bbf007a07424b2c3870b6200141b98aff081a25944ee814700b600ac56e4bbf911a03844514bbd91860dec464440d922622544a4894501c22e8c05d8bbb160d0bae1c385b1000a0dcc27782eb028e016c20686cb13322bfc56e8895128a2ee645d80bb03022c1a56ecbb906f6227456e88c29773228c4648add807a0604673499989de1b2c2e98adc8d972efc48e80db10e510361c385b1000a0dcc406881510322074410881b0ff60d741bd80e71ea10bae1c384ef081a266417586cb05b526661c384ef0b6200141b98bbd15ba174c4fb8bbf177226625dfc0dd01c2218a2e9cf510ba6)))) (q (q (ReplayFast.packedGroup 6 0x8cc4488ab185b20b6c08286bd139a1b3c45341d1856a0adc3fe878d0d5a16840e880d1067e1acc1f0c70907c2168441fca5b09e10f862e3889d0b4210fc3fe81750b6a0cfc451857909fa1c2430186250c3222a457a916b0e1e118c22d806f0fa6226410d93190f3e1e9c3ba871f0e2a103c1f080968f1b074415882b511120adc3fe82ab111a03442dc800f022204843c6883f22ea228c5df86db0b060f545d18a9584ee26a67a084cb1e8920fe0e88b9a8f1b0ad40e88121068a0cfc35386810e5b227408885b9001e002c2da917511460edc37885830b22225416d83d3114e0f541bd8127188d074615a82b70ffa00142d882ab0a1e146428a86b1177e22541c4837503a21c961c883971ead1b6e7a68f27048a3e1a356c45908aa166e3e98599807222522cbc899115217dc4414595970a2b743ee89131246085c28385cd1a2e060412188b5152a46da2c9c2431a2d14c613c82751a61101e2038cf4841b08344d48407907e339a106c3b9029a3c540d0c1a71e6905360cd872c81a3034435186ad0d5e0ad415882ab056e0a3c19f81a10242116422a8457041a05345c288f51216101c477414d867e1abc35180d10b4211540a68b450e11101e2e689a8829b1ab419f828f056e0aac15882b50d5e1a8c06881a108b211541068b8515ba16c4002845306e6094c11f814c84a734746858a9304ee244a106c0d108a6116415b8ba910310536351833f0b421c2430180d125fa16c422a800508a60dcc22b84590d5a1904155828f170a08340a680b517fa2ee4489420d8b62034422a800508a60dcc22c86a30d5e165427e850717d625243c684af23e905365c280f90e4a1ca43a787a304a605344898489124505365c289a9179a06743f088db17020c5c0a641a1800a16c444687fd111205d4090858d25fa1c2422c84550832115c22988850fa622544548373062e0834283803915261c3c4d48be7048608fc29840d18d4616e42d882b505620cfc0688571034222742bc85751146229c38286c70cc619c20d0c6af01a215c4088859b0b32164c35186410b7216c415882ab051e0cfc0d088ef11fa15e42ba8903120e1c142fd86c70d7a23cc338890f06220bb423a86e309d21f141c3922708c6085c3ed41a1867e0a3c15b82ab05620ad432086ad0d4603440d086af0ae204441a28bfb080e2b740078005123208cc5fe892f019a0b6408c811312d215dc43644078d5a0aac15a86a301a21abc2b88111067e0a3c15b82b10c8206845fd8add0b2e165400585b5068a0d2c2ba8ab108c6116c5ea86db07a2085c05a91b701f2012c39481d90e260264037840700ee45ac1758d12956303442ba857905560ad435686a30d5e15c4088833f051e0adc158864103422fec0078005068a0d2c1c38ab1166a2ff406984b717d92cd62dc85b1123e247438284e90d8e11d43384ab1870e1ab415582b50d460344357857102220cfc14782b7056219040d08bfb15ba00142d8846508be0dcc59a8bfd1226248c54985cd15612cd635780d10ae20e1c19f828f056e0aac15882b50c821ab435181a10b2e003c0028345069602d406984af09d2076c59a894897f700f401b83b9150e15d45ea846312ca253411985fb12512f563ee87f1046617ec3ef4a879286118c3f4472d833e09dc81343b9950e066c0d390348343166c2cc85930ae2003c002800b101a20243fe881b0aea209438285fb0d8e1af4647882b04660c441738add0dc62a1c3e281a1244d034615b834506960ee4068872c97a700ec40a40d1856e0ee406887c91752206415a87fd05622024155880d0d461ab435785b90b6206045fd867122620e1c40a803b17a62f525fdc2b5056e0ee43fe82b110120aac40686a30d5a003c0028345067e19640698bfb17fb2f8456e4bfb83022034007800500162a1c1198c8f0d920b6a5d6ce99033e3a925d4c2b7056a1ff41588809001e0014005834506960f5c5d6865901a620745d481db1002019c0c08147165636225d6c345069620ac2fc872d83b620021dcc0d10d5a1abc15a82b1056e0d141a5872d0772222444e87d3088e2fec0ec888305de2eb444c805117fa19645ffc5f911592ff6444800f000a034c44f81470a0602ec2b288311732459a5fdc2b50772034439686ad0d5e2fec5d6889897f70014005834506960f5c5fe43b987721cb406886ad0d5e001400582b105560d141a5833f006e1f745fd8bad17fb076c0334bad88b62eb25fdc7db03b21f5c0c08a8704661f7c16c82db03922fec3f2845b07e92fee3eb916317ef17dc3f943b98e5a034435186ad0d5e003c00282b1056e1b6c06984af096e0ee41d985a11ba64ca25d0c91f120e08cc49a4b7b833a344a36dc6a30d5a1abc15a82b105560a3c1a2834b16f6196436d888d1112227c5f080bb19a11b6e56e86db17c22fdc48d80bb19b6067466646db95ba23bc3ed88fd17e223fc22382171a62333c2818279017203dc41c8729028e1c4c36d4b7b8b7200142d8800b0b6a19c45bd84ab1742116c23083d103b6019c5e88add17f62fc447c8c8d1a4d2fee5f0891717f3249c2f9892297a322b444c85f311512dee245800b0b6a12ec1b383d117a22234444889d11322f8469d8b7b1a712f865fb827717c234725fbcd0b0486333a5e8c4bb15ba2f441db8bf30b4234c46928d0b199e34a427482430996) (q (ReplayFast.packedGroup 6 0x14c4674447780661ac40888beb08ed1e36298827f1a8511de0e882ab22d611dc15581d122d62ac415b82b513a600cc35881110b8e103406882b1051e0d141a584470f1a177459188ef11ae01dc6628cb5048a32e2591c2171646062c40388db016a141c07c91b70e52012c3a281d905d606b23c6cab10b6a18643c688e90316248a558c919031623823c6cab111de235c302878c9563062c2c485910d962ac442e49d3973a2032206c03303a2034415a82ab056e103408889d3174a203440d87c90076205435985dd104e2fac8b58b9d17712fae0058591010d2ee62da916b0c32301c30280771c692e96019840d0222274c0e880d105560adc5c286b30d4e162401b87dd0b72003c00591750fde03842c1859107aa021c5d1916b0316301a359c6b3076f0edc2f1c4e722e910362f181d101a216e400780050b620ad415882ab056e1aa428785190a2a1ac4775917506ea12140a6803d081905361dc880d103a053465449d3869600cc05485e303a2003c002800b05560adc1478345067e2ee45d2880d103611142c8808d0ff607fc0b8860317d61bd44e94beb843208cc18882e70772171c88f4ba5869600cc0548bb90156178c2c885708f8f0dac0cd8df48ae316240e882190e1e167c2b8806f009603442dc800f001616d415a82ab051e0d141a5833f011a07fc30186f50b061bec37482db07a60f5435981270b8e2fac6098919123a218c48f8ba5088a13f43e34c1382ea1c3c007800500161dcc4368867088a0c4488f4beb85ce0bcc49e4bb9869600cc05481d101a20adc5f58bb9182600f4319894e97d70d2c01980a9056e2fac609cc13104d2fae353834b006602a42f181d101a20aac5f58c1380160d2c19f8591011a301630881fe97d716e400789230b1245d44bf80e10db6160c1ea8ba303364a122f1c03303a2034415882ab056e0d2c40485e3007a1f6c47a80a90a3204445dc85c717d617744854beb8ae223f440488ef0b6a0d2c19f861b043211142c4890301c22fac46a86190316181479b4beb80de07fc03e860310c2188c18c8bd5a342057a5dcc5190d662c6c1db403383a20ac415b8bb9006620242f1803d0fb6118c47a4bb9856a16940e880d1000a16c400585b505622ee447e8bd5070e23d45f5846508be242c2f483d106e623e42e68d4d1aaa357c1ae8aff077a23fc8ea890697d70ac45dc8bd511ea0aac477843f03a20d2c19f87db1646085c8b581ff00de180c04c871f0f4e1224308890a97ab0adc1588bb910120aac47785a5087e0744068846308c21f6c48582171646296c2e386b30d02240c070840696471f6c47e800b11aa02240c58077196d296e1a5833f22d607fc0378603164500ce0e8800b056a0aac15b8345067e2fb40198beb03ca45ac602838d08c6116c0438c130d4e296c1d58bd503360704119802d1fe92f565ea82331fc206040de4bd58b6a002c1e88c15006e2a1c3ef87e517aa0b6408d9031077a1fc260ac5b500160f4400780051036323c40c82d90236044c60a882497ab16d400583d1000a2a1c3ef87e517aa0b640898c15877a01946de4c1388c60adc15582b503a22fb42d280d1001e00140058345067e1acc1dc86ef04660b6c3ef8037191d301601982b705560ad40e88bed0b4a03441a2833f18221acc1dc8233180930462d886250bd13016608803d180a24a2608c00f000a002c6478c058dde0b6a5f5c033056e0aac15a81d117da1694068800f000a002c2da8345067e2ea430c86b30772119423086ef04662e144e94033856e0aac15a81d117da03441a5833f03fe2fac01983b904662fec6028c0b181e201440a86050076209c23287c8981f00f45c288db08ca18144a74c0b903600f44a14c0597f60ee4005846301123014603c805006e1f62602c1f517fb385c8808e3697f741ac0d38fec80670adc15a81d106960cfc0ff82ab17da2fac00585b517fa118c22d83a701120f445fd80330f912fee01b881b17f620125fec5b1001616d42f4838708ca11745c2808907a2206c40287c917f701dc76d4bed901a259401b84630fb92fae5ce818b007a00dc46d84630fb12ee62d081d101a20aac1a5833f177207fc3c68beb0d4e1c225f5c3e115ba101c13a81f111ad2ee600782b705562ee406883e10562001440380d30b4a07441a2833f17d61acc3cd8add080e1bbc0ce827505b62c1c4884beb8b4a1684068800b056a0cfc353862517521c1457a8e3922d6118c25c808720a605a25dcc5a50b42034419f86810d6620fc3844ba98b6a189430c43e187c234825c0cadd07c209d420343e19a5e091468541d181a20ad415b833f17022fac3598bb903a216841f0478d9a322ea469f41d1856a03445f581d1056e0ac444482ab022216243c64bb997d62e0415a80d10b622ee40904beb83a20ac415a888901a20aac15b850f0f192ee62d2845508ae17a43594ba9848a35c25c0c2b503a20ac444480d105560adc340878c966b1f4c44e87fd111a002c42c808701b62ac603a8cb08f1b1ff45df82c199ce33ac1228cf883a30ad415b87fd02ea0ac444482ab111a0a3c1a2833f0f1a1ab444e81d10cea1a9c59a846308b611843e988991152086c387868111462efc27e8ab1112208cc18882e705812cd63fe86ad113a05d444680050b620e1c44a850700721f4c232845f115222641b9870f17ae) (ReplayFast.packedGroup 6 0x35b4444889f1a1e02ec35087a9051622445df8bb3111935b600285190b6214541ba850f07122f044a288c511fe35a60c086b29783001428c85b10a2a0dd42878389001e16e42428d69051635ac01e8bc09ad70a2c5088add080e02ec29888ee9ad3001428c85b10a2a0dd400785b90a1e121434186a11a8a358c654840711de09d456e4d63800a16c41ba803d18e22512687c0050b620dd400785b9090a28bc441889f039e2a9259ac0b7017223fa2cdc0eb0b362cd2596c22d03612a265108e7a8d6727bc54983990722403a281c5030d6527be6879007033e3f8a4f2c181199a279454480bb13dd279605e89e49423336c5968ccc8f333274653819d193d112622485650f3113fe27f85071421270e32c89c299bb0e3c6764bfb8cae2fec6964657833606746b44651805241022eccd4f19ba12746b841378bb20d1c3768651026e195c39b862c8bb3194409b85d90e6e18c26aecec71d96124c7604d4b86ba3b4c1c48cd3072e3b426a2caa5148206746544d439d463bbc1228ec69a7f06044038db1033e3692561cdb515863722328c633068e1baa09bcd3f026e1ad432885bd0c6618b41a392b49a7f195c2ec834b0d6927fe4ff81349a6b080c2bf801707de168a697c5a10b4a13aa68fc3e9022134761c788949a3716042c2808c9a2712ac6a94cff88264a0a67cc68b06460692590c139164133961ea8ce189c20442096c2130259332e1cf8350858f140c1634cc988aa118c0434cb3882e0f423bdc5c107120e1c3bd85c118d532ae88883ed008616b41e84c938a86138a5a1c42b16852afe22c8abe853b173c282829d1cc24772648c57f0ab116562ca832b023903966188d3d01ca33d261bc03f186d321631f8359224532062d29140858345d494182c098ff08740ed4c7d8b0a460263dc3d5090a31de8ba93290b024c2c0884c73848642a424a90868eb70b9c11987530eb60b4a638cca903362a9260ac29501c203d2399c2130ade04b21a4c1a523ee10ec60a84df00860d221a8c2fb06a11cc605b82f10e661cc40994c6f8b02114c0884c6d8a321ada635c5870b452d1e1d28b4694bb145452e437186e24a0a62dc2471b71303619e834703f91abe31b86af096a3032263c4c724fa0e942c38c5a98d318f424284dd0221319e1a980130b624c2c1ba4c65843e45a40d74c63839a06f2630c2a5050e0cf412d4c5b80320dcc1ba8453099130c662d838f1861316e92e8fca9497292c0694c57823e4b740924c5594621862628c3470696096a626c09f00c931167b784e51ebd3106257916e987f461c0674c3d88f2121a61dc511019d03662d780d907a930e68ba9329024130d62a58486986716042a9428d851a45d2616c32f07c930a63ce83150af60374391873902b504b68f1804d0259309e385831521e9197632e8d448823110c2084c2580fe1852611c5890f51306615981ae97ab128c03d831b17a904d62b782f9026930562c08438825328840948e7894630cb438242b58b82442451882b524ca131a4cac9950511304e286811097d7160c2a94bd3889e141c01c829b016e46da5dcc04f016e32625cbd31923ae1d123d7c22d0bc24bc23ccc4ff06ba1e621d6c3ad0f5d1dbe2e4876f0a550a7614e869c9717196435d4b858d4a04422ecc5d90c6503de06d829501ed2e062808b8a8cdb08ec346848b0c8e19b41ae80bd1dad296e15b851d224d28d630b820093ef147415b86b6882315e420849a38d0249923d4c3231d0d1d1622889a28e53073c0e98daa8d670a6c51a46b188a6454a354c0dd01ed1a9e227829b2449138e31e84e307a91a4e5698e308b2b0bec18f810e87c3074c61a86bf037d0b0688883830d25034622c8ede806700cc2c680d085630914481414d829a15c41f089f719d1053640688ef0d960b02068c033056a0aac15b814d101a07444b280d083a3146422a811081a30ac4155814d11de0adc406803303a2034400780050b620ad414783450696201c7758111087e116422b85e90b29053601981d101a216c415a82b1056e0534088843f08b2115422b85e9081a2e043ed890b0d4e173447a46a7842e34ac52d847783162352206cb8517a61f220a6c1d101a216e400780050b620ac415582b70d52143c28c85150d623bac1ba8485041a03e41dc814d01da04a613c914c81f314c456e403383a200cc20680f902522b7423b81110d5214c42034477881a03e40e88add025200cc06882b1056e167c3598407070e09d41f08d2510122bfc06d858b10c106b60d6819d21d6091485741ad835a41ca094c40d01a20ac415588ef02520f820d6c245206d04de1a58632825303e420681d10052101a07cc40d00660744068800f000a0ac415582b7051e0d2c2e386a708ee2ee409b85dd015615c440688ef1226201c28380b5019a03e40948729172e1d140c08211035904de5dc86a7081a04dc2b8c78d1a9633ea09bc34b006611dc15b82ab0562074420686b1015202ac08885c7051e0d1440688ef1232248c09b807d0ae11d1e10c8211119d04de477892311ae086425187a70f521cd43a381ad030222d40ec805f00962e5c48b82f1016e15b409b4bb9881a034415882ab17720f844774bb98d4e10345914ba58b6a002c1e98969174238fa5cec00f000a002c6ae4b239646348223bc6a7081a034415882ab08ee34841f088ef1647))) (q (ReplayFast.packedGroup 6 0x19242378f1e99cb1c2c3718f830f8a07c491388e5040e07fa623c5b9147a097c01982af055a02d434589811042228c793819d06652f662bb89830ac20aec11b864113061c2c0b885b90b6208ec179866b0dc600cc3dc87c50e72489c0af820703ce01bc5ddc10f181a2392158c00f0b721b3c1ea86c9057616c479d8f330d1600cc15882370476495c33842b19e2a3ce451e82b0963b0c6415d82771e2a2c748808f38963b16e4367897b0aee1b244c18561057616c435e8641046e08ec17986710cd61b8c28a87b918721ce458e8f2e97730a2c48d88ef001e00140a4880d01a602ec0db4ae795ce090c1228ee095cf2b9c74f4bb39a861f2c1218d42975b00b48194ba580ae3d0a5c5cf4104fe40ba4cdc3890a32266a3a8c0b50c82196432f80c51306240c425829105e61d443684b6d855a28f226cc02d09b12d9607382cb12652c76013815e953305ec24f4a9785f60962548c415082e0802546c35d12552a1603081dc94e70c7414248578232215a52ac5f70bf22632500ca0111bd2846454894f119e35a44854a01915e17e447649e59b020f9c728499d87a215524cbc41d0221215e17f82d88adb15ac2b6885693270f9c4f8879900761f5a4acc2a50509042e58e810b020e21d2356c1b314b6103435687fc8e67258c45f87331085251e387870d131524ae359892b126f069c0cd9044925724546a64921801616d421d8a55040924565e68a92921316245b649059cf22eec73b49018316181471a48fb863a0a1a47bc32f011923c6206840691bb32dc696840b1a491f5650887d51759211642989dd108220dc42286050b9a4352463c0731cd905260a484c10d96039c40648c18b4a0fca15bc17709f20ada45ec57f022122de267827f12391ec63d8899d132601ec4cb48b196fe419a450cf611eaa4bac679489b9ece3dbc2018dfa912f00b47b04893807a223e4f78a851a99222e78986ef1e190cce1998509109346b407a483399ca150c088481f8be2152c1e6481783a635da409cac3048e09146c4480f8d064bea405c0470511200e1f19170835717340d547ff843e0c940ff463b8d3e18ec37982848fdb04e48a547e78a9a012491f83cf0b66107c209848708f60f523bdc3a50ef51f8e0438a7301111f560cd81a71d6d1f2e80f82471ff106de73f81b71d151e463c88e891eb212547bb4791875e3a0c24e8f548d47069c52046099e4a3c5c1238e76875f125c2498e7c86b301fc0b642c98b3e471215bc44f0f210aae1bd85d2836f132c7414137826e06dc2b38569152106de09b8a8d0ade2d9209bc5650ad615b454b401182e205d45ec8a00801b04940b44007800e08b40db400790160adc28e8519026e001c3d480111dd61454287835706a60fc4562800d00ce182492387ed075e0b2440f82aa85930d641a987cb11621a8c320888b11362a941218d4a85570aac35a86410d46222c3ea87ff10660a6c16447cb8d46222c3ea888f0ffe20cc14882c980720b22351c35306aa1acc3518bcd1a991a8e01d803d0f951826003800d00ce00441a9835501a6491c3f683af114223041ae8a9300761f9a1d7c0070022034c47b88bd112e1f8c4f28037102d0ade15b83010dd6242408842b790060adc35c8683026e0d5c1a983f106b2200c47888c706aa237485d9044856f0ebc09b835706a60fc41ac880311e2231c91e88930f52004400382b705561a8c42480d3120a22dc46e881304863b4a1d7c13706ae0d4c1f88359100623c4463923d06aa0ebc00887a9000e182435d80d30556203c46e8901111631c46a648f18cb212e2463d23d112604dc1aa83530f522b1445088c10d65212615b82ab1091230645088c1030224041ae88fa9183231c1ae88c0914322841ae889a90930d4c1aa86b31092222a46ec137100622dc08887a91126242446e91f30022003457148dd86b20d5c478855b11b9242637886f50d720d2c31848f186b20d4c1aa835711e124161ac835509dd23c6706838f188d237648489370466248245bc137112622c61a983551531224e09b835506a6200c1d7892b0c6608a411188bd03762372405c22f0c65200e09b80110f52001c28785150a3a1464775881f1016200c4a38817125602ec14588171296241448a48039016207c3d481370022001c775851d0a2a143c91e828b0c662124114822311e2224c0c088b7100622c446580e10176062c73c4893914a224c3ff888f017624160708bb290930d4c1aa86b3152621243ff48f186a60d544638d691141202e40f923d026e14743d4880b0a3223dc287835306aa222c01e8a930516204e405888b007a24141a9835511e203845e68cf4901f0d4c1aa880712b22f5c424880f0466204a4acc35906a6251c6a2889690930d4c1aa8bd7007a224c119888e903f1a847d047ed9092251c40f8959120222843f6803d1771295e121824b1e9504de09b87a9860e295a09bc1370e5a00cc00780051dd62e2c06a811100661ea435c47c7928a35a446247a98de247ca396c13700662cb451780050b621cb43d4850f0a2a147428c880910021ff41c483751ad220523d4c0330d72044437d862c8e5b00cc59685b9001e002c2da87a90d722e2c08881210d021a0c24286f10df6160c2c886ff22ea18c420286cb068e088c16d808d024e2e9439687c70ed11ea60198b2d145e167c28785150a32) (q (ReplayFast.packedGroup 6 0x68444f44d98066052400785b9000a16c489f8ee90d720e2428a8ba306ea06cc0d084d9112a2f5c67544d98366068444687fd112a15c413b899907223d6a203c0e303e605242dc868b080e06cc446885911561ff427d8677052e3d3479d8f2709b21c8c3d580f50d3202d4121864104be222226cc57b0f02136239dc0571e611766007849f169a05ea203c1f301c605240d0c40703421d420a4c1490d961fea0f9c0e30b620ca45f1834b051e00cc15382a505520a2c33a86f10dde04440ff84f503e62d342f5873a83e716e400780050b621f1438e85eb0a26034c33781f30f2223fc44f860914ae24120f9c88b03e62a9465481f10bb2066c42c80dd0ff91f1627a873b8c62055439d41f390e2037440e41558f8a2fec0aa84070343066c0d0415596fa251c445820b03e207cc4f580dd10fa218443c85cb206a08fc0aa49eb928e202441488270b96269c81a87b7047e489a445c85d01ba20123e2c75110e6037443e885d0f8a21e2439c829104e20143e2c5cb204a07c47f54751880e3c540cf8f208e7721643fe888501ba1cec79181f11e291cee3fe8889115616e400780050b621cec56f851301a619bc44f8a570c8e3a2239dcf4704860cca19bc5b10b7219bc0028375066e2a943598944866f1f542d885b90cde00141ba833711ea1a8c40343378b6216e43378bef1256090c47f890d093a12542e790e4856316c42f58461256107a60f4819f034e385a108c1ef03ea41aa0f4ce21033638ca084c109042238a2084c1ef03ea40da071c873056207a43798285123a038c084421183e2391a084c1e90de61bbc0848f171e563d240f888e5142a073c4644109821224cc1658109126616e40f482b10de60a14345891d0466240c3d4898305da1c2c2da86d30dde21cc18a8171001e002c35e821104ce0cdc08e884b111615bc0f888e503fe2ddc10380b513d90cde0b8830504b2096c08780cb0c82081c4b88567184d08462908eff20a611cc79941e985620424499887302e2003c00586bd05162474108898103d21b1c4c183370e7608cc48182cb0a7a0474182920f04b2096c41081390196190414a8971178e159c0ee8277184e23240e28f148e771af40848211130207a4363833713362b3c7a043379266260c176828b123a21cc2dc85b101b620844fb851d257a190405a83370ea225c433885671d1e1b8c42587c3020e27aa19bc8730516247406d88211266003c005827504f208cc5b28faf12063a3c08e41e9851624744998873001e002c4bd812703d21f1439d4211851624741588109126621cc007800b066e0844363897b024e07a43e2c10d14710846346828b123a24cc2dc85b113061f14481866b0466191410847c5930621cc145891d01b6208434689330b72003c2d8800b018e1e244b88669023a212c321810714723ef219bc68d056204244998873001e002c39d86c70f8a0cdc3c4811d1792212a19bc9830d1a16e42d8833712051f16145891d126621cc007800b0466240c3c4811d1096041c29e47898b7216c41828259232a096a39dc28b123a24cc439800f001625ec09381e9021a14f677f82771e210ac6439810912660c540b885b90b620cfc1a5828f0066260415888210a7a240c15282ad123a1b2c34588a30eaa1cec17482ed1192260c51785e704191d56105821911ca30144bf473b8a121c3419d92270e561edc07a820d016a171c12f86410d3914f6158882100662604386834b067e21cc0848933062a0b9c29e828b054e19d437788a303fe239410581550b8e172c2e7897f25e2252229ec23b056220840198981021224cc2dc85b1123a1b2c345823303d21b1c4c183378cd63902158c0331302042449985b90b620aa4157891d0d16240c11981e90d8e260c33586451e96084681c827f216907a64998873001e002c4bd8127021a3efc780827f1f3d042636489830562042429e86cb104207a401982af066d07a615886c91306042429e86cb1042190451e89030c8a296c4c04109856221cc19186cf12f604242bb86c91306158435e8211130200cc142891d0d960c64410873b12060bcc14881e88e77003c00582fb241e047c16c4211856221cc19186cf12f604242bb86c91306158435e873b123a1b2c18c8297104208440f482e505e60be4481920f109507a638581710dc61ee43e28739244e0574103806f03d22eea108c70b02e20abc159890311460bcc37187b90f8a1ce4913815d0416084403788e50a52232239dc6c913061c2c1918171051614b414282a70cea1bbc1a881ff051e0aa4451890311ca2084179831b041645dc36f453d851614b43418351066f26043228902856321cc19186cf12f604243648983163a2f6448e864105620cda084c10502120b6417f884a866f0c642bb85610d7a056c39d873d0f761e243aa86e30a7a0cdc02b828097b321cc58e891d05621b244c186cf0646003c0058f4b17b2240c51e82fb04be00cc16c8981023e190c065897097b33c5c7a5800f1e561b244c182bb000a08ec52b86451cf6260477580330d6e1bbc8788f48963b1b3c4bd86c91306158419181710b7216c435e828b0a5a0a1434186ef06a207fc1478981120619ac472864505e60c6c6728f3885630c6413286cf12f61b244c18561001e16e41ea832302e21af458e82b104ce2f6462389030db60bcc3778ce5048a) (ReplayFast.packedGroup 6 0x389a3c1c86310ba03e40c58ff1034e41ba3b5c15902f64ca42d285a101c600142d8800b1992056c19681f30dde10740fd86110516021c2f2814908be449c0d98373068a076c2b0876b01ce21a438b885a8ed7244c45a8717839e1aca2b0c88d01ce21620acc1b702f616842d8800b02b233240ad832d03e61bbc30885e51f0206840d98ade82b306dc0bd8159065a08040fe86ef0c2e087c1108f271e7637ec1588f81033a216444e80750fa505660db817b26522cfc0ac817b01c616e437986ef0d160a14153828f054a0aa415881a110b21ff44488889110a04241658c2904862cdc78a4159836e05ec2dc83230ac2056438b88eb0ea21a2c14282a70562068445547519e7607bc6fd47178ac205640bd85b500161b3c99181b72652080451a86ef113625b22b0c17b064606dc99485a102b607cc3778b3e8997117c1b941f38b721c240ff852d0d15056e005808508b202320acc1b702b20804377815a82b3038c27d81590ae605ec2da800b0d9e4c8c2dc83230d9206dc99485a1087e07cc38b845308b61174588861909961c242b0868b0a5a0a141538351051e0aa40aa87fd15be1daa38bc4fb0e1a15cc4b1886b02b6237c2b081710dde0c6c10291a300f625520f9c0e309f61c340ac817b0b6a002c36793230b720c8c0db93290abe056c377868b040a0a1415382b10342216444e8a7b1109056e58b8f3a82b31b3c19186c9036e05ec21f80e3001e002c43a8987131205c42bd870d09f607cc4ae856b0b3a1e4c38b87112586241c17d82d9020a047c0ad81590f120c6c18c806f054a45ac46b41f381c61b3c43a857b130e05ec2da800b26460c8c0db932908a6116c22e845f12d207cc043867b0dde226a391c05109f300ec3cc41f390ea25a44a6898503e6239a26ac8451061132e43f898f12a625bc4c688ed03e717245ea41b78cea05ec99480e30b72003c14581b708d2414c971849f090a1b3c0f9814909a6132c26a8b8b1f6a218c48881071075135613c8863122220ec08380571f8d132e0628143068a31720f9c67503e61cec13b8ba483e70a2c0058863122207cc48c92fd08b2235c3ee8085062b01cc4fc41f390c60c540f989f900f61c8a0f9c8630af6002c0378cc902be244c39e84f906f61e0c26a41b78cea0a2c0bd932901c6002c176840710c600a40db84cb03e624643a88087013e1ca43e8c1dd11691d466f781ef0e4701d446b87dd0df30cb4171c22103f907ce145800b25fa116446b808503de37ba0dbc2ed0516002c7b081b712260dec48c92fd08b2235c04281ef1be506de431800b1992118c22a8df30fba01d448c417b81c616e400781f302f60b8c1c481b70a3a3b9434582ed0de200a437ac5b9001e3b941768407000a16c428b83750a3a225c48d85b90b62132c2358f51123e124c36386691ec91bc62dc851d0d16003c77283890acf2e24176cba30ace41542669066836f0b8c1c4800f01c616e4005811102421bc42c186f90dea0f5433d808d05da2e8c0db8567899e134c82641b7836e22c2176c1110de22e2400785b90222160c1ea812105c60e240f980e3080e218c1768918880f09dc13f89a885db002c09081110df21bd433d808d0b6a160c202800f0b720f54171838903e6038c71f82771226235c176837b00f622dc72b42e382f607cc071800b0b6a146c2ec8c390222048437885830df21bd4202867b011a0b8c431891911ae01ec76d82ed171222dc2698e5685c7060c073886d1c7e09d413c8877036f133482a418397462a545e3417b880e05ec1c483a9187105ee0f9840709b2038c0a4817b030605ec0db85b1080e0b8c2f281f309b2038c0a4800f0ea2159c5d187231e5d1d460db85b1080e0b8c2f281f309b2038c0a4800f1e9a3d044d48723955e4b8c30791188acf09dc7b38aaf25fa183c47581f11f09060e33b8b3e82f706dc20385c701c607cc0a4800f0b7220344928183093e1214363817b124e129c5bc825f11de18243228a570f49060e0f9880d036e249407182e31226101c2d885eb0bca08b40ca84d90b8e05245d182ed0b3e060c48c860f0e120cfc0d7418386f63d0478d8183156a1e92176c11102421c8a171c1b703e6101c26c85c701c6052400286bd0bb21d4436386cf0b06044427a8513075a0b8c40689251236249c48882a305da159c0a7c643029d0b8e2dc85b10cd22e8c3e2857111420b8c4bb86771ece1f447ad42e38f8a0b8c24982771eb522867a582771f0d1d4607181f30292101c26c85d9174606dc2e38005001616d43a88405076a144c1d683d711421f144cc846b104a24144c3499992ee2074482c677052e0ccc91c8f5a9143247c48d846b11411d465d185b100162f1c4d4827710c6247c3a8812125fa163488c860f086a144c2f3808517720ab4438c22b035d1f167bc82771e891d465d1800512321c8c0888513075a246c2358f6b1ec23d5467983bd25d51c8e48c886300161be437a867b11ae023403d868d83e237da33dc00b0e4506de0f9840709b2038c0a4800f0b721a340db8c390222160c1ea8ba3171226a413b867a8e4707fc1008221010d06de01985b9001e001428c8515075a1aac1c48485149606dc12f879111fe295c30444d98b721bc45c2868a880f038c0f98149001e16e400285b1080e00cc26c86f102221a8452e8519090a0dd452587910366)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d4e3a989231272233c48582330cee06047ff475389f6172c34e928926311d3e0bb8033128e0a3c21f898112fe24cc464821b05d22414481824f123a0a9c15488a31042172c0c080371a2d093e174821b02ee08cc3a9874f039e093a482c03313020a3c15282ad123a228c18885cb223d23c60bd80330b42038c5af8603065e4ca42dc85b10cd60a9415782ad02d20ac430a905300de225c458891d0f42228c410803701f122c613d88ab111a1ff433b80e1178d09ee17681a104f60b0c49288f11245225e3f787dd0fa61f2407081a082f7038c0bd8c2c82ff1f344ff87f682f716840718b5f02f618942d885b502fe114c22d86190f0617a20bfc5a101c62d7c0bd832f0c4a1ec4002800b02fe071c0878853861228720e3c21d044a2ea422a8c1082ff16840718b5f02f606dc0e3811502fe16845af869b0c2909463ee87db0fbe0b9c1284755922e257c496875511f1071e2d080e316be05ec0db8641065e1e040e341b78c4a16942d885b50d6e2bd42f381b708aa087c30c41c78c4a041407187b10b8e180c21f86bd0e9a071c4dc833993fe1b444eb87c124aa1fca0e3c1050c4a171c30185a50d7a081c19c810f02f206dc18786b70cbe04dc37187c10f861e8c39a8853026a275c0e387d690a7214c98c87cc8f6316d422c844100fa18623c0c00f00163a1436381248e9b26344b185f711a50b4e41d8155124d0946188825104661d3489282d28ecb243c54d88f88eb724644b5892f11fa1d56387855586221d6a0bdc0e302f61852198c5cf20dd0a4e10d818b05260cc2220c5b508b20b8c30c4331807606aa139c311066105ee2d286b902f6038c19782870b422d7c3019329087e01bc20e869b0362043c172876b03ca46d403e87b1088224744c088a312fe1fbc14b87550b9623c40bb82728883251c21f8897088224944b6898b0fea0a4c2bc821902ee15543b28273a23e2e5c13983b88ecb05dc10c829312da10fc2e6895108b625843a28765062207023a2c7130eee025c1f1840e8aab22c42aa903b1f5e0b2c0e0455582ee0864149819d033e3ffc3a284d784de4cda220c43f09ae110448c890512d5135e15087dd0fe619dc2e58219192a41bc8c890b2888310fc220845b09ae244c482894e89af085c1bd87208883002c2da83d10882245c482895e888305dc2bc84fb0b4210fc22089850d8e155423484d70cee2fe226bc4fb0db2135c2b58781131a1eac4d34985923e2614482c67711e3172c458d06f204e066c5cb4897928e10fc44688ab113a22a43e984fb0cee15e40bb889708b622642f988ad08821b1c45344418882157c9404897912a2b7c1bd90d88f634ca482987a10342060c44647a18342228a3b5c41d001616d404484650c311a6e20e800b0d3505ee2d080e316be0cbc99485a5001605a430a841d02f61ae40cb810f0d3707ec0508088832f038c8298105065e0a1c35e834705ca0b540d88197123a24cc4c088a3052e0c4438687550d3609fc13c8c428d3730bc161c2751ffe0674859419785da09ec8a2831504ea2494488888d0e1a13ec15082c3033a065c34d8c0122ed0c5684a84cd215509ee45b84d3080e4034868819d111905ee20e80e30b4205a414386030b4a1af42e38625175201f40fd810f036e1adc320817f0dca04540bd897f0fde260c98c884b0f421eec36841b78c4a16c48ed417ba0a64ca417682e502f218942e381050c061694071800500161af435b864102fe1b9408a817b08b6019452d81dd061e197c09b81b70dc61ee43e091250f4609ec49193190fb909ee070827504f60b4c40841b7924e0384415417b8b623e5a0aac6d10ade29f2071c0e302f64ca40db8155062a0a2c3b58b3e8f07087c0d7431582aa00cc0bd932901c61bcc37786830f06225c3d888b1062a158610f81fe862b1164229800b0b6a056c10293230a8e1b1c367831510f215844354315920a0c544c488f111b126264fc807312bb237c2f988ec862b24e418a88e8920b1f943fb85f30fe522c633d815b116221b447088710fd223c6039868d8d1a37a2458c67b02b622c4438889b9136217403b87ce9163002c2da8def1bd237dc1bd840103e237c446d845b07a11ec60bd932902aa1bcc37786830f06225c3d880e2913701ec03a87d890ef16e42d885b512a6169c2fc88ba8f6300142d88a5b0f62118c22f84590bd20dcc0d082ab912a0aac44e47b1801616d444d8cc908aa116c10083d1116223c43d88877006e301c3f486050fe521de6748cef10ee33c23d8c9d30f6237a2478cf371e46066c67b48b1840221643e988a9113a221430280751bed226e00285b10bd223c43fe87d3112a1e4c01c845319ea33bc1b98cdc912f002c2da845708ba1194230867b07a2296c2ef8793081a33a46778cf119ee21de2008ab08f27166c3fe45df8066177a3c1c1550d06038c3b5ca5b0291177e2ef8b2c8ac317cc43f41598c0a10420aac1b702f64ca407185b902b21dac2b086f30dde1a2c1008285054e0a3c15282a90562222c3c180dd09fa21640aa845708ca1184436840d0f9e21a41bd807719791e0e15880050b621ff441484fb02aa115c22e846508c2206c1b9840d157a20541bd8bcd1aa915863b58159036e05ec2d280e305160524417828b0ac20ac42d2912706960d14157916b0f06039c46b88ef03b622d40c08ff103de) (ReplayFast.packedGroup 6 0x1faa3a6c0050b620ddc4ad8949151a25c239ac3910336413a391cd2b056f00b46aa410181c60cbc2d0810104af05a409ac5b90b6a04544d341018b72013c34584c30dde038c002800b0d7a04d415b810103ba019404f861482031af4071804f0dde130c2dc868b026a0adc0ca80050b62002c035810108aa11642f482570da2275c371c0530fc91b460ca85b10bd21fdc59c84f90fc9095e002800b00d61f3441a88430e462102080c6bd01c6013c37784c30b721a2c09a82b70202118c0acc00b0f4e0014035874c80a7275c02987d682031af407185b9009e1a2c01986ef098604d415b9329000a002c03585010ada16940ca85b10bd21aec32086d106e60cbc2d081590faa04040b4887720a624ac32589d906ba276a0acc56f0c820be437187b90eea06542d885e9000a0dcc233832f265202d40aa810502ca01bc050807d021e095c50885f51192230c45d8159115d1b4619785a113fe04140b442b7832a00cc99485a5087e00142d8800b08a6116c22f85e90d761904422874700c61d4c2b685010e1615bc36887c10f861eec3898735056e01348f1809b016a040420642b791920adc4614845832a16c42f4832f001628540ee8089108a012c0b2810513fe05fc4c6896f12a6249c4768605052514060ee850112dd23c664487f794aa24123caca55110504d62618005001604d4231845b0f291e9e002800b00ca322209ac4c3000a002c09a845308b21e560328c89000a002c032874d83ba1d3452a88d28e9b077452a85f3119d1cce39987e48e3f1f5c01c88008ad7114c2cb41358b72013c345803301c604d430a93290142027c0d781dd091104d6071800b26520cbc02786ef0ad605ea098c131026a286215bc8bb0af20ada2b6c83513ba1ca22b5c00503fe080450a821f186e1222280c98311a61d3c4a944c3809e1bbc071832f0016115c232824f02f5127e01d892b0d662f343cc8bfb1aaa357c1f384c28913228c441889d0e9e2252127c22303fd085e197800b069607fc0bdc0890c29013e071832f26521684002800b16be05ec1a280330f62013c22b845d08c218948da8a2d03660224033875311e226044ad8949114623244f585cf00a2329a027c17b0066013c1a2834b042e076c468421782f600cc027898b0fee038c2d08b5f0c0617dc4b0899908b62c4498c89510366122456f404f8fee05dc0bd8033128e038c19785a116be1ec41a2834b087e003c002800b130a1e9c3d1871f042e0f5c3cf806f083a140402784fb20a6127c36381db00ce05142b68794809f05ec3fb89850f4e1c7c10b879f00de14042d080e316be10741eb87a30066251c19787b1049e0d141a585a5087e0014005804f0ad6012c033901b038626222b5c3d702ee0764376874d0ad61e563ca8579118625ac028901a8a030d141a5897f2036012c02881d91191013e27d85090a0225fc4108971203612f4025804f00a203140ec88348f3f18540714217930a1fdc0bd80e30b422d7c1a2834b1332085c0ed88be842f1e9c38f879f0eea00cc301843f0b6a114c22d8b110c3245ac0378217036626e44514217868a0d2c10b80970132012c01d81d9117526663d3871f0fee038c19785a116be1ec4127817b068a4ca421f85b504262664229845b0c3245ac0378097009601344d449eb929200ec45149b9913a104444a49a981c616e42da86ed0e5227740a29335134f044c369499992be1bb457249858fee038c19785a116be1ec4127817b068a0d2c301898512fe4c642e4894903b61bb422d88c914aa256a4c2c7f701c60cbc2d08b5f0f62093c0bd83450696180c4c2899903b6233c45f931908b6172445d4999868a180c1098999263217d42e486ed12c6116c4a94999806610fc2da895f08a6116c588861912d6253c8b5837b00de1c840d988a8930b05ec071832f0b422d7c3d8824f068a26141a2834b131217cc0ed86ed11a526261a2834b03b6233a4c2c6ed14a9241646785f311a51fde0bd80e3065e16845af87b1049e0d141a587f703b61f5a3fbc7f3068a17d437687f68f6311943d8424f82f60d140719329000a16c400585b5049e115c22e8461236a28b41e8806706e602243a988f111921fbc4ad48f18b6a002c1e888f11176230c4578bbd00ee397402b8e5491e300142d883730b6a002c1e885b90e521fbc2d3837b12a91fbe02889f08ea71fbc3eb87e90fc21d3e1bd8728849f19040bd8033051e0d141a585a101c62d7c3019329087e16e400788f10d8e0f540ed824f0fde1fcc3fa87d709f6085413985cb0fa60a9c15987dd0f92188e070818284e74a2c34e424f82f60d141a588f103b6003c2dc86c707aa038c7428033128e190414785a116be180c2d285b104e6171c2f385e5054e0acc15683ab120a308405a862312fe24cc464891d049e240a311c4fb0d3a1ecc3da87a30e564c644918c15104d09ce0bd83450696076c00785b907aa00cc2d080e316be180c994874f04e60a9415782ad0c2a01bc45842738c060d141a581db0e9e05dc0198947051e0a2c48284fb0ea609cc4918939119e242c33b82e70622084c0f142738e9e0a3c019890509f6251c21f821b130a19dc34c87b30f6e1e8c31185c9131222cc13988f29313086c0bb898911720b9c18892269313093c2fb892d08b624a24c2c1b3111924164a38925131624ec468824f1219)) (q (ReplayFast.packedGroup 6 0x1034403478181c60eb42c78359054a00cc19f85b90b6219ac3488168875b0cfc07183ad07c9053e2b4814e887b2cac423881c875b00140078359054a033404983450696076c019833f001a16e42d883ad0dde1a440ff862f0cd610f43c087959166242c2fa890e8f034ac43048b5310e612ce40380ed0fa910f695885b90b6219ac2598a41100e10f40d38882896723f446a8889121618145fd443d8302281a1d6c28b06b3038c2c8809300660ae41a2834b03b60cfc00680e3000a002c088816906b207241d6843d015601ac1f884b304c6097a21ec00f067e038c0b4809300660ae42dc868b000a16c4067825f0f0219a21d6c0e3067e05a41ac81c922ea05b400681110b7200cc3458093068a0d2c0ed80050b62002c031808907ea0eb428983770b721a2c2d883b3236a179a1d6c3450696076c00681c90016001403183f500a645d401980e30b6217ac24486330f021b421acc00f067e038c0b6800d0222024c1a2834b03b600cc00285b1001601fc03183590d5e033c3768513099217ac1fc863307590d660498005067e038c0b6807f00160d141a581db00c600340888033057216e434585b104be0d6433487090a26098c30783f9075b014c368879511310d66019833f01c605a42dc868b0f01024e19f80e301260eb42c78358875b038c2c89175000a0d141a581db0016038c006800f055a0334049884500d60a9c2dc80330d16065419f811102d2414c0e483f103660eb42458263087a25b44828ae724362eca482c2a712a625bc4828057206125be52b8e7a920b09fc48249538c12254c7f088b71ff1254e3048bb312a622dc74c496d920623bc4acc40705d9254e3e58609048e22dc7f7443da2ea10f480a802b1e4d241615381cf116921161a580aa8127001400782ad019a0a9c2dc80330d160d141a581db067e0034071800b00c624142c7816d108a0cfc35883f501261c22482c00b000a0d141a581db00c60cfc00680e30b6a24141fa83d3039215140b44905801600141a2834b03b6018c2dc80330d16038c422c0530b7216c461687810eca19ac4098ac314d2369a2fec5fd10351ffe5fd81011fda067c81247c7868e07fa3e1c33d16291eee0e78db28d5b17dc4aa40538d5a014c45f41f3800a11540058067036615ac20681f31a2e299c653478792da172c4b5475b84862bfa32bc16d0ac30cfc1a081ae898b0cac2b044c38986262c2e689508987172c2e7894e801b038c0068c2c86670a8c1994217881a04040f984011a4a35540ce8d1083e7357c5bd8d268203346432b8d2c809f17940d9400d8202013c006868309861bbc071832f2652168400585b50d7a04148298115026a4c8c186879f050a07cc29682a7054a0aa495884c50eb6085c3fe880110e60604404475b826a0c340ed421785520a9c34192b1061a19d400285b100161d3c10b845308aa019c1b981470dda02d4320856b081a1d6c58089508eb7103424f8b010fe91d3e95880050b62023c231845f08b22a1c1b9889d0e2e230a262c2a9054e1a0c95882a5128e19d499485a5087e003c00285b107f6085c231845f013e0dcc0a381d9142202d406984b9091219043a385fd02ea131401e8c0f12a21b8e2e592928bfb208440a874f100114ee45587d30ffa226445385090a7506d622d81b507ed1316580898112da25844c384fd139905660078005001617f2080c04f001a1a0c26186ef01c616c40058101098a2c4415885e5054e1ffc22a8a43011205940ac8691801e002c3ad44c5898a0404006804f0dde038c19786e308a61a423adc6c70d920492371c6ef065e00142d886e306e51c6e41a88b3016e2002262c101009e003437780e3065e1314371c4550d23085c14240538d5a014c41a44c581c613148298c2c898b0404027800d0d06038c19793290b4a131425c8959001e001406a869103660cdc3e9889511121ff401c8806898b013c006868301c60cbc2dc800f0b62002c262866b0d8e1b2409283e4898b003426280e285f319144ff410181c60cbc2d08101013e05b2080c5b1009e003434182f90d8e038c26184c508be118c2f2800506e6116419781dd0202414c1f244c5865e256217cc4c30b62013c006868308c61794002845f06e61164071832f265216e4007800b0b6a1af41ea84c50da628a4035856d0a020be40808ccb06a2314417d80b50c820b64082815482034ca42d285b9001e00142d8866b097203540d98100898b003c071800b0d9204946164101866e1222006c0e3065e1684007800b02021b1c36484c500191ab6356804d0dc51ab63e68051108518ee0e78aa88b3b1f7411987de8a7705dc4e644c5898a1e7a281c7e902ee1d6a262c5b9009e1a2c01980e3065e0404186810f040e1b1c3d486c909861bbc994843f00161af403780a1185a04143dc87bb028e4af402586ed0c761314229845b00c20fbc044821f112e28440bb80970e361c4c39387c10faa103456e853b15fe1f1c28182430d66205229dcd570c3a3552262c0a100de081c994843f000a16c4005806706ee285411283b30112225c356817701321d5438c871323261e1c3e081a10e9a2b745d085730abe14ec26684c5170e16723e0c8a9111a2244444870f09e51eee2dc804f0d160404007830d00661ee43d485a5000a449c06947b98cb21bb23d3c0050b620ddc3f287e1151a) (q (ReplayFast.packedGroup 6 0x13ec2d885b90ce20c0c59a81310e5e1dd4244891d130625c44818649135d122625189190822244a181c84b094620ea0aac0e302aa0aae186813482ab072400285b1001a0f9408881730a3214541ba83f105aa0b9428e9175020a003c00586bd0d22033c035830f0a0217f42b6825f0c8227fc0aa80b913b50a760058227043a0222131c1b3000a003c0679175186e12242fe875b0ad905ce2dc80e30f3e058404982850d160f9438483df035e00341f281730b7216c4071879f02c2024c142868b0e120f7c08786e50cd2098c088851322ea17ac0cb81a10556228a0b9c5b901c61e7c0b08093050a1a2c0e4917520a604141f2800d001616d435e8709116204d41ef810f05ca0a74181825f02e6186403e92a707ea014c0c182ed062a0b4c4924315880e366c13a8dca8307260c46485f912b505ce14e825f016a038c3cf816101260f942dc82850d161c241ef810f06060b940bc88b1026a04148da839d0e1a060c48e884b130624cc47288c9052e05cc2b78311041227b20c1d05322ea038c3cf816101260a141f285b90d161c241ef8179053a043c18191b5073a097c45882e5026a0724082800d0d7a0bb40c182d30cee09d418a42d3816a249c45a82d30bf2190c48b891b09920fc20c1c1831222235c0dd88b4830745d42dc868b03050e76475893b0376234214ec39d07ca038c04988b1026a0034088800f000a0a7428b80d501f90a763cf80e307ca05842dc8093050a1a2c38483df021e22c409a917520a6003408880050b62456c0a785130bca06c40cb829d0f41053e2dc868b029d0e7607180930f3e05841f285b9050a1a2c38488b1026a0f7c0bc810f061e45d4829800d0222003c00285b10c66290c3be85eb01fa144c0a7c14f073a134a1efc00b0b6a07ec1ef48b18d220c3437648a1931e27fc42a4873887a2cd440443e58b22038a049c00d01c6024c1f2851b0759159e5bf907487cb0f948298093001a038c2b380330b620acc2f58389055e1644088851701f60cda2b3c38907ca414c2dc803301260aa434582b3111a22ac45186770acd211e40e8599881a1f4c2cc87fc8d4700f435986a3101120762d885eb100e243444488f511e62b742e782cb1a111fae5eb83b911290f96071833f07c91ece6548931118a06ec47147a3903a227c01b87ea8f03001400780d3121a202444488b311fe20e463882f50f791d6e59a87d48e6310f43ea88ab113e1f4c4188647009a364238ed2b10e3a227c4bb88e312ea172c5208feb03de388238ecaa5195229044ea819d03de221236dc7fd1146222439888308d4f16c42f587fd1112225456f87d300721e6a339c033051e1f540d080f9077203b413c88290ff21efc41545e18b721a2c26985e11052202440e880d0c8e10f44d745e18bc22494477891b0c8e02ec77c45e181c23cec54486db166a20e2269c981123a25c44818647165626ba1cec623124a23bc48d864701763b8474484d31df10d6621481c8829f16e434588211052202440e880d05da191c33b90dd21d21334450409380660d141a5833f001a038c2d8800b0d7a076c049814f0c5e18cc3778591236a183c1ce8111054e0ab42f084f502d218540829053022a044c09a81c901121bb463a86af173a05d42ec84a306b11766492891f122e1c344e68918894745d4176840701c23d9c7938f4d0eb62a221cec00d006616c41a5814f0c6617ac2ec862f0dde024c1a280e30b721af42c891b50c1e04448ba84f50a261c746168105022a04d40e486ed07e219bc152839d094613ee41089d305d9128e8ba817509460d664c0897b12ce0d644ad44a382ea0bb45588623124a247c48b83598e1a27320a7c093068a038c0a786ed026a30b20a7c14f0b6216e401982ad0cde003407185910222144c027414f8c82024c1a2834b03b600cc19f800d01c616e40a782a504aa1a2c0a190530226164438486150222486427a8359073b1ff444688a3177e060a1acc591067e16e4019868b0e12251c147874704f62604410891d12662324139869d02ea0ba4188917684f7185403792190c0616e434592b1053a309413d8896853b01bc90c86030b721a2c95885b50c3201f4458889684e726042e5897e829f00cc9588641068a0d2c0ed85b90b6219bc0a786a706b2130c3a38033051e0a7425182730d3a25fc4a7896b104e1ecc01e84430ce60e72251c4fb0a0a252214ed175130225444148aaf007a3552139c273128623f44618c0b03020a72139c28f0d3a1ecc3d1867306960cfc22284a304e6180c0ff88db11ca201401e839c86b300cc14787fd113a220c45588a915be111410a850906b209ca353c00d01c6144c1d6c59102210d661a5833f0c0618140ff8884829f16c42dc80330cde122c9588093068a0d2c0ed800d01c60014005858f0222098c27a86af2616144c0a3899f0096019c50883d7029e1ff4441888915be22543e9821500721a9c54982431a79053e958840d029e0d946a6414fa5622bf45e68afa81270eb41ac82a501260d2c00680e30d7a1e040a7860f04f9053e2c78111108e144c1a286ed09ea001400780cd0696076c019828f10e622cc48688391112243c47f890b05ea172c0a7487380664ac41a286ed0696076c5a9843d0fa917d641388010bea20aa423c3450dda001400780cd0696076c01985b10bd618cc5a9899f0f2a) (ReplayFast.packedGroup 6 0x20a440488151056206c322837b15ce424a098c00f000a0b6417f82fb019904b615188490dbd038e3cd82450722435a05ec59315b9024e2d881af036608b42f24091807a00e444488710fb500360d9825f000a16c41ba88070fd62b9c00689450d46227a006caa518e229041cb8894800f038c616800d07ca04440718007012202f4542832f0a8e024c219870907121464244409381c602f419780930f3e0a1403780910612043c1128227040e04d45178a850226414c082800d07ca044400780050b621af490c86ef025a147428c85150f5204dc2f480d30eaa225c0a3844b0096025c38987c10e9a10341768bf315b904b607180bd065e024c3cf82850dde01bc0488309021e08941138207026a2a14517811320a6041400683e5022216e42d886bd0bce04b40ee804b02724c9c07e866f026e225c28987550896025c38987c104f60684206891d04e61e34695412d86121bb205ec0e30c2a00341f28111017a144c28c809301220014007812d019e4c9c0718161091204c490c8708817b00341f2811101c60e2405e851509120b4c0b0870901c6001c1c4812d001a0f9408880bd0a2a0b4c03f8093091230ac04890530b7216c4348860f02aa19ac25a932682ab16c40028a430bd644d48ad86a704f6068441084b3120502f60498091000a003c09680cf264e00341f281110a3e0e24003810501c60b4c0b0807f050a290c0aa84d90d4202f440488ff1782222205ec005001e033c21e80bd0faa2efc3fe41558122024c096800701c60e241698a4302c200341f281110a3e16c40aa86b50bd2183c38441558122024c0968005001e033c99385b90b621a44338412d812200341f28111012616e42d8851d0a2e04b489a86910cd104b600683e50222146c1c485170a3a414c007800501aa12240aa40bd800a003c067843d100e1f543d188310ad21b6a048c09120a6041400683e50222024c2dc800f000a16c4096838926160ea41d1851b0a32033c0d98be3029e19bc05e87810bc210f46a187d5099e1e4444f414f8b7216c40a7412d812200341f28111012616e42d8812d0a36146428981730262053e12f82590dca19a2098c09301c60b4c0b0828520a616e42d8866f029d04b604980e301220b4c0b0828500160014003807f00c600341f281110b7216c409686ef14ba10cc1ba83f90a8d04b6161817300160014048800701c60b4c03f806320a600341f281110126003c2d88c2b026214541ba82e5024a0b5412c812d07f2014a096c0050016018c1318183025a25b421e81291b190b9600285b1001a0f94088800701c60244169807f026214541ba809318560b0c0b9800b00c6414c2a883f300a6098c0c182e522c204b641d88b51226246c3ee844f017215a401c812c85cb36640168d9685a7001c1f2800d001e002c21a855118ad065e3fc8801009a1f220c1c2631b3632b40768d9282630b0c00683e50222147c0718093185602440039053000a16c4005832f0d221854612870900c60d643078131035e1794087889707ea065c43b8053193600e413141738122001c8298105001a0f94088809301c6003c002800b0d7a03340678515096a122412d8a3d18560cf41728307024a05b42a8807f0106018c1ce86b105a6060c0298172858702440039053001a0f94088809301c616e400780050b62002c28e851706ea1224615815501aa2c242f582c3065e1a4430a8c250e1219a4031835904b623040cb86f503050b0e28e85b1161217ac3788981123a2524451820d0b9e0b0c8374489812616e437982850d15055600683e50222145c2d885b90a3a2c7c337800506ea024c0718c2b017a0bb437881550de902f62d885b90cde260448e884b12e2240c05e83158c8e26ba048c00d07ca044404980e30b7216c409a82ab0122147428b920f060719bc376415592da254c13f88b71a86092c639891a8123038c30a800d07ca04440aa85130a32038c19780930556043c1038113022a001c82985b900fe020c142868b0e124864307839d128e2e740488623119224cc0dd88e48123247445a891111ae248c48f87dd12360ba418985730aba11440484263904220340b9c31505d904de0bb813682ab038c19780930556043c09a8007001a0f94088879f050a04c428f87a902a904c619785b90b62145452e87090c1e17940d9813082ab038c1978093050a00341f281110b76003c002851f01a60554307872d09b21c220aac0e3065e024c087800d07ca044409881b30d561bb209bc1750f9104c603f80830461001e082800d07ca044404980e3001e00142d886bd22ea07243cf806f02c20a140b9851d0a3214541ba8131021e081c1ef829d0e1213643508a4b04be06cc09b8113026a051c003804b013a284428188972036085c0bb87130f8104de00683e5022205cc28e8093001e001428a80e30f3e0584098810f07be1c243508a4b04be146414284d9053a098a098c0050b6200341f2811102e6146428a83750a3a038c3cf816101260a140e49175020a003c00585b5068e0aac34880cf02aa4c9c1f881dd026e019403e81af026218642f484d510e61f543fe8bbf0db504c61a380930f3e00341f2811102e6146428e81550392038c0b082ab0d2207740d78005001616c428a837507e2019403e804b001e033c99382e5050a01bc8ba9053020a18cc62784d90c06)))) (q (q (ReplayFast.packedGroup 6 0x3c2d880d30ce2050c50f8347068a06bc4d18846809b00c400282c3000e162c2dc800f0b62002c026804b00ca018c0bf80cd053a1314338809b045211740ed8d7d02220d142878a430bd5026e1ce8005001e033404d8207044a0fda262c0070b7216c4285811107de1174502866b0066290c34085e90d710a760bf800b000a01340318065009600c416180070b1628bc18587c303b6081c11283f708f6114c14e869102d50fde2d885e9000a003c066839d0faa1ff444688a9112a1f4c27f8295089a48920bfc00b000a013403180650062003c1fb86d50f522ae4914817f073d0fde003858b098a04cc25b850b02220fdc30a412d8a1204b225bc5b9001e00142d884b6898b001c2c585b9001e00142d885b5136e1b4c0b283f702220e0c28784b7819e19a412f43f788a60a7452643e988ea3a3425c83e906e50f9612780888673115c22e83d0813716c417285e501360bc60d982b885cb16c4019850f1f2e1aea026c04d18590a6e1ce863a832f4cc4003409b8b62024c2f587d50d4d013601880050586003c0828197006604cc066809b101a1f243fc880905220bc414d81c304260134262840d0ffa177c0d7821f104e0d1c402870f062e44bc1ce87b90be90a6e04d81dd1001026e01881970266001c161809b000e162c2878111087e00cc08280310b72003c2d8800b0d7a1a0419789a304a21a4435c86410c062d1433885c7182218945e18a43035e0d0c255883511a6081c1fb83388267001c28780330b160b9412f82590cbe0cf48b7868104a22d14274409b8b16143c088843f006604dc09988f511de20e43ed8091052a01345b8809a826700cc08283e50266210402687e08267162c28781110386014c229845d0536001400780cd087e04dc2ae8507026600e4280868117c104ce17781050f9a1fcc3f480b70e1e15b42ce811b0fe2158c2ba914902650f96177829b000a003c06684b70aba131401e80390fa61f340d780b7040e0f92262c501193a090c64c44b785de0a6c48988410fc202dc10983e5973215b46c5826f225d065e01880050586003c25b84c509ae024c0d9822d068a0ab42e381df019a13640cb8951102a244c42087e111ea013405b856d0ad2362a0cbc2c3006212dc26284d701260ab40d985c7045a0d140ef84d9032e20a43fa885509aa24341098bd2832f0b0c01880050d7a041425b84c509ae024c14782ad0366171c116834503be13642ae800f019a14ec2b7819710121a441f28645105515be01c87cd0fb602dc2b685691b16073474c456d9b1a073474d456984ea09dc199455d901a1f7441d88ef016e1d2229dc51f0a021414386813709f61f243fc844f0135147e68581cd193d140668681cd194113ee13a827715b51366002800f019a22d446888bb0e3622cc400871f199a333c668824504ea1e9226bc1371156223444a87fd0fa620c438682a30072113c04d81dd1105026e17a8213009a026c64f84d71941131601885b1032a10342f58799098a13542e788410fc201340ee88ba89ab1fd442a804d03ba2342269c9250b9e244a262c0310b6206542f5840d0f320b0c68b81cd0fa200c42d881950bd610340c78d2a896f00c416184898b6217940d981dd091222543fe88830fa62b7c4188039009a329a244c1dd0b621794206874715ba1e640cb84c31a56074c46888bb119e22d422682772526074c8df444b801e00148c380d30556051a162c1dd1b021eec1628dc2887b32b402b8ca285cb00cc003843d134505fe33280ce82d3077440088190fde1f22018c0070b161434088845b08c210fc095800b0d7a0b941a08207068e0d2c0b4816d020a01bc1ef8089053a1314018825904b602d43208c411a5e374c1d08675224e10f44a3844b022a1b1c029817f07ca228404b93250dbd112e09b80050016019c2da83d107ea122422587ef0fea1f243f887e90a122732225c8d11002112c3eb448992c220643f2844b806e2c0221ec00f000a197c3d48135019d00c6003858b05ca04ac1a0816d07be0944018439d887a21cc41c42518d021c22018c0070b1614340888461128e0014005845b05ca04ac1a0816d053a019c2da83df011213140b4810506960d1c10383d10586003c35e9127026e0e743aa8031026a051c37680b501a6190412884b70fde22cc45c8555116900c6003850d224e044415880050016116c0338105025616e400785b1024a1df42a78d2f1ba60e840188c2113661cc43c0439d800e1434172834b224e04ac2c5834102da0f7c0058089098a04441588461128e001422d829d00ce16c40b481050b72003c35e811b02260fd4029877d0faa1c6c364866b1a7e1e52172c0070b161434088845b08c210fc09582c300161af417284f109da0e9c30a80890fc60cac082854f073a308c16a811302f200cc0ed805308961e5417cc7f712c2210c17c89628897014c019894703660abc09b83f5089602d42fa87f70e6600dc3f2444b855e00cc12f864111420f9428486730bb10fd629d889c87cb20ac4ff87f8873b001c2c584ed22de153c0d982c30b72003c00585b50da604944e182ab021e0d6415c80cb0cca097a1acc0c501fd0b96003812b00161bbc0bd82d3865607fa161c0070d120a2a13dc41b070d098e2d885eb0b72142c26f84dd0cde060e19b800d111105ce573909323c23fd20aac25f1042) (q (ReplayFast.packedGroup 6 0x60e525814682ff21943ef807311b104de44d81f511c104d67388a1b1c4504ce47e8787035a4092096c1e9198504062d885e90202130c5fd9024820316c42f4800b010a21643e9888515be231a03ec031001e002c36486c7024d01363fb8956806318540188101025a013402e8132809b001c026850d025a16c4287850b0b7201f42f5816b012619bc1a286ec80fb00c403f85b5001604b436383d30d92001c02685110a1a162c00285b10b4a168c287850b09ea1af40d9807d1156225444e87fd113e224444c88a70e1a05d41ae83bd139a0b2c840407d800e0134288850d020200c403f807d013a04b436486c7026a162c1978b6f070e00142d885a50b46143c28584c1066e1f5418381db0c662e740d080ed04ad04d68cf8c2c825b0404003858b009a0cbc5b785110a1600c403f85b9001e001400585b5025a033c09a822900ba2674369412d800e013428585b90a1e16c433485110a1a162c1978b6f006201fc1c3825f025a024c2f58182825b001c026850d0b62143c28881010a1616e4334825f05860ae40d985e5006202742c5832f16de169403f8dd30dde18ba080c1dd000e013428585b90a1e16c409686690b16143400285a50b461444018807f001e002c2da8101068a292c12f844b073a0c3c36783d3191618ec98e88bb118a234441a866d11650406003804d0a1616e428785b1025a19a42c5832f16de143400285a50b46144427a82c3001e1af409b80cf096e04040bf8801116a234c46288d1106a22cc14a8645195209dc3df417f800e013428580050a1e04b40078511026e033c25b829a826f04d40a241018b7216c4334800f000a033c25b8100825b001c2c5804d065e2dbc018807f0a1a0e1c00285b10b4a168c288850f0a16002c2da86c707a605fc096813703be085c087822b0bd61fac0168d36842f003c002830d060e1b940678101873a04020efc30b190504de64590311b6e299c7f0412d82fe00c4003804d0a1a162c00285b10b4a168c03f85b500161b1c1e98c8b065e2dbc288850f0a1613d403e82c3001e1af409b823b029e0c1c05a8c3f1496043c082864104560f7c1178dd30bd619d40ef812d04ea085c2618dc102a63faa10bc5b10bd62b7c454889d110a1814835412d834204b20efc80d02ea176209bc007009a1444285813682ff00c402685a5108904de22581338d2230b2080c56d1aba2312071c22f0c5d0286066839d16d5013601880070b160444231807d0ed609ec04f80a10062001c2c5811108c616c4232832f04a217940d982c309d630b48b7854f009a038c1ac817f0571038e1a28c8308c616c423285e50366001422f8373000e16e43488877020229243b2866b16a6130c5f7892b01c61aca080c4630b6211942f281b308be17d45a987f7158e1d3c01e81010c0a257a026c00f0016043c0bc82ab024900c6003858b001600c40268511022204cc30a827b09d613c4377832f185a45bc09b82170112114c0638105000e1444002800b0d7a449c1ac834b068a019434881df0f2a014c17c421785a606d61a59126826f002c22b83e48267296c026409b8d0213c2026c031000e162c026809b060a05fc09b80330a1e04cc088832f04a2059434d810e82ff0c14065814304be199409a4137865e001c2c58b59000a16c40188375013605ac0d98599000e162c00585b5026e04440bf825309d21bbc181845d08ae06d41e8821712850c0e261872284a7162c088827b02d906d6003858b022200c40d985990586002c2da845d08ae0f441c384e9122a1bbc6958217049e2ac20bfc0050b620dd4003858b022205fc0d982c3001616d444a889f09fe0c0c22e845707a222641c3889d06ba13a46a48d470dde10046a7417f83662b7469e889515be123c5f34137800a16c40188375013605ac0d98599047616e40da86690d8e04dc9338d0c82d716c45878c52826f06d427a85a5009a026c182823b006204dc16180070b16002c2da86bd03660fa412c810f07ea0fdc31686ef0c1e0e1c1ef83d304a605ac1f88105027217640bf8d231a4e32344f38d2487ef130c18143f59a2e054c51b8ca702723422181c1b30ffa22344558adf05460c0a1f4c1b309ea169400384c10b620d2c14786af0c66095c3fe888d11562b7c181c4fb1a55095e3ea84c31a9a48446b341b5809a026c003858b1662095a0bfc277033a2e441fa40bd9af235ec13b8d848137013401880070b7216c404d830d02fe02f48b78303065e162c28782510d022d145e140bd809a026c18686ed000e002c2da804d02fe045423c858b013611ec285832f02260c3401882c30cb202f40a381dd188206d40cb845706430e1c27541978b62179423381b30ad6130c0f940bd820a0c34002813700161af409c832100ce11742298b11128e0e1c0d982b9021e081c2818197081a1f5456e821709861bbc05e8bf11a550c8609b85b1145e076c10e89470bca081c1128197081a1f5426180bd1a560a7623b88ee832f22344448555112105fe1978196825b1ff409688aa8137013401880070b1616e42d881350136142c088817f0cd600cc197816504a21a0434d86b9035e3042114c3210262287a0bfc0070b16142c08881350b7200142d885b502fe08a4369832f026108a628583e882ff001c28585b9000a16c42da8141143e12fc3698d3506e5026e00280070b72) (ReplayFast.packedGroup 6 0x30c46781bb11d1030e30288af10ba23ac46b82e9042a05c42be8319052e08cc19d877311aa1d04402825f02ba030c0838836853724e446c8605125d094612880068267001c09982518066268a099c031000e00d40508229035a085c09985b1009d04ce2d885e507d2119c099847b091e2cc456342178a1a118c08841338422236417582331ff502860058031011a00d400380050b6202840998229042e0c8c364825105b20d1c1a282fb05fe01ac14d913d0bca06c423383e503ea2b1a1f2c3e505e6235214dc005001601ac046829a842f002c0468005042e01ac5ee829b835a014c6bd8d831aee286c6ba4217801e001400582ff143e0b640a2833f00ce28f423281110a1626f2099c229014204cc0188007000a16c410b81110a1614341ba83f0842f117c22d845d0646094416c8b1105360d1c1a281b08267002c2da81328143002c2da80a102671b3c1e940a1842e04cc1c3800b00620234003800f000a16c402f8135035a117c25f82290222095c285851100ba143c25b80a0897f002c046838700be04d4262830105b20cfc51e84bf08f513160139010897f091401390da88f7235447e807b10c104d609a8e0e842f002c018808d08f600d4002800b068e0bfc03582c50146014a099c035006211ec1a382ff042e04ca23dc32305b104ce005808d000a01ac89e81ad00a6360201ac007026600d4206c50d08c62e6a1f4c863123201ec46b41c7825221bc73d405f9c7e04244704035806a290c0e38450806b07740998035081a027c00385b100be17ac28782698452044202fc1dd026600d4206809f000a017c2d8837300b6001c00782691062225444c83e90b120444285850f0a22033c44f84670ffa02e41ae8ed287d307740998035081a027c113863284d310340ee8133013e016c02f8007001e00142c481110a1614440678268806b00140ee813300be16c41b98227006216d401a838b015211ec22885e908b20e1c30c848f11b623a444286b30b9a24ac39a83e8891f07d43ff889d00f6216201ac1dd0266016c02f8031000e003c00285b10016056c04685870222142c2878511019e00d415085eb091e09a63ea82690739123e002800f019e16c41b98831113e1ff444a889901720d747698cd3091e0e5c2178ed0891f3abc0f88ed4806b016c002800f019e017c2d8837303862e5446f88db11c620141ae80b9006a334a23dc00500be16c41b9805b044e16d41c580a908b22c9c1c38619138e112c46d88e11db6114444285e9025a067c48a44518b6206cc52180330bc9112e1c3821d056e0c2c1c881f11c550c2e0f88e2c856f253c3028942843b07c465b41338062002c10e81e5010a001c099850d0a2216c42d2850f054217ac2cc82b706162b14233430b83de330a15bc0070266144428682a10b3216c428785eb1a56119c00381330a1a16c428782a10bd61694562421d800e04cc28685110a1e169401885b100160adc10e82a1089617ac2cc830b1a5508762d884510bd6166410e8d2a88a316c423d42b7800e04cc28685110b6216942878031056e114423dc22508ef06cc31785e488a3087422887c3142908762d885eb061e0874318846789862b7a15bc00702661434287803100160a8422582b706170c2c18784c30c26021c20642b7800e04cc288850d054216642d8850f0bd600c40058451081a021c21782b688a316c42f58599001602140128cc28897001c099850d0b62143c15085eb0062002c1fd8087081a221444d830f025910361968528861f236c47585cf11090c2e44e88850c262b7a150c50d0a1e16c40d98a430bca071e1a28a2c826704cc517830b05420c3c63f85b50c3204840e381da87ef07c470b43f383e238da187c13305420c2c517830f000e162452192b10f860942187c34b03b50a86099830b054208940ed42a18f860fcc1878133145e00c450a82a1026d0fa61f4812c8543001c2c38111087e1ffc0958031001602142da86c70e1209441fe867504a608140fa837911d21f6446d88eb00760a84282876e87e70c3c099830b145e077401880070b72003c002800b0b6a1f0c19b85290c321bbc09586c700fa04845a2845323ea019424381431386031426182530b320fa60128d2a866f021c2188996861f04cc1858a2f03ba012c3e98c7f1152114410d803110b2221403980970e321ce436486c71122229c2bb810d14650bce71981f11cd904ce0ee8005001608a4088813308ba296413641378016021c10087ff026e07a40968cb5033a32da099c229022200c4003800b0b6a1f0c099821708a6021c294861904a2114c2da8619162206cc17c413383ba08a43e18111087e012c0188007000a002c032830903b6081c1a58225043a0c3c128878917a2002c04285b90b624ac43358133066e0bcc1f4896111f2172c1f242f3928e21e44c587f3121626340b8831b0542025c179933687d316e42d8866b19ae0f942e585f3131d0f967228e21048a39ba099c5b90b6219ac44d813303ea0cde4ae88e882674ac4080812b02650c3e00581dd04520014032830903b6087408880070b6a18643778303883213c210bc0070a1a085a17cc29b02010b0e229843b0557137c088429ba562002c042813704a6221445486051139095e2d183f284a7130c09642298b12001a10bc00703bf116c5cd41ad913621b43f4807311c1))) (q (ReplayFast.packedGroup 6 0x244a129c88d10b222ac06d833281cb00f444980e51acd071602f8005006a002c07180c300ce003c003858708b20444288850b00d626fc0a18547038a1c22128c0050b620dcc6548aa51aba350c1288a21048a218c489847317d215dc22441f390c223bc47f880901b61e42068c0c3000e017c0958587000a00d400580e300ce11640888511013a0334007850f0a1601ac2d8833f04b6292c049814304c617ac0bc916f263e2e7403e8b530342358c6b584b311fd03360408200818703440618c5103e5030e003803500be038c06180d104a6001409585b106e600c42dc800f001616d406680d50a2212e423a92a505221b4c376832d0f8d0a4618f87c705b1094e9808053000a04ac2d883730b0e097c1298a3f073a14440888291152223e44f88a608523204c561824b1b4d094e12f80531b1a36244098a6c84a3097c47c8917062a2582118c8af041b23a40ffc5f711bd04060fa81f11af1034606180e3000e017c2c3812b006a00c406881010146044422c8457046104062c3812b0b62040422b931f0222143c2f54101825616c42c385e905ca07fc233845900a604046d88b5b1b8107fe08880ab0a221222068c0c301c6001c02f8587025600d4018800f000a16c400580d10366014c04281ff183206bc01982ad0bca033422b8111124210e41a784df0a8e0e746c98d8b1b1a441c6c341ff80be001c095834b0419030e071800700be04ac018800b018603440d981cb010a07fc106c9a3012507fe0038587025616c41a28033028a17942a384570871072e10f81af067e07fa0c1c1ef1fd904ce42d80730fad030e003805f0b0e04ac2d881330186143c35d811108ae17a2061c005001e001c02f81330306038c0958035006216c400585eb039607cc04280c3060a0c34500827d08ce04040fa83e48187038c003805f0b0e04ac01a8031028a151c06141f3865a07fa0e5c00700be04ac2d885eb000a003c099818301c60dcc2c3803500620d1c0a281470a8e030c10092d708ce1bb497e81c504f607cc06281cb0da21e9c24f893f00a222ea0e5c88317fe22620e2c5870222137c21941838b0e116408880ab0a1614441a381828267038c003805f0b0e04ac01a8031067e0d2c1a2803303fe05142a39303018716c42f5800b010a10e422b819708ce040406186ed07ca07d450040e3800e017c09580050b62114c63583f90266003c018800700be161c22981110a22143c285812b000a16c402e80e31496053c04985990bd6098c403886111de222440480db0419038e018800b067e0d2c51380e28267001c02f812b0b0e114c08880a3000a16c463583f9000e161c22981110a1e04ac01a80050b62002c031822b08ed038e003858705861c22051c50b0a22001400780cf04be0e7428785b10bd6098c3ea81c71119017e018805f01430cb433d405f806a00c4005808d01420414051805f01c622bc42e88e111ae1f6418c857d088e084c0ae873f0e26025c0e6829a81c7028c0508031006a038c15d800b011a0bac09a40e38016023409a81c50266003c08e80e304a2030c5ce868d0396036c0dd885a84a323cc0e4c1bb1165030e1828a6e80bf028c05081c9001600c40468035000e003c0618127023a08a42908217070e017c12982510269094e10b88d711b208cc46a8c51060a096c1568b0f006622146ca825284a3085c1c381c501c6094476d83c51c5d041e0f88e5081c722d40dd89108187002c018808d0142028c08282bb05aa030c14780330522041c537829b01c60bae09981cb80160234880810881c7002c018808d053600d4457885d11c2235c07188eb100a15f438681cb0ee50a6e70b8e19026a2e0c6f342918576002c018808d01460a4409a81c08523030c01980a3001600c40468035038a22bc42e88e111ae038c47582eb05de15f438682b30ee620120e2c109048a04ca083c00b0062023401a88d511fa218447788b3121a04d40b883190afa08243868a330e72072c91640c381460284082800b0062023401a8a3d02f208ac11780c3020e04cc09a8245121623f44778901111104d61fb8e2282670fcc7384107915e217447088d711aa22144748171063215f414882ef171e1ce40ae40c39c32042417588d4814702840e4800b0062023400381ad0146017c1c38229042d028e01883e9035a0284005808d001e030c15d8233023a11ec12f8c510272028a061c0c30381038e01a88af042a0e2c47440c380620fa40d680a1039200d400381f5062e030c071886d10b6082408388590316416c2019051081a0e1a083c0350062216c0d68007045605e4147803305660ab443e87fb08f61c340ba850905de1d8c38889090d9219d4961887e81c707d401883e9035a0284005808d006a16c403d88c30716038c0bc8033020e02a40d984630bc9041e2d8889d0bce062c3c3906a81c707d40d6822b18a2227423d818b03023fb2061c10710c9028601880c3014206b423280e2820f01ec49740a1801600c40468035020e02840058031011a00d409a8133053622bc42e88e111ae15f40e24267860a35920e2c31902e20ba41658e011bfe2ed40ae8267038a4a4214dc2cb03e23802128c18b030d04ce46c81f117f9030e09980c3001600c40468035020f386408481cf115d030e050813304a2002c018808d006a04d414d80c3118606ec47040c3928e) (q (ReplayFast.packedGroup 6 0x4d2028c0a303ca094c01880070982003c00585b50222056c028834307fa1484098818303e211cc718418388e639a2098c00f00160d0c00384c108e62b4a080c1f50305014601880a303ca04440ad803504a6001c00285b100160144095845908a6019c1b98073026607d40e987ba80e7079409a81970202075c45f83e307ce3932028c0730062028c0f2811102b600d41298007000a002c098838d042e116c0d68067026a065c080860511862a1c0288954832f398c53382c4826301cc01880a303ca04440ad8011006a094c00384c1032e06dc2fb813103ca06b403d845f10d506de00384c1006200d4008825301460444039819703ca06dc0d6845f0d5906de129803101460794088815b026a001c008803500e613040e78197870e07940ad80050b62216c45d88c300f618147318e5b032e117c3eb81b71ca20dd41c0848b08de39a20dbc391071e2e5a0cbc0050b620dcc45f83db1ca101ce01880a303ca04440ad803504a6001c00285b1001601cc0cb81b70f5e115c2328373070e06b40338135039e22fc46189e503e23b6a0dbc1e502b600142d8800b10f2233c4af81b7025611641b980670fde1fca0dbc96b00f604c20cbc1e502b64bbc22e845f119e06b4098c1cf026901ce01a81110146094c0188007001e002c2da834307fa01cc637819680e707940ad80050b62002c2da83d10256116422b837300ce21e446787f312be01cc028810113c9028e01a8007001e002c2da80a302620d0c1fe8545022206dc19c88e8836f002c2da83fd115e06dc4708c6f03fd06de088800b0b6a0fec1e8819788b60c82098c0070b1200d405188af04a600c4088813108be1194106413182b622bc09892ef08b623840d68387039e388c70f84011c3904c63ec88af000a16c4005806711be1fbc1b983ab0365028e12981ca813b09ec278405f828e31040a24011800e017c04e80110b121bbc098834b014504c6008805f0062001c2c486f70dde04c2027c8b3100202ec462404d82e205d43fd4011800e144402f86ef013a004405a825f0a160e74286850f0b3e16c404981b3068a17940a1860f22de374a008c04f013a017c01a8031000e003c00285b1001616d42c486f70dde013400881c506960d1415982ad036e04440cb850b0b46034c0a1807d22de374c277860f0c2e10bc3d98a0305210716003805f0dde013404e85890146143404940cd819a2c94321890c814716d408881c50145013601992648023017c37b804f05fe0b64364809d16da215c3778b73000e162401a8031098216e400780050b62002c2da829b06960acc0db8111032e142c2d1848701a600440f98dd309de183c4ca83f104a2013214dc05f000e02742da8179043e08b430c812b0125094e01880070b121bdc37782530221071e2858c3a809f00c4114809d00be001c2d886f70dde094c088850f0a1a013c00382290062017c04e86f70dde094c088850b001e2da42888005019e002c3078611011a0a440e383e88523273c6eb42538b6a16940db81c58c52087c1818618836f1694098c00b0b6a065c5a284f0814706dc0d8409d800e001400780310146097c04e85b90b6a096c1838a3d0da6017c37781310a220cf41148c510016065c12941318cc6292a04ec0a30452097c05a809d18a2017c0188007001616d419f828f00660abc3778197161e04c40e2888d09a620344b281a104d700a469541c582e200d418c80f9112a220c45587fd0a0a1c3406d80f50e56071419d82f705d222b410ac6c91121071610a82091152184444240f9834203e406d83b91052205413c8275066104c642c813110c5065e095850d042e044404384610c0d04c615787fb161e21a40d0803d01f1028e114800701461434095805f006a00c400585b50222116c66484610c32303437687f7117e2b944af40cd8c922c92051c031000e003c00285b1019a04c41a3834b032e071411782290222168c28585110146292c2cc880703e507160cb813106960d1c0668031000e003c00285b10b1204442d1850b0a22028c52581f30a1e0014007834b1496201c003805f0b1216c42f486ef08ce13bc6e9842f14821c7455282210f45028e003800f000a142c28880a3149645bc0a141978b42169412941318262001c2888197000d04c60668007001e00140e281311496142c0cbc58904a504c606680050062017c00385b1032e0dd411482530a1e098c098838709b610bc97e860f0e3a07ca098c131019a071408780070452094c05182ff061a16c428785eb000a098c2d2819706ea00d4277916f103a18cc5a987d503421a8c076881484a7017c0038b450dde13c20e2c0330571065e02f80070a162d14377822909e104c637b805e81c709ac80740d188b2114c22b8196819b017c377828a818700b4770405f800e4c1c02f409d800e1a24630405f806a001c0078005001616d402f858701c6030c033806b08b204442858511013a10e42a383b5019a26fc62880a8819b001c2c38143067a0d2204ec00700be161c00280350016038c061806708b20444288850f00d604ac007809d067a0d1418292b70126098c384409d8186001c02f812b0b0e001401a800b01c6019c22c81110a22027406680310a1e01ac2d8837301a2043c0e2825f02d60ab405a8139263e04c42338b9d0e1219d426f84dd04a60684072886901b6) (ReplayFast.packedGroup 6 0xf1c025807d04b202d42d587d9089e084c912407d91b620141568b0f110a0c3c01e80e280e7001c028850d0062236c28888050a16238c28785b10b720044337859f000a16942d1835d00e6053c1568b0f11262212039c00700a2142c01888e30aca143446d835d0a22201428788eb0546004432085b1016a1abc163803d01262212018c0110b72001c028850f0b62142c337850d00620ab4049405f852a0a8c49240318062001c0288511009a143428784f50022190401a85b10bd601cc26f89ad0516082403e894708ce017c42c88ab0ffa223418d82a30d3a036c3db81d51e41017e02880e30412001c28685110a1e00c405e803d00bd038e0e78d16817b0a2c3fd80f91019027607c886880fb014400384df051600d428785b10a1a17ac4d680050a22167c2dc80110a1619bc11d85a50b46003c005862d0c662654117839f07e216640e380670a02147c1fa857109a62232039c073000e014428785b10b7200442858669001e1bbc3638d5309dd01ce00380510a1e16c428685eb0062144402680110b72142c334803509ea1694320862d128e119c0398859110622ac3fe831b04120a8c34e87b7244e0ba410a4073801e002c02885a50b3e014c2198343000e143c28685b10bd6004401a862d08ce001428885b90a1619a42d180731176200403e80e480e7082c00380510a1e143423380050b3e16c42f585a50b461c5c02fc00700a2143c4a380310a22013400885b90b62142c334850d09ea19044348951102a0c6c151869d0f6e1b2491382e91251014e00885b9000e014428785b10a1619a4372866f006a167c28680050b4a168c01885b5070e014c02f806f00e602742f5838b0142186424740a18b6217ac45788db0e2e221204ec007006200d402880110a1e16c42dc850b0cde19a437280530a1a1694156822b0362043c2f286f71bc101ce00380510b4a00c401a80110a1e16c42dc850b0cde19a4372805300be01bc4f1405f800e00c401a80510022167c28785b10b72142c33786690dca014c28685a500be17942f58b0f045a378437b810e80bf08ec00285b10b460e1c00581b300be023497c846703660e1c0398883117606243594073870e073c071405f83660e2c0c18467039e3882029c50d070e167c00285b10b4a168c288850f0016021c0b581b30b32014c0d68183039e32d2029c50d0a1e05ac0d9823b000a169400792f922d6119c12c8d3d07ea071a028c03500620014005809d00e60144029826908ca11840338387017a216c46180750fad014e028845d04d101460038b9b00e6168405086ef000e20fc03985a101421bbc00384ed00e616840508005000e0044377812d08b604c45db80350016027403785b50dee110403383d1006204cc8b58287181a0144893816900be014c21e8597034200dc5f680db0f9d017e02f801082630ecc3b89316825b01cc2d080a10dde001c1c384f080e70274037807300a200d4003812b0b0e044422b8453026200142d8845306e6115c2f484590016019c20c8415025a220c45d88bf03ff264c495412d800a002c03380bd804e1ca204ec07300a200d400380050b62002c04e812b0b0e044422c845708a6019c2f48373017a106420e8196817b16c422b85e9017a080444288e911b6173409640bd800a16c4229837308ae17a422c800b00ce105c1a680bd110622ec24f87d6817b00142d883730bd2002c0338597017a1fbc5fb40bd800a16c41b985b90b6a169c24f87e4813b001c04e80bd0b1202860398051006a00c42d8800b0222028422d845f0bd2021c09b820111090286005813101420232098c201046102f604e8073006a00c400285b1001616d4114811108ca118422e808706e60f441008130813b001c04e80bd08ba2e6a05ec09d00a200c400385b100161624377811108b6117c1c385e9066e07fc2338cc30042396204ec031000e002c05e83370b121bbc0888217013907fe01992ca817b014405e8268836f0c7c3c740bd806a16d400586030062001421f81b70dde186437b916b181a0b8c0fe828700ce081c0e2885b11861f5c45f88b50afa1d1405e83190e7e014c0ae8105028907160e78816836f002c00285b108c21194312838706e6019c0cbc1b7039e060e44188bb025a07a448a4131800a002c03388af11be1fbc3ec407380a200d40188007000a16c400585b503ca04c40e2808d00e6162430c81110dde1184232845d070e0dcc03383d1030501ce0038b9b001600c40f281c5011a04c409a8051006a16c4039845d08b6117c2f48137039e220a039c0050b62002c2da83d100e6019c2318465070e0dcc22589c680e704d40f280050b6201cc0cb83730756087492282f2838b04c40f28051006a00c4003800f000a16c4005812b0b0e04440ad845908ae114c03385e906e60714179807308ce0d0c209868109d107160028007025616c4229837308b200d400580670062056c20c84150dde060e0db8035039e060c4418cbf033638ba0dbce1b102e387465a83911175060e01a81cf14ce220c6bc819b087904c60f28031000e04c42c48111026610641b441338b6a186423281ac826307d40378035000e002c2da81ef0266161c2bf83fd20b604c427380570acd04ce0808035006204440e7885b026601ec22c88c280a308a40284131820207bc82d9051039e100c46140a3a40e))))) (q (q (q (ReplayFast.packedGroup 6 0xce63f180ab22a20d0473341a3800e068a19bc04719650cce994833307110126447893713dd00260cc80090842202c19b834f160601244e084c106720da41c0920106b10e060118e5286d33d749008f02869f0d3c4e043599e06008c702434fa21a06621a4cf2d19da067c7ab43378332108419b89c10bde44341e6433788420d220ccc009051201240cc833708420e1c1c68043069e2b241ac434f869e0d821accdd1154636821a7c3e71b5d0d261eb9232866f10842f79175070e136c1c6834903ee47a41e64199866e06621a4c5a1001210842f784610c3245d42728a3083ef14fc0884199938207dc2108f5503320e1a0fbc1f7066f0cdc19cc421070e06644e04337801210842f7833707a20f34021853f070e270428684e50692118462a4337938210841c384e109b60b7c19b42dd953e08c616882cd1f6507de210880b070e270411881998b1207da0a7ca310e0a18641a08d7c80130024210819880130b740048421029e0ce440f434982220fe42bf83cc8687092c3e5400980120a2219dccb903de348219cc38706ce0e1c19bc45b07f10cce1d48110866345ec03e432187b61802141cbf505050c562898110860b14e490140d9815e036217bc0af05ed0c0e003873685ef139406c42f187ba4982177c51706b10ba628888bc8593143c22f88bc8027221c44280128583141c27e8b2884bb0114046423d808229da117c357231908b630f8beb024d03e605783ed222203e411690a526160e8420f8110845b02bc12e83cb058102fe2138110815f08bc2e080af05923c8416480af1e2e08f405782c915d602fc116423d845a02d416480af045e170c304822d015e08f416480af159608ba11ec2370576125c92d82e90c9e08f436b902a817f02fc3bf422d859202bc547800915c22d3c78d822d1e460a242368f1c845b0b2411780af15c22a3c78d8b4f0b823c842368f151e3a2c2c11683fb1632379a175c3a313910ba62d78247092e493442f921c85b314b42e842c9815e00a4129c01d1a1502be0578253151e3452163c08f15a102be16380af04a60b2468080ad19a10b261638253045e170c53f8d40858f02bc12982c7003a2c12163c1cf04a608bc2e185c1248a45f4858426d803609b2057c1cf015e094c11785c3058e35048be8cd0858f0074129822f0b8249147a340af84a608bc2e090fd04a602bc11782c704da2c2c08285c3248a20b42368d3a858f094c11785c100463d1c9228cea858b00a47a742c393960b0c6f4801f19610b0e01280231ba90a6e0148c5e85230e8c586428780522d5a136c9ab1c51099613290ad0a724262132c5350a6e428a129c25304ca09b4122819d030d094e1328a1b04a602b405a8b4915e109b6136822f0b8206a479a426d805208bc2e0801f19e9099611785c30b82099483680291efd099611785c304ca09a65278f3884cb06741328ab5045e170c0148a8284cb067411785c304ca00a47bb80af156a3a22132c029045e170c54780091eca11b47b68289161608b47c18df907f62c6211ec5af0b5a08f42384253845e170c54e8ebb048a170475b847d199d094651d8f3a83330e1c8ba850d033108be1178291004a0942117c22f04a302fc1ec422f817e0b0c1178251017e2a74136422f84a202fc162822f00522b32117c0bf045e09d4926823904d20b2c163422f94f20b2c117425184a202fc547878a84a30b24236826504a2067412980bf228d094e0568269156a0a1a128c26505b2094414d80bf015a094c781425184a216fc05f82531eb10b6623682c884cb0b6401480bf0b5e3cfc7818acd015a09a41d7924d048e316c23782650c9a3d6c260885085b30b2405f8a8f005211b47a842c9817e0b2458582d885cb00a47a942d98ca23d4a164c0bf151e3d44014903e858f02b40578fc2852302fc6f680bf05210a1e05f82871e7d0b1605f82c380523cfa14dca7f04d10a4600e8cba84a7094c143c0bf156509b60148af284d302fc55b425384a209a412980b10b7e02fc00e826d1a0509a61348275017e439a134c2510b7e02fc129826923f2430a134c0bf04a2094c13480ad0b7e47e49108ed684d30074134426d94363542134c269017e008c65d426984d202fc5858d0308da3522134c0bf151e351a129c0bf0a45094605f8f57003a3532118c0231c9d08be79f90ff15e508b61c385ad001245d41e9820307a1041e11681071c5508b60f781f5208d08a628983c8844b0d042ca40d188aa0342111ca390a79085605887e684270e8c63340598b420162106c44f0e41033624580cc841313f43544207815a2c820eac2c918dd05a600a87ec829f18fc61a41338bb61972098c5c1098d04b611189c481f3005c56a40e58b02377a03ec5bf1b7501ce289815080a70774112826c80a3000c3bd40318006002404680870062132c8a840358a1e0442018c00919924562008c25f05e1001e2d885b9000e0044028850b0a1e1444286866f00a600c401a8b77073e3acc0a7861303fa0ab45d38b0f08ce10bc2cc8722806b00c402980110b72001c028850f0b62142c337850d000a1694288800f0d5e071c55f80930b3208ec0b5809325f2119c1fa8d3c8063014c00885b9000e014428785b10a1619a4372866f006a167c28680050b4a168c28884f5001e002c2da8031115e23ac40288db054601cc46f83f107f2) (q (ReplayFast.packedGroup 6 0x99415f800b004216d416283d1040624a42bf893b080a22f416f845d1622077449c88b90b92073c7fd440584ca0afc003857f0aae098407888d909ba28c2162c00704c203c413282bf0afe155c23a89310b72003c2d880050002236401080e502562a44496892902220d7426d900320590afe003826101e2236413280210b72003c15f82c50b022a442ab837f9dce0442162c00704c203c4499892f06fe0b121fbc1dd1172073c34b42c584ca0afc4cd82c523fa3ed2188c1dd11710afe003826101e224cc46c8265004216e400785b1001616d449d85831696277c308855707a245d44978939090a01cc49485e506f6172484742318b6217942f58613039503c6224826500420b1400385b9001e00142d8800b0b6a160c2ab831108ea000411883f707a2080c1c383a9057e28c41f984dd0d0209ec588838f01e10afe16285b904ca001c2c18557001e16c4002831108ea000411883f7001600842da83d104060e1c1d488db072230b493588e305a20afc70181ad08be0294164805d05d223ac41b87bd10090fde00385830aae11d40728b4b0256237c471835d11b50c4613280070b06155c16285b9001e121463b83a905a20c4218ac45506290fd600382650aae003c2dc848518ee0ea42248021078e01cc1fa82df04f627d40ee81d717790fd60038265001e16e42428c7707522de4253825f05c22bfa13dc00705be27d40ee8af684cb0b14003826104ca24d4168800704c2099449a80210b6a002c1e98f9f080a16345a583f711ce10a40f78e0284cb001c01085b500160f4c5a5840d004203bc2da800b07a60b14003826111b2099429b903303e207bc85384291c850996206800704c209ec499802101de0fd41328fb9099a3c02206c0210b6a002c1e982c5000e112435f82d11f3e073c202858d16960fdc2148e0303de23b495f88ae87ef09ec01080ef0b6a002c1e980070b72003c00285b10e024bb4589833d067e0ca419785190a2a1a8428e825b14960dd417081f287eb16d400583d3000e16e44e0841f077f0e240e8828196261c0213dc021001616d4991800704f6099414482ab17bd09ee01080ef058a001c130831114a614dc5d64265804203bc162800704c23ed41d4908d0a6e24d2077c5b9001e002c2da8c3d07a90086162800704c216e4007802107ea03bc0ef82650ec209ec5328fb484f716e400784870a16001c0798b4317bd099601081df01de0fd4162800704c2109c49a83a907ee04ac140827b08320992140c2c501de109c01081df07ee04ac4a6800704c224d414083fb000a16c42d181110462142c4b9835d077d0fde1fa800704c200840ef893507520a04077842107ee0ccc078819d0366229a140c02103be03bc1fa82c5000e09842dc800f0b0e0f542138935075210b421582658212080447341df800e298a077c3f5000e422c0ef8b2f0ab21032010c0070042156c0ef8421005a03ba0efc0070ab609847db828104ca24d2077c2c5000e09842108427126a0ea41c39175098203bc1558b890516247c13f91971e8903be1d381b301de2b74453402180420b1400382610b72003c0ef848707ea103420b892f126a14e41de8fb5125a2cbc039838688430b14003826114ca3e7a20bc00f0b72121c245800723b20ea2206c00704c2003c818908b050203cc7a1828b214209fc48843f583be0b140038261062229940169030862300b47cf4281858a0b447db41df800e00ba078c2c505a23eea05bc0070dcd008601082c5000e09847d9908114ca00be2c185588043001c2dc800f0b6200847fb840d0ab615642bf84ad0b3e341420b4021805e0b140038261087a156c21383f7126a02dc8ba8021075103be0d983b9114d02de05b8589018e13249418d2e818f00142d8837506ee14340a840b7858a109c21083f5018e241c05b884f02860d1c1a28309035e23340c088a6816f02dc5408824818f001c1308935000a16c4063837506ee14340ef40c78c82001c00284b1018e197c412898701da03c407792c10b12247c088831106e247d433a86990eae0a0221ec2c5000e16e400780050b6212b400084a50956097c20b83f7087a0fd220bc25f058a001c13085590b0a15fc07f844705c22184481880901ba0b4478042e188920b14168841705c111260038aa0888f097c0078005001623cc4338933191e037473d8a571e2d00be162800704c216e400785b11a0234e453282d10ab615642bf84ad1a0a201c01744278a6614e47dc442187ea0b14003825f084e108448385330a72188221ec421084e241c35f86e7121d109e1fa82c5000e09841258a6514891086162800704c224d44798539082f092c7de440d858a001c13085b9001e16c47db82d1126a09942568d131d8a097c84f824b11e50ff612f800704c20ea41fcc17311e50fde162800704c23e3c5328ff687eb0b14003826114ca3a42162c007058a40f21f9c63d18d214fc243406b802e01aa1f2c455024102fe20b80be879b07d40f88e2e8797180c0f886928793119404441f78bde0f441da841503ed0ece0038c84875f2b4c734438599c22a64419876107090eae42981da87530ea416582d1212d0ea67da82cd1fa50e8e255863909010e866ad80ed1dc50e0607c8017045d0dbe02387e3042e0e1a1b4c3a106de114c941435992124212155c4e705550d3e1bb820306e9) (ReplayFast.packedGroup 6 0x70c0a7800704c200041658581126a009473285351c210a6e08884350a22146c1c441e98b0207a20fbc007001616d42d08557264504364798861021a241a0e1c5b9001e4b9a010c00100420b2c0108075800e00be00082cd1c2a00947d840218042001c130800b0b6a24bc01783d107a601d446c81f7053607a41f581c306210a6e0178265801616d42c183d283d3001c2dc800f0aae3b9408841c3838645d400585b507a20fac22f845b03d21d4a0fbc2e907d6117c0ee87df117207a603b81c480eb16d4005802f07a60f440038261125e00846068c7f1172003c005800704c2001463e88670b72160c196855705c63b943ef82df00ea0712017c007005e003c005800704c2001430a8867125e008449a81f70a221624088826511b201ec0f487010e0e1a0419f834104f60ef44968b1108ba117c22d81b105f109ee1e68e6283d3144408880050b6216d430c8b9317521174230889103d20dcc1c38929122a330a132c589001e002c0028867125e001c100916b0c2228c4196860312721a04171878312760ac413287de83ef003c30a85b907aa07da132c89100ea07a42e58b968407001c13081ef1c1e398c5328e72804300840038261001e0014005820304f6323c132802f126909960038261125e003c0058265000a219c14d88d900f616e429083d505ba0b8448880db05920cd65328df085c3001c00785b925820f5216ec92f11b201ec0038dfd01b64b04488429b8a42003c005800704c20994002886705b2244406d82c905361a1c79e42c98002003c78382231bca100c0798f048537001c1308a6505363cc213dc20304ca008413d828105920b6400785b90a420f54243850b0002001c16582cd1fba38547d882751232218c1de840300ea245c1d487dd08be2ec2164c2810a4209940008007001e0b2c1668fdd1c2a3ec413a81ef07d2238414580f308060ea2140c0010596000400382cd1e2509ee1018265004209ec4fc8281059225a443a80750fe21be403d88e68593001c64842818406008400385b9001e00bc1ea427b84060084003827b0ab22cbc2bf828107510afe44588e48503080c13280210002001c16582cd1fba38547d881ef0806012416c88e084f7080c13280070b72003c1ea882510ea036c960891e84cb16e400789fb25aa0f52101c02102ca07de0a780070ab6098400780050016054449a886703c2052c29c853716cd052e0fb85351cd6052c7bd41f79cca052c7b841e1800e09842ad8935029e26840f080291e11078629980291e0d05460a78001000e0b2c16689a0829f001c2ad800104c20dac49a82cb16b90086003800b0b6a0f4c01085830aad03c600390771f5641448318ddb1e6d0126365827502922892010c5b500160f4c1e8800704c216c429f80210222347c0a8845d08be0e1c07885e90b32053c54981e105ba012444841e1800228dc618414f800e0984494827b160d04fe3ea8cdb19aa347466940f1800e16c40d98c650bca2ea401981af06821c1a039c599196100862da800b07a614fc1e88007001e00142d28b4d02ce00845bc81c7095230fc4df84dd0a1e04fc63c86eb02d61e240a781b30c5a45ac17c4021800e16e400785b10042129c242850f0cde19a418386ea80432d341c3800700420ea42d2800104be01cc57f8233017214b41948285054e02a42cc880681732d4448c407384be16d400583d30a7e059c003847509ba01cc1ce8143067a1c12039c28b04be001c000812910c623bc0f091b3145500865a683870b6a002c1e98001000e098400780051252323c497802104be0ff4479837b126611d426e8931051602ec094891080431694000800704c216e400785b1094e12141f989310a1e0a2c3348911128204a405c883c8003001c13085b9001e002c2da802104ca03c40f2800100e604240fb83d10c3211742c181650222155c1fa8ee516f21214253844683ef03c4039810900020994010800704c216e4007800b0b0203942ab81f7090a3b945bc84a702ce097c22382e11206202443080dd1e5607bc6f540738002099400380f103ca080c2ab802100e602fc00785b9090a1454214828080e7000400785b904ca001c07881e50406155c24280210b6a048c130800b07a202241fa807308be24a4497893302220dec5bc84a707f9080e0058d1a800303c40f282650042002c00083c704060a86616808c840700841328001078e03c4003857f0aae080c23a81e50b72003c00285b10b6a042430c845d05d222f41f98705067a0cfc150825b04b219a48f981c6854303c40078005066d00062dc8265000e15fc2ab8475001e16c4002800101e2008400585b507a204ac15f811109b60b2419a82a103660cea19bc0d302860cda19dc7eb06750a8601082c9066a0994003857f0aae16e400780f1057e0444772800b0b6a0f44095820308ea00142d885e50bd6189c0b582a10152034c0338141066f0e7419b404f809e07940dd8b9d07ef24c405d88f2866f3ab40f78dd88593008413280070afe155c23a800f01e20afc1f98bde858b16c42f281b308ce166469e42bf801616d41e88337082a0422101c57f001616d42878111040607dc19b8108840715fc287811103ca002c2da83c7059211740448619021103c61328021000e098400585b501e20afc2bf82c507a2080c28782df07ed080e078800704c2))) (q (ReplayFast.packedGroup 6 0x400382610b72003c0778a310b3e16242c18c3912660a2c1ea891105da09dc5c440ef800e0984007800b000a219c017802100022364046815b085210c4307812103be4bec3828939126a244419f8341041e15dc0758a3901b62d94288881081d7001c130891111b20c6c0178603004201bc0af873f0e9607e40c581af112100be00380eb0e0203ac0178021000e002c2c88703065a0232075c02f0042002c07585910dfe19ec04640eb805e008406ec00700161c1c4ef88f6805f00bc01080070b72003c06e80eb16262d2c2c692ed03a20cbc1c4815b0222147428a8485028503ae00380e58b1a1c0206fc70d048a08fc0f140dd800e00bc2dc832905162c4c0198284805f16240038261005e277c46c402f805e031600392c08093034c131402f83ca00840038261005e20442888049065e4cc2024c00b011a056c2c38110805f001c130891101be0c5c00081911e6e07ac11b8f15052a05d40758001001e001400585b504760914121823f1e7239e4141802f01a619d40a7866308f100be78a800f000a08ec1218e79095e034a010c00704c2003c002800b005e031496a80dd191e219c078891101b6008410088d90d1a07d40f78ddc8043001c13080dd004201245a588d88093001c13080dd018a00842c38049082a044428589310a1e16c4095800518d6002c144802f001e323c96a886701e2244406d892900020434277875101de09dc0728f2d06ba24b2086c93b0c0619d43078939041e052a078c0072582031206ec0c500920084000800700160a04165810d028209d401683a90512104c155820114a10316024802f004203142c7842504020374140810d057d03760108049018a1094100841f0386163c017800704c201d446c868d03ea07bc07840c5805e008400382610b72003c0b380c501ba121418a8151126601d4494837d1681054600380c502a20ea2086c001000e0b2c086415180560a0206ec0c5005e059c003826101ba01d401583a880eb003c002800b00ea323a06ec021005e059c062804903ee044406e81430a5a0b642da800b000e155c1da843b04c20a040a883ed0a5e07740bf81c5117105462d881450c1e1bf414282a71122179c0d0414b889a17249494145801e001401985150d4224c45258790828716e400780050b622974345803303a21a9435083751496097c085c00d03e503760038557018a00bc0b3800104c20a2c0688281126a2444499822305da1f1413b85371f1503463658149104103160248021000e16e44e083be80930314024407592660374433404980ea00840ef800704c216e40078005001604840b28c812616121c0a780490502219c46c893503c2052c0f78334809316e401081df001e01d40908c812616121c0a7858d0872183c005800504260004003826104ea01249608151122101262dc800f090e00bc010858d02ca00040038261000a16c41c48049066607440d98be3068a0a3c15280d30cde050c38e816f073a202447989031852218203ac02103be00bc00080070b72003c2d085a508b21154085807516860344407814501361d84024814e828b00140038261001e002c1408769191e24a401c87de81a300bc010845908aa115c0ef800704c216c406885e508a21664233826b0ed101d62d0802103be001c007820500ea03cc380410d828a050203ac14f0216008422a85b1000a114c1b9845903be001c130810d00ea23640f88202821b0004003826105960434496410b8b42059a017c021005e163c0b3402f805e031601080a3800e2d2a017c02f0146008408580c5004a0502062c00704c223640bf81ef03ea11647d581e9084a03bc49a81111f4e144428b80c48217028c0108001000e098470a8e01059a23640f88e0f084a10540f4811101de24d428885171c160316499846b126100be0518021000e09842dc800f000a002c0ef80c5005e219c49a88d902e215dc18d82671c1238540ae8e01176a14cc292873903e2384470781c30ec2042c14d812b1c0e10fc22c845712521d9c3ef8939072a0e4c5cb4267818a001c130802f11b200840bf81ef08b2053c0e1829a805f001c051802e828b0b340f78e14818b028c01080070402031408583a9005a0506000800716b9042e21584190535031610080210c26001c60682611272031400382610042028c1fd892d08a60a6c0e1814f0782321a062c0070be61bac49e40a38042000400382610b72003c00285b10596050405181df053624d422c845508a624a41b9892d0592042c41e814502fe30340a180c5090e2f944984145800e098400082cb014600840ef893502820a6c22c8457127211542d8800508a60dcc49682c9001e002c4338577021620f42af87df04361c3c0bb843f0b7217dc45c830902860514062804b090e24c48d28e0d091a3842086c20111b205fc08383db04f5028e16480010596001c1308021028216e4007810d1dca044420a8a9111b211640bf80a2821b050400082cb000e09842dc85b10aae07dc49a81110a22145c28e8933126224ec23582c9021620f4133810d0cde191c56b42c982ce050600082cb0042001c130800b0b6a167c2c385810b1e070c4998935021620f41648425076a080446c82dd08d624c406284bb07da050216ec3cb075d0b26003826100020b2c0108581126a070c0a782c914ca14dc55342c98042) (q (ReplayFast.packedGroup 6 0x1c2d8800b014617a409f8b4b010904fe000800702c229c2051c5990586001402f8001000e16e4007800b112e028c042816102c603d4345803314e24bb4301876b022229743508a4b04be201c477888911ea2354149890a81eb001c30f40ef8c2a0342071c001001e002c2c0858f024d02ee0f789d080bf017c161404f809e2e7447180bb11a9031646d880500721f6202fc05f0a5a2cec02f828b0d0a14b452380c503ca161c000800f000a002c04e81110a1601241528285067a058412c808514be02aa024c50b000a003c024409d8b6217ac22b845908ce166405e405f80be1a040b380c503ca16c404985eb013a036e0178467017b34ac0148cf4805f001c017860f0c620d04538409d8b62059c04985eb01de017c06281e5000a1db42cc81cb08b201fc155809d017a225442c80db0e4a174a05ec03d0342036c434409d8b6217ac40a882913a61ff42e790450722413a02fc167018a01bc2d8858702d6044427a850f0a22142c04985eb027e038c0b781cb062e017c05e87fc80bf024c0e585b10bd60004082805f013a227c42c80db02ae1cf439380f5016a02ec54b8888813b00f404e41cb92ca20320b7c5b10bd6001c0bf888d09a62b748d98d6e827f059c2c3816b0222143c0498511018a01bc2d880050eda01fc2cc813f06f205fc446820b02dd05fe2b88b2282df244c492888d041a1f7209fc50f0b62024c2f5850b0a2200042dc800f000a13bc2438115038e04fc1ce8259060e12da071c58702d6044428585110a1e059c06281e50002001c007800b010a46140b781410a9a10cc382800b001e000408e85b1012617ac00385b9000a0cf41a080ab0c1e297c02d846704b226cc5ce866f02ba1b9c0718b5301da06820b8c60f0e0105be00385b509de048c2a9415d8faa2244446815d02a105ae2c385a5083613c20b3c15f02d6161c0b3416b806616c42f580ef01d60cfc06281e50b0e0fec0008007001e4bb4538876b0852119c08884dd0aa6461403f85991abe35bc21b8d6682cf0cfc003870482cb00cc2d885eb067e001c9768a71085e119c3f58d3c82bf00cc19f80070b6205940d9415d94422bbc544415182a2001c5ed82cd1e7a03b475f41519e5634840768eac818b001c2d8815111b60314077880502ba06cc0af833f0066059653885e482bb236c2c3800f000a16c4005801302ba00f4287811108ae23a42f485cd1a55057e00381af06820d1c11582db0fb2236401c8bdb1a41057646d800f000a16c400580130bd60c3c01e8d2a81ef03ac53940d78632036c06b80f6818b00b40624151818a00b404080c501de053c2cc8a8a829f06cc10f823101cf00cc0d740c581ce0314096814f085216d4091808101de34940e58598829f14842c383fb000e154c0a083c52095050626d834c825b020c000800f025a4612062c0e7000e236c06288d701de20140a0841b085e0aac07241419e5e349406d803910ba01fc3ec40ef8b0e001c288912702220cfc20e870681d7001c0a840e7829e161c00380c501ce169420e841b08b213c45a580070b72236446d88d70fb233e40758a5b00722012073c0c50b0e001c2da81110a220504077812309b6039c2a9812d11b6201446b8571007a00e444287d9045606bc0a8c33f068a0b6a096c00701062642077c5870222142c288850f018a053c09688d912220204077412d8b72161c088850b001e050427784870a22143c2d8800518d603140008119038e05440d9815d01020c7c096415d91b6201446b85d304fe0e820a8c5b90b6205ac118866f02e623520a0c5870222142c288850f0b62001463580c5029e001c2dc82ab1696236446d88d719f2050430785e50ba5052e1a28284825b1664096814a829f0aec07380290219052e2338d54828303bc040807f100a036c42e410d800e3d041668f6881df16e400780050b6203ac2cc81b302d608c446a80d30cde05ca075cd3704ea33ba073c5870002001c00785b502460d3420d84db0556154c288828b230a020c03f88db100a235c3ec80390ae1008600385b10bca1a94382400180420a04014802100020b2c0a0402f8016115c1e440218042001c130800b005e039c07589390c1e0a82075c00704c203bc2dc810d005e1bec01080e70ed6044452e89311222236418b867500de00040078005001616d430d820f0c3210a40ef8935090e053c13a818b1122052c3ef807f0456219c2bb815f01d61cf401982ad0e2224ec5c088f2829700bc01080e701de1bf400582c681cf30b40038261005e185c497814b126615e407786fb0b72043437e8e951222180c010806f001e001400588670632039c0af873f0eee10444948519199204420a5c00704c200bc30b892f0c2224e4222870f01de1bec08689110cea180c010806f001e0014005868112760a5c6168867010e05c42be8319042e24a429585050f561ed43ba87390e2a103c0ae83bb0a4e156449a410d821a00bc003826102962d2c30788d9041e24e20a5c0ef005e1bf40868021000e09840058c2d050a023415386111122086449c410d985a03bc01786fd050a003c005800704c2001443380ef0d0624ec38692c1126619d40178603004201bc000828f05520a941538c8f00ea23cc44880f10636236430b8611125e24e422286e281e315ec0b8815f0e7a1ce4393922d04821e72077c0070c3e) (ReplayFast.packedGroup 6 0x142d8800b0072029c043859900e206b48b5878901a619ac1c182d90d160532038c007192e32e465a8cc7039a01c2053c02f000202948a8825c8073000406a80ab022a04e405b802f0b72003c00285b1007208ac053825d01e20e0c33480d3055a292a078c0070b72196c3458583146100e600080d5015604540788139027602d401785b9001e001400580870142319404981b3035a0d2c15685c703b2034c1c180d10d1637ac6f38159048a00e2055c0f10002003c00581270b220cbc0b68007001e0004078800b024e164419787070222187c2da802f07a6035409c813b016e16e400285b107be043c0ec80ab0d16297428680d304ae2c3c31988f08157000406a8139027600bc003800f01e2002c0938591065e1c1c1ef81d9021e01bc3018111000a16c496082a7054a45d406984c90a2617ac05585990c661d4c2338b97142103c600080d50276038e00380db86460b6a06ac001000a456c06a811101ae0c8c04240d78002003c0058ae281ab001400780cf0002456c00385b90b3e071c25a80d518c2035c19f8e9481af318400385b904b60cf474a40d58b7219fc52e40b781aa035c08880070e0a16e405b8a5d020a0a1205bc0b701aa035c003800b001e036c00080e3023a1c1c017816d07be03c4082c3450dd503c600385b90b62043c183866f0dcd038e00391f281af16442c180d681bf001c005800f0002036c8f9811c81b7001c55540d78002001c007800b023e049c18682da81ab001c19e86ea819b09e412188ee816f001c05b86ea817f00bc13240bd805e0e1c0bf80b919dd02de05b86590f5200cc000800f000a002c186830101aa047409285850222147435086ab073a30ac0d987d502ba1ff2051c0cd00be23fa050c2a70125027647981c911a902461a0834705b50216003808385f60b6a02fc0cd164a19144bb4053800e42d416690ec805f001c2dc802f02561154029828b01ee19d407181d102222c4c28d851316960ca43078285128e0a3c15382a500be2244455889f11521ff44428889041e05d418982e722ee2e0202fc053005e03dc0718329050a0d1400384550222144c152851b169614b402f81db009d017e029828b0b7200bc09580f701c607441948285000e16c422a81110a260a9400780050a36034c589860f054e179c3ea4053805e04ac2dc80530d1616340e84053805e04ac00385b100a6065402f859f0a3614640b8861f0bce03440d0405f87ca00ba029c053111a001c2c685610e09014e003861f0b1a014c01784550256001c0e881110a3605245e386770e0a15844554053805e115409580070b7224742c68b4b02420744472851b0d163a5441081710c3e0cfc1a086cb00a606bc45140538b6206540c582730bce3cd2026c05322d900be017805f0002003c005858d009a020419e833f06820ca41978323023a483c041851d000a16c428b83750b1a001c00780010016049c2dc8ee50aa607545a5868b02e21c0433784290dd2076c042823d11e102162d885b90cde1c745a9829d0f65020e02f802f0b1a020419f91268103001c2dc8a5b25ea3a52026c58d005e017c00385b905660134090851d01020a1474a40818b1a001c2dc85b106820ca40d8868b02e21792026c02f0b4a20ba017c083009a00bc0008007001e002c0d9814f035e024c1a0834705b6038c040813f0e0e1dac20a816d1866049a040c083005e06bc1a08007068e0b6c040408382be00ba040c0e30e0900e647788f510121f6c01c817e809b017c0178007000a002c02680330bbe055c0d78a4308a611641a3806700ff1bac478404d805e06cc00385b10126179419f8a70805f017c1c48001000e16e400785b100160b0c042828b0a5a03dc33a80e301220f54242854d0106166422c808100fe02ac08881570866013408e823d027a13d425284a70bd61bf402d86e904be1fac017828514220a3c0508b53043206843ea807501da0c4c40a88291012037c359408381220214161805f0b62020c05185eb0139028e0198157050a0c940ad409d80be003c2dc8091090a021407b80e305160b0c003809d1626044437e8b4b005e2de425284a7050a119c0b2825f0145020e02f800f0b72024424283d5010a03dc07182c3000a000400385b102c2020c03f8115050a00cc15285eb013a456c088802f094e119c16280a3900e35bc16688f28123021407b852d05160b0c02f8001001e16c404880a3230a04b40b08285006617ac06d40a380be0b0c042828b0a5a03dc04880e3000a0e2400385b9001e16c42a981d5017e10a41b98b1300661a9428a86a1017a292c12f88071112245447a409181c60e2400080070b72003c005859908b201fc0558111024e047411e8553027a10a458980330d4a14543508259001a23d40488808810b0b0c037805f0712000408285b9010a116403f80d1014606843fe888d10b20b0406b80f10d1616340ab8143024103c602f88a3112a0e2407886771156055c4ac40f19f020e5c7b340a380be0b0c042807f01a2020422c806f0712001c2d885eb027e028c0e5815702ce0bb44e98407052a30247a68f8b1e4e09bc166819b110a21640f380f1046d059e4518821007a25220abc5b9001e070c1bf40a381a233bc67480a313a504fe3528120814733a4000810502fe33ec44688d7123a218c268829f03da2aec10440858586)))) (q (q (ReplayFast.packedGroup 6 0x4428c8111001a00cc1d886b700c2177405f80b7000e16e400285b1001601cc16d8085009e0bfc17e867100c6312c478407386460032035c0110a3204440178baa80c314640888033005e0edc35c404f800e16e42d8800b05b602141a382ff05fa19c489e836700d500360058073005e0044019800d035e087c11580890016003c0008615024d00360078001001601cc09383ad001e00040058073024e049401c8011006602dc00385b9000a143c28a83d5001a0284525400d8066392428c85b10a2a143c00385b90ce2018430f802f0a320e1c28a850f0d4a00343ea804f11e501ce05b8011007200d40398001022a1614088800b005e16d4003851500ea154c1e880050a3216c41ba8033014e06bc521822b15d1029e002800f0a2a033c28c8007013a097c050c6a10c3d0276002800f019e16e42d88671073a02740308ebb03363aa204ec005001e033c2dc85b10ce20e7466f40738b06004401a803300e60a140688039000e044428a8075013a1c12039c001005e01cc196825c80e70d040088035007200bc00385b50b060ca4196811101a2146428a8075013a1c0430c85df015206b4039409d800a14642d8851506ea001c35081451f120b347a540358afe00d202dc02f1c4604d470f8e1d0802238201cc0110072145408886410066008404e805a80bf017c000409d819628f406b40938002003c649405b802200e428a81110c820014000802122b604ec071805b00bf058c30a405b802214540888001001e002c029c583024d00e601c8641002200cc05b8007001e0014525807504be014c487805b0dae3bc202dc64104be02dc487805b11fe124c36b825f000e00142d88ed91d7e0dd430688890336338a02dc0071d564aa474d4053802201d40198641001e00145258039016e00bc00385b11a86014c02d8e9d1d560dd428c8c6d0222178c05f81731d421bec29990f91d4d016e320800700ea350c00285b1048a28ac760837506ee14641eb8111017e025476240538c82001c6a1802f001616d4249897900a60914515836507ae0f4402d8ec50a6625ca02dc5210c82442c6a14053955a001c755802f001616d41e989730a663a8201cc641002202dc00380b504be008401c897911fe091c12586d7200100e60088641016a008403a80b704be00e4029849b093a125c24c8343002201d4019805b00be1ada03ac0010b72003c2438543006a121202fc0b7121e1c2c404801100b604442c18033134600bc47e89070aea16d400583d30cea05d448180e10db21bec7b583ff1ee9016e01780050b621464287838706ea2bfc85c405391de249c324891a804300cc00785150042044425e84e30d6d00e600886830515008600085150222150c25e4011816e00bc00085b90b6200e40298011064e03dc14582850cea0a9c152866b0c2a058c08884f500b6028c2858513261617ac03081550faa068407684b3121a23d42e7802080b713d42d885b90cd619d4017805f00b6142c289930b0bd601840aa81a101da12cc57f8d5880bf001c7658ebb1df63aa4166893b102222440cd874280b700042dc800f073a01d408a8487009e1434131404f809e001c02d801f059a35ca02dc02f22ea3d2c84990a91a8213340768820809f001c04e40498a3e2f6c45c4021805e2bfc47e890d11ea0a8c22189b08023014c01c80b7000e16e42d8801104be19a42c8811114ba187a008c0530b22014c027832b016e16c42dc866b0072001c088861f000e16e434581a50a1a184402480210022024a027c0b70b6216e433580530072013c2c8811101ea2974051839d14262832027c0530b22014c0008113016e16c42dc866b007200bc005811101ea1a2c52e82ab09ba185405180c70112016c02780c30f65016e184805b1905014e0008007001e002c029811f024e017617f80da809f097c0274053807216c42dc80b700ba0e0c334825f01aa15fc088805305160284024405380ba0e0c05b80390b6216e4334825f0146014c5098eba80a702dc01c805d070603542bf81110b6216e43348005069e097c051802f0002001c00585b5073a046403a8053009213742a983d10caa013c10f832d03fa392c043405384be00bc003800b1462014c046805f059a29d47a5409da0f60b3481c407587ee204202fc007216e3e24066902880bb00e406980b700720174000802f22ea16e400785b10016017c07b828b0a5a0474601813d065208a40aa810f054e17ac03081a100ea00a40a8406184be00bc8ba8889179605ca02fc0010b72003c005868b014e16e434580d1016e00e402e8001005e45d400385b1023204f42c182291d2a0cfc12c866b00be04341fc405f805e02e457f860912de295c094405d8b72003c2d88669090a034c02f80d10d1602ac000811904be00bc003800f001616d42c1822d14620f44655808d00ba07cc0d689d50c11017e2d885b90cd2097c0078485005e0004003800b0b6a03dc296811d027a160c1948553021e0f44030805d010e45ac0d6809d00be275471240d38002003c00580d301ee04740a383290295034e00385b90d1602ac0a3833d25c902ae2dc868b0002003c00580a78bf6047201cc0b7000e16e400780050b6202ac01c80a70cd2034c52582a5067e035434592e481ab15fc60940a7807208a40554039800203540558115027202dc01785b9001e) (q (ReplayFast.packedGroup 6 0x140098598804b00bc2da800f0c320cb40088529181a00340008007000a0094009c45b006d0046009802f00160034007869b000e16842da861914620cb400285b10022166422d8027003a0682008c013001a009422d803915ba06840088007009e09d45ed81c0809f001c0148bdb047100e6006800f0d36001c2d0802f0b6a1864518832d000a16c400580278182179c019810f13e6077437388f0804b00bc2d883870bd20684391802f070e00342d285a1000e130c012809b101e209c49180e112fd00960178387001a16942d080070986173404d880f102a244c070894880270034007869b00de00bc30185a50b4210fc45487d30436004c5cb80990e321dd4012845b070e119c4dc809b114500960108596802722a4006859908b622642fb802100a5003e006802f0002001c00285b10016003c00980250bd2118c22d80270402021c0b082d3142a0d1c01b4027801600bc006800f0b62004c01285e908c60ac402e8063002216942d08007110a022460380270136203c0d680ef1961009600685a1000e15843834013801e01740318011001a00bc000800500161184232845d0c56004c4708089018a2374010916d115e00940e24021800a002c1d5400f8022003401780050b62002c2da81b3001e1184232845d070e0dcc1e8801311c21f6444288db011200ec48a803880270034232802f0002002c100824f02c2021a007c1b3002200342d08007001e0014005802113be004a010c021001a16840178007026e277c0134037a2da01fa013c02f001605ea010c1b3002200342d0802f001616d4231845f07a203740274011802200340f2802f0ed6168406e401183ca00342d0802f000e00445d4810900ba018402f80630042040402d8463006e06b40cd92dd20ee0b34013405b80ba00342d0802f00d6016c32b81ac80b700342d8846500b501ae00685b10bd211942cc4037801a1684017800b0b6a118c22d81ad07a205b42b080368043004403180610041018e006802f0eb10186008805d005e07940068ba90b42001c0fa868d0c2a1c04383833f06820ca40d780d10d020ac202ec00d0b4a449c52d82b30561009e017892f00ee1f7a010c02f03ca00340088ba90d1a00ac72d401183ca003401781b3004e008402e801108c618540d681370d1a22a444e86050c1500460f2802700ba00840d9800d0b4a1684017801108be16648938a5b067e05b417c4011805e0794013805d004206cc00285b1001616d41e883730c2a004202ec021036600342d285a1000e11842328599224e00d619f8706804306cc00685a5005e00142d885b50c3218a4230846508ba18542cc8373035a449c01a8021068a0762013c1e5001a00bc2da805d00be1864230802680bf34b40148cf6804f00bc1c380bb1a4a009c65b405d83ea087201bc0370fa5016e2f2822b01cd00de017803711c222146038d570806358201bc02f00ee206c44e803703de34b2029c8010fae00dc44140118b6217a4017804f020e00444b58943113a173410882f28023013c2d885e9005e0e1c01c8053112a21641c7807b0021014e100802f070e014c43482b700f638d40ce805a80a70e3c2e6801100f621e2027c2010b6217a4017838711c223a446d88850b9a00e6250803921c2100c86a4039881610248654021805e0e1c0cb40118616396a006c04f001a16e40088a5b0071004600680110a2e044428b82ef224e03ac06b4011805e013c8ba8011001a02dc00080070b72003c00285b114b619a40109127020603f42cf8b0906ea02042f5861f14620cf41a08323047a096c05481d9014606b40c18d83039a3892010c33f01d60082027c00d0002003c00585110222162c2bf812701d6449a008c00d005e0004003800f0016004428881110b1615fc12e8991024d00d6000800f224e03fc075823c80230034000800f0016004401a851d0222058c0294035801a16e401a80398d160aa45f14035805e00040058035007205840464039865a00d600880218002001c007800b0c3e014c3824011802216e407b868b005e0004003861f0bf6264412e401194b600360088033001a00840d78007012100860068039002200cc05b802f001e00142d8800b00420e1c01a81110a1e145403a837500ba017c04680f7009e1a843528a3d1496042a02fc05d0002001c18f8991010a046404e405d8002001c089811b13fa0272027c00f002200d4088850f001a00cc47d851500ea0014010802f070e000496e80d1017a16640b381cb014a02a41768a5f0442274c1cf84a2806b00840178387001a004401985b10b3e013c47d86b90bd200d40db838b0b3205fc48c87dd11ae01dc65e8589017100d600680110066013c47d8021005e0e1c000800702c609744c880350a86034405e8bc702ce25640e5404f801a01ac008805f012602fc0028021001a00e40178001000e002c02781b7071616640d68cc5197e331c65a8cb719821a7c2998cc300e2067457c8119114d013e008803300be024c05f859f000a008400680b70002001c2dc85b1001617a437d86bb009e0b6c042834705fe0bf433880a922b6018c8f6864a809f0084006802f06820c7405481370f2500860068011000e1464088806100d6013c34f805d002200cc0068a3d00720004002915b092200841ce406b805e0004003816304ba160c4c8404f80d6) (ReplayFast.packedGroup 6 0xa460f800580160014161807324310016007800500422f12002c00b001e0124161800500e6414a002c0cd00ae441c00240218052003e128800b00a6003c79e8021059a02dc06f4021819a3cc40078f3d014e3bfa007c0cd1e6218fc00780211e59014e00580db0c7e0b0c0558067001e02cc873404997be03948ba400b8586002c915838d0092014c7958f4d1e8e01d47a585d7033e33aa03ac0091e860034061405395b2012600582c3085e01240298085017a01d40498f8b059a07040f2861f04b9024e13b82c3085e0a3203ac2c324321304004846906f201d40498f8b1e223e1c1678304817b00a4042c04900a60b0c00592190982031c51d82790cfa46cc838868f20f5014e02482c300164864270922b085e014c0428045042e02240f28029003e481467e4085801601240048053001a0b0c2348379005202140498f5b1f162824788408584ee441c60d4053801a00240698f2d24c63cc2024c2c3001648ac1c680c50092021405e804500a645bc064848b057600a41b191031eb502f604282c3243213040148bc500eb09dc88182cb00e9021616180c5243213040638085008a014c06482bb0179031e79d8f3509ee3ce2042c2c31476002490c84c1010a015c82c408584f208e490582cb1f590126005828b00922d840639215010901261d982c3245645bc0998048818f002c0048b61059602f439d8f3a817b2e7c51d40498bda45bc2a783b30c7e0b0c022921909c248ac217835518820124333821715021b4c0d98089057207ec0bc400b8016282c5ab8ad90017002c06380cb0162013405e800d019e00a406840cf805207c406740cb818e48545b0808580520212063c00b018e02f400680cb01a7036c51d40cb81963cd205ec2c320a645bc05180bc818f002c06a8eff018e003479c40c785960372005c00b16c600a460f800b81ae307406b8bc70586034c02980d7018e002c0f88045003e43c490282bb19fa032605890530a9e45bc09280c9147d002e0f88d7f003e48141a48cfd001645bc24591bb19e1031e06980b101ae3cb479a80d91e721a3c0638f3d059a1b0c33c85210982120c24589a4818f45bc24580c71e290366796863900160362069c0d701a63c4459e8f3a81a7034c8838c1681a73bfc79682cb01a6037e79c80dda2023c52069c63901a603660108f3081ab03541388fae81af035c06c80dd005241f48d9801d0a61037601480da801702c4161854d042a002c8998d5281b709e48d9812e81b345bc24582c3001600a41c6836321cd035e5d780d580520af45a440d38586108c56084e106dd03467be8f8319ee198479140cfa40a3ca46318d9c819b27840664069822a01a205bc0b1016e0b0a066c0cd14460442066c4130eb1032e78a8f390cc233a2063c24524b503161d98bb7015e036405e817c8187498c79f4031815e00c2060c219035502fe19f8224801f014400740bd894a3382033c46900cd02ee056823c817304bc79e40b78c7202ae63d807389b601ca053c53915d902961368cb9004633aa051c41b2505028690a809d803e00a4673409b88da2d82039c4e100e501ee03d8cd8813301142a48163023d025e1fd875c812748646228f6a810f28dc5b040078c6e001a02dc05b046901ee1218ab5031e08d203bc1cd00f5016e0c78186809f005402d400f8c7e013c2e08b47074a17b400784ab094a0ad41c2862b04fa49f2033c63f0be20d5c0cc81a300ce02bc03b4085a20e3c9a03fc02d00fd020600f8d0c80ff0b0c90a85f1024648ba03ec01500d501ee0c2818d195d01de971863f0a9617c407984e106b101d67888f0b24163c3a039c111074e002a038c02b1f4501be27282eb1871017e00a805e800300041c0406b800208ba033c0012391018e000917e80c30004740405f8002283a02ec0010c69016e0008ef280a70004758404f800249e2026c00123cd01260008652807300043cb40378002453a019c00121ed00be00085bc804f3124198400f86d205f2006c00d001d002e0058388804b06ec0c9402181661a52009c3450ef90046245807c800f0004003400f87461b841758c6f22e9003627084db0b8612ac1b48110801705041c340078b7e4722002cf07003a341a000c00d005e00142d8800b0b6a003c000846108ca117431483d106e60084033800700220f8c1f382e51b790046003800d0002119422e800f0c5200840e988be800f0014006800108ca002c22e800f0c5200840338625036611842dc85b10b6a001c3f2889909f2169a003c005001a0004232800b08ba003c314802100ce18940d984610b620dcc01785b507a20e1c4f888bb03fe220a000c00f001a00bc00080050b62002c2da8619002206cc10f81af068a00cc58885e508c601340068b11000e076403f4011805e16d40078619065a003400887b108be110404f81dd01be23c2008c01100ba003c52d800d0b4a449c07582af055203fc05a802f0b6a18648b5806f0026068401280070b4228c42dc868b06960d140138037003a1e6201bc00d0b42000400389bb24da47bc8cf4027800e012c0ec801d00520122012c3b915b9004e4a3800d087e22a43e9888d112222240bb821b09e6093438991b9012d004601785b5001e1864196800d0b4200444f482d90a52004c01287fd0b36116c2cb4013800200bc2da8619001a0cb40038c0d0a52))) (q (ReplayFast.packedGroup 6 0xda002c005253200b40069032800f001c0108001802e002454e82c3253200b400085a91b16006405c4009a53200b4161842324fa00d2003d299005a073c007903b00ae02e40df805d005600cc6db400380062a7400d8007000600a4440826900ee073c01d8013193e014c6e08011004201bc004800e8023062411d82c3084626d4008801e800f021c001c1cf000602e4003802b037d001e03b803b1b6e00a4009806d1d59000e03b8029000609a492c80210be2048c052400380ee00ec6db81cf06b6000c01083db00ae00e4013903a8007001c0014029800a00ec8198005005100ee0e9803d07ce06241b085ff030a0a64060803b00f100f61f381d300ee00f4010928f0ebd00f61618047084632bc0f28089011e0162001c00300fe010c01f85f107b200f475b9245199d00fe002807f18b100a654e8a37005100c60e683e3146e0f040188b60805b285c124401d86f20074017402b859a0b447cf4005805a00ac0028d25003a00fa015c02b007f2a3c01780050a8100f624a8778807334849799034806f0f8c64f4003800601f200bc003002d00ce001804c805300a47d3400980120c82014cdbf00263ad200ac0030065002e0018045006d00260138365031219241344003802a00e4074803d21ce002c025803f007a0124014800305163fc40078021001203e467f90750c5a371c0ee81cf0c3a054c86382331665000e01e803904a600fc001804f00d600fc1488040809f02b40438028801700f401f804b0052005401c85c504d2013c010800b0b6601d2027c039005219d401f803d001e094a025c03d009206a401c400b807200542678029015e11bc245800a807f00f401f80291fca28dc54e839a809300fc01c803d000601243bd87ac809300f400a80e921ce00e2014c03d183e00e200ac0390052012401c8015005600147f240158092012c00a8038809701240588005007228dc0384049807200f488a4041855630e201fc02b007100f60148039814200e2017c02f1e5500e678a8f2b146e2a745784023806a003c01181cf06f248348dc8bfb1006017c69540359a42491481a401f800a007a018c3fb00aa06f404781e5007e0b0a00dcccf003a39e200ac00500a1004e05680410272013c00d81690d8a01ec0188035007202ec08f81d5012202a43c28035027202b401c8031017600540094035806a00c400d807b0d8a05a40278139008202b401e81d50222161405d8083068202fc04680a8806b013c00a80310b3e00d4030803d806202b48cf82fb00c500c600d807b0d8a00c42a88084806301240208139015a047c0188039803601ec0b48207006a04440b181b5015100c61618031233e0b5c16a8139015a006c03d804f002a012c05a8099186e00e4088810f179e0d442db84f5038e144c14780fb055a2974176897d1196213445288231296158c17a803c8063467c15d8139015a006c03d82c3242a02640888035047608dc040401b8f860b0c0338041027202b400d804f012600c400a85a5013e4abc03284b908a609540dc808a8063010409c80ad0036047c00a80bb0026154403480928037058c02780ad012604e40208015003601cc0888031013e12e4032825508a606e401f401b8036024c2d28068807b00f48ce4069949a019c0344093815a04e400a8a6b0ef9021603383f080f705a422f86c480d30fc40344073802a4aba034c1390082005403282270d89017e00e802e80a300ac817403f808a0222017cf2f007e00bc79a8dcf1e2900fe7968f2f000a3ccc78a8ce9007e3cc400783db039e4bcc79a8027220a3ce201fc87b007e3cf2017c2c300a249f42118f310066025c6cb402380ee008c01782c2804701dc0118355010e0b0c01c805f001a0074798911d1e59017e58d80411582108c26f838702220b7c2318cc9079e01cc0344023800a34a46748d2301d2008c65b805f153a333a03bd299049101d609182c280bb0f8c02e402d805a001450b40738012108c36e808906562852031c13900822d548cf405d87c20f0a003c5f1000d00fe2d482c2806300fc1f78c4c805f2c6c14880a30221006616690c680030064211805d000200bc018858b158100be1a9801900c633fc017406f86b63232035c00506e101862ab80ad00c2154a033c353007101660eb83e700a9014e0d383990ba900d69368517040d004e16d82fb002500be211804700020ce200fd17500b2374a00dc3570071005e00b806a801f4854128801f003649f41fd8057005e003421b800e803700bc00d8243156a08d40d391a68037015c00f801b001a11fc1aa8e3b1d7e0064031809a8037006c017c057001a11fc699401fa42a0f640068355003e11b45b089b5092a00bc01a9261003a0f746cb403580723afc16685330d820252017c355199e0bc401c8c9e803f0f64017800d06aa11b45b0801f006a323493040358072015c75e402f80ae34c200fc243092a4a82006c005001a3c7c0028117001b00bc01a801f001901261aa8038806b00141aa8d2900ee329401c807a805f00140438fe9000a488a006c005003a3cca002c2c3000a13940068b1b06650036161800509ca0e2490c8b75163618f40178b130a3200d40068b8c805f18f41aa82f7005e13940378b8d26161b342404035806a1aea010cd27003a3cc2007c01d1e79002e13c823506be485a002c00516c6) (q (ReplayFast.packedGroup 2 0x260018001000a016c0c882330381001e00092130005001614380018002000e04e82531e290006000800307b100061619299005a00540008021005e001421780230262307c0188a9d1b15001694c802d00020084002809b253200b400280070002008493e8023070e00541a9800b06da0c0c05c8095003a) (ReplayFast.packedGroup 0 0x60014000800700b600240c080250471)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41512 : (runProg 6 (evenMask 217) (s41512,get4 s41512 0) p41512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 58] [63] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h68 h75 h82 h83 h85 h89 h110 h115 h118 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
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
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s41512 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4062,(R (R Z7521 u82 82) u89 89),(R u65 Z20 65)⟩,⟨(R (R Z1197 u83 83) u85 85),Z4930,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z1989,(R Z6269 u75 75),Z1989,Z1989⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R Z7069 u83 83),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z336,Z4248,(R Z7689 u89 89),Z336⟩,⟨Z1383,Z5143,Z1383,Z1383⟩,⟨Z2130,Z6574,Z2130,Z2130⟩,⟨(R u127 Z3031 127),(R Z7180 u75 75),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨(R Z614 u75 75),Z4444,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1549 96),Z5281,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2254 48),(R (R Z6782 u68 68) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R u127 Z3258 127) u128 128),(R (R Z7296 u75 75) u89 89),(R (R u127 Z3258 127) u128 128),(R (R u127 Z3258 127) u128 128)⟩⟩,⟨⟨Z894,Z4682,Z894,Z894⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R Z5979 u68 68) u83 83),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2429 112),Z6897,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3716,(R Z7386 u75 75),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4098,(R Z7550 u82 82),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u96 Z1235 96),Z4981,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2015,Z6326,Z2015,Z2015⟩,⟨(R u54 Z2853 54),(R Z7089 u82 82),(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z389,Z4288,(R Z7710 u89 89),Z389⟩,⟨(R u32 Z1431 32),Z5196,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2159,(R (R Z6720 u68 68) u89 89),Z2159,Z2159⟩,⟨Z3081,(R Z7207 u82 82),Z3081,Z3081⟩⟩,⟨⟨Z667,Z4496,Z667,Z667⟩,⟨(R u96 Z1601 96),Z5345,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2295,(R (R (R Z6807 u68 68) u83 83) u89 89),Z2295,Z2295⟩,⟨Z3399,(R (R Z7314 u75 75) u82 82),Z3399,Z3399⟩⟩,⟨⟨Z1001,Z4753,Z1001,Z1001⟩,⟨Z1845,(R Z6046 u82 82),Z1845,Z1845⟩,⟨(R u112 Z2474 112),Z6939,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3827,(R Z7413 u83 83),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4150,(R Z7589 u83 83),(R u65 Z225 65)⟩,⟨Z1313,Z5064,Z1313,Z1313⟩,⟨(R u48 Z2032 48),(R Z6390 u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2946,(R Z7120 u89 89),Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4336,Z7747,(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1476,Z5231,Z1476,Z1476⟩,⟨Z2189,(R Z6741 u68 68),Z2189,Z2189⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7238 u89 89),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z719 u110 110),Z4556,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u96 Z1645 96),Z5537,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2333,(R (R Z6836 u68 68) u89 89),Z2333,Z2333⟩,⟨Z3465,(R (R Z7344 u75 75) u89 89),Z3465,Z3465⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z4781,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6138,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2551 113),(R Z6965 u83 83),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3877,Z7445,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z293,Z4202,(R Z7612 u83 83),Z293⟩,⟨(R (R Z1358 u82 82) u89 89),Z5100,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u112 Z2073 112),(R Z6442 u83 83),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2989,Z7146,Z2989,Z2989⟩⟩,⟨⟨Z522,Z4390,Z7804,Z522⟩,⟨(R (R Z1517 u85 85) u89 89),Z5253,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2226,(R Z6762 u68 68),Z2226,Z2226⟩,⟨(R u54 Z3176 54),Z7262,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z764,Z4610,Z764,Z764⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z5757,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2351 48),(R Z6859 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3615,(R Z7363 u75 75),Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4861,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z1933,Z6210,Z1933,Z1933⟩,⟨Z2673,Z7050,Z2673,Z2673⟩,⟨Z4010,(R (R (R Z7490 u82 82) u83 83) u89 89),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4070,(R Z7528 u82 82),(R u65 Z28 65)⟩,⟨(R u32 Z1203 32),Z4935,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1993,(R Z6287 u75 75),Z1993,Z1993⟩,⟨(R (R (R (R Z2809 u51 51) u53 53) u63 63) u183 183),Z7074,(R (R (R (R Z2809 u51 51) u53 53) u63 63) u183 183),(R (R (R (R Z2809 u51 51) u53 53) u63 63) u183 183)⟩⟩,⟨⟨(R Z349 u67 67),Z4262,(R Z7696 u89 89),(R Z349 u67 67)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5150,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2135,Z6606,Z2135,Z2135⟩,⟨(R u127 Z3044 127),(R Z7185 u75 75),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z622,Z4452,Z622,Z622⟩,⟨(R u96 Z1559 96),Z5289,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2261 48),(R Z6787 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R u127 Z3262 127) u128 128),(R Z7300 u75 75),(R (R u127 Z3262 127) u128 128),(R (R u127 Z3262 127) u128 128)⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z4702,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z5998 u68 68),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u127 (R u112 Z2433 112) 127),(R Z6903 u82 82),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3735,(R Z7396 u75 75),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4110,(R Z7565 u82 82),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u96 Z1242 96),Z5003,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2019,Z6346,Z2019,Z2019⟩,⟨Z2876,(R (R Z7096 u83 83) u89 89),Z2876,Z2876⟩⟩,⟨⟨(R Z404 u68 68),Z4298,(R Z7715 u89 89),(R Z404 u68 68)⟩,⟨(R u96 Z1445 96),Z5208,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2166,(R Z6727 u68 68),Z2166,Z2166⟩,⟨Z3088,(R Z7212 u82 82),Z3088,Z3088⟩⟩,⟨⟨Z671,Z4514,Z671,Z671⟩,⟨(R u127 (R u96 Z1605 96) 127),Z5376,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨Z2305,(R (R Z6811 u68 68) u83 83),Z2305,Z2305⟩,⟨Z3436,(R (R Z7319 u75 75) u82 82),Z3436,Z3436⟩⟩,⟨⟨Z1009,Z4760,Z1009,Z1009⟩,⟨Z1852,Z6066,Z1852,Z1852⟩,⟨(R u112 Z2485 112),(R Z6949 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3832,(R Z7417 u83 83),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4164,(R Z7594 u83 83),(R u65 Z238 65)⟩,⟨Z1321,Z5068,Z1321,Z1321⟩,⟨(R u48 Z2041 48),(R Z6410 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2965,(R Z7125 u89 89),Z2965,Z2965⟩⟩,⟨⟨Z503,Z4346,Z7769,Z503⟩,⟨Z1482,Z5236,Z1482,Z1482⟩,⟨Z2202,(R (R Z6748 u68 68) u75 75),Z2202,Z2202⟩,⟨(R u127 Z3135 127),(R Z7242 u89 89),(R u127 Z3135 127),(R u127 Z3135 127)⟩⟩,⟨⟨Z724,Z4566,Z724,Z724⟩,⟨(R u96 Z1650 96),Z5603,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2337,(R Z6840 u68 68),Z2337,Z2337⟩,⟨Z3536,(R (R Z7349 u75 75) u89 89),Z3536,Z3536⟩⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z4802,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1905,Z6166,Z1905,Z1905⟩,⟨Z2645,(R Z6989 u89 89),Z2645,Z2645⟩,⟨Z3974,Z7454,Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z297,Z4214,(R Z7617 u83 83),Z297⟩,⟨Z1363,Z5107,Z1363,Z1363⟩,⟨Z2083,(R Z6506 u89 89),Z2083,Z2083⟩,⟨Z2993,Z7154,Z2993,Z2993⟩⟩,⟨⟨(R u3 Z532 3),Z4406,Z7830,(R u3 Z532 3)⟩,⟨(R u32 Z1521 32),Z5259,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2236,(R (R (R Z6766 u68 68) u75 75) u83 83),Z2236,Z2236⟩,⟨(R (R Z3206 u118 118) u128 128),Z7269,(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨(R Z773 u75 75),Z4630,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1750,Z5887,Z1750,Z1750⟩,⟨(R u48 Z2361 48),(R Z6870 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3619,(R Z7369 u75 75),Z3619,Z3619⟩⟩,⟨⟨(R u21 Z1151 21),Z4904,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1951,Z6223,Z1951,Z1951⟩,⟨(R Z2677 u115 115),(R (R Z7055 u75 75) u83 83),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z4018,(R (R Z7494 u82 82) u83 83),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4078,(R Z7535 u82 82),(R u65 Z32 65)⟩,⟨(R u32 Z1212 32),Z4945,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2002,(R Z6298 u83 83),Z2002,Z2002⟩,⟨(R u127 Z2822 127),Z7079,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z356,Z4270,(R Z7701 u89 89),Z356⟩,⟨(R u32 Z1414 32),Z5163,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2141,Z6642,Z2141,Z2141⟩,⟨Z3055,(R Z7191 u89 89),Z3055,Z3055⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4470,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1573 32),Z5303,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2275 112),(R (R Z6797 u68 68) u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3333,(R Z7305 u75 75),Z3333,Z3333⟩⟩,⟨⟨(R u3 Z953 3),Z4733,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1822,(R Z6023 u68 68),Z1822,Z1822⟩,⟨(R u127 (R u112 Z2437 112) 127),Z6914,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3758,(R Z7402 u82 82),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z4126,(R (R Z7580 u83 83) u89 89),(R u3 Z147 3)⟩,⟨Z1250,Z5016,Z1250,Z1250⟩,⟨Z2023,(R (R Z6357 u82 82) u89 89),Z2023,Z2023⟩,⟨(R Z2891 u128 128),(R Z7100 u83 83),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u65 Z450 65),Z4316,(R Z7720 u89 89),(R u65 Z450 65)⟩,⟨(R u96 Z1452 96),Z5217,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2176,(R (R Z6732 u68 68) u75 75),Z2176,Z2176⟩,⟨Z3098,(R Z7218 u83 83),Z3098,Z3098⟩⟩,⟨⟨Z692,Z4526,Z692,Z692⟩,⟨(R u32 Z1628 32),Z5444,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2311,(R (R Z6816 u68 68) u83 83),Z2311,Z2311⟩,⟨Z3452,(R (R Z7324 u75 75) u83 83),Z3452,Z3452⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4771,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R Z1866 u68 68),(R Z6106 u75 75),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u113 Z2510 113),(R Z6953 u82 82),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3861,(R Z7422 u83 83),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z263,Z4172,(R Z7601 u83 83),Z263⟩,⟨Z1330,Z5075,Z1330,Z1330⟩,⟨(R u48 Z2050 48),(R Z6418 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2973,Z7133,Z2973,Z2973⟩⟩,⟨⟨Z508,Z4358,Z7776,Z508⟩,⟨(R u21 Z1486 21),Z5241,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2206,(R (R Z6753 u68 68) u89 89),Z2206,Z2206⟩,⟨Z3151,Z7248,Z3151,Z3151⟩⟩,⟨⟨Z738,Z4578,Z738,Z738⟩,⟨(R (R u96 Z1658 96) u128 128),Z5718,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2341,(R Z6845 u68 68),Z2341,Z2341⟩,⟨Z3566,(R Z7353 u75 75),Z3566,Z3566⟩⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z4807,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1920,(R Z6178 u82 82),Z1920,Z1920⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7021,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3984,Z7459,Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4226,(R Z7622 u83 83),(R u3 Z305 3)⟩,⟨Z1372,Z5123,Z1372,Z1372⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6530 u89 89),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2997,Z7167,Z2997,Z2997⟩⟩,⟨⟨Z580,Z4424,Z580,Z580⟩,⟨(R u32 Z1531 32),Z5263,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2240 u75 75),(R (R Z6771 u68 68) u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u127 Z3249 127),Z7277,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4650,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1760,(R Z5955 u68 68),Z1760,Z1760⟩,⟨Z2401,(R Z6878 u68 68),Z2401,Z2401⟩,⟨Z3658,(R Z7376 u75 75),Z3658,Z3658⟩⟩,⟨⟨(R u21 Z1161 21),Z4912,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z6238 u75 75) u82 82),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u113 Z2724 113),(R Z7060 u75 75),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z4030,(R (R Z7499 u82 82) u83 83),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4086,(R Z7540 u82 82),(R u65 Z70 65)⟩,⟨(R u32 Z1219 32),Z4957,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2009,Z6314,Z2009,Z2009⟩,⟨(R Z2836 u115 115),(R (R Z7084 u82 82) u89 89),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z378,Z4278,(R Z7705 u89 89),Z378⟩,⟨(R u32 Z1424 32),Z5178,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2152,(R Z6714 u68 68),Z2152,Z2152⟩,⟨Z3075,(R (R Z7202 u82 82) u83 83),Z3075,Z3075⟩⟩,⟨⟨Z654,Z4482,Z654,Z654⟩,⟨(R u32 Z1578 32),Z5308,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2285 112),(R (R Z6802 u68 68) u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3392,(R (R Z7310 u75 75) u82 82),Z3392,Z3392⟩⟩,⟨⟨Z991,Z4741,Z991,Z991⟩,⟨Z1834,Z6035,Z1834,Z1834⟩,⟨(R u48 Z2459 48),(R Z6923 u75 75),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3762,(R Z7408 u82 82),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z159,Z4138,(R (R Z7585 u83 83) u89 89),Z159⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5060,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2027,(R Z6362 u82 82),Z2027,Z2027⟩,⟨(R u113 Z2927 113),(R Z7105 u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z472,Z4326,Z7734,Z472⟩,⟨Z1463,Z5223,Z1463,Z1463⟩,⟨(R Z2183 u110 110),(R (R Z6737 u68 68) u89 89),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3103 u128 128),(R Z7223 u83 83),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z702,Z4538,Z702,Z702⟩,⟨(R u32 Z1633 32),Z5464,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2315,(R (R Z6831 u68 68) u89 89),Z2315,Z2315⟩,⟨Z3460,(R (R Z7329 u75 75) u83 83),Z3460,Z3460⟩⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z4775,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R Z1870 u68 68),(R Z6118 u83 83),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2519 113),(R Z6961 u83 83),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3873,(R Z7437 u89 89),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z283,Z4190,(R Z7606 u83 83),Z283⟩,⟨(R (R Z1354 u82 82) u89 89),Z5091,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u112 Z2065 112),(R Z6433 u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2984,Z7139,Z2984,Z2984⟩⟩,⟨⟨(R u3 Z517 3),Z4378,Z7785,(R u3 Z517 3)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5245,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2214,(R Z6757 u68 68),Z2214,Z2214⟩,⟨Z3165,Z7256,Z3165,Z3165⟩⟩,⟨⟨Z746,Z4596,Z746,Z746⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5738,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2345 u110 110),(R Z6853 u68 68),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3589,(R Z7359 u75 75),Z3589,Z3589⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4817,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u54 Z1927 54),Z6193,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2665,(R Z7042 u89 89),Z2665,Z2665⟩,⟨Z3994,Z7465,Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u3 Z319 3),Z4238,(R Z7630 u83 83),(R u3 Z319 3)⟩,⟨Z1376,Z5139,Z1376,Z1376⟩,⟨Z2116,Z6557,Z2116,Z2116⟩,⟨(R (R (R (R Z3020 u51 51) u57 57) u63 63) u187 187),(R (R Z7175 u75 75) u83 83),(R (R (R (R Z3020 u51 51) u57 57) u63 63) u187 187),(R (R (R (R Z3020 u51 51) u57 57) u63 63) u187 187)⟩⟩,⟨⟨Z591,Z4434,Z591,Z591⟩,⟨(R u32 Z1535 32),Z5271,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2247 48),(R (R Z6776 u68 68) u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3253 127),Z7290,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4666,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1765,(R Z5970 u68 68),Z1765,Z1765⟩,⟨(R u48 Z2406 48),(R Z6888 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3688,(R Z7381 u75 75),Z3688,Z3688⟩⟩,⟨⟨Z1173,Z4924,Z1173,Z1173⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6254 u75 75),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u54 Z2754 54),(R Z7065 u75 75),(R u54 Z2754 54),(R u54 Z2754 54)⟩,⟨Z4050,(R (R Z7515 u82 82) u89 89),Z4050,Z4050⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4064,(R Z7522 u82 82),(R u65 Z21 65)⟩,⟨(R Z1198 u85 85),Z4932,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1990,(R Z6270 u75 75),Z1990,Z1990⟩,⟨Z2787,(R Z7071 u89 89),Z2787,Z2787⟩⟩,⟨⟨Z346,Z4254,(R Z7691 u89 89),Z346⟩,⟨Z1385,Z5144,Z1385,Z1385⟩,⟨Z2131,Z6577,Z2131,Z2131⟩,⟨(R u127 Z3032 127),(R Z7181 u75 75),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z4446,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1556 96),Z5286,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2255 48),(R Z6783 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R u127 Z3259 127) u128 128),(R Z7297 u75 75),(R (R u127 Z3259 127) u128 128),(R (R u127 Z3259 127) u128 128)⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z4686,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1796,(R (R Z5986 u68 68) u89 89),Z1796,Z1796⟩,⟨(R u127 (R u112 Z2430 112) 127),Z6898,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3719,(R Z7392 u75 75),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4100,(R Z7551 u82 82),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u96 Z1236 96),Z4985,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2016,Z6334,Z2016,Z2016⟩,⟨Z2865,(R Z7091 u82 82),Z2865,Z2865⟩⟩,⟨⟨(R Z400 u68 68),Z4290,(R Z7711 u89 89),(R Z400 u68 68)⟩,⟨(R u32 Z1432 32),Z5197,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2162,(R Z6723 u68 68),Z2162,Z2162⟩,⟨Z3082,(R Z7208 u82 82),Z3082,Z3082⟩⟩,⟨⟨Z668,Z4498,Z668,Z668⟩,⟨(R u127 (R u96 Z1602 96) 127),Z5357,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨Z2300,(R (R Z6808 u68 68) u83 83),Z2300,Z2300⟩,⟨Z3432,(R (R Z7316 u75 75) u82 82),Z3432,Z3432⟩⟩,⟨⟨Z1002,Z4754,Z1002,Z1002⟩,⟨Z1846,(R Z6050 u83 83),Z1846,Z1846⟩,⟨(R u112 Z2476 112),Z6945,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3829,(R Z7414 u83 83),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4154,(R Z7590 u83 83),(R u65 Z227 65)⟩,⟨Z1315,Z5065,Z1315,Z1315⟩,⟨(R u48 Z2035 48),(R (R Z6405 u83 83) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2958,(R Z7121 u89 89),Z2958,Z2958⟩⟩,⟨⟨Z497,Z4338,Z7751,Z497⟩,⟨(R u21 Z1477 21),Z5232,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2192,(R Z6742 u68 68),Z2192,Z2192⟩,⟨(R (R (R (R Z3131 u53 53) u57 57) u63 63) u189 189),(R Z7239 u89 89),(R (R (R (R Z3131 u53 53) u57 57) u63 63) u189 189),(R (R (R (R Z3131 u53 53) u57 57) u63 63) u189 189)⟩⟩,⟨⟨(R Z720 u110 110),Z4558,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u96 Z1646 96),Z5592,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2334,(R (R Z6837 u68 68) u89 89),Z2334,Z2334⟩,⟨Z3467,(R (R Z7345 u75 75) u89 89),Z3467,Z3467⟩⟩,⟨⟨Z1095,Z4782,Z1095,Z1095⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6142,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2556 113),(R Z6967 u83 83),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3878,Z7446,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z294,Z4206,(R Z7614 u83 83),Z294⟩,⟨(R Z1359 u82 82),Z5103,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨(R u112 Z2074 112),(R Z6446 u83 83),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2990,Z7148,Z2990,Z2990⟩⟩,⟨⟨(R u3 Z529 3),Z4394,Z7819,(R u3 Z529 3)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5254,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2227,(R Z6763 u68 68),Z2227,Z2227⟩,⟨Z3181,Z7263,Z3181,Z3181⟩⟩,⟨⟨Z765,Z4614,Z765,Z765⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5759,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2352 48),(R Z6860 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3616,(R Z7364 u75 75),Z3616,Z3616⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z4862,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u54 Z1934 54),Z6218,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2674,Z7051,Z2674,Z2674⟩,⟨Z4012,(R (R Z7491 u82 82) u83 83),Z4012,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4072,(R Z7531 u82 82),(R u65 Z29 65)⟩,⟨(R u32 Z1206 32),Z4939,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1996,(R Z6290 u75 75),Z1996,Z1996⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7075,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R Z351 u67 67),Z4264,(R Z7697 u89 89),(R Z351 u67 67)⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z5152,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨Z2136,Z6629,Z2136,Z2136⟩,⟨(R Z3049 u115 115),(R Z7186 u75 75),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z628,Z4454,Z628,Z628⟩,⟨(R u96 Z1560 96),Z5290,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2269 112),(R (R (R Z6793 u68 68) u82 82) u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7301 u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z941,Z4710,Z941,Z941⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6002 u68 68),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2434 112),(R Z6904 u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3737,(R Z7397 u75 75),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z4114,(R Z7566 u82 82),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u96 Z1244 96),Z5007,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2020,(R (R Z6349 u82 82) u83 83),Z2020,Z2020⟩,⟨Z2885,(R Z7097 u83 83),Z2885,Z2885⟩⟩,⟨⟨(R Z405 u68 68),Z4302,(R Z7716 u89 89),(R Z405 u68 68)⟩,⟨(R u96 Z1446 96),Z5211,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2170,(R Z6728 u68 68),Z2170,Z2170⟩,⟨Z3092,(R Z7214 u82 82),Z3092,Z3092⟩⟩,⟨⟨Z676,Z4516,Z676,Z676⟩,⟨(R u96 Z1606 96),Z5422,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2306,(R (R Z6812 u68 68) u83 83),Z2306,Z2306⟩,⟨Z3437,(R (R (R Z7321 u75 75) u83 83) u89 89),Z3437,Z3437⟩⟩,⟨⟨Z1014,Z4763,Z1014,Z1014⟩,⟨Z1856,Z6090,Z1856,Z1856⟩,⟨(R (R u112 (R Z2487 u110 110) 112) u128 128),(R Z6950 u82 82),(R (R u112 (R Z2487 u110 110) 112) u128 128),(R (R u112 (R Z2487 u110 110) 112) u128 128)⟩,⟨Z3858,(R Z7419 u83 83),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z247,Z4166,(R Z7597 u83 83),Z247⟩,⟨Z1327,Z5069,Z1327,Z1327⟩,⟨(R u48 Z2045 48),(R Z6413 u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7127 u89 89),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z504,Z4348,Z7770,Z504⟩,⟨(R u21 Z1483 21),Z5238,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2203,(R Z6749 u68 68),Z2203,Z2203⟩,⟨Z3141,(R Z7245 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z735,Z4568,Z735,Z735⟩,⟨(R u96 Z1652 96),Z5658,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2338,(R Z6841 u68 68),Z2338,Z2338⟩,⟨Z3540,(R (R Z7350 u75 75) u89 89),Z3540,Z3540⟩⟩,⟨⟨(R u21 Z1100 21),Z4804,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1911,(R Z6170 u75 75),Z1911,Z1911⟩,⟨Z2646,(R Z6990 u89 89),Z2646,Z2646⟩,⟨Z3976,Z7455,Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z298,Z4218,(R Z7619 u83 83),Z298⟩,⟨Z1369,Z5110,Z1369,Z1369⟩,⟨Z2084,(R Z6510 u89 89),Z2084,Z2084⟩,⟨Z2994,Z7157,Z2994,Z2994⟩⟩,⟨⟨Z565,Z4410,Z7837,Z565⟩,⟨(R u32 Z1522 32),Z5260,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2237 u75 75),(R (R (R Z6768 u68 68) u75 75) u89 89),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R (R (R Z3208 u110 110) u118 118) u128 128),Z7270,(R (R (R Z3208 u110 110) u118 118) u128 128),(R (R (R Z3208 u110 110) u118 118) u128 128)⟩⟩,⟨⟨Z774,Z4634,Z774,Z774⟩,⟨Z1752,Z5895,Z1752,Z1752⟩,⟨(R u48 Z2362 48),(R Z6871 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3620,(R Z7370 u75 75),Z3620,Z3620⟩⟩,⟨⟨(R u21 Z1152 21),Z4906,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1954,Z6226,Z1954,Z1954⟩,⟨(R Z2678 u115 115),(R (R Z7057 u75 75) u89 89),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z4022,(R (R Z7495 u82 82) u83 83),Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4080,(R Z7536 u82 82),(R (R u65 Z34 65) u67 67)⟩,⟨(R u32 Z1215 32),Z4946,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2004,(R Z6306 u89 89),Z2004,Z2004⟩,⟨Z2823,Z7080,Z2823,Z2823⟩⟩,⟨⟨Z357,Z4272,(R Z7702 u89 89),Z357⟩,⟨(R u32 Z1418 32),Z5167,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2144,Z6650,Z2144,Z2144⟩,⟨Z3056,Z7193,Z3056,Z3056⟩⟩,⟨⟨Z647,Z4474,Z647,Z647⟩,⟨(R u32 Z1574 32),Z5304,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2279 112),(R (R Z6798 u68 68) u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3335,(R Z7306 u75 75),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z4734,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1826,(R Z6026 u68 68),Z1826,Z1826⟩,⟨(R u48 Z2456 48),Z6915,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3759,(R Z7403 u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u3 Z149 3),Z4128,(R (R Z7581 u83 83) u89 89),(R u3 Z149 3)⟩,⟨Z1255,Z5057,Z1255,Z1255⟩,⟨Z2024,(R (R Z6358 u82 82) u89 89),Z2024,Z2024⟩,⟨(R (R Z2892 u118 118) u128 128),(R Z7101 u83 83),(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z455 u75 75) u89 89),Z4318,(R Z7721 u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨(R u96 Z1456 96),Z5219,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2177,(R Z6733 u68 68),Z2177,Z2177⟩,⟨(R Z3099 u128 128),(R Z7219 u83 83),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z694,Z4530,Z694,Z694⟩,⟨(R u32 Z1629 32),Z5450,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2312,(R (R Z6817 u68 68) u83 83),Z2312,Z2312⟩,⟨Z3455,(R (R Z7325 u75 75) u83 83),Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u83 83),Z4772,(R (R (R Z1038 u68 68) u82 82) u83 83),(R (R (R Z1038 u68 68) u82 82) u83 83)⟩,⟨(R Z1867 u68 68),Z6110,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2515 113),(R Z6955 u82 82),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3862,(R Z7434 u89 89),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z267,Z4174,(R Z7602 u83 83),Z267⟩,⟨Z1333,Z5076,Z1333,Z1333⟩,⟨(R u112 Z2058 112),(R Z6421 u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2978,Z7136,Z2978,Z2978⟩⟩,⟨⟨Z509,Z4362,Z7781,Z509⟩,⟨Z1489,Z5242,Z1489,Z1489⟩,⟨Z2209,(R Z6754 u68 68),Z2209,Z2209⟩,⟨Z3156,Z7251,Z3156,Z3156⟩⟩,⟨⟨Z739,Z4582,Z739,Z739⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5720,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2342 u110 110),(R Z6848 u68 68),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3572,(R Z7354 u75 75),Z3572,Z3572⟩⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z4808,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z1922,(R Z6181 u83 83),Z1922,Z1922⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7037 u75 75),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3986,Z7460,Z3986,Z3986⟩⟩⟩,⟨⟨⟨Z308,Z4230,(R Z7627 u83 83),Z308⟩,⟨Z1373,Z5127,Z1373,Z1373⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6534,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2998,Z7169,Z2998,Z2998⟩⟩,⟨⟨Z581,Z4426,Z581,Z581⟩,⟨(R u32 Z1532 32),Z5264,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2241 u75 75),(R (R Z6772 u68 68) u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u127 Z3250 127),Z7279,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4654,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1761,(R Z5958 u68 68),Z1761,Z1761⟩,⟨(R u48 Z2402 48),(R Z6882 u68 68),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3660,(R Z7377 u75 75),Z3660,Z3660⟩⟩,⟨⟨(R u21 Z1163 21),Z4916,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z1972 u110 110),(R (R Z6242 u75 75) u83 83),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u54 Z2748 54),(R Z7061 u75 75),(R u54 Z2748 54),(R u54 Z2748 54)⟩,⟨Z4034,(R (R Z7500 u82 82) u83 83),Z4034,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4090,(R Z7542 u82 82),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u32 Z1221 32),Z4971,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2010,Z6315,Z2010,Z2010⟩,⟨Z2840,(R Z7085 u82 82),Z2840,Z2840⟩⟩,⟨⟨Z379,Z4280,(R Z7706 u89 89),Z379⟩,⟨(R u32 Z1425 32),Z5183,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2155,(R (R Z6715 u68 68) u75 75),Z2155,Z2155⟩,⟨Z3077,(R (R Z7204 u82 82) u89 89),Z3077,Z3077⟩⟩,⟨⟨Z660,Z4486,Z660,Z660⟩,⟨(R u32 Z1580 32),Z5310,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2286 112),(R (R Z6803 u68 68) u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3394,(R (R Z7311 u75 75) u82 82),Z3394,Z3394⟩⟩,⟨⟨Z992,Z4742,Z992,Z992⟩,⟨Z1840,(R Z6038 u75 75),Z1840,Z1840⟩,⟨(R u48 Z2460 48),(R Z6930 u75 75),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3763,(R Z7409 u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z160,Z4142,(R (R Z7586 u83 83) u89 89),Z160⟩,⟨Z1307,Z5061,Z1307,Z1307⟩,⟨Z2028,(R Z6363 u82 82),Z2028,Z2028⟩,⟨(R u113 Z2930 113),(R Z7106 u83 83),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z475,Z4330,Z7735,Z475⟩,⟨Z1466,Z5224,Z1466,Z1466⟩,⟨(R Z2184 u110 110),(R Z6738 u68 68),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z3104 u128 128),(R Z7224 u83 83),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z703,Z4542,Z703,Z703⟩,⟨(R u32 Z1642 32),Z5476,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2318,(R (R Z6832 u68 68) u89 89),Z2318,Z2318⟩,⟨Z3462,(R (R Z7330 u75 75) u83 83),Z3462,Z3462⟩⟩,⟨⟨(R u21 Z1044 21),Z4776,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1871,(R Z6126 u89 89),Z1871,Z1871⟩,⟨(R u113 Z2520 113),(R Z6962 u83 83),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3874,(R Z7438 u89 89),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z287,Z4194,(R Z7608 u83 83),Z287⟩,⟨(R (R Z1355 u82 82) u89 89),Z5092,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2067 112),(R Z6434 u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2985,Z7141,Z2985,Z2985⟩⟩,⟨⟨Z518,Z4382,Z7791,Z518⟩,⟨(R (R Z1514 u85 85) u89 89),Z5247,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2217,(R Z6758 u68 68),Z2217,Z2217⟩,⟨(R u54 Z3166 54),Z7257,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z747,Z4598,Z747,Z747⟩,⟨Z1712,Z5743,Z1712,Z1712⟩,⟨(R Z2346 u110 110),(R Z6854 u68 68),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3591,(R Z7360 u75 75),Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4850,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u54 Z1930 54),Z6194,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2668,Z7046,Z2668,Z2668⟩,⟨Z3998,Z7466,Z3998,Z3998⟩⟩⟩,⟨⟨⟨Z320,Z4240,(R Z7631 u83 83),Z320⟩,⟨Z1377,Z5140,Z1377,Z1377⟩,⟨Z2121,Z6558,Z2121,Z2121⟩,⟨(R (R (R (R Z3021 u51 51) u57 57) u63 63) u187 187),(R (R Z7177 u75 75) u89 89),(R (R (R (R Z3021 u51 51) u57 57) u63 63) u187 187),(R (R (R (R Z3021 u51 51) u57 57) u63 63) u187 187)⟩⟩,⟨⟨Z607,Z4436,Z607,Z607⟩,⟨(R u96 Z1546 96),Z5272,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2248 48),(R (R Z6777 u68 68) u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3254 127),Z7291,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4674,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1770,(R (R Z5974 u68 68) u82 82),Z1770,Z1770⟩,⟨(R u48 Z2408 48),(R Z6890 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3707,(R Z7382 u75 75),Z3707,Z3707⟩⟩,⟨⟨Z1184,Z4926,Z1184,Z1184⟩,⟨Z1977,(R Z6258 u75 75),Z1977,Z1977⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z7066 u75 75),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,⟨Z4054,(R (R Z7516 u82 82) u89 89),Z4054,Z4054⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4066,(R Z7524 u82 82),(R u65 Z22 65)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4933,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z1991,(R Z6278 u75 75),Z1991,Z1991⟩,⟨Z2797,Z7072,Z2797,Z2797⟩⟩,⟨⟨(R Z347 u67 67),Z4258,(R Z7693 u89 89),(R Z347 u67 67)⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z5145,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨Z2133,Z6598,Z2133,Z2133⟩,⟨Z3035,(R Z7182 u75 75),Z3035,Z3035⟩⟩,⟨⟨Z618,Z4448,Z618,Z618⟩,⟨(R u96 Z1557 96),Z5287,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2259 48),(R Z6784 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R u127 Z3260 127) u128 128),(R Z7298 u75 75),(R (R u127 Z3260 127) u128 128),(R (R u127 Z3260 127) u128 128)⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z4694,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1812 u115 115),(R Z5990 u68 68),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2431 112),Z6899,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3724,(R Z7393 u75 75),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4102,(R Z7553 u82 82),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u96 Z1238 96),Z4996,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2017,Z6338,Z2017,Z2017⟩,⟨Z2872,(R Z7092 u82 82),Z2872,Z2872⟩⟩,⟨⟨(R Z401 u68 68),Z4292,(R Z7712 u89 89),(R Z401 u68 68)⟩,⟨(R u96 Z1440 96),Z5202,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2164,(R Z6724 u68 68),Z2164,Z2164⟩,⟨Z3086,(R Z7209 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z669,Z4502,Z669,Z669⟩,⟨(R u96 Z1603 96),Z5360,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2303,(R (R Z6809 u68 68) u83 83),Z2303,Z2303⟩,⟨Z3433,(R (R Z7317 u75 75) u82 82),Z3433,Z3433⟩⟩,⟨⟨Z1004,Z4757,Z1004,Z1004⟩,⟨Z1847,(R Z6058 u89 89),Z1847,Z1847⟩,⟨(R u112 Z2481 112),(R (R Z6946 u82 82) u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3830,(R Z7415 u83 83),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4158,(R Z7591 u83 83),(R u65 Z231 65)⟩,⟨Z1316,Z5066,Z1316,Z1316⟩,⟨(R u48 Z2038 48),(R (R Z6406 u83 83) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2959,(R Z7122 u89 89),Z2959,Z2959⟩⟩,⟨⟨Z498,Z4342,Z7753,Z498⟩,⟨(R u21 Z1480 21),Z5233,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2193,(R Z6745 u68 68),Z2193,Z2193⟩,⟨(R u127 Z3133 127),(R Z7240 u89 89),(R u127 Z3133 127),(R u127 Z3133 127)⟩⟩,⟨⟨(R Z721 u110 110),Z4562,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1648 96),Z5601,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2335,(R (R Z6838 u68 68) u89 89),Z2335,Z2335⟩,⟨Z3512,(R (R Z7346 u75 75) u89 89),Z3512,Z3512⟩⟩,⟨⟨(R u21 Z1096 21),Z4799,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6158,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R Z2574 u82 82) u118 118),(R Z6968 u83 83),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3879,Z7452,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z295,Z4210,(R Z7615 u83 83),Z295⟩,⟨Z1360,Z5104,Z1360,Z1360⟩,⟨(R u112 Z2076 112),(R Z6494 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2991,Z7151,Z2991,Z2991⟩⟩,⟨⟨(R u3 Z530 3),Z4398,Z7820,(R u3 Z530 3)⟩,⟨Z1519,Z5256,Z1519,Z1519⟩,⟨Z2229,(R (R Z6764 u68 68) u75 75),Z2229,Z2229⟩,⟨Z3191,Z7265,Z3191,Z3191⟩⟩,⟨⟨(R Z771 u75 75),Z4622,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z5800,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2359 48),(R Z6862 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3617,(R Z7367 u75 75),Z3617,Z3617⟩⟩,⟨⟨Z1148,Z4863,Z1148,Z1148⟩,⟨(R u54 Z1936 54),Z6221,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R Z2675 u115 115),(R Z7053 u75 75),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z4014,(R (R Z7492 u82 82) u83 83),Z4014,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4074,(R Z7532 u82 82),(R u65 Z30 65)⟩,⟨(R u32 Z1209 32),Z4940,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1999,(R Z6293 u82 82),Z1999,Z1999⟩,⟨(R u127 Z2815 127),Z7076,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z352 u67 67),Z4266,(R Z7698 u89 89),(R Z352 u67 67)⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z5158,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨Z2138,Z6637,Z2138,Z2138⟩,⟨Z3052,(R Z7188 u82 82),Z3052,Z3052⟩⟩,⟨⟨Z634,Z4458,Z634,Z634⟩,⟨(R u96 Z1561 96),Z5293,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2273 112),(R (R (R Z6795 u68 68) u82 82) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7303 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u3 Z942 3),Z4714,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1818,(R Z6005 u68 68),Z1818,Z1818⟩,⟨(R u127 (R u112 Z2435 112) 127),(R Z6906 u89 89),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3739,(R (R Z7398 u82 82) u83 83),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4122,(R (R Z7578 u83 83) u89 89),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u96 Z1245 96),Z5014,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2021,(R (R Z6350 u82 82) u83 83),Z2021,Z2021⟩,⟨(R (R Z2887 u118 118) u128 128),(R Z7098 u83 83),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z437 65),Z4306,(R Z7717 u89 89),(R u65 Z437 65)⟩,⟨(R u96 Z1450 96),Z5212,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2171,(R Z6729 u68 68),Z2171,Z2171⟩,⟨Z3093,(R (R Z7216 u83 83) u89 89),Z3093,Z3093⟩⟩,⟨⟨Z678,Z4518,Z678,Z678⟩,⟨(R u127 (R u96 Z1607 96) 127),Z5432,(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨Z2308,(R (R Z6814 u68 68) u83 83),Z2308,Z2308⟩,⟨Z3439,(R (R Z7322 u75 75) u83 83),Z3439,Z3439⟩⟩,⟨⟨Z1015,Z4769,Z1015,Z1015⟩,⟨Z1858,Z6098,Z1858,Z1858⟩,⟨(R u113 Z2507 113),(R Z6951 u82 82),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3859,(R Z7420 u83 83),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z261,Z4168,(R Z7598 u83 83),Z261⟩,⟨Z1328,Z5070,Z1328,Z1328⟩,⟨(R u48 Z2047 48),(R Z6414 u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7129,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z506,Z4350,Z7774,Z506⟩,⟨(R u21 Z1484 21),Z5239,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2204,(R (R Z6750 u68 68) u82 82),Z2204,Z2204⟩,⟨(R u127 Z3145 127),(R Z7246 u89 89),(R u127 Z3145 127),(R u127 Z3145 127)⟩⟩,⟨⟨Z736,Z4570,Z736,Z736⟩,⟨(R u96 Z1653 96),Z5666,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2339,(R Z6842 u68 68),Z2339,Z2339⟩,⟨Z3563,(R (R Z7351 u75 75) u89 89),Z3563,Z3563⟩⟩,⟨⟨(R u21 Z1101 21),Z4805,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1918,Z6174,Z1918,Z1918⟩,⟨Z2647,(R Z6991 u89 89),Z2647,Z2647⟩,⟨Z3978,Z7457,Z3978,Z3978⟩⟩⟩,⟨⟨⟨Z299,Z4222,(R Z7620 u83 83),Z299⟩,⟨Z1370,Z5116,Z1370,Z1370⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z6522 u89 89),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2995,Z7159,Z2995,Z2995⟩⟩,⟨⟨Z567,Z4414,Z7852,Z567⟩,⟨(R u32 Z1523 32),Z5261,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2238 u75 75),(R (R Z6769 u68 68) u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R (R (R Z3210 u110 110) u118 118) u128 128),Z7271,(R (R (R Z3210 u110 110) u118 118) u128 128),(R (R (R Z3210 u110 110) u118 118) u128 128)⟩⟩,⟨⟨(R Z775 u75 75),Z4638,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1754,Z5951,Z1754,Z1754⟩,⟨(R u48 Z2363 48),(R Z6872 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3654,(R Z7374 u75 75),Z3654,Z3654⟩⟩,⟨⟨(R u21 Z1159 21),Z4910,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1957,Z6230,Z1957,Z1957⟩,⟨(R u113 Z2718 113),(R Z7058 u75 75),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z4024,(R (R Z7497 u82 82) u83 83),Z4024,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4082,(R Z7537 u82 82),(R u65 Z66 65)⟩,⟨(R u32 Z1216 32),Z4955,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2006,Z6310,Z2006,Z2006⟩,⟨(R u127 Z2828 127),Z7081,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z372,Z4274,(R Z7703 u89 89),Z372⟩,⟨(R u32 Z1419 32),Z5173,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2145,Z6665,Z2145,Z2145⟩,⟨Z3060,Z7194,Z3060,Z3060⟩⟩,⟨⟨Z648,Z4476,Z648,Z648⟩,⟨(R u32 Z1575 32),Z5305,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2280 112),(R (R Z6799 u68 68) u82 82),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3337,(R (R (R Z7307 u75 75) u82 82) u83 83),Z3337,Z3337⟩⟩,⟨⟨Z989,Z4736,Z989,Z989⟩,⟨Z1827,Z6030,Z1827,Z1827⟩,⟨(R u48 Z2457 48),(R (R Z6918 u75 75) u82 82),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3760,(R Z7404 u82 82),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z4130,(R (R Z7582 u83 83) u89 89),(R u3 Z150 3)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5058,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2025,(R (R Z6359 u82 82) u89 89),Z2025,Z2025⟩,⟨(R u113 Z2921 113),(R Z7103 u83 83),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z459,Z4322,(R Z7730 u89 89),Z459⟩,⟨(R u96 Z1457 96),Z5220,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2178,(R (R Z6734 u68 68) u82 82),Z2178,Z2178⟩,⟨(R Z3100 u128 128),(R Z7220 u83 83),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z695,Z4534,Z695,Z695⟩,⟨(R u32 Z1631 32),Z5455,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2313,(R (R Z6829 u68 68) u89 89),Z2313,Z2313⟩,⟨Z3456,(R (R Z7326 u75 75) u83 83),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u83 83),Z4773,(R (R (R Z1039 u68 68) u82 82) u83 83),(R (R (R Z1039 u68 68) u82 82) u83 83)⟩,⟨(R Z1868 u68 68),Z6111,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2517 113),(R Z6956 u82 82),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3863,(R Z7435 u89 89),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4178,(R Z7603 u83 83),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1349,Z5078,Z1349,Z1349⟩,⟨(R u112 Z2061 112),(R Z6425 u83 83),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2979,Z7137,Z2979,Z2979⟩⟩,⟨⟨Z510,Z4370,Z7783,Z510⟩,⟨Z1502,Z5243,Z1502,Z1502⟩,⟨Z2211,(R Z6755 u68 68),Z2211,Z2211⟩,⟨Z3158,Z7253,Z3158,Z3158⟩⟩,⟨⟨Z740,Z4590,Z740,Z740⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5727,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2343 u110 110),(R Z6850 u68 68),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3575,(R Z7355 u75 75),Z3575,Z3575⟩⟩,⟨⟨(R u54 Z1113 54),Z4811,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1923,(R Z6182 u83 83),Z1923,Z1923⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7039 u82 82),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3988,Z7461,Z3988,Z3988⟩⟩⟩,⟨⟨⟨Z309,Z4234,(R Z7628 u83 83),Z309⟩,⟨Z1374,Z5133,Z1374,Z1374⟩,⟨Z2110,Z6541,Z2110,Z2110⟩,⟨Z2999,(R Z7173 u75 75),Z2999,Z2999⟩⟩,⟨⟨Z588,Z4430,Z588,Z588⟩,⟨(R u32 Z1533 32),Z5265,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2242,(R (R Z6773 u68 68) u75 75),Z2242,Z2242⟩,⟨(R u127 Z3251 127),Z7280,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4658,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1762,(R Z5962 u68 68),Z1762,Z1762⟩,⟨(R u48 Z2403 48),Z6886,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3680,(R Z7379 u75 75),Z3680,Z3680⟩⟩,⟨⟨(R u21 Z1164 21),Z4921,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z6243 u75 75) u83 83),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u54 Z2749 54),(R Z7062 u75 75),(R u54 Z2749 54),(R u54 Z2749 54)⟩,⟨Z4038,(R (R Z7513 u82 82) u89 89),Z4038,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z4094,(R Z7545 u82 82),(R u3 (R u1 Z90 1) 3)⟩,⟨(R u96 Z1229 96),Z4979,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2013,Z6318,Z2013,Z2013⟩,⟨(R u54 Z2841 54),(R Z7086 u82 82),(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z382,Z4282,(R Z7708 u89 89),Z382⟩,⟨(R u32 Z1426 32),Z5184,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2156,(R (R Z6717 u68 68) u82 82),Z2156,Z2156⟩,⟨Z3078,(R Z7205 u82 82),Z3078,Z3078⟩⟩,⟨⟨Z665,Z4490,Z665,Z665⟩,⟨(R u96 Z1599 96),Z5328,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2287 112),(R (R Z6804 u68 68) u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3395,(R (R Z7312 u75 75) u82 82),Z3395,Z3395⟩⟩,⟨⟨Z993,Z4743,Z993,Z993⟩,⟨Z1843,Z6042,Z1843,Z1843⟩,⟨(R u48 Z2471 48),(R Z6931 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3764,(R Z7410 u82 82),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z161,Z4146,(R (R Z7587 u83 83) u89 89),Z161⟩,⟨Z1309,Z5062,Z1309,Z1309⟩,⟨Z2029,(R Z6378 u82 82),Z2029,Z2029⟩,⟨(R u113 Z2933 113),(R Z7118 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z478,Z4332,Z7737,Z478⟩,⟨(R u21 Z1471 21),Z5227,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R Z2185 u110 110),(R Z6739 u68 68),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3105,(R Z7225 u83 83),Z3105,Z3105⟩⟩,⟨⟨Z705,Z4546,Z705,Z705⟩,⟨(R u96 Z1643 96),Z5479,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2319,(R (R Z6833 u68 68) u89 89),Z2319,Z2319⟩,⟨Z3463,(R (R Z7331 u75 75) u83 83),Z3463,Z3463⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z4779,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1873,Z6130,Z1873,Z1873⟩,⟨(R (R u113 Z2521 113) u115 115),(R Z6963 u83 83),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3875,(R Z7441 u89 89),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z288,Z4198,(R Z7610 u83 83),Z288⟩,⟨(R Z1356 u89 89),Z5093,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u112 Z2070 112),(R Z6437 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2986,Z7143,Z2986,Z2986⟩⟩,⟨⟨Z519,Z4384,Z7794,Z519⟩,⟨(R Z1515 u89 89),Z5248,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2218,(R Z6760 u68 68),Z2218,Z2218⟩,⟨(R u54 Z3167 54),Z7258,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z748,Z4602,Z748,Z748⟩,⟨Z1723,Z5744,Z1723,Z1723⟩,⟨(R u48 Z2349 48),(R Z6855 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3596,(R Z7361 u75 75),Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4852,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1931,Z6205,Z1931,Z1931⟩,⟨Z2671,Z7047,Z2671,Z2671⟩,⟨Z4002,Z7467,Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z334,Z4242,(R Z7632 u83 83),Z334⟩,⟨Z1378,Z5141,Z1378,Z1378⟩,⟨Z2122,Z6566,Z2122,Z2122⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7178 u75 75),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z4438,(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨(R u96 Z1547 96),Z5277,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2249 48),(R (R Z6778 u68 68) u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3255 127),(R (R Z7293 u75 75) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4676,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u3 Z1774 3),(R (R Z5977 u68 68) u83 83),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u48 Z2410 48),Z6891,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3708,(R Z7384 u75 75),Z3708,Z3708⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4927,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1978,(R Z6262 u75 75),Z1978,Z1978⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R Z7067 u75 75),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,⟨Z4058,(R (R Z7518 u82 82) u89 89),Z4058,Z4058⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4068,(R Z7525 u82 82),(R u65 Z23 65)⟩,⟨Z1201,Z4934,Z1201,Z1201⟩,⟨Z1992,(R Z6282 u75 75),Z1992,Z1992⟩,⟨(R (R (R (R Z2808 u51 51) u53 53) u63 63) u183 183),Z7073,(R (R (R (R Z2808 u51 51) u53 53) u63 63) u183 183),(R (R (R (R Z2808 u51 51) u53 53) u63 63) u183 183)⟩⟩,⟨⟨(R Z348 u67 67),Z4260,(R Z7694 u89 89),(R Z348 u67 67)⟩,⟨(R (R Z1408 u83 83) u89 89),Z5146,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2134,Z6602,Z2134,Z2134⟩,⟨(R u127 Z3037 127),(R Z7184 u75 75),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z621,Z4450,Z621,Z621⟩,⟨(R u96 Z1558 96),Z5288,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2260 48),(R Z6785 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R u127 Z3261 127) u128 128),(R Z7299 u75 75),(R (R u127 Z3261 127) u128 128),(R (R u127 Z3261 127) u128 128)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z4698,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z5995 u68 68),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2432 112),Z6902,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3733,(R Z7395 u75 75),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4106,(R Z7555 u82 82),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1241 96),Z5002,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2018,Z6342,Z2018,Z2018⟩,⟨Z2873,(R Z7093 u82 82),Z2873,Z2873⟩⟩,⟨⟨Z403,Z4294,(R Z7714 u89 89),Z403⟩,⟨(R u96 Z1444 96),Z5203,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2165,(R Z6725 u68 68),Z2165,Z2165⟩,⟨Z3087,(R Z7211 u82 82),Z3087,Z3087⟩⟩,⟨⟨Z670,Z4506,Z670,Z670⟩,⟨(R u96 Z1604 96),Z5368,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2304,(R (R Z6810 u68 68) u83 83),Z2304,Z2304⟩,⟨Z3434,(R (R Z7318 u75 75) u82 82),Z3434,Z3434⟩⟩,⟨⟨Z1005,Z4758,Z1005,Z1005⟩,⟨Z1850,Z6062,Z1850,Z1850⟩,⟨(R u112 Z2483 112),(R (R Z6948 u82 82) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3831,(R Z7416 u83 83),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4162,(R Z7593 u83 83),(R u65 Z233 65)⟩,⟨Z1317,Z5067,Z1317,Z1317⟩,⟨(R u48 Z2039 48),(R Z6409 u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2962,(R Z7124 u89 89),Z2962,Z2962⟩⟩,⟨⟨Z501,Z4344,Z7755,Z501⟩,⟨(R u21 Z1481 21),Z5235,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2201,(R Z6747 u68 68),Z2201,Z2201⟩,⟨(R u127 Z3134 127),(R Z7241 u89 89),(R u127 Z3134 127),(R u127 Z3134 127)⟩⟩,⟨⟨(R Z723 u110 110),Z4564,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u96 Z1649 96),Z5602,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2336,(R Z6839 u68 68),Z2336,Z2336⟩,⟨Z3515,(R (R Z7347 u75 75) u89 89),Z3515,Z3515⟩⟩,⟨⟨(R u21 Z1098 21),Z4800,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1899,Z6162,Z1899,Z1899⟩,⟨Z2628,(R Z6969 u83 83),Z2628,Z2628⟩,⟨Z3881,Z7453,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z296,Z4212,(R Z7616 u83 83),Z296⟩,⟨Z1362,Z5106,Z1362,Z1362⟩,⟨Z2079,(R Z6498 u89 89),Z2079,Z2079⟩,⟨Z2992,Z7152,Z2992,Z2992⟩⟩,⟨⟨Z531,Z4402,Z7827,Z531⟩,⟨(R u32 Z1520 32),Z5258,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2232,(R (R (R Z6765 u68 68) u75 75) u82 82),Z2232,Z2232⟩,⟨(R (R (R Z3205 u110 110) u118 118) u128 128),Z7266,(R (R (R Z3205 u110 110) u118 118) u128 128),(R (R (R Z3205 u110 110) u118 118) u128 128)⟩⟩,⟨⟨(R Z772 u75 75),Z4626,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1749,Z5883,Z1749,Z1749⟩,⟨(R u48 Z2360 48),(R Z6863 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3618,(R Z7368 u75 75),Z3618,Z3618⟩⟩,⟨⟨(R u21 Z1149 21),Z4868,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u54 Z1943 54),Z6222,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R Z2676 u115 115),(R (R Z7054 u75 75) u82 82),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z4016,(R (R Z7493 u82 82) u83 83),Z4016,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4076,(R Z7533 u82 82),(R u65 Z31 65)⟩,⟨(R u32 Z1210 32),Z4942,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2001,(R Z6294 u82 82),Z2001,Z2001⟩,⟨(R u127 Z2821 127),Z7078,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨Z353,Z4268,(R Z7699 u89 89),Z353⟩,⟨Z1413,Z5160,Z1413,Z1413⟩,⟨Z2140,Z6641,Z2140,Z2140⟩,⟨Z3054,(R Z7189 u83 83),Z3054,Z3054⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4462,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1570,Z5298,Z1570,Z1570⟩,⟨(R u112 Z2274 112),(R (R Z6796 u68 68) u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7304 u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u3 Z944 3),Z4722,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1821,(R Z6006 u68 68),Z1821,Z1821⟩,⟨(R u112 Z2436 112),Z6908,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3741,(R (R Z7400 u82 82) u89 89),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z4124,(R (R Z7579 u83 83) u89 89),(R u3 Z146 3)⟩,⟨(R u96 Z1247 96),Z5015,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2022,(R (R Z6351 u82 82) u83 83),Z2022,Z2022⟩,⟨(R (R Z2890 u118 118) u128 128),(R Z7099 u83 83),(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z441 65),Z4314,(R Z7719 u89 89),(R u65 Z441 65)⟩,⟨(R u96 Z1451 96),Z5213,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2172,(R Z6731 u68 68),Z2172,Z2172⟩,⟨Z3094,(R Z7217 u83 83),Z3094,Z3094⟩⟩,⟨⟨Z680,Z4522,Z680,Z680⟩,⟨(R u127 (R u96 Z1608 96) 127),Z5433,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨Z2310,(R (R Z6815 u68 68) u83 83),Z2310,Z2310⟩,⟨Z3451,(R (R Z7323 u75 75) u83 83),Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u83 83),Z4770,(R (R (R Z1036 u68 68) u82 82) u83 83),(R (R (R Z1036 u68 68) u82 82) u83 83)⟩,⟨Z1865,Z6102,Z1865,Z1865⟩,⟨(R u113 Z2508 113),(R Z6952 u82 82),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3860,(R Z7421 u83 83),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z262,Z4170,(R Z7599 u83 83),Z262⟩,⟨Z1329,Z5071,Z1329,Z1329⟩,⟨(R u48 Z2048 48),(R Z6415 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7130,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z507,Z4354,Z7775,Z507⟩,⟨Z1485,Z5240,Z1485,Z1485⟩,⟨Z2205,(R (R Z6751 u68 68) u83 83),Z2205,Z2205⟩,⟨(R u127 Z3147 127),(R Z7247 u89 89),(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨Z737,Z4574,Z737,Z737⟩,⟨(R u96 Z1655 96),Z5712,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2340,(R Z6844 u68 68),Z2340,Z2340⟩,⟨Z3564,(R (R Z7352 u75 75) u89 89),Z3564,Z3564⟩⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z4806,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨Z1919,(R Z6177 u82 82),Z1919,Z1919⟩,⟨Z2648,Z7006,Z2648,Z2648⟩,⟨Z3982,Z7458,Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z300,Z4224,(R Z7621 u83 83),Z300⟩,⟨Z1371,Z5122,Z1371,Z1371⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6526 u89 89),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2996,Z7160,Z2996,Z2996⟩⟩,⟨⟨Z579,Z4422,Z579,Z579⟩,⟨(R u32 Z1530 32),Z5262,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2239 u75 75),(R (R Z6770 u68 68) u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u127 Z3248 127),Z7275,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z777,Z4642,Z777,Z777⟩,⟨Z1759,(R Z5954 u68 68),Z1759,Z1759⟩,⟨(R u48 Z2364 48),(R Z6873 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3656,(R Z7375 u75 75),Z3656,Z3656⟩⟩,⟨⟨(R u21 Z1160 21),Z4911,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1963,(R Z6234 u75 75),Z1963,Z1963⟩,⟨(R u113 Z2719 113),(R Z7059 u75 75),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z4026,(R (R Z7498 u82 82) u83 83),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4084,(R Z7539 u82 82),(R u65 Z68 65)⟩,⟨(R u32 Z1218 32),Z4956,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2007,Z6313,Z2007,Z2007⟩,⟨(R u127 Z2833 127),(R (R Z7082 u82 82) u83 83),(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨Z377,Z4276,(R Z7704 u89 89),Z377⟩,⟨(R u32 Z1420 32),Z5176,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2146,(R Z6713 u68 68),Z2146,Z2146⟩,⟨Z3061,Z7199,Z3061,Z3061⟩⟩,⟨⟨Z651,Z4478,Z651,Z651⟩,⟨(R u32 Z1577 32),Z5307,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2281 112),(R (R Z6800 u68 68) u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3339,(R (R (R Z7309 u75 75) u82 82) u89 89),Z3339,Z3339⟩⟩,⟨⟨Z990,Z4737,Z990,Z990⟩,⟨Z1828,Z6034,Z1828,Z1828⟩,⟨(R u48 Z2458 48),(R (R Z6919 u75 75) u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3761,(R Z7407 u82 82),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z158,Z4134,(R (R Z7584 u83 83) u89 89),Z158⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5059,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2026,(R Z6361 u82 82),Z2026,Z2026⟩,⟨(R u113 Z2924 113),(R Z7104 u83 83),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z471,Z4324,(R Z7731 u89 89),Z471⟩,⟨(R u96 Z1458 96),Z5222,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2182,(R (R Z6735 u68 68) u83 83),Z2182,Z2182⟩,⟨(R Z3101 u128 128),(R Z7221 u83 83),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z697,Z4536,Z697,Z697⟩,⟨(R u32 Z1632 32),Z5459,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2314,(R (R Z6830 u68 68) u89 89),Z2314,Z2314⟩,⟨Z3458,(R (R Z7328 u75 75) u83 83),Z3458,Z3458⟩⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z4774,(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨(R Z1869 u68 68),(R Z6114 u82 82),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2518 113),(R (R Z6960 u83 83) u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3864,(R Z7436 u89 89),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4182,(R Z7605 u83 83),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1352,Z5083,Z1352,Z1352⟩,⟨(R u112 Z2064 112),(R Z6426 u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2983,Z7138,Z2983,Z2983⟩⟩,⟨⟨Z511,Z4374,Z7784,Z511⟩,⟨Z1508,Z5244,Z1508,Z1508⟩,⟨Z2212,(R Z6756 u68 68),Z2212,Z2212⟩,⟨(R u54 Z3163 54),Z7254,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z745,Z4594,Z745,Z745⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5733,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2344 u110 110),(R Z6852 u68 68),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3579,(R Z7356 u75 75),Z3579,Z3579⟩⟩,⟨⟨(R u54 Z1114 54),Z4814,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1924,(R Z6190 u89 89),Z1924,Z1924⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7040 u83 83),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3990,Z7462,Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z310,Z4236,(R Z7629 u83 83),Z310⟩,⟨Z1375,Z5138,Z1375,Z1375⟩,⟨Z2115,Z6542,Z2115,Z2115⟩,⟨Z3009,(R (R Z7174 u75 75) u82 82),Z3009,Z3009⟩⟩,⟨⟨Z590,Z4432,Z590,Z590⟩,⟨(R u32 Z1534 32),Z5266,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2243 48),(R (R Z6775 u68 68) u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3252 127),Z7288,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4662,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1763,(R (R Z5966 u68 68) u75 75),Z1763,Z1763⟩,⟨(R u48 Z2405 48),(R Z6887 u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3684,(R Z7380 u75 75),Z3684,Z3684⟩⟩,⟨⟨Z1167,Z4923,Z1167,Z1167⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z6250 u75 75) u89 89),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u54 Z2750 54),(R Z7064 u75 75),(R u54 Z2750 54),(R u54 Z2750 54)⟩,⟨Z4042,(R (R Z7514 u82 82) u89 89),Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4096,(R Z7549 u82 82),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u96 Z1232 96),Z4980,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2014,Z6322,Z2014,Z2014⟩,⟨(R u54 Z2852 54),(R Z7087 u82 82),(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨Z383,Z4286,(R Z7709 u89 89),Z383⟩,⟨(R u32 Z1430 32),Z5185,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2158,(R (R Z6718 u68 68) u83 83),Z2158,Z2158⟩,⟨Z3080,(R Z7206 u82 82),Z3080,Z3080⟩⟩,⟨⟨Z666,Z4494,Z666,Z666⟩,⟨(R u96 Z1600 96),Z5340,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2292,(R (R Z6805 u68 68) u82 82),Z2292,Z2292⟩,⟨Z3397,(R (R Z7313 u75 75) u82 82),Z3397,Z3397⟩⟩,⟨⟨Z999,Z4751,Z999,Z999⟩,⟨Z1844,(R Z6045 u82 82),Z1844,Z1844⟩,⟨(R u112 Z2473 112),(R Z6935 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3826,(R (R Z7412 u83 83) u89 89),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4148,(R Z7588 u83 83),(R u65 Z221 65)⟩,⟨Z1312,Z5063,Z1312,Z1312⟩,⟨Z2030,(R Z6386 u82 82),Z2030,Z2030⟩,⟨(R u113 Z2936 113),(R Z7119 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4334,Z7741,(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u21 Z1475 21),Z5230,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R Z2188 u110 110),(R Z6740 u68 68),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3115,(R Z7226 u83 83),Z3115,Z3115⟩⟩,⟨⟨Z714,Z4554,Z714,Z714⟩,⟨(R u96 Z1644 96),Z5524,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2332,(R (R Z6835 u68 68) u89 89),Z2332,Z2332⟩,⟨Z3464,(R (R Z7343 u75 75) u89 89),Z3464,Z3464⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z4780,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6134,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2550 113),(R Z6964 u83 83),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3876,(R Z7442 u89 89),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z289,Z4200,(R Z7611 u83 83),Z289⟩,⟨(R (R Z1357 u82 82) u89 89),Z5097,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u112 Z2071 112),(R Z6438 u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2988,Z7145,Z2988,Z2988⟩⟩,⟨⟨(R u3 Z520 3),Z4386,Z7795,(R u3 Z520 3)⟩,⟨(R Z1516 u85 85),Z5250,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2223,(R Z6761 u68 68),Z2223,Z2223⟩,⟨(R u54 Z3175 54),Z7259,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z749,Z4606,Z749,Z749⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5745,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2350 48),(R Z6857 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3614,(R Z7362 u75 75),Z3614,Z3614⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4854,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u54 Z1932 54),Z6206,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2672,Z7049,Z2672,Z2672⟩,⟨Z4006,Z7473,Z4006,Z4006⟩⟩⟩,⟨⟨⟨Z335,Z4246,(R Z7688 u89 89),Z335⟩,⟨Z1380,Z5142,Z1380,Z1380⟩,⟨Z2125,Z6571,Z2125,Z2125⟩,⟨(R (R (R (R Z3025 u51 51) u57 57) u63 63) u187 187),(R Z7179 u75 75),(R (R (R (R Z3025 u51 51) u57 57) u63 63) u187 187),(R (R (R (R Z3025 u51 51) u57 57) u63 63) u187 187)⟩⟩,⟨⟨(R (R Z613 u68 68) u75 75),Z4442,(R (R Z613 u68 68) u75 75),(R (R Z613 u68 68) u75 75)⟩,⟨(R u96 Z1548 96),Z5280,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2253 48),(R (R Z6780 u68 68) u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3256 127),(R (R Z7294 u75 75) u83 83),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4678,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u3 Z1783 3),(R (R Z5978 u68 68) u83 83),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2428 112),Z6895,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3710,(R Z7385 u75 75),Z3710,Z3710⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4929,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z1980,(R Z6266 u75 75),Z1980,Z1980⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R Z7068 u82 82),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,⟨Z4060,(R (R Z7520 u82 82) u89 89),Z4060,Z4060⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41512 ok41512)
