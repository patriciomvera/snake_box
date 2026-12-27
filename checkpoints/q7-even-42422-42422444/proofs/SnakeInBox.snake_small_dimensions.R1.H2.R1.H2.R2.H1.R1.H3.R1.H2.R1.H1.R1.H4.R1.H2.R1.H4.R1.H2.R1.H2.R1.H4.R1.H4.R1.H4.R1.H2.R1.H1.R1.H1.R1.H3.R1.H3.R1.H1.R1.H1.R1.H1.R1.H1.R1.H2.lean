import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s14631 : Store4 := (node (node (node (node (node (node (lf 1335429) (lf 84665751093274) (lf 1335429) (lf 1335429)) (lf 1728707) (lf 69827243499579) (lf 927841589735833654)) (node (node (lf 10330573028833030774792) (lf 108856349114406) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 13893197967) (lf 3309867) (lf 127550328455201)) (node (node (lf 12617908397) (lf 945864778902454322) (lf 12617908397) (lf 12617908397)) (lf 50033349713947) (lf 3187075) (lf 107756703268872)) (node (lf 12416639129) (lf 7181262891) (lf 783718705078321192) (lf 78067876003854))) (node (node (node (lf 24740957921293) (lf 891797393312727066) (lf 24740957921293) (lf 24740957921293)) (lf 117661570228418) (lf 139105000128700) (lf 918844286085726280)) (node (node (lf 85837127663781805736280076) (lf 945863679390810150) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 50033618231379) (lf 3260741) (lf 945832893064773640)) (node (node (lf 3288719405) (lf 1126035154961088562) (lf 3288719405) (lf 3288719405)) (lf 6241869901) (lf 878288798419763216) (lf 137447141163016)) (node (lf 1548349) (lf 13577380161132323012656) (lf 1080956280485314600) (lf 1098956382188912654))) (node (node (node (lf 43433863667727) (lf 9076743924857162055706) (lf 43433863667727) (lf 43433863667727)) (lf 1663051) (lf 1056881) (lf 1144026466477916236)) (node (node (lf 10671579279) (lf 1126027458379579430) (lf 10671579279) (lf 10671579279)) (lf 134704470319301) (lf 3391829) (lf 882786895388639240)) (node (node (lf 16174686353) (lf 130855172161606) (lf 16174686353) (lf 16174686353)) (lf 2089119) (lf 1144003925751349272) (lf 1107996566926999560)) (node (lf 16980091053) (lf 66528305913909) (lf 981879287706239020) (lf 8781541969884674048014))) (node (node (node (lf 99516339658901) (lf 130849266024484) (lf 99516339658901) (lf 99516339658901)) (lf 112713566560397) (lf 3359007) (lf 1144034163059310682)) (node (node (lf 57727112241189) (lf 13288128554) (lf 57727112241189) (lf 57727112241189)) (lf 1761491) (lf 3195235) (lf 107756703219720)) (node (lf 134153036562613) (lf 16443547845) (lf 810737553727979550) (lf 882782497342275596)) (node (lf 17114325175) (lf 1684415537923154006) (lf 837768497676632116) (lf 882786895388770324)))) (node (node (node (node (lf 13221601413) (lf 1071941381091803162) (lf 13221601413) (lf 13221601413)) (lf 178126521434181) (lf 139105067032763) (lf 1144014371850010678)) (node (node (lf 32437673631771) (lf 130849266024486) (lf 32437673631771) (lf 32437673631771)) (lf 131405532684431) (lf 3326259) (lf 108856349179937)) (node (node (lf 26941189349415) (lf 1107994367903711282) (lf 26941189349415) (lf 26941189349415)) (lf 12765696388745191309338) (lf 3391869) (lf 127550328487944)) (node (lf 16711622825) (lf 1957999) (lf 878301994170105896) (lf 1044913185855143950))) (node (node (node (lf 112710479126669) (lf 1071941381091901466) (lf 112710479126669) (lf 112710479126669)) (lf 40136939708425) (lf 14093889002893577470062) (lf 954873085252239432)) (node (node (lf 103914386186381) (lf 1098986069003108390) (lf 103914386186381) (lf 103914386186381)) (lf 133605361377491) (lf 3244363) (lf 1125976880843948040)) (node (node (lf 7583703085) (lf 8560199085085080240196) (lf 7583703085) (lf 7583703085)) (lf 8389369933) (lf 819744752043212816) (lf 1107993268392067080)) (node (lf 8389107771) (lf 16175186096) (lf 783720904101576748) (lf 945833992576647182))) (node (node (node (lf 113261375783055) (lf 9224480007033692536858) (lf 113261375783055) (lf 113261375783055)) (lf 1486246157188972619) (lf 3482023) (lf 1135020366734786638)) (node (node (lf 270361) (lf 16778215462) (lf 270361) (lf 270361)) (lf 134154714497220) (lf 3391835) (lf 1044916484389896200)) (node (node (lf 168229171789875) (lf 8781596046065551425610) (lf 168229171789875) (lf 168229171789875)) (lf 12987084339227268874272) (lf 837759151358033948) (lf 1108000964973576200)) (node (lf 4228341791) (lf 139104933028069) (lf 1144021519279570988) (lf 8781559984283183562766))) (node (node (node (lf 954862087250813060) (lf 891820483057057828) (lf 954862087250813060) (lf 954862087250813060)) (lf 13758922892) (lf 3490079) (lf 1144052854756982908)) (node (node (lf 57727112224777) (lf 1098989367538040874) (lf 57727112224777) (lf 57727112224777)) (lf 1761479) (lf 3342691) (lf 294920)) (node (lf 31339772796967) (lf 136905372803301) (lf 878304192522305566) (lf 108861046964236)) (node (lf 401441) (lf 1144050111280234678) (lf 918841538447507508) (lf 882786895388786708)))) (node (node (node (node (lf 581641) (lf 882790193923702810) (lf 581641) (lf 581641)) (lf 8412634141899923931268) (lf 9372081034554964132026) (lf 954865386523361338)) (node (node (lf 1270064576834289691) (lf 107756703334438) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 5436465225) (lf 3506491) (lf 891820487016497220)) (node (node (lf 61026049777679) (lf 1098989367538040882) (lf 61026049777679) (lf 61026049777679)) (lf 16846119115) (lf 3359103) (lf 137447141097480)) (node (lf 67623924949035) (lf 69826438094895) (lf 900827139132686376) (lf 78068144455694))) (node (node (node (lf 918828891648401540) (lf 7748515301152875118618) (lf 918828891648401540) (lf 918828891648401540)) (lf 48933166948361) (lf 14093889002893308969022) (lf 1080973872671359048)) (node (node (lf 1302559) (lf 1071967769371164710) (lf 1302559) (lf 1302559)) (lf 1089990970954113218) (lf 3457357) (lf 1044913185854963720)) (node (node (lf 11879702697) (lf 8781695121958818873412) (lf 11879702697) (lf 11879702697)) (lf 1794255) (lf 927831143100301328) (lf 1044943972181000200)) (node (lf 8389107741) (lf 16846332147) (lf 900814494413422636) (lf 1125977980355821582))) (node (node (node (lf 9731948684) (lf 311332) (lf 9731948684) (lf 9731948684)) (lf 1053962173398212802) (lf 3457297) (lf 1117009266760155220)) (node (node (lf 160532187643941) (lf 111055640870954) (lf 160532187643941) (lf 160532187643941)) (lf 1761367) (lf 3375457) (lf 1125981278890524680)) (node (node (lf 33538661834789) (lf 135253487173706) (lf 33538661834789) (lf 33538661834789)) (lf 1990891) (lf 963859940924637212) (lf 1126030756914511880)) (node (lf 4228243487) (lf 9298276040563618513108) (lf 900827139535339566) (lf 130851414065166))) (node (node (node (lf 14429905049) (lf 1044943972181000228) (lf 14429905049) (lf 14429905049)) (lf 43435743043599) (lf 3227941) (lf 2416189448)) (node (node (lf 15570763945) (lf 15972810794) (lf 15570763945) (lf 15570763945)) (lf 5973401673) (lf 3482023) (lf 2818883592)) (node (lf 16577454263) (lf 1117024664621449384) (lf 954852741804097566) (lf 693632410490978318)) (node (lf 1564849) (lf 1121531563521933496) (lf 963869287243235380) (lf 1125981278890672148)))) (node (node (node (node (lf 4899282953) (lf 10335109146) (lf 4899282953) (lf 4899282953)) (lf 47834058006599) (lf 14020102025499227422780) (lf 1080966176089964602)) (node (node (lf 119859250954395) (lf 409638) (lf 119859250954395) (lf 119859250954395)) (lf 5436448785) (lf 3506497) (lf 76969169485832)) (node (node (lf 130854635831471) (lf 1126015363751493682) (lf 130854635831471) (lf 130854635831471)) (lf 138003407855771) (lf 3473791) (lf 115454224252936)) (node (lf 104466222637210) (lf 1144046262788374702) (lf 954855490918711336) (lf 945833992576614414))) (node (node (node (lf 43432789811215) (lf 9076689881661633511450) (lf 43432789811215) (lf 43432789811215)) (lf 13490503876) (lf 17114783983) (lf 963882481382768716)) (node (node (lf 1288063580436160526) (lf 1098993765584617510) (lf 1288063580436160526) (lf 1288063580436160526)) (lf 46734814781461) (lf 3227987) (lf 81366276538376)) (node (node (lf 11879686289) (lf 9224281872839343685702) (lf 11879686289) (lf 11879686289)) (lf 2089175) (lf 878301993096364056) (lf 1044946171204288520)) (node (lf 16980091067) (lf 16846315731) (lf 927836092177694764) (lf 1071934784022134798))) (node (node (node (lf 29139004497941) (lf 3355787300) (lf 29139004497941) (lf 29139004497941)) (lf 42336231399437) (lf 3277083) (lf 1117010366271782998)) (node (node (lf 3691372583) (lf 134148203626538) (lf 3691372583) (lf 3691372583)) (lf 1540295949653041234) (lf 3490145) (lf 10334978056)) (node (node (lf 64324987297813) (lf 9224480037820018114642) (lf 64324987297813) (lf 64324987297813)) (lf 1990819) (lf 1144003926019784732) (lf 78074720927756)) (node (lf 12819325103) (lf 69827109511255) (lf 981880387217866798) (lf 9224443971639603740686))) (node (node (node (lf 14362787992) (lf 1071984262045827108) (lf 14362787992) (lf 14362787992)) (lf 12322920481182758518798) (lf 3211559) (lf 81366410862612)) (node (node (lf 1342130966965370923) (lf 909834881834975282) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 8120901705) (lf 3211639) (lf 311304)) (node (lf 8120639541) (lf 7449960523) (lf 1116982328389730334) (lf 7748326143371455447054)) (node (lf 104466222612656) (lf 2056315) (lf 1135006073083625524) (lf 1044916484390141972))))) (node (node (node (node (node (lf 1597573) (lf 909811792090546202) (lf 1597573) (lf 1597573)) (lf 1613893) (lf 13946297033705294348346) (lf 963870386754863158)) (node (node (lf 12416393365) (lf 115454224187430) (lf 12416393365) (lf 12416393365)) (lf 131405532717199) (lf 3326251) (lf 311329)) (node (node (lf 11812577420) (lf 1044943972181000242) (lf 11812577420) (lf 11812577420)) (lf 67626072694811) (lf 3219847) (lf 108856349114376)) (node (lf 16711622839) (lf 16846282987) (lf 810740302842593320) (lf 78068144439310))) (node (node (node (lf 42334217707533) (lf 909811792090644506) (lf 42334217707533) (lf 42334217707533)) (lf 1646665) (lf 16980590780) (lf 918844288233209928)) (node (node (lf 85837127663781805736230924) (lf 1044942872669356070) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 185823237144659) (lf 3293509) (lf 1044912086343319560)) (node (node (lf 3288719401) (lf 8560181070686570725444) (lf 3288719401) (lf 3288719401)) (lf 6241820749) (lf 756694357259911184) (lf 891820483057057800)) (node (lf 4094124085) (lf 111225898279995991730552880) (lf 1116985077504344104) (lf 78068681359374))) (node (node (node (lf 113811198713999) (lf 137449289236506) (lf 113811198713999) (lf 113811198713999)) (lf 50033081294923) (lf 3252619) (lf 963883580894396494)) (node (node (lf 1302671) (lf 15972810790) (lf 1302671) (lf 1302671)) (lf 117112149942421) (lf 3359063) (lf 891794094777597960)) (node (node (lf 8855234388183685070992) (lf 137452242026566) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1144034166482518174) (lf 734173611149213724) (lf 1126010965704917000)) (node (lf 16980091037) (lf 68727329169461) (lf 1080958479508570156) (lf 9076689875064563744782))) (node (node (node (lf 117108525703317) (lf 135247849406500) (lf 117108525703317) (lf 117108525703317)) (lf 13758972100) (lf 3408159) (lf 1144046257687216240)) (node (node (lf 26940786663433) (lf 1126008766681628714) (lf 26940786663433) (lf 26940786663433)) (lf 14430134471) (lf 3228003) (lf 108856349065224)) (node (lf 134152768102548) (lf 1908841) (lf 878300893987373086) (lf 1044912086343532556)) (node (lf 12819226783) (lf 140204444672183) (lf 900818892459933748) (lf 945837291111481364)))) (node (node (node (node (lf 13221666949) (lf 1107970178647638042) (lf 13221666949) (lf 13221666949)) (lf 178126521466949) (lf 9372081034555501134042) (lf 900822190994817082)) (node (node (lf 50029859676187) (lf 134148203560998) (lf 50029859676187) (lf 50029859676187)) (lf 16040714383) (lf 3391797) (lf 108860308766770)) (node (node (lf 25841409253391) (lf 1126008766681628722) (lf 25841409253391) (lf 25841409253391)) (lf 14698569931) (lf 3416479) (lf 344072)) (node (lf 16711622809) (lf 69826572574799) (lf 837761900606865448) (lf 9529753614))) (node (node (node (lf 112711552966797) (lf 1098962979258777626) (lf 112711552966797) (lf 112711552966797)) (lf 57730333745223) (lf 115457138711704186634747966) (lf 963880282359513160)) (node (node (lf 86321998758028) (lf 13288128550) (lf 86321998758028) (lf 86321998758028)) (lf 981902380739748034) (lf 3293515) (lf 78067741605896)) (node (node (lf 7583703081) (lf 9224281871739832057924) (lf 7583703081) (lf 7583703081)) (lf 6241755165) (lf 837759150552727568) (lf 1126007667169984520)) (node (lf 4094074925) (lf 132507124957360) (lf 810742501865848876) (lf 9529802766))) (node (node (node (lf 113261375897743) (lf 2818883620) (lf 113261375897743) (lf 113261375897743)) (lf 120410416455883) (lf 3514795) (lf 1144027565989544014)) (node (node (lf 270353) (lf 1126030756914511910) (lf 270353) (lf 270353)) (lf 117112082825364) (lf 3440987) (lf 9932275720)) (node (node (lf 168229171806259) (lf 9076743951245441122378) (lf 168229171806259) (lf 168229171806259)) (lf 2900074) (lf 900809546141335580) (lf 1071984262045827080)) (node (lf 8523341883) (lf 139104933028053) (lf 810743601377476654) (lf 9224281842053018107918))) (node (node (node (lf 954862087519248516) (lf 945863679390810148) (lf 954862087519248516) (lf 954862087519248516)) (lf 1695823) (lf 3522847) (lf 7822338313941447966760)) (node (node (lf 12349472937) (lf 1126010965704917034) (lf 12349472937) (lf 12349472937)) (lf 2023639) (lf 3211625) (lf 130849265975304)) (node (lf 34638307680295) (lf 136905372803273) (lf 900809546275553310) (lf 8560199054298754662412)) (node (lf 96718788214909369626001440) (lf 66528440393833) (lf 927840490224205876) (lf 945837291111497748)))) (node (node (node (node (lf 319503) (lf 891797393312661530) (lf 319503) (lf 319503)) (lf 8412670170696942895236) (lf 9372076526007534436538) (lf 963872585778118714)) (node (node (lf 120409073885339) (lf 108856349179942) (lf 120409073885339) (lf 120409073885339)) (lf 7583965263) (lf 3350935) (lf 13153894433)) (node (node (lf 131403519221903) (lf 1126010965704917042) (lf 131403519221903) (lf 131403519221903)) (lf 14698504347) (lf 3383707) (lf 107756703334408)) (node (lf 67623924949019) (lf 140203907735727) (lf 918826693899681832) (lf 78068681326606))) (node (node (node (lf 918828892453707908) (lf 9224254827052323602458) (lf 918828892453707908) (lf 918828892453707908)) (lf 57729259970569) (lf 140204578889967) (lf 1135017068199903304)) (node (node (lf 1288047087694594062) (lf 1126010965704917030) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 1744981) (lf 3408207) (lf 9529573384)) (node (node (lf 11879702673) (lf 7748542346939895201862) (lf 11879702673) (lf 11879702673)) (lf 2089179) (lf 963859940119330832) (lf 13288128520)) (node (lf 12685107381) (lf 16443662547) (lf 900827139401121836) (lf 891790796242960398))) (node (node (node (lf 11812348046) (lf 130849265991716) (lf 11812348046) (lf 11812348046)) (lf 1679437) (lf 3490065) (lf 1135023665269669972)) (node (node (lf 160532187676709) (lf 115454224252970) (lf 160532187676709) (lf 160532187676709)) (lf 65426781003847) (lf 3408225) (lf 84665214124040)) (node (node (lf 29140480991253) (lf 137452510462026) (lf 29140480991253) (lf 29140480991253)) (lf 1925315) (lf 981874339434151964) (lf 1126035154961088520)) (node (lf 8523341871) (lf 9150688575524852891828) (lf 918829992434565166) (lf 137448483930126))) (node (node (node (lf 14429905055) (lf 13288128548) (lf 14429905055) (lf 14429905055)) (lf 61028197556239) (lf 3260709) (lf 2550407176)) (node (node (lf 32438747504683) (lf 16778215466) (lf 32438747504683) (lf 32438747504683)) (lf 8120901719) (lf 3506545) (lf 3355754504)) (node (lf 135252682408119) (lf 1080992018976014504) (lf 963859941058854942) (lf 693632410759413774)) (node (lf 1548473) (lf 136905708437688) (lf 981883685752750132) (lf 81367216242708)))) (node (node (node (node (lf 22541666230281) (lf 1071941381091835930) (lf 22541666230281) (lf 22541666230281)) (lf 5839118407) (lf 14020102025498824769596) (lf 1116994973108994106)) (node (node (lf 119859250970779) (lf 130849266090022) (lf 119859250970779) (lf 119859250970779)) (lf 5436416017) (lf 3522881) (lf 882782497342062600)) (node (node (lf 130853696299150) (lf 1099005860212703282) (lf 130853696299150) (lf 130853696299150)) (lf 138003407790235) (lf 3506559) (lf 127550328553480)) (node (lf 137451705696443) (lf 1080995317913600174) (lf 954870334661230632) (lf 1044913185855160334))) (node (node (node (lf 43433863553039) (lf 9224263834251578359834) (lf 43433863553039) (lf 43433863553039)) (lf 127556839325892) (lf 1056895) (lf 981896879892283468)) (node (node (lf 10671579279) (lf 1126015363751493670) (lf 10671579279) (lf 10671579279)) (lf 64327135158293) (lf 3277139) (lf 81366410756104)) (node (node (lf 16174686381) (lf 9076743949046417866822) (lf 16174686381) (lf 16174686381)) (lf 1761439) (lf 837759151089598488) (lf 13556596744)) (node (lf 12685058205) (lf 2007157) (lf 954857689941966892) (lf 107761669537806))) (node (node (node (lf 46731190542357) (lf 108856349114404) (lf 46731190542357) (lf 46731190542357)) (lf 44535388872717) (lf 3375389) (lf 1135024764781297750)) (node (node (lf 1324087980348211239) (lf 135247849472042) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 1540295949653041222) (lf 3514795) (lf 1125984577425457160)) (node (node (lf 93091568025198314593222676) (lf 137454926381166) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1089999767986520226) (lf 756694358199435294) (lf 8781289767206029213708)) (node (lf 12819325087) (lf 69827109511223) (lf 1080959579020197934) (lf 9076897040647423164430))) (node (node (node (lf 14362787998) (lf 15972810788) (lf 14362787998) (lf 14362787998)) (lf 131405532717255) (lf 3326247) (lf 2550431777)) (node (node (lf 1417261) (lf 1044942872669356082) (lf 1417261) (lf 1417261)) (lf 8120901657) (lf 3252619) (lf 130849265991688)) (node (lf 8120639513) (lf 7449960491) (lf 1134996726899245086) (lf 8781343811501069385742)) (node (lf 1614019) (lf 69827377979483) (lf 1144013272338382900) (lf 8560199058696801173524))))) (node (node (node (node (node (lf 13020446852) (lf 945840589646381082) (lf 13020446852) (lf 13020446852)) (lf 46734412161093) (lf 140204713140443) (lf 981891933365026870)) (node (node (lf 12349284500) (lf 127550328487974) (lf 12349284500) (lf 12349284500)) (lf 16040714439) (lf 3277107) (lf 1056806)) (node (node (lf 12617883788) (lf 13288128562) (lf 12617883788) (lf 12617883788)) (lf 67626072629275) (lf 3277179) (lf 111055640805384)) (node (lf 12416622745) (lf 16040943819) (lf 878300894658461736) (lf 891790796242845710))) (node (node (node (lf 42334217805837) (lf 945840589646479386) (lf 42334217805837) (lf 42334217805837)) (lf 48933166964805) (lf 16980541628) (lf 927851485340483656)) (node (node (lf 86322065875085) (lf 13153894438) (lf 86322065875085) (lf 86322065875085)) (lf 185823505580115) (lf 3342661) (lf 9395339272)) (node (node (lf 7583703087) (lf 108864805060676) (lf 7583703087) (lf 7583703087)) (lf 8389369941) (lf 783715955024183312) (lf 909834881834975240)) (node (lf 4094124077) (lf 132507192074417) (lf 1144006675268616232) (lf 882783596853936142))) (node (node (node (lf 95668115996815) (lf 9076870025646728658970) (lf 95668115996815) (lf 95668115996815)) (lf 1486246156383649867) (lf 3350935) (lf 1080977171206242382)) (node (node (lf 270367) (lf 16375513126) (lf 270367) (lf 270367)) (lf 134704470319253) (lf 3424599) (lf 909808493555515400)) (node (node (lf 32439284441139) (lf 9076870049835984470086) (lf 32439284441139) (lf 32439284441139)) (lf 761945) (lf 783715955829489692) (lf 1044950569250865160)) (node (lf 1564735) (lf 1675405039931916340) (lf 1116987276527599660) (lf 7748542316153569624078))) (node (node (node (lf 117108257235077) (lf 111055640870948) (lf 117108257235077) (lf 117108257235077)) (lf 112713499443340) (lf 3440927) (lf 1135043456478969976)) (node (node (lf 31338833174537) (lf 945866977925742634) (lf 31338833174537) (lf 31338833174537)) (lf 16577650899) (lf 3260771) (lf 111055640756232)) (node (lf 134153036538004) (lf 66528037642281) (lf 819744752982736926) (lf 9395552268)) (node (lf 516129) (lf 1144050661371822294) (lf 900827139937992756) (lf 1098959680723779604)))) (node (node (node (node (lf 122889) (lf 1125984577425555482) (lf 122889) (lf 122889)) (lf 117111747322053) (lf 9372081034555501134010) (lf 900827140340645946)) (node (node (lf 50031738724379) (lf 135247849406502) (lf 50031738724379) (lf 50031738724379)) (lf 1071970524325265550) (lf 3424565) (lf 135247849472033)) (node (node (lf 61026049810471) (lf 945866977925742642) (lf 61026049810471) (lf 61026049810471)) (lf 16846119123) (lf 3441021) (lf 130849266024456)) (node (lf 1531963) (lf 69826572574767) (lf 878304193193394216) (lf 1071934784022020110))) (node (node (node (lf 774704907479523460) (lf 1107970178647736346) (lf 774704907479523460) (lf 774704907479523460)) (lf 57729259986953) (lf 14093889002893577470014) (lf 963880284506996808)) (node (node (lf 103364630364308) (lf 945866977925742630) (lf 103364630364308) (lf 103364630364308)) (lf 1089988771796639938) (lf 3342667) (lf 78067875823624)) (node (node (lf 7583703057) (lf 9224317900536851087428) (lf 7583703057) (lf 7583703057)) (lf 8389369885) (lf 900827137522073616) (lf 909835981346619400)) (node (lf 8389107765) (lf 16175136944) (lf 819749701120606252) (lf 1071934784022069262))) (node (node (node (lf 82209907429036952849072140) (lf 3355754532) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1053955576194228418) (lf 3547567) (lf 963886879429279828)) (node (node (lf 29140078370853) (lf 107756703334442) (lf 29140078370853) (lf 29140078370853)) (lf 134154714497172) (lf 3539291) (lf 1098959680723648520)) (node (node (lf 1482805) (lf 9076843030437243453514) (lf 1482805) (lf 1482805)) (lf 1876163) (lf 918823944650850332) (lf 1126027458379579400)) (node (lf 4228309039) (lf 139104933028021) (lf 819750800632234030) (lf 8781596013080202592270))) (node (node (node (lf 12282224793) (lf 1044942872669356068) (lf 12282224793) (lf 12282224793)) (lf 44535523139655) (lf 3178789) (lf 8043699242826365239336)) (node (node (lf 127555698294953) (lf 1071972167417741354) (lf 127555698294953) (lf 127555698294953)) (lf 16577650887) (lf 3285391) (lf 134148203511816)) (node (lf 65424633258023) (lf 136905372803241) (lf 918823944785068062) (lf 127552744914956)) (node (lf 1564861) (lf 113643749955258445950812216) (lf 954862087988478004) (lf 9932423188)))) (node (node (node (node (lf 581671) (lf 909811792090578970) (lf 581671) (lf 581671)) (lf 8412670172895966150788) (lf 14020102025499227619420) (lf 981886984287633466)) (node (node (lf 102265185861787) (lf 111055640870950) (lf 102265185861787) (lf 102265185861787)) (lf 5436465169) (lf 3375425) (lf 76968364179464)) (node (node (lf 131404458745999) (lf 14093533234) (lf 131404458745999) (lf 131404458745999)) (lf 16846119067) (lf 3408255) (lf 108856349179912)) (node (lf 67623924883483) (lf 132507191861423) (lf 918841537642201128) (lf 882783596853903374))) (node (node (node (lf 1171471) (lf 7453376403172240179226) (lf 1171471) (lf 1171471)) (lf 128106595147973) (lf 17114816759) (lf 1144024267454660680)) (node (node (lf 1288063580436160538) (lf 14093533222) (lf 1288063580436160538) (lf 1288063580436160538)) (lf 51132995625029) (lf 3457359) (lf 1071934784021839880)) (node (node (lf 16174686383) (lf 8560199086184591867974) (lf 16174686383) (lf 16174686383)) (lf 1794207) (lf 981874338628845584) (lf 1098987168514752520)) (node (lf 12685107373) (lf 16846348531) (lf 918828892922937388) (lf 909805195020877838))) (node (node (node (lf 11812348044) (lf 135247849373732) (lf 11812348044) (lf 11812348044)) (lf 44535388921925) (lf 3293461) (lf 1144030864524427348)) (node (node (lf 3154452519) (lf 409642) (lf 3154452519) (lf 3154452519)) (lf 12618104419557713788998) (lf 3440993) (lf 84665750994952)) (node (node (lf 64324987412517) (lf 9224480033421971603530) (lf 64324987412517) (lf 64324987412517)) (lf 1925283) (lf 1116982328255512604) (lf 639588115450806284)) (node (lf 8523341855) (lf 9298262528114529304756) (lf 927837191689322542) (lf 9003083042754686468110))) (node (node (node (lf 12215107736) (lf 14093533220) (lf 12215107736) (lf 12215107736)) (lf 61028197523471) (lf 3309861) (lf 8657387528)) (node (node (lf 1342130966160048171) (lf 1126030756914511914) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 5973385289) (lf 3178869) (lf 107756703236104)) (node (lf 3825655861) (lf 1925227) (lf 981874339568369694) (lf 693632411296284686)) (node (lf 1548465) (lf 136905708339384) (lf 981891933230809140) (lf 909808493555695636)))) (node (node (node (node (lf 40134926082057) (lf 1125984577425588250) (lf 40134926082057) (lf 40134926082057)) (lf 113263121064130) (lf 16980590836) (lf 1135009371618508858)) (node (node (lf 1286173) (lf 135247849472038) (lf 1286173) (lf 1286173)) (lf 7583965201) (lf 3547567) (lf 891789696731021320)) (node (node (lf 130854635823246) (lf 16778215474) (lf 130854635823246) (lf 130854635823246)) (lf 1126020317460381850) (lf 3539327) (lf 409608)) (node (lf 137451571470490) (lf 1144045712696787118) (lf 963862690173468712) (lf 9529769998))) (node (node (node (lf 3154370575) (lf 9076707896060143026202) (lf 3154370575) (lf 3154370575)) (lf 15570903238) (lf 1056893) (lf 981896882039767116)) (node (node (lf 1302683) (lf 15570108454) (lf 1302683) (lf 1302683)) (lf 64327135043605) (lf 3293523) (lf 81366679191560)) (node (node (lf 11879653521) (lf 9224317901636362715206) (lf 11879653521) (lf 11879653521)) (lf 2089167) (lf 878304192119652376) (lf 1071967769371164680)) (node (lf 16980091061) (lf 68727597867093) (lf 954870334929666092) (lf 8781532962685419290638))) (node (node (node (lf 46732801187861) (lf 115454224187428) (lf 46732801187861) (lf 46732801187861)) (lf 12249052440094493458444) (lf 3391773) (lf 1144031964036055126)) (node (node (lf 26940786663461) (lf 1071964470836232234) (lf 26940786663461) (lf 26940786663461)) (lf 14430134471) (lf 3539297) (lf 2818867208)) (node (lf 134702859460757) (lf 16443580645) (lf 774708756708950046) (lf 9395535884)) (node (lf 12819292335) (lf 66528440148023) (lf 1116988376039227438) (lf 693635709831168020))) (node (node (node (lf 1253401) (lf 3355787302) (lf 1253401) (lf 1253401)) (lf 113813078204559) (lf 3244331) (lf 8657387556)) (node (node (lf 24741897609229) (lf 1071964470836232242) (lf 24741897609229) (lf 24741897609229)) (lf 1794139) (lf 3424633) (lf 137447141064712)) (node (lf 12416639157) (lf 8255266891) (lf 1144003926154002462) (lf 9076491716680959082510)) (node (lf 1630403) (lf 69827377979451) (lf 1144021519816441908) (lf 9003056024455457079316))))) (node (node (node (node (node (lf 10000375941) (lf 10335076378) (lf 10000375941) (lf 10000375941)) (lf 178125984563269) (lf 140204713140411) (lf 1080963977066709046)) (node (node (lf 1269787) (lf 344102) (lf 1269787) (lf 1269787)) (lf 13893165199) (lf 3309875) (lf 344097)) (node (node (lf 1433647) (lf 1071965570347876402) (lf 1433647) (lf 1433647)) (lf 12765696388745191374874) (lf 3375485) (lf 115454224187400)) (node (lf 12416524441) (lf 16846250187) (lf 819747502097350696) (lf 909805195020763150))) (node (node (node (lf 95118293082253) (lf 10335174682) (lf 95118293082253) (lf 95118293082253)) (lf 57729259987013) (lf 2089087) (lf 954873083104755784)) (node (node (lf 103914386186389) (lf 1071964470836232230) (lf 103914386186389) (lf 103914386186389)) (lf 185823505596499) (lf 3162443) (lf 1107962482066030600)) (node (node (lf 3288703017) (lf 7748542345840383574084) (lf 3288703017) (lf 3288703017)) (lf 6241820701) (lf 810737552788455440) (lf 1044942872669356040)) (node (lf 4094124061) (lf 16175186152) (lf 1144021519011135528) (lf 891790796242894862))) (node (node (node (lf 113260302041231) (lf 9224443978236673507354) (lf 113260302041231) (lf 113260302041231)) (lf 1486246157188956235) (lf 3449251) (lf 1117005968225271886)) (node (node (lf 270365) (lf 16509747238) (lf 270365) (lf 270365)) (lf 134704470204565) (lf 3473751) (lf 945837291111350280)) (node (node (lf 168228903354419) (lf 9224480031222948347974) (lf 168228903354419) (lf 168228903354419)) (lf 663585) (lf 810737553593761820) (lf 14093533192)) (node (lf 4228341807) (lf 139104933028083) (lf 1144008874291871788) (lf 111060204470286))) (node (node (node (lf 117110136316053) (lf 115454224252964) (lf 117110136316053) (lf 117110136316053)) (lf 13758972044) (lf 3473695) (lf 1144050655733727352)) (node (node (lf 57727112241161) (lf 1071967769371164714) (lf 57727112241161) (lf 57727112241161)) (lf 16577650887) (lf 3309923) (lf 127550328438792)) (node (lf 1499191) (lf 1621361844068098120) (lf 837759151492251678) (lf 1125976880844161036)) (node (lf 1056831) (lf 1117028513516011702) (lf 918833290969448500) (lf 81366679339028)))) (node (node (node (node (lf 319497) (lf 84665751126042) (lf 319497) (lf 319497)) (lf 8412670172896167502018) (lf 9372081034555501002938) (lf 927843788759089210)) (node (node (lf 50031738740763) (lf 137447141097510) (lf 50031738740763) (lf 50031738740763)) (lf 5436465229) (lf 3359035) (lf 891820483057057825)) (node (node (lf 61026049810447) (lf 1071967769371164722) (lf 61026049810447) (lf 61026049810447)) (lf 14698569883) (lf 3506557) (lf 135247849406472)) (node (lf 32439015923739) (lf 62129856700463) (lf 900812295390167080) (lf 1098956382188896270))) (node (node (node (lf 918820095555379332) (lf 7453367395972985421850) (lf 918820095555379332) (lf 918820095555379332)) (lf 44535120437257) (lf 14093889002893577404478) (lf 981894680869027912)) (node (node (lf 103364630315148) (lf 13556596774) (lf 103364630315148) (lf 103364630315148)) (lf 1089990970819895490) (lf 3391821) (lf 78068144259080)) (node (node (lf 11879702701) (lf 127556503011396) (lf 11879702701) (lf 11879702701)) (lf 1794263) (lf 918841536031588368) (lf 945864778902454280)) (node (lf 8389107757) (lf 16577896691) (lf 837764099630121004) (lf 1098956382188945422))) (node (node (node (lf 82209907429036952849072136) (lf 107756703236132) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1053962173263995074) (lf 3375377) (lf 981901277938794580)) (node (node (lf 160531650773029) (lf 108856349179946) (lf 160531650773029) (lf 160531650773029)) (lf 134154714382484) (lf 3318163) (lf 1107966880112607240)) (node (node (lf 31339638579237) (lf 130855440597066) (lf 31339638579237) (lf 31339638579237)) (lf 1876131) (lf 927831143905607708) (lf 16778215432)) (node (lf 4228309023) (lf 139104664330421) (lf 837765199141748782) (lf 9224317870850037137422))) (node (node (node (lf 14429708441) (lf 1098986069003108388) (lf 14429708441) (lf 14429708441)) (lf 61028197556295) (lf 3195173) (lf 8043735271623384268840)) (node (node (lf 15570698409) (lf 1126015363751493674) (lf 15570698409) (lf 15570698409)) (lf 5973401685) (lf 3457393) (lf 137447141048328)) (node (lf 16577405111) (lf 136904835670185) (lf 927831144039825438) (lf 130851279847436)) (node (lf 1564857) (lf 136905775554793) (lf 954870335466537012) (lf 1098959680723795988)))) (node (node (node (node (lf 4899151881) (lf 945840589646413850) (lf 4899151881) (lf 4899151881)) (lf 1630279) (lf 114852675792889672658288700) (lf 981891933633462330)) (node (node (lf 119857371906203) (lf 115454224252966) (lf 119857371906203) (lf 119857371906203)) (lf 5436448841) (lf 3408193) (lf 76968632614920)) (node (node (lf 104465417232526) (lf 1071972167417741362) (lf 104465417232526) (lf 104465417232526)) (lf 138003407855819) (lf 3441023) (lf 111055640870920)) (node (lf 94905178124558541550600218) (lf 1144046262788374734) (lf 927833893154439208) (lf 891790796242862094))) (node (node (node (lf 25840603766799) (lf 7748524308352129875994) (lf 25840603766799) (lf 25840603766799)) (lf 127556839325892) (lf 17114816751) (lf 1144024269602144328)) (node (node (lf 10551816850933027127310) (lf 1071972167417741350) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 64327135158341) (lf 3162451) (lf 1125977980355592200)) (node (node (lf 11879686313) (lf 9076707920249398837318) (lf 11879686313) (lf 11879686313)) (lf 1761487) (lf 1144003925214478352) (lf 945866977925742600)) (node (lf 12685107357) (lf 16577880275) (lf 918841537910636588) (lf 945833992576712718))) (node (node (node (lf 1220629) (lf 137447141064740) (lf 1220629) (lf 1220629)) (lf 51132458688581) (lf 3424537) (lf 1080981569252753494)) (node (node (lf 3691323431) (lf 130849266090026) (lf 3691323431) (lf 3691323431)) (lf 1540279456911474758) (lf 3473761) (lf 882790193923571720)) (node (node (lf 64324987412501) (lf 9076870056433054236754) (lf 64324987412501) (lf 64324987412501)) (lf 1990851) (lf 1134996726765027356) (lf 639588115719241740)) (node (lf 12819325111) (lf 2023543) (lf 963865988708352046) (lf 9076870019049658892302))) (node (node (node (lf 14362591384) (lf 1098993765584617508) (lf 14362591384) (lf 14362591384)) (lf 12322920481182758551566) (lf 3326245) (lf 127550328414216)) (node (node (lf 1342130966965354539) (lf 891820483057057842) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 8120901717) (lf 3277173) (lf 115454224154632)) (node (lf 3825639465) (lf 8255299691) (lf 1080953531370700830) (lf 7453178238191565750286)) (node (lf 1515697) (lf 136905574121656) (lf 1116991674574110772) (lf 909808493555761172)))) (node (node (node (node (lf 1155085) (lf 882790193923768346) (lf 1155085) (lf 1155085)) (lf 117661167575234) (lf 139105000128700) (lf 1144016570873266234)) (node (node (lf 85837127663781805736280084) (lf 137447141163046) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1728595) (lf 3178821) (lf 909804095508938760)) (node (node (lf 1450033) (lf 1108016358136594482) (lf 1450033) (lf 1450033)) (lf 6241869909) (lf 734173610343907344) (lf 134148203626504)) (node (lf 137451705688218) (lf 1974385) (lf 981877088682983464) (lf 1071934784022036494))) (node (node (node (lf 5301854223) (lf 9224281848650087874586) (lf 5301854223) (lf 5301854223)) (lf 15570903236) (lf 1056889) (lf 1135019267223158860)) (node (node (lf 105014032031887) (lf 1071984262045827110) (lf 105014032031887) (lf 105014032031887)) (lf 102762974726248130400518164) (lf 3342675) (lf 81367216062472)) (node (node (lf 16174686377) (lf 8781695123058330501190) (lf 16174686377) (lf 16174686377)) (lf 1695903) (lf 981874339165716504) (lf 1098989367538040840)) (node (lf 12684992669) (lf 68727597867061) (lf 963864889196724268) (lf 7748524301755060109326))) (node (node (node (lf 1243039680132481045) (lf 127550328487972) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 12249052440094493409292) (lf 3490077) (lf 1135026963804553306)) (node (node (lf 22542605918217) (lf 909835981346619434) (lf 22542605918217) (lf 22542605918217)) (lf 16577650899) (lf 3162467) (lf 3355738120)) (node (lf 103366442524820) (lf 15638241477) (lf 783715955963707422) (lf 76968632827916)) (node (lf 12819292319) (lf 69826975031351) (lf 1144009973803499566) (lf 9002704743684521541652))) (node (node (node (lf 10330573028833030774804) (lf 107756703268902) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 16040714443) (lf 3260715) (lf 135247849357345)) (node (node (lf 103365905588364) (lf 909835981346619442) (lf 103365905588364) (lf 103365905588364)) (lf 67626072694859) (lf 3449251) (lf 3355787272)) (node (lf 12416639145) (lf 8255266859) (lf 774711505823563816) (lf 9224065669270903930894)) (node (lf 1663171) (lf 68727731871803) (lf 837769597188259894) (lf 84665751076890))))))
set_option maxRecDepth 524288 in
private def p14631 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x412487c12d053a0e8a483c03703a202e23dac25504ae134a3d9c303054912de15b82a3096e0822210c1bd084109d63d987b504e609d447f47b5921e09c448347b38f721ecc13787b486a30d4420983b10849279e1cb839d13cb04d41d649e384b2081a481c233040d23ee481822911f527860c380748a030cc419b82b0862f0c5c28049df867e0d041ce49c1872a04d41d5496d86fe270222fc39700860e6220cc18912d9028619680250142117c20c49dd8382108a0cfc18b010906761c1842282cb06740f6819e82c705940f98162934b06444d2499993320822288c1d50a21276e0ea842a93b3055c4ba49d7930610aa23ec2d108fa264a4eac19501f112160c8848493a725bc0a349d1847e087a4e7c4a30411135626a84de939b056406849cb85c60ac24e4c2231375271e2d085a5071a16024e2c5df0716176a221c44301ed270e23080b8893f127c10449c1832225c24dfc2ff054d139617f84e492eb25d40a349bd85da264a4ddc2ed043d257e086895e937313bc28c499781fa265a4dbc13507510c661dc8319055d26d60ee89b3830205ca4d8c04b008e26be09980549247005449149ad86321402351c00f0d45261600787148fdf05b406d44e3856e1fba249c985085511c618084e3069611c425e849293430e6c0a0804892d30a8c11182d1043d0fae171830d0a010d9e1f5836689b7088c26d495d85820ab2280c3b905610d7e1c18410841f08d4281821d04d625741af82d104a61404107450f85760a8a208c3b10a1d103e11a821c86a310441a8840e8e3b11a40f5449188d21242285c4b50691140e11a821e8a030acc26744f586be0d2c25584bd048a094c27a820e89ff05cc27bc18100ed133e267834a89eb0acc15144db89b60872275c13f0759124e249824905a213aa278c4bd08e913b6144821c884f070421243e183f60ec44d0439f844608721b3c3e106ce109c1cf839689d709ac4c944db84d60912267c4bd054512b6180818f0492052c24484ac89270c04153446b8266014a217c0c508d5097e191825e8143031c050409f818e027a051c0c7014510b621d842c885710ec2174429887610a21f6c43b0855032621f83ec809b032c02640818192020220bc43d082d105621e8414883310f420c43a188820e82234c4db08d11226249848888ab133c22a44b589e212d2258c4f10961131627f84c48993142c26444af8a1612ba273c4ed09ed1166276845889af140c27544d58a0213d21a5c4e706950d2626b834889a713541a444d189a60d2224cc4d1069107ae24c81ea883707ec4b440b3818a02ca05ac0c5016902de06280b6809f032c02740b9818a02e208ec377023906b60d6841a842307ec108424d83fe093210ac1fb04290ab610082ac8557080415544dd8702091a107c1fb041d087e0fe821e843b07f410e42af84020aba158c201056109460ff8250849f07fc127449b83d60d2426e849a89c3003c38e4495892a07aa24ec1eb093a126a242c14b01f2138424249ab8176011a110c1fd05120882067c0f501aa033a08ec37b11e5046e08d81f10239265e23680ce898f12d427884c68a0b13b42824065800a019403b446d8696265c23649a981fa03da4d3c0bb00f5139627282a68a270dfc28949a586fe25924d1c0bb009513a6274834a8a2706544b244f387022572266c14100a5125e0e18422874711041d14421879e108212fc205052e097a228c34908a202e20bac1ad087a04840ba8497083511ae05a8307099a11aa20dc43d064a0f0c20d445389e6136c229450f86ba0d6a225c0c703620cb4225851288bf143c26d845e892f142424b49a186c20d6a4cfc1fd06b51136226846a80ff05e406382fb00b201fa22bc4ff08ad144e0d880a288a31184268444988921142266c44d09991186289846089f3140c27c497d85fe25f24ccc99901a1082e24f820a89bf137c1a5495d8696257412244ef889213ba4cec0070009142628585089337082c252847701a5266623a84a3899e128a24fc34b093e265e28084de8897117c225850f083525f60c8897c932b0b8c4c941cd86da0fda0bac1cd02ea07aa4c9c1fd0441261e1a48987057d14461a4842d13061342283c5110a26141a4c8c1b7131f075c0fc498d83ee07bc08b498b841a08e24afc34b12be03d2109c1fb042526164c281ea931307f400244fd876a0f9226ec44d09b9111e22384fc930f134c260c50b0981136622584d90691261624a89838a261442245c15b03d6122c28584969303064c466496d86de0fda246c4ff091913ee1da835a89c313b423f44c392da03da25cc4710971123e289848e886310ec218445d8a161172254c5130985120e270834a88fb09ac4b14445888a120a23dc44508f511c627d84a8888711f4067844308e111de222847692cf07fc0048261042912de4b384b692ff002c00244878292121c15244bd899e12f2272c34b09ca12ee27684ba92fb0a9c0a58487897a133c243497b82da25c61a58971029525e6272834a92ef1404236497392e625d64b8834a92e705540a4495d92ba12a24b8c4e512df13b4242496192c203da4b1c963049125b624084ab899e12aa4b5c963048d25a6004800492c7258c25444a7848e082c25389678a02127a4b2c34b12be03e24b1c44309c7138c1a549618696257e23e895d89f6138a23cc50308f1) (q (ReplayFast.packedGroup 6 0x20b2041c8390676012c083804702660ce4197870f131e0d641aa88410826102c0c681d9037203e40fc848108fe12f44b782e90106059c00a814b1211020e19d82d105d20b8403a8083030a062c49082a3002a2422490c01512750a8e1ac834f0546052415983d3124d210619d832f0e1e1b3404d8841105a2124170818f12b20c0430a46cd82ca0764366484186760cbc387809b123620b40c882e10c2a0bfc42048398e1e0d641aa801513a60cbc19d8339128a046c1cb8135022e0764209809b1242246c174883892430ba44a3482d8e1e248448d882c928b274c00a894505d21f0a4a2c35513a60ce41ce80150e1e042c2ea827305d225124e9c0151326004c3e149b98a220e5a4dac35500ee24f403d839d030207840b949b18262045a4c7c3810e1f221c007870e927b01dc4da807a90ef0d64311486b86b21afa1b7c36f01dd19963328653078217e23f1c359069e058c0c28a5a8117000430a808b0acd1a0630f83910b9d0af6340886b10ee0af43f1491b860a065430a47df8fbe054c41547fd836a03fa3fcc7f902a6056448d47f98ffa05543fc492d86c603ba495c1f503e603aa493c00f02ad23be0e0813b020100be00081b5020600bc09c810084ef0a3c1218276919703f43b248bb81be1a9245cc79d001a1be2359c0130d6522a651f88ee8cf7205417f88168ce700541a3467186c619cc33d80e70ce1013e096804e8e3f0b0c31146ed8662264a36fc077115201ea366c097036e066a35fc9950662272a35cc1c30159055e35f86df0dda055c35c46bf8d9a1c7c0ac86be8d9b05540a986cc876b0ed41c18a1891670cc4158462394a20ab2310c6210c460d6a458c0c1136122b605d89a700ee22a60c080849143058c2f0483782a6274a11ec23d042520d604b819881eb0e0407a483381d60dca283c13d00a9105e1fe842d0a0e105a1a3c347106a28f44994347868e24f41828836868f0c0417f883a84f3132418441e9843209e20f2c34703d207941c583a3106326e421545698a7614f4002450d83ba283a246c13901fd056e286848d02b5159e2b38569000920be01482668f9f074405b47c582fa263a3bcc7790f8a0c143e74805900a20bc1808303125520be4968305124d2016419883105fe20ba401c8cb10120c1445847eb8fd622ec402830511591fae3f5830305fe200a3f5c8b31019138e27188a111520aec3f444e39172138c3f548b9857a0ae445c4a61834605dc24a4a5f87660aba52ec1dd026a07e252dc3d1037a057a123c259048d077e0ef817294b30cf41284a578336075c03d4a55814a025a529c3390825294619782ae94270cd403b49d58bc617ac10c85f08133025419a809891bb2374088887e916f042c08788b691af042c08888d68db7064436d44fb84fa284a245c43b09f5112e21e844a824b0dfc4ea40e585260492071c0e501c6122a527c0a501290c4e1898250949b06d40cc4a4b801e1cb24aac30112a929260ff800490fb005443e476d844e1db2523c0110df12916007873294270e1c509494186f62502247c48f032d290e09f83a894830dfc4704a3f860223aa49cca3f12720e044714a3f86fe0df446f4a3d860624e251dc13d00a528e60bf817288fb0df423e4a3780261dca4b4c2590ec90dde1bb871092b7054c0a3848912d1254e1bf837b12b5253e4a7837d06f2256a4a7c95306ee253a51ac37f0702254a479c19311e5139625482da88fb0bfc23e84e4849309244574747801e1d1a3e9c0130fa528ce007873a91670c0445949d393a6284222ac19108a928c62188a2f81721136226851c945b0fbc1f24a2b80261f12514c00f0e0d289e1688220870b0644406427b870a09ea512c2ed0441288e23b896893ef0e044fb496985721292144c7910512222225cc1f1020109261808249097227a2173c2e7050a264a252c4bf094a25a24fbc2b91436088c4fb4a218326238a4f6c27d13d9287e0c183f6942b28542744a1d84d6012a50dc2b9093d28662198412942f04ec1d64a1588ee2842509c31b04a128460a980d091e30cd4025411d823a256c1bf88f08e37089c38d46e7844e1b9a236c37b08d9283e09981f8941b25041bd88e089b7128c25584db040d282e25184bd12d325a41044a0980a600b2503c1b302c1281604981b70159280e0c789729403063c0a449ff866e09424fec7b902aa1f524e9c9d308e527ee4fd879e8f5304343d449f793ee087a4fdc0150f8111d623a80d093f3088c24f49f785a2133a4fac26b137909ee13d89ed9326257619782508a2304d408b44fb818a1442256c3810959116e1d9895c824b04944f643a1870613ea050c1af01410d8614e83a080bf0cb402f40f186c2002c163821281df03c40fb80ee839b0e0c22d4189831207324f9c18b07ed27c60de841e93df04bc08b49ed871e0e8a4f5c13112bf077408b425d89a212bc12e486f86f6257a3f2c28309b90e8609683a08fc30d741f78370879b0f3421244d389a61a3626282d88d031a043f282b910dd1a0615b82bb0fc119de0c28067010919ce340867701c219ca340c0df01d21a02057c1c300c602ba33fc68d02aa19fa4f4c2b9054913761c2825089870cc4127445b88660e5a22ac4dd0702130a153c09f016a118422d41b183aa02da02fc1b1082d005e22a84a300be005c104410586060a9a081c10303ea) (ReplayFast.packedGroup 6 0x1bd2011c3b70561007628b84c505b5000e00181b90846008c0fd820106a213ac0fe8237000607fc131819d142e0d4c1fc83cd081227941d683a713ce277c08f81f702820e2419b83f507ae0074034825f0c5101a61ab834d06a6062c03485b30c4216442e8852d0c6e18b40d5817701960a6417783a080d30bd409d8069052e0a6c297418b86460c7c31e413b83f607f42d384e30b9101a621d84290916146c29080cb09b100762f285ef0bd217f42b182f5052e0c8c2454003917e0fd400183bb004607fc0fd826304020d4417384eb027606740fe82bd00d2059c1f1801d0316089c371418b83f60d5c1a981ff045a1c94380838112e225b40c7872b03161b5a116c1fb03fa03a4116859b0b0a1654347869102a60f220c5c315082501a601181ff03f6098c100835105ce07f40c5801d9246228a001c02303fe07ec131820106a20b9c27581fd046e067400189f307ee01a40c1801d031617bc2c283c50e4d0d461e582c885cf13ac09d802303fa07ec0ce8a1705ce124c1738351019a17bc10285e886a316f410285b685cf166c1028594844f07ec0fe822d046621a20c5c2e702760674011835706a6279421782270316026c1a0833b13be0ed20c5c02305ce067409d835706660cbc0c583b4844f08040ff8227063a0d42217c35706a60f342098331065e0e741dac3e907690f3621a8437076b0fd40fb83aa844f08040fd81fd03fe089a0c5c3b5031601e21dac20103f60d5c0fe81ff07d20cec19783b501360d44113c805044e0d1a1a8c5f50c2e051430242e7804604ec15ec1fb03fa1c4a09dc02303fa07ec11b819d0bca18342758591075a04ec09a85b30ba20334079885f1096039c36e425f83f607f42de84e30b3500760fd81fd02ae097c41c801d0a72051429e425f840207ec31482bd0b2100760fd81fd107200742c681450b1108f61b484928047008c0cec1bd0799008e0ce88bf06b2000425883f5128e01a4035849700460cec03683e8804722fc00083f5128e01ac24b83f70776015c1aa83a705ce08f411b80230bda17ec2f18561087603141e485e704c609fc4f3423d85ce00041a7823c804722fc1fa82e7092e251c11b849b13820cdc198827f04c60e240e183d7117e04fc4778355075a108c1a881f102820fe40cc8087085e14cc257859904be170431d8535004618ba2ccc62709c616ea299c51508c610a42be85df120e14da12fc31f095e132418382a10b7e18e431585330047008c12f442f8b4a16642ce866b0b3e156c2c081d3054210ba373c5fb0bd6158433785ca8dc320b4066855d0b8e16e4337c1d1121d125e21a849689c7033424944b1833a12c417584e2827f04fc07644e3917e0eb409a808506aa01dc4ef83a6896322fc1fa449b86aa279c1d34349852210ec1a4449387e21b8c119822910e10fc6370886d01ce213a1e4c2970646255a1e3c43b0925062e0c583f4874310ec0e9849a86930c8c17a83490962097a1b4c35b0dce1bea1adc0df01c21d2a0cec36903ea10941ad819d07920e841d3436986b606741b483a107550af615e87f901c2138a1adc3ad03ea108a0ceca510cde0fc41e3835b075a0e9c0fa819c8cdf07dc1d6466d8876072c4eb8a608cd719ac19083230cdd19ae336831f0cd529461e4836903ee0fc251fc1d508590b8618683b905c1239619888f085c30b8415847c58582297a1bbc3770e190c3e00a870285bf0c3c16f4383870607341ce813512bd139e0ff81fd0e5912a61c0870a894b0c0c18288e4825f04bc08044a181620b4403d43c589c6037c15e41eb824e06ac0f542d783661f120d6c49909520b5a0adc3c3035a01740ad4209856e12dc0aa8209094a128424484e7028e0f741e24a3d870e0f8250cc1ed03ea045a507c503066e103a4fec17d02e607b40b0416f917e05bc1f349d3867e01da4d9c1f503ee058226ac4d5078924de161831885cb0b941718936858b0b1418c485f81e6217a4c7c13f02fe07e2219c43307060e620f4c29103d1243e02083911461114e0c380ea809f243c229804e930f0ecc16282ac92af0bd41028986928f0f2c1fb436986d20eb24a2c1c9016d24ee17182aa87e70f6421642f787960fca151c2f70545134e15084d2924f02140c0833700f523860c583f290e7086416d404f853a013a3b4c87311c203f43b442df876e0b7c15847998f3222dc4414921822204343d848fb836607640fc48bf8306062c03c484986aa10e41cb48418256049c2e146458baa19141c6864a8363146c23481b08dcf22fc074885280931684291859706aa16941cb838b02321604024803b13fa1e32018c253000203ec066802300621d72371c6e30dce1b8238dc193031e1c4238ac33908151c4e41c87130e361c5241cc8fb045a08cc47b482d8b0203342d447c38a96154410c854e895b069c04482a680f301e419d8074889b02d4226842c87831104095849485470f040bc80c881f301840af408381060cfc19b807b01060a8c1458331067a0cfc19b80f906b20ac4135870f02ce1f0c03b810d0302255c0b984ad03ae026c42242a3802a020c198833d067e0cdc07c870f054601ec3e1c35906aa01dc49e818102e6075c2e7809b0826063c0c8884881f303e423fc07b00ee075c4d942a3821604343e182850fad020e41c80c3010620e449e804a81f30d641aa84130136))) (q (ReplayFast.packedGroup 6 0x67445f835907d20f5c1fc801d005e031402e80670876075451f851b130611a405c80350706046c11386e7038607e408f808d0cde183c5308596811b173c530858080cf0f5c30f864b0bf615642d281c90346070c0bb806711de29742e385df00961b8402080f30f05019e32580c5039a198c1e08461017200d4020811b0bbd0176017802509fa22fc1ac83e907f2019c30f864b0ab2070c0fc898f026e04c40e680490b8e177c025804100b9019e1ac83e907ae075451f851b08d202e401a89eb044e070c077805f87de1092017c4fd004a067445f835907d20f5c00083f90ace15f42a1856f0ac2072c0e1842d03f2260c017855b131e04dc098813d039a157402580490abe147c01d805d81e61eb2017c11f0876072c53080cb0ce2079428f81410aed00761ac83e909fa01dc0128409033a0f5c00083f9013a031c00e802f087601740338567039610b44c1819f00be01aa033c3d707f2075451f80890a36183c234866f0172173c01a83830235017e45f83cb128e019c20c836b0ac2156c2bb812b14c101761fc83d7003a01dc4c984fd000201542b381a7039610b428a845d033e015c04f832b064e15b44c58570805f009420484fd00ee15f430f864b0392069c044802f068a0a9c02b819e805f102430f80890392197405a8465098a0f5c10d82da803b007432e857d0c3e192c31a81c90112086417880b505b61314232401d80ba0074305802f0ad501762b98613005f022402a401d80020bc401785670ade072c10c801d085900be1788055147e022428b860f098a21ca012c4fd06b20fa41eb835507f2103420581d7004a0cc44c9805d00be0234049802f0c66196c2bd864905e2086400e8a3e8127150c2a887c30a9628fc178801c80bf024c194402f89fa0d541ac840d08160fa40eb88bf004a0cc44c9809d011a0cb4063805d08760f5c1fc802f00aa075451f85150a361424234805f01720eec01a83f70706021c0cc81f5069e0ea4419402f8ae615bc017856a811b0cc445f8359069e0c541888199149a07d40d9808d07ee08dc10683d4811b00041b581cd0232099c0258a0880bb0d541ac840b09fa0fa445f840d03ae0094198899307ae19742be86690c96031421e8315033229340fa81a1036606dc2e385fb0ab20cb4017863501d60c342d28177019a056c32a820d059228b411b402f85e2086414884e5093100961ac83e906aa10340eb840b07ae0fe4017802503ea0664043809300ba08f402a85c70ab20284334405d8ada190402ac1d508990096012838906aa0d64206840b07d2075c08c83a906620122018c0310ba5012632289c507220e3c331402586aa0d64205830d004900c62c085cb0b5200c4292402587f213f41aa8359081a0fa40eb840b005e06240c58077009200945168315033207d41d68322804b22fc1aa8359081a102c01783f700aa281c0d7832306d6189c2d886330bc60cc40db854b00ba00941e1825e80ab22fc1fb8001069e0b24108836b06622122024c34f06aa13f41ac840d08160fa40eb802f00ee0f5c000808d0422085410f8419059a0814031806706620c54019819903ea046402a86e700921b8443d421f80020d3c10a84fd00ee0b1c0cf408d87f213f41aa8359081a0fa40eb840b005e06240c5821f145a023400081b70066274411d85b10a9600943b7421f89fa0d541ac840d07d2075c205807700020b240d781b3036e0d420d7c8bf00020584115418b917e0d641a783550c4215b42da863f035e0d341dd8419140e0b9a0c4c4fd06b20fa445f8355081a075c20583d707f2062414b83bb145a062c10f834d0ad9087e1dd802f0002087c0cc8087012600cc17a8225069208f62ae857b0142150a10fc3bb0446087c000834f042207d40db80ed00660bd41128349047a156a14bc22300020d3c108835506b2102c14b830d05910a5e27e835907d222fc1aa840d03ae01dc1fb8189069e088c205820506e603ac00081f5136608ae0cc819f012601aa102c29b07510626000834f044608441aa84fd117e0d64206840b07d2075c01783d707f20d4c15e83ef045607e44c882d7064606840198189044a0b9c1868297040a0bd41648571091619521a9c001069e088c10884fd117e0d541ac840d08160fa403b818b07ee08ac16b830d13220b24000835180d6067a191c331039908ae1a783a506e604c4219418b86aa0d6420683e903ae01dc1eb8a2d031500be5268093005d062e1dd8223043e00041a7821106aa0d64205840d07f2062c1a68323124a08ac497434d8c8218fc0ea89db0a2a146c284846900be02d42a68087065306dc0cc432386920c8c19482f50ca6018c502418b80020d3c11182110af615cc2b682f10d26062a15ec4fd06b20fa445f8355081a075c1fb83bb0446087c1eb800107f20af40fc80ed13220b5c0d081b500660b9c17a8225069215742a18769004a1db21a4c297018a122c0c58668844b088c10f822505e21da42df42f586520cac2ab42e78ada19042c985e70b6a03140ea8177024e0f1a15ec35907d20d5420681d708160a6e0fa808d862a0662045c08b011a02242ba429981d2037c451426386aa130c146425f818e112c32986330c9218fc1a48668845b075c0b942278ab21514337854e83ff28bc1f6418b887a0a5c19484d10a12105209dc32f00f501a61f8872701c2) (q (ReplayFast.packedGroup 6 0x125408889c28113216c169885c8047221c062861f0b8e17ec0d5808d010e02242ac80ad00ae03ac2d280cd0cfa008a02ac0770dda0d641a7806700aa03e404e81a3011a021c056806307a61092046c0b50922065a02ac067012a0154044855907b21552033c61f07b2186a02ac81305a6205a01ec00300f601dc0c0817303e207b40e2835506b208b4206893d005e011400e80c507f226b415682f7007a10fc1ec861f0bbe01541e78987013a040405681a302f2171c2ac81210112017e247849480ab000c03d893d008a00f41ec85df00ee0604116861f087e0d641568355081a0bdc0b981f1038a00bc00e80c507f227f436f809d01d6018c0d185a500aa156201ec00306b20ab403d807703020d54116840d05ee05cc0f881ed038a24f4022802f003a03141fc861b0cce177421d803d13fa1b7c04e80eb00c6068c2d1855500ab048c5308089091d00f64d68987015a15540448818805f00ac022801d00060d641aa83f9127a01ec03b8181045a05cc20681c503da07c4080803d00aa017c0ce802f0bc1017e02a80c5029a00bc2e785af024206ac02f83c702ee03ac2c5405f8b9e0e241c6805d87521862017c43b018a063c05a846108d2146c215805d01d600ba02ec38901e60e341d485c280ab187c2ef80f30b8d00f602e803d07b2187c07985de807b186c07985dc8057011400e80c500060fe4015803d05a624f403d8077030208b40b981f100aa017c4fe80670126023204ec5fb07b217da046c89710ce03ac38c808d01be1692049c06700060074022802b007a01ec02f89fd00ee06040b98359045a031449e81f100aa0fe44d68317055a0acc36f871f00c603ac049884d0ffe023430f80890ab1024e04988950de622441c0834b0452273a049c0c5011a187c2ac85a50112037c36a408d87b2186c2ee85a30bee0434084866c80cf000c022802b007a01ec03b818102e608b40f88055110e216407586ff01be16941ec85a280bf0114015803d05a624544c386de80bb171c1ec85c480ab0d541ac840d05a60bdc1568015112d00f6001835906aa01ec03b8181045a104c3768985112500ae02a802b0cba00741fc85d7007a07543d18793021a28bc4ed403d803a00f42eb402b80060d641aa805500960cc40154055800624f2022c07b000601141ac835500ee060411684130dda242400a889c808b000c23f80450006254400180830006231a022c35506b2104c18d8045003a000c1fc805d1016017c0858055127a177a02fc35506b2104c18d80031016011400e83f90efa017c4a284690a3628fc49e804b0bbe0a0c086884480bf015430f405d831e187c0ea8a3f127a146c2e78469007a02e2022c0030e1d00960a78151078d007600e85710afa10ec2b9800306b200041aa83f9127a01ec03b855f02ce06040e9822d081a104c2b382f705fa15e41ec82f307e6145c28e8447098a0b64012889d11b60434079891f0aba23bc1cc4025854a12fc244814702f2068c064867f02aa127442a810910c50076001835906aa009400e802b88fe104a012c00306b20d5423f840c803b15cc177857d087600041fc84090ace072c00e857907b20fcc28a85170a36117426084470546158403b81bd05661f8c0c2805700c205842a183bb018e069c19384d901460afc00f825b040609a42b6401d8afa00042048567039610ec2b98003117e06742b081a3003a0f7c2b28173127a01dc0f681f10abe23841dd81010aba03cc3438887117e03ac0cf855b00ae0334011c0e30db9007603d83f90afa00042048567039610b428c84ef033a158445f800302e624f40f681f10abe0cc408089b50ade157402e839101e6156c370886080070d641eb83e9004a00740018573004615c419882ef06b20d541fc84130aea06e40eb8199063e0a8404383070d1a132a011c01d004a13f41ac83e906aa0f2c1988413004606e40eb8199059a025c03180768007007419883d706b20fa427e88bf004a007400181dd00ee0114015835507f2104c01181b90332021c04b805500cd01160ee835906aa0fe41988413037206642868a5d010e0154331829d0a6d00ae1ac83e909fa22fc00181dd018a00941eb835507f200ac20981b90332297404380550cba198433182ef063e1104269402b86620072001c01d004a0d641aa80030372027a001c01d004a13f445f835907d20f5c1fc805f000600ac20481d7033207e4043809700ee047c04680550cc2177c2d281d1131e04f405a8663008a14dc2318467051a00dc14e84c9089209040268309003e0c7c0578654805700741ac8355013d000e27e8025003a017c0ce88bf06b20fa41eb835507f202340158035008a027451680030126027e1988412813b10940124093818a075c0cc81f9010e04e402a80b30bf6177c33185c708d205dc0e8844103d5017e02f8432811b007401284fd06b20fa41eb835507f2085c43583310826075c0cc8087012e01dc02a865d0bbe074405a8465098a0b6c17780678caa0f2c03182cc805713f4012801d00be0a3413180c5003a13f4012819d06b20fa41eb835507f2092c20981d70332021c04b80550bf6177c331817703a2110405a846903d6171c015810280bf017c001401d86860d641f481710039017645f80ed06c60db40728576805f172c2c0808d0256049c2ed88ef0b510076012840909fa) (ReplayFast.packedGroup 6 0x6440c7884282c3235448e8195104d057e1f28a1f07d1056e0c9814882a30e243cc81110f51053e45b87cc828f0cc40a3413f827e233c5108812827f053c09f81951215053e41081911075051e16182aa82830ac415583b3059d04fe0c9818f11c504f60048a488273000c208413781c2043a09ac287081d01a6034829907e104c609881950322207a098c981102104be27c84d706cd04b611a84ec810305ec040412b8fca0a0c478412985a2269a091ca231421048610c82f10359047e1a083330135046600786dc822f2734278850e822b045448c83051219045618083031225043e0b688368213003c39440e78212039c3ca410991ba042c08788a68203055406440ed874a0dc2072c83106c1032607480d0817306a420b40238046015205bc28d01d902d60ea81fe814705dc0f5404d856604ba022c1d5017100de1d78a2c805b07ec4bf402983c6077403a4003800603940268035005a040426681190075000e072804d006a01140148037005a000c1aa83f9067204b408d85810abe17542ed80490bbe210414989db0a3213bc1d18363013d01360018337005a000c051804d0672040405a804b03b200aa05ac11b016901360518045006e00b40018339020203244db83a90b52157c02585d50bbe07c408f814103aa06642928087052a02dc2338449009a007c071c1090f55028e016800306aa028c08a832f0672040409180e313fe07644178135018e045a08ac00306aa04b2051c00306aa04b4016812100960454051838900060fe41c9832f020203240cc81f9010e22fc09c412180060d54080812d01c604660ec851082131e2c07e8758808b000c1aa810701c6011205ac0490fa10116016810701ca012c05a810700060d5402280e3866e0ce41ce4045808a042c04688c2808b00a44438109011a00b4001833701c6037c3864029805a000c0148045020e0cdc19c804b148601243e88a3b007504260468108812701543e88121012603f43d540b58f3a1eac08687d08127024c2da4045805a01142af80370b5200a400183f9066e0ce42ea85df03aa290c2ed804902520a4c215851909de24b41d14045823200a60018337016a0e24016800306aa0fe41ce8397026200f419781010192048c09581d9033207e401a80c7010e01142838029026d04be0978665077a17da095c1d91361048e0018355066e032409581228273011409bc56d0c8206c44ed4045826e011405b846708d212d428d842b0c9609dc33041378ade15d41908277048609e42594045818a079c0ea81cf0c96199c3308609051e01140c082fb0a8104be1e18664825b0cdc19c8396824700b4001832f024504ae0ec839c819303240dc8100824720d40804121811a1d540868756823304c407581ef02310426430810b10a5039e07387bc804700740aa802280ab01543c6402380461f52080c00306b20d541978a5281df014c01d4037805a000c1ac8355020600dc09c8027066e0cbc19c80c90826025c0e0819903b2012c02940ed84ea00742ea40e38b2e01042ad40cb866e012a050c21d0142032c07182290f2a039e08687a481c71e5c08687a6819718c41c7862481431abc08686ac806f032447781c1006e04bc1aa80ca80ab1e0c086878080471ebc08687a0803b0074011403780060cdc01b836301920704477802d008e046c01d80b500921e343cf87b90142040421381f7026e1f840b987d702da14a430380550b0d02d619c8002806f00b401b813701da05fc4f0403781c600dc01680b501cb0cdc00140e3819223bc01683550142031c4f780cb87360cf41cc40c78516011a01bc0c9038223bc081801f0a4604bc2d0829d025a00b42ad83f90b0200dc026844f130611840638407080a162c2cf808f0f9d031e4e389db0b4902d6023811b013e031c01280b50d56038435640c980060d641aa832f0e2900ee01d856f0a6200dc2ea40c7807602342ea40b5804a1ac2057c6010b9a0e4430440a386aa044c4d0408d8222043c4434003800600b61ac8355066a0d04016840b03b606e405e8198805b0d641aa83350682104a010c001005a16ac2a385830a4e0084046409f86d2027c42980e710f102860f684b8813f1bac1ad86fa81271f1c3dd82590eb102363b288bb0eb9022609e80ea80af0d640b7405581be013a022c2770642142a01dc0450abe00ec28f4045808200e4292403d917e0db409f4003800601ea017c2290b1d00ae08c811b0266011a001c4f70006078421a8172804b009407380e90f0100963c480df0f350076012801d0f250096085810f1135008e44388d70f45007608687b88007009400e80230cba0754015800306b20d541fc893d00f601dc2eb8181045a1034309818f01e602d42df846911de146c32b838d0855009600e80230cba0754022802b00060d641aa888702da180c03b8181045a103420986ed005e17c4012801510b500be0c0817303da08b430989fd01f2057c1e7855100ae193419384ac804b000c011802b008a221c0b6860300ee06040b981f103da24f42eb801d0cba07541fc81010049008e022802b003a000c1ac835507f200bc03d893d00ee06041168173081a104c0e281ed03e21bb401e805511c206741dd81010046022404685cb01d620b2046c887004a03ac06a8582804b221c01280d501d615fa012c14f087603140d58121004a)))) (q (q (ReplayFast.packedGroup 6 0xcbc1aa802504a20cd40274025806e009419783330052013e08a807a805300940018333065e1bb40b28001006e159c30783550b9e0e74340804113f500960128339000605943078001006e159c1aa861f01d6075408d898d022a0e241cb85ff0072146c23480288073000c0b28615003a0d64215843107f60f5c0b683db0c3a1fac30d82f7055d00a60018165008a00e4266852a804b000c0b28001006e159c03d8025022a03aa012c06d000605943078029006e01ec0c080010ace0d3c1f1861b0162046c50c846b12be29744f583890a5603b430c858b007200941b2804e816301b4001816506b20ac430a8067007e173c0868439025501b6014803700f6060400181650002159c49e817303c203aa01bc00302ca0cd430a8029006e019c1a0861f0c1e0d64037806d1326184c1f485ff068e0f7c09080b112aa2562090c77d04e220f2058c91b0606252a01bc35900de0ac2014c00302ca00041aa803701620494014839d0242183c2b385cf0d020cd430a8803025623d44738305103504ae001816502161dec3e4891b0fb100a61aa811b005226e2090c125006e0d54090839d015904961a0833900ed048600e8003024a221c095819311d61ec44908120816300dc00e8355016201dc03a832f067204541ce80eb015a04940478193025720543b9808d0241023e4438003103a248404785d8824b0074001818f032220fc406877f021a048613985d4815b007400180ad031e0644423411586aa046c50c898d14ba0e5a075c00302ca183c1aa85cf073a1a04020877b0f921f6448d87ac815b0074001881b032623d2033c00300b619ec40e405b894a000c454403f80060c7400e81650fd6221c30a818f070900de1aa825112ba284a00ec35500b600dc083803f003a019c199839c80cf0cc402d403f806e041c472805a806f016c197805b0662000c0b280830c26183c10d803f044600dc1aa824d04a6016c376808302de000c0b2834f1042233c0928481094612f410380eb11ee259c033403f8106000c0b2860f006e184c056861f0876016c376816f06b200041a7860b05e2086414886891042233c0928481097a03ac10982ad0c2223dc19a8901056a159c0ea803f08a103ae15987b306162402056c33300b5019e3b481030b5d016e001816500b6020c30a405b82de00dc02d8067015a041c2898826815b020c01b805b00ce0d54128816f000605942e780ad0606225c086810b122e0a0c3db40ad8106000c0b285cf006e016c0338801021604343ba812b1051020e001816080cf05bc407830311a5016e1ac835513fe0ac202cc5df0bb210042e74037806e0cc402d805902de000c0b28359066e0ac40c58615027e0a1c142801d0236176202dc05911fe21ac02d4059806e0d642808003063a016c00a8120806f000c01b831d00b6048400a805880b7000c18e81651046019c08a861480b305bc00181650316185409f82e9132500de02d816f00b2000c0b28037010602b40758615060a21ac410412182de000c0b288011236221a075c359055e0acc001813f13f20872056c359139623fa041c03702de000c0b2808310fa246c00a889481070054400406782de208c0ca88d080b30dfc1be88d0806f0a7c02d816f0006059417e8333066a0cbc4358877056600dc41188d111fe0dfc0ca860f0106184a01bc2b300b605bc001816506fa00dc32e86130c8615cc21d81cb027e0ff4062827104da196c05683cb0cb2082c24f825705f2114201bc16f06fa0acc02d8059000605941ac800100ce0f5c1f288bf006e251c11b80eb026210f409085670c16031410c82f105aa13143da84a68263000c0b2861d0c66086409f4037806e02b4001816502de03ac02d837d01062412090c003010604fa075c60f0c960ff432440ad80061072033c2b302de000c0b28067015a183c32583fd07be0f6432486010c8e060c17b40ad82de0df402d80830d121a2c4b5849f04aa095c09040838432127a033c0831139016e02c816f000605941ac83550262207c47c88cd1122183c48d831d06660cbc435861311ee09bc10c88fd0c160e5c11b836b00ce0f94041405980060d6402c8865030a0c7438f819680b3055c0b7800302ca056418e818b02fe185402c8993002204fa02cc16f0316000c0b2861500b2016c05685f302c6000c20f81c11256061a056c00302ca18544f8816280b7000c0b2861502de0b1c07883390cc20ff432f89dd0b82016c2f9815d0845016e1ac834f029a03341e9836f0b3d01660b7818b02f6016c2f980590aa602b40fa81f3037e03ac0c3c5c1019a167a02cc00302ca016429f806f010a022c0c3880101be167a02dc00302ca18540b781890c9e0ce433083fd0cbe1ae40ce85530fc6016c29f4189800610840b1c65f07fa0ce4330415982de000c1ac871f0c460b040b1819702fe05ec0ac81890be60ffc20e85f8832f0cd419786de82af05bc001816506b21b5437f87171236065418e832f0e3e116c0ab88a083170bfc182882482b305ec0b7800302ca056446c891b0fbd06260b7800302ca18542f0830502b220aa0c2c16f000605941ac882311a2065430a81150e3e1f143fb8163122205642f0417f82de000c0b287ff10b2246c432417b82de000c0b287dd12361fca0bcc355073a02da0b7c003113e003c390416182c205bc479881882df) (q (ReplayFast.packedGroup 6 0x15c0148993004a013c00d800306b20d541598677010a018c02d804500e201bc04b807b031a010417e833303ae257c2298053073a05e41f2819b007606d402a802b0472262c163803100460082015c04f08a6009c014801d13260094015882d00460fbc07883ab005d00ae014801d132600944ea84870f7d009e00e804f0036009c05e807b0dbe0604116806300dd009e00e8359004a013c026802900360d3c1aa80bd127a01ec36f8181045a13fc527806f023e07b40f8805101fe009c07c839d08a600ec1e8803f00721e3c011882c804f013c0268359069e067c470806107a90076197833b0006006c04d86cd0082009401480ef009e016c012832f0676000c00d809b0d9a00a41aa8339073a0ba405b82eb003a025c0db80f9008226440268359069e01540428a5500c61ff403383d511c200fc3d0816d0fb50096014801b0006009419d832f00961b3404d4025809e00a400d8001132600940608059009604cc45889a7127a015c36f850d00ba293c052806b036a262c0194025809a00a400d802b007a22fc03780c100b2026c0258089066624f4014804b004e00d41ac83d707d200dc2868389034206ec03a843d00fa01fc012856b0c6a182c1fe80b4807b00ac027802900360d6401e83e7030202ec4d189ab012a14340548050807b00a400d803d008e02fc0254047807a0774039403d809e01cc0c081df09fd00ae01580290036000c1ac80bb134624f4366833307c900ae020801d006a0134014801b010e000c02380c1007a012c0ec802b072623ec0cd8389034206d4039822d07ae01d421e807d00fe00942f1856b0c6a163c03c85b080ff00a400d80870c9615bc2f5859700f216e203ec01b010e15cc32e85f10b7e167403cc0c5016607540bb81270e3901d601486490c66196c012c2f1004901ce4d3801a8083000c02040478052006c00183550182011c02581d90d9a00ac199845e80ab00a43c680550f0e1e1413785d480e30b7c00d404f808a013a013c1bf004e1232027c01b0006013c04b809b036e01c2028c02900a226bc02540718336075c03a406f8132006a036ca4111c5019e01480af0b5a1d6c07e87ac80bb006c0308095012e0b5c09d404d80060134211402f814200ba02dc02900360d541894059805226ac00d404f865e01da026c01b038606e404c4029866e00a402681b7003602f41988096809b006c00180bd14ae00a2017c0e7013e00bc35a82330b1d011605e801a808700343ce403f809a00fc2f6402f813e1d2c498802f127d01060f881f5033500fe0268665077e194201cc5f10bc217b42e5809d0bf617e402681c7064a02e2014c01b06620cfc04d401d800607bc0f9819a803700a4007801b003a000c38d86db0da500a600d801d110e063c02d4025843207a426382da8037000c0b2801b004a187c21c8028804b00a4012800302ca006c1eb8389006a0004061856703aa28c200dc01b0186009200dc00302ca006c30f8039067224f201cc0290072009200dc029004a006c01cc28b0095006e00181650002159c0128035007e00e42ff804508ca115c23481d50876031401481dd127a044c0b98a3900e207cc45f817d0b1615a430d85e105f60204051807f003616bc2a4852b004e03fa01cc00302ca00042b381d500520e24012803507be0f6c02286130c3611a445f851b0196031c021832f09ba00e201fc00302ca00042b381d500520e240128035146100a601280c3005200fc03d8025018600da01fc00302ca00a4012835905020a1c19888b3007e19cc30a40378096077401540298006059419c861f06760cdc01485cf005607c430780370716017201bc00302ca00a42e78337067600ac0ee85ff03de0ce430f80010ace0754197835513fe009401a80390a3611a40224029804a041c0148073019500a6083802500060594014853b00de032a014c07d00f100960148025066e274a014c025067e01040128029009e00dc3b98003103a221c0b283550662296413f881b0222016201bc0290082009401b80670026016a033c00302ca173c085808d04fe202201bc041004a007400181650efe1dc40c885cf021a09fc3bd4029808200940018165066200a430a80670eee1dfc17f80370ef1019e033804f0006059401485cf004a042c01b803e80cf000c0b28025066200a430a803700cd00a6020805b146e000c0208028809f010401280030236013c142813f002a016e00e8003070a221a027c11b071200941ca8003067a286419881650002159c30a861f0c320754235852b01ca0fec211861c80830074020818f004a000c0b28355066e0cc419f80370c2618540458549009e09fc127811b0b9e016c150861100c60b2c13080aa80b705440a7404f8006059400e818f004a0cc430a8037007e013c48d83031455013e0128037007e000c0b2801d031e0cc430a80130f960c043bc4041803a00940018165110e0104027833100b618540c980130f61013e00e80250662013c0c980030f62009419f827f023602b4046808f0abd013e01280410662221c00181650c2a09fc08d85cf009e0c0c49088f4809f05444764041804a00de1ac8500805300740c8877f00262032012c08300060594307802506aa094401485cf065e184c4c9800106160ccc19a861f073a1a042b380410f821f34169866e80530d5401282510666) (ReplayFast.packedGroup 6 0x12f423b802101d2059c01e879b025226fa00ec00502a61be400b800b005e0aec00e838113b2133c1ee84d4803b002c15d800d003a140c20782d1099e0de4144401d801a007c1ba8379003900be00286f9002e002c01a802f0702285407488bc806b08d4281840f05a209ac27a837500062312017c01f06ea00bc445401f942a03a4442401d8f2222144448289020213b402c8220800b005c0fe80050fd900661c0837d0e21005e00b800b0032007400780270ea60df417f805506961b3c255824700c50076007816d0016256c23e80270da200e435480530e21006600b8109002e05b4013800f0e5625b43804017914a002c0fe8017006611c41a5802114160ae400c800d003a136c12c875f0eaa1d9c05d819105fe00d200ec03312f214142748489088a007c015803b0cf21fc40c882ff12da269407b814902ea100a00cc1fd0de21aec027802b0d29005e452805700161be400b83750702000c446888b003a00641044017914a1be400581fd0696005c02d896909b5016e01587ec80af015c02d805f110e0e041a584a300c21d8c4cb801913c501861c0834b094625a4481405f90fe01a4032876080b707f402b805b0016221c1c0803906961fb400bc1530572005a02dc87f00d20e0450a802b0fd1015e02b86f10dea013c34a4057801607f401586f10dea27dc35d400b804a21d40058057004a003c45a4057870200940fe86f700a61a8401580550d8d002e0128883004a28a2002c00b0009013e12c8381069613cc251826b073e278a024c10d0909010626f897912ee25bc0ad803d90ae230406486fc806b25944b18107143900c651a827b12a5009601282e303fa1afc4ca803512760cfc018814080771d7c01587e6806b0aa4376402585c6265419f8025124e01da019c38106fa223a013c033004e00d400a800f007a0fac398403585c2009c022803b002a00d41f58a44807f03840274035804e003c383800f002a00fc0708041004e00cc01a83810092013e4bd848309d211e403780f30fdd012602480210e921cbc025c2ed137608fc01688ac80930e040c7844301fa1b1c39780390d4100fe01f8049009e00fc01380450075012602080e1142211cc4b7813702a6009c01a804508da012c00a82e5135a0122025c94b129200545128932807f00fc025804f802a003c1f58702809701c4020404994020082020c015009e00fe3a38027807e017c02e8053001e009c352403f89c201cc030803f01c201040248381002a003c50a869b0e4600e436040498096010600a806100e61384020838100aa003c3528a4500721b2a020c03f01c201cc27080410246012401c8056807f00542708061006601cc02d838100aa00fc0338039001e1b22033c0330d450186039804500d6019c00a84e101c2011452580610072003c36281530572043c4cc89c90e8101ae03984e100660114494806b0ed600e439c87fb01be054c15c810f133227244a6407380be014c02e406b802a24d2032c381132d0186007869e80b7003c384405985a2088c097846e8077003c39b403380ca011401980610076016400a8201063226b416e82c5126e0acc020800f0e461cd40aa805b00561a72030c01500b20174022803300760e0402a83eb00c1016e07e8259133501660198015009f0fac4c2403b802a0ee4007804e806700cc01680350066011401d801500b100ee51480330076005401a804500b301640078027026a014c34e4059801e04d4396403b802a00cc3438059006a0194043804507f2016c020812d001e1af433a870d06f200ea02dc7f50e0a237c06f850305a201ac08b88e880b300cc02d8059004e003c029869880b3011402c4033806a0114039800f00661c0439280790072014c34d403380660054385805300e900ce39b8705002a1cb427380390d3e03f4437873d044213b401982d1044612dc39f4079802a1c8a03ac73300721a92039c05f00ba0e042708055001e1b2a01dc15309be25e44ba897712de05ac0b48a1101a6052406e803a80e3054c1c0805080cb005452283eb00ca1d1a037c477088a033a035c1fd02720dd402a87f480070ec4001406580ca0172033c00f0e490196022802114660054007838108e21cca031c0390d4d018600786c280bf003c022873a80bb003c385405b801e1bfa02cc00f0e2d015e00786bc80a313a4028897480ab054c50a80d712e9014e07e838109d2265c22280d501e9014623b80d701a1013e35f872c809b059c250404b801e1c02024c00f0d2d011e00786e8808b0054522838713da00d600786b2800f001c01a4041801e1c0a01fc00f0e6100f600787448077069402f4039800e00a2000c001027900de0008a3c805b0004016403580022922019c00106bd00c60008064805f00041f0402b80022672014c0011311009e000841a800b0004002402585c6051c4ca402381e6036a010c6d9001e201a00ec2b702aa282c23a401b846a26ea001c00106ba267a000c027005200744c98025009e013400d800306b200041a7835500ae0084011808500b60114037807b149e026c03080a702e2014417e833307aa07e41f2811502be00ec1ce81790056084c10a841906d6094c02481430fb21eb43e480fb08a900ae01282650206038c04985a880470104010801d004e015c0278001008a021403d805d132201aa010c01d004e))) (q (q (ReplayFast.packedGroup 4 0x221a00cc00f1435005e0078a02802b003c27440118696003e00a80110032003c00a83750036005c4a0401b8032003c13d802f008a22aa00cc00f002a0dd400c801b141a005e4f6800d002d006e00780190036011413d88808037003c08e827b00d9003e007801b0702221a00dc8af001f003c00a40198022005637c8015008a009c25486e4802b006400a86f9003609ec187401586fe1be400e894f002a00a449c401d86fe1be400d827b0039006e1bb837b003500a600786ef0fa6003c13d87430e4228940024009910e00c4461802b001200a2015c6f9137a07f44528033100e00ac016804280670dec01288b504d607f4006879d005609f412487ec8063291c455402f80620dfc4a1402d85da22b200fc015004a2912001c3870005007600a8942803300643a1837f0e09005e00b87aa80370dfc3a8400b88b225bc25d819306060414005814a802f0dec3e840138036012a005c04d01210016002802700160df4007874e8017002c00b820f000a004c1be8381001e009c388401380260014005800f004e11f43a94013800a003c0058017000a004c00e816d003e00b40178049007e25f4513874a805f1c2409b86bc803f009c3a6803f0e210076013847d0d6d00164638017141e007437c800b000a00340198153069613a40208a1512ea) (ReplayFast.packedGroup 3 0x22d40018899100e002c0144003919200644578017110e22644038031031e00ac00788c50006006a00bc019115e201c01b88c5110e005c44c4019804200bc01840018fda1be43428683048200a425d8001114a0ae400c89e9005a08bc118832104b9001e00387648007000c0228025117a1be44528233000e00643f64025803e011445a401f803e009201cc039002900fe4b488a4807b22d4012c0250061009e00284ab13ea009a006c00d144a1e72007c00f12c100ee00789a88073003c0374035801e0142019c00f12c900be0078470805b003c105402b801e25ca014c00f12f1009e0078244803b003c4b8401b9196)) (q (ReplayFast.packedGroup 2 0x8c00e400b800a00040038003006a03640a280328013000400280390005001e27080018002001602388508007000c08c884a80070174000c887117200c40018001115e226437c80050022009c0068009002600fa000c8990062000c0008191119213ec45c4001807a0054222803b0eca001c0004003803e) (ReplayFast.packedGroup 0 0x5000e0004001801508f6002401a800b019a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14631 : (runProg 6 (evenMask 217) (s14631,get4 s14631 0) p14631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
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
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h68 h69 h73 h75 h82 h83 h85 h89 h110 h111 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s14631 := ⟨⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7412 u83 83) u89 89),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u113 (R u65 Z1705 65) 113),Z3121,Z4482⟩,⟨⟨(R Z590 u11 11),(R (R Z7569 u83 83) u85 85),(R Z590 u11 11),(R Z590 u11 11)⟩,(R u111 Z2018 111),Z3524,(R Z6425 u83 83)⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R Z7698 u89 89),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,Z2313,Z3866,(R (R Z6819 u68 68) u85 85)⟩,⟨(R u96 Z1445 96),(R u49 Z2700 49),Z4258,(R (R Z7082 u82 82) u83 83)⟩⟩,⟨⟨⟨Z261,(R Z7435 u89 89),Z261,Z261⟩,(R (R Z1817 u67 67) u115 115),(R (R Z3207 u110 110) u128 128),Z4554⟩,⟨⟨Z695,(R Z7590 u83 83),Z695,Z695⟩,Z2084,Z3637,(R Z6724 u68 68)⟩,⟨⟨(R u32 Z1203 32),(R Z7732 u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2350 48),Z3984,(R (R Z6838 u68 68) u89 89)⟩,⟨Z1519,(R Z2864 u54 54),Z4298,(R Z7104 u83 83)⟩⟩,⟨⟨⟨Z320,Z7472,Z320,Z320⟩,Z1871,(R u48 (R u32 Z3284 32) 48),Z4618⟩,⟨⟨(R u111 Z765 111),(R Z7622 u83 83),(R u111 Z765 111),(R u111 Z765 111)⟩,Z2170,Z3708,(R Z6754 u68 68)⟩,⟨⟨(R u96 Z1247 96),(R (R Z7787 u54 54) u118 118),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 (R u111 Z2437 111) 112),Z4118,(R Z6861 u68 68)⟩,⟨(R u96 Z1560 96),Z2962,Z4350,Z7141⟩⟩,⟨⟨⟨Z497,(R (R Z7508 u82 82) u85 85),Z497,Z497⟩,Z1957,Z3460,Z4706⟩,⟨⟨Z993,(R (R (R Z7655 u54 54) u85 85) u118 118),Z993,Z993⟩,(R u111 (R u75 Z2228 75) 111),Z3767,(R (R Z6796 u68 68) u82 82)⟩,⟨(R (R Z1355 u82 82) u89 89),(R u113 Z2556 113),Z4202,(R Z6961 u83 83)⟩,⟨(R u96 Z1605 96),(R (R Z3020 u51 51) u57 57),Z4426,(R Z7205 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z7419 u83 83),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3141,Z4510⟩,⟨⟨Z621,(R (R Z7574 u83 83) u85 85),Z621,Z621⟩,Z2022,Z3561,(R Z6497 u89 89)⟩,⟨⟨Z1149,(R Z7703 u89 89),Z1149,Z1149⟩,(R Z2319 u47 47),Z3874,(R (R Z6823 u68 68) u85 85)⟩,⟨(R u96 Z1457 96),Z2787,Z4268,(R Z7089 u82 82)⟩⟩,⟨⟨⟨Z288,(R Z7440 u89 89),Z288,Z288⟩,Z1822,(R Z3232 u47 47),Z4564⟩,⟨⟨Z705,(R Z7594 u83 83),Z705,Z705⟩,Z2121,Z3665,(R Z6730 u68 68)⟩,⟨⟨(R u32 Z1216 32),Z7742,(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2362 48),Z4002,(R Z6846 u68 68)⟩,⟨(R u32 Z1523 32),(R (R (R Z2890 u104 104) u118 118) u128 128),Z4314,(R Z7111 u85 85)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z7488,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R (R Z1897 u5 5) u33 33),Z3335,Z4642⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z7626 u54 54) u83 83) u118 118),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R Z2183 u108 108) u110 110),Z3735,(R Z6758 u68 68)⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7799,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u48 (R Z2471 u47 47) 48),Z4146,(R Z6867 u68 68)⟩,⟨(R u32 Z1575 32),Z2983,Z4368,Z7148⟩⟩,⟨⟨⟨(R Z509 u73 73),(R Z7522 u82 82),(R Z509 u73 73),(R Z509 u73 73)⟩,(R (R (R Z1976 u104 104) u110 110) u118 118),Z3465,Z4730⟩,⟨⟨Z1005,(R Z7664 u85 85),Z1005,Z1005⟩,(R u111 (R u75 Z2233 75) 111),Z3774,(R (R (R (R Z6801 u54 54) u68 68) u82 82) u118 118)⟩,⟨Z1362,Z2665,Z4212,(R (R Z7004 u54 54) u118 118)⟩,⟨(R u32 Z1639 32),(R Z3051 u115 115),Z4436,(R Z7217 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R Z7424 u85 85),(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,Z1761,Z3155,Z4526⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z7578 u83 83) u89 89),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R u48 Z2035 48),Z3595,Z6535⟩,⟨⟨Z1167,(R Z7709 u89 89),Z1167,Z1167⟩,(R u111 Z2335 111),Z3880,(R (R Z6828 u68 68) u85 85)⟩,⟨Z1484,Z2807,Z4276,(R (R Z7095 u83 83) u85 85)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z7446,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1833,(R Z3236 u47 47),Z4574⟩,⟨⟨Z724,(R Z7608 u83 83),Z724,Z724⟩,(R Z2135 u73 73),Z3675,(R Z6742 u68 68)⟩,⟨⟨(R u96 Z1232 96),Z7755,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 (R u111 Z2429 111) 112),Z4018,(R Z6850 u68 68)⟩,⟨(R u32 Z1535 32),(R u113 Z2924 113),Z4330,(R Z7117 u85 85)⟩⟩,⟨⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R (R Z7496 u54 54) u82 82) u83 83) u118 118),(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,(R Z1923 u69 69),Z3395,Z4662⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z7635 u85 85) u89 89),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z2189,Z3758,(R Z6763 u68 68)⟩,⟨⟨Z1312,(R (R Z7810 u54 54) u118 118),Z1312,Z1312⟩,(R u113 Z2515 113),Z4166,(R Z6880 u68 68)⟩,⟨(R u32 Z1580 32),Z2993,Z4384,(R (R Z7163 u54 54) u118 118)⟩⟩,⟨⟨⟨(R u75 Z548 75),(R Z7533 u82 82),(R u75 Z548 75),(R u75 Z548 75)⟩,Z1990,Z3491,(R (R Z5973 u68 68) u82 82)⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u83 83),(R (R (R Z7678 u54 54) u85 85) u118 118),(R (R (R Z1039 u68 68) u82 82) u83 83),(R (R (R Z1039 u68 68) u82 82) u83 83)⟩,(R u48 Z2247 48),Z3830,(R (R (R Z6806 u68 68) u83 83) u85 85)⟩,⟨(R u75 Z1405 75),(R Z2676 u115 115),Z4226,(R Z7069 u83 83)⟩,⟨(R u96 Z1645 96),(R Z3100 u128 128),Z4446,(R Z7226 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u3 Z151 3),(R (R (R Z7429 u54 54) u85 85) u118 118),(R u3 Z151 3),(R u3 Z151 3)⟩,Z1770,(R Z3182 u54 54),Z4538⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R (R (R Z7583 u54 54) u83 83) u89 89) u118 118),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R u48 Z2045 48),Z3618,(R (R Z6720 u68 68) u89 89)⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z7717 u89 89),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,Z2340,Z3884,(R (R Z6832 u68 68) u89 89)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z2835 u115 115),Z4286,(R Z7100 u83 83)⟩⟩,⟨⟨⟨Z309,Z7459,Z309,Z309⟩,(R (R (R Z1866 u68 68) u104 104) u108 108),(R u111 Z3254 111),Z4598⟩,⟨⟨(R (R Z749 u11 11) u47 47),(R Z7615 u83 83),(R (R Z749 u11 11) u47 47),(R (R Z749 u11 11) u47 47)⟩,Z2145,Z3701,(R (R Z6750 u68 68) u82 82)⟩,⟨⟨(R u96 Z1241 96),Z7775,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 (R u111 Z2433 111) 112),Z4076,(R Z6857 u68 68)⟩,⟨(R u96 Z1549 96),(R u113 Z2936 113),Z4338,(R Z7124 u89 89)⟩⟩,⟨⟨⟨Z471,(R (R (R Z7501 u82 82) u85 85) u89 89),Z471,Z471⟩,Z1931,Z3446,Z4682⟩,⟨⟨(R u3 Z953 3),(R (R Z7640 u85 85) u89 89),(R u3 Z953 3),(R u3 Z953 3)⟩,(R (R Z2212 u11 11) u47 47),Z3762,(R (R (R Z6788 u54 54) u68 68) u118 118)⟩,⟨⟨Z1327,Z7832,Z1327,Z1327⟩,(R u113 Z2519 113),Z4186,(R (R Z6896 u54 54) u118 118)⟩,⟨(R u96 Z1600 96),Z3005,Z4402,Z7169⟩⟩,⟨⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R Z7553 u82 82),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,(R Z2002 u47 47),Z3500,(R Z6181 u83 83)⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z7689 u89 89),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,(R u48 Z2259 48),Z3852,(R (R (R (R Z6813 u54 54) u68 68) u83 83) u118 118)⟩,⟨(R u32 Z1426 32),(R u49 Z2693 49),Z4242,Z7075⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3105,Z4462,(R Z7242 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z7415 u83 83),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1712,(R Z3130 u57 57),Z4490⟩,⟨⟨(R u75 Z594 75),(R (R Z7571 u83 83) u85 85),(R u75 Z594 75),(R u75 Z594 75)⟩,Z2019,Z3525,(R (R (R Z6429 u54 54) u83 83) u118 118)⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R Z7699 u89 89),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,Z2314,Z3868,(R (R Z6820 u68 68) u85 85)⟩,⟨(R u96 Z1446 96),(R u113 Z2718 113),Z4262,(R (R Z7083 u82 82) u85 85)⟩⟩,⟨⟨⟨Z263,(R Z7436 u89 89),Z263,Z263⟩,Z1818,(R (R (R Z3208 u110 110) u118 118) u128 128),Z4556⟩,⟨⟨Z697,(R Z7591 u83 83),Z697,Z697⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3639,(R Z6725 u68 68)⟩,⟨⟨(R u32 Z1206 32),Z7735,(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2359 48),Z3986,(R Z6839 u68 68)⟩,⟨(R u32 Z1520 32),Z2865,Z4302,(R (R Z7107 u85 85) u89 89)⟩⟩,⟨⟨⟨Z336,(R (R Z7482 u54 54) u118 118),Z336,Z336⟩,Z1873,Z3322,Z4626⟩,⟨⟨(R u111 (R u75 Z768 75) 111),(R (R (R Z7623 u54 54) u83 83) u118 118),(R u111 (R u75 Z768 75) 111),(R u111 (R u75 Z768 75) 111)⟩,Z2171,Z3716,(R Z6755 u68 68)⟩,⟨⟨Z1250,(R (R Z7790 u54 54) u118 118),Z1250,Z1250⟩,(R u111 Z2453 111),Z4122,(R Z6862 u68 68)⟩,⟨(R u96 Z1561 96),Z2965,Z4354,Z7143⟩⟩,⟨⟨⟨Z498,(R (R Z7510 u82 82) u85 85),Z498,Z498⟩,(R (R (R Z1971 u104 104) u110 110) u118 118),Z3462,Z4718⟩,⟨⟨Z995,(R Z7659 u85 85),Z995,Z995⟩,(R u75 Z2230 75),Z3769,(R (R Z6797 u68 68) u82 82)⟩,⟨(R (R Z1357 u82 82) u89 89),Z2628,Z4204,(R Z6965 u83 83)⟩,⟨(R u96 Z1606 96),Z3032,Z4430,(R Z7208 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R Z7421 u83 83),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z3152,Z4514⟩,⟨⟨Z622,(R (R Z7575 u83 83) u85 85),Z622,Z622⟩,(R u111 Z2023 111),Z3564,(R Z6499 u89 89)⟩,⟨⟨Z1160,(R Z7704 u89 89),Z1160,Z1160⟩,(R u111 Z2332 111),Z3875,(R (R (R (R Z6824 u54 54) u68 68) u85 85) u118 118)⟩,⟨(R u96 Z1458 96),Z2795,Z4270,(R (R (R Z7090 u54 54) u82 82) u118 118)⟩⟩,⟨⟨⟨Z293,(R Z7441 u89 89),Z293,Z293⟩,Z1826,Z3233,Z4566⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R (R Z7600 u54 54) u83 83) u118 118),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,(R Z2131 u73 73),Z3668,(R (R Z6734 u68 68) u82 82)⟩,⟨⟨(R u32 Z1219 32),Z7747,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2363 48),Z4006,(R Z6847 u68 68)⟩,⟨(R u32 Z1530 32),(R (R Z2891 u104 104) u128 128),Z4318,(R (R (R Z7113 u54 54) u85 85) u118 118)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R (R Z7489 u82 82) u83 83) u85 85),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1899,Z3337,Z4646⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7629 u83 83),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R (R Z2184 u108 108) u110 110),Z3737,(R (R (R Z6759 u54 54) u68 68) u118 118)⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7801,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z4150,(R Z6870 u68 68)⟩,⟨(R u32 Z1576 32),Z2984,Z4370,Z7151⟩⟩,⟨⟨⟨(R Z510 u73 73),(R Z7524 u82 82),(R Z510 u73 73),(R Z510 u73 73)⟩,Z1977,Z3467,Z5383⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u83 83),(R Z7666 u85 85),(R (R (R Z1036 u68 68) u82 82) u83 83),(R (R (R Z1036 u68 68) u82 82) u83 83)⟩,(R u111 (R u75 Z2234 75) 111),Z3794,(R (R Z6802 u68 68) u82 82)⟩,⟨Z1371,Z2671,Z4214,Z7010⟩,⟨(R u32 Z1642 32),Z3054,Z4438,(R Z7220 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R Z7425 u85 85),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,Z1762,Z3157,Z4530⟩,⟨⟨Z654,(R (R Z7579 u83 83) u89 89),Z654,Z654⟩,(R u48 Z2038 48),Z3613,(R (R Z6549 u54 54) u118 118)⟩,⟨⟨Z1184,(R Z7711 u89 89),Z1184,Z1184⟩,(R u111 Z2336 111),Z3881,(R (R Z6829 u68 68) u89 89)⟩,⟨Z1485,Z2822,Z4278,(R (R Z7096 u83 83) u89 89)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z7452,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1834,Z3248,Z4582⟩,⟨⟨(R (R Z746 u11 11) u47 47),(R Z7611 u83 83),(R (R Z746 u11 11) u47 47),(R (R Z746 u11 11) u47 47)⟩,Z2136,Z3682,(R (R (R Z6743 u54 54) u68 68) u118 118)⟩,⟨⟨(R u96 Z1235 96),Z7769,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 (R u111 Z2430 111) 112),Z4026,(R (R (R Z6851 u54 54) u68 68) u118 118)⟩,⟨(R u96 Z1546 96),(R u113 Z2927 113),Z4332,(R Z7119 u89 89)⟩⟩,⟨⟨⟨(R (R (R Z404 u68 68) u80 80) u104 104),(R (R Z7497 u82 82) u83 83),(R (R (R Z404 u68 68) u80 80) u104 104),(R (R (R Z404 u68 68) u80 80) u104 104)⟩,Z1924,Z3397,Z4666⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z7636 u85 85) u89 89),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z2203,Z3759,(R (R Z6781 u68 68) u85 85)⟩,⟨⟨Z1315,(R (R Z7811 u54 54) u118 118),Z1315,Z1315⟩,(R u113 Z2516 113),Z4170,(R Z6883 u68 68)⟩,⟨(R u32 Z1581 32),Z2996,Z4386,(R (R Z7166 u54 54) u118 118)⟩⟩,⟨⟨⟨(R u75 Z557 75),(R (R (R Z7534 u54 54) u82 82) u118 118),(R u75 Z557 75),(R u75 Z557 75)⟩,Z1993,Z3493,(R (R Z5977 u68 68) u83 83)⟩,⟨⟨Z1044,(R (R (R Z7681 u54 54) u85 85) u118 118),Z1044,Z1044⟩,(R u48 Z2248 48),Z3831,(R (R (R Z6807 u68 68) u83 83) u89 89)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z2677 u115 115),Z4230,(R Z7070 u85 85)⟩,⟨(R u96 Z1648 96),(R (R Z3101 u108 108) u128 128),Z4450,(R (R Z7227 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z7430 u85 85),Z158,Z158⟩,(R u3 Z1783 3),(R Z3184 u54 54),Z4542⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z7584 u83 83) u89 89),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R u48 Z2048 48),Z3619,(R Z6721 u68 68)⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z7720 u89 89),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,Z2341,Z3885,(R (R Z6833 u68 68) u89 89)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z2836 u115 115),Z4288,(R Z7101 u83 83)⟩⟩,⟨⟨⟨Z310,Z7460,Z310,Z310⟩,(R (R Z1867 u68 68) u104 104),(R u48 (R u32 Z3274 32) 48),Z4602⟩,⟨⟨(R u75 Z761 75),(R Z7617 u83 83),(R u75 Z761 75),(R u75 Z761 75)⟩,Z2146,Z3703,(R (R Z6751 u68 68) u83 83)⟩,⟨⟨(R u96 Z1242 96),Z7780,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 (R u111 Z2434 111) 112),Z4078,(R (R (R Z6858 u54 54) u68 68) u118 118)⟩,⟨(R u96 Z1557 96),Z2946,Z4342,(R (R Z7132 u54 54) u118 118)⟩⟩,⟨⟨⟨Z472,(R (R Z7503 u82 82) u85 85),Z472,Z472⟩,Z1937,Z3451,Z4686⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R Z7641 u85 85) u89 89),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,(R (R Z2214 u11 11) u47 47),Z3763,(R Z6792 u68 68)⟩,⟨⟨Z1333,(R (R Z7845 u54 54) u118 118),Z1333,Z1333⟩,(R (R u113 Z2521 113) u115 115),Z4190,Z6897⟩,⟨(R u96 Z1601 96),Z3006,Z4406,Z7170⟩⟩,⟨⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R (R (R Z7557 u54 54) u82 82) u118 118),(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,Z2015,Z3506,(R (R Z6349 u82 82) u83 83)⟩,⟨⟨Z1095,(R Z7691 u89 89),Z1095,Z1095⟩,(R u48 Z2261 48),Z3854,(R (R Z6814 u68 68) u83 83)⟩,⟨(R u32 Z1432 32),(R u49 Z2694 49),Z4246,Z7078⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3108,Z4466,Z7266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R Z7416 u83 83),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z1723,Z3134,Z4496⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R (R Z7572 u83 83) u85 85),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,(R u111 Z2020 111),Z3559,(R (R (R Z6431 u54 54) u83 83) u118 118)⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z7700 u54 54) u89 89) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,Z2315,Z3870,(R (R Z6821 u68 68) u85 85)⟩,⟨(R u96 Z1451 96),(R u113 Z2719 113),Z4264,(R Z7086 u82 82)⟩⟩,⟨⟨⟨Z267,(R Z7437 u89 89),Z267,Z267⟩,Z1820,(R (R (R Z3210 u110 110) u118 118) u128 128),Z4558⟩,⟨⟨Z702,(R (R (R Z7592 u54 54) u83 83) u118 118),Z702,Z702⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3641,(R (R (R Z6726 u54 54) u68 68) u118 118)⟩,⟨⟨(R u32 Z1210 32),(R (R Z7736 u54 54) u118 118),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2360 48),Z3994,(R Z6840 u68 68)⟩,⟨(R u32 Z1521 32),Z2873,Z4310,(R Z7108 u85 85)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z7484,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R (R Z1894 u5 5) u33 33),Z3328,Z4634⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z7624 u54 54) u83 83) u118 118),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2172,Z3719,(R Z6756 u68 68)⟩,⟨⟨Z1255,Z7792,Z1255,Z1255⟩,(R u48 Z2461 48),Z4134,(R Z6863 u68 68)⟩,⟨Z1572,(R (R Z2970 u50 50) u57 57),Z4358,Z7145⟩⟩,⟨⟨⟨Z500,(R (R Z7514 u82 82) u89 89),Z500,Z500⟩,(R (R Z1972 u104 104) u110 110),Z3463,Z4722⟩,⟨⟨Z997,(R Z7660 u85 85),Z997,Z997⟩,(R u75 Z2231 75),Z3771,(R (R Z6798 u68 68) u82 82)⟩,⟨(R (R Z1358 u82 82) u89 89),Z2646,Z4206,(R (R (R Z6966 u54 54) u83 83) u118 118)⟩,⟨(R u32 Z1630 32),(R Z3046 u115 115),Z4432,(R Z7212 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R Z7422 u83 83),(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,Z1749,Z3153,Z4516⟩,⟨⟨Z628,(R (R Z7576 u83 83) u85 85),Z628,Z628⟩,(R Z2026 u104 104),Z3566,(R Z6525 u89 89)⟩,⟨⟨Z1161,(R Z7705 u89 89),Z1161,Z1161⟩,(R u111 Z2333 111),Z3876,(R (R Z6825 u68 68) u85 85)⟩,⟨Z1466,Z2796,Z4272,(R Z7091 u82 82)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z7442 u89 89),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1828,(R Z3234 u47 47),Z4568⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R Z7605 u83 83),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,(R Z2133 u73 73),Z3670,(R (R Z6735 u68 68) u83 83)⟩,⟨⟨(R u32 Z1221 32),Z7753,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2364 48),Z4012,(R Z6848 u68 68)⟩,⟨(R u32 Z1532 32),(R (R (R Z2892 u104 104) u118 118) u128 128),Z4322,(R Z7114 u85 85)⟩⟩,⟨⟨⟨Z377,(R (R (R Z7490 u82 82) u83 83) u89 89),Z377,Z377⟩,(R Z1920 u69 69),Z3339,Z4650⟩,⟨⟨Z894,(R (R Z7633 u85 85) u89 89),Z894,Z894⟩,(R (R Z2185 u108 108) u110 110),Z3741,(R Z6761 u68 68)⟩,⟨⟨Z1307,Z7806,Z1307,Z1307⟩,(R u113 Z2509 113),Z4154,(R Z6873 u68 68)⟩,⟨(R u32 Z1577 32),Z2985,Z4374,Z7154⟩⟩,⟨⟨⟨(R u75 Z544 75),(R Z7525 u82 82),(R u75 Z544 75),(R u75 Z544 75)⟩,Z1978,Z3488,Z5385⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R Z7669 u85 85),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,(R u75 Z2235 75),Z3823,(R (R Z6803 u68 68) u82 82)⟩,⟨Z1375,Z2672,Z4218,(R (R Z7022 u54 54) u118 118)⟩,⟨(R u96 Z1643 96),Z3075,Z4442,(R (R (R Z7222 u54 54) u83 83) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R Z7426 u85 85),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,Z1763,(R Z3179 u54 54),Z4534⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z7580 u83 83) u89 89),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R u48 Z2039 48),Z3614,(R (R Z6718 u68 68) u83 83)⟩,⟨⟨Z1194,(R (R (R Z7713 u54 54) u89 89) u118 118),Z1194,Z1194⟩,(R u111 Z2337 111),Z3882,(R (R Z6830 u68 68) u89 89)⟩,⟨Z1486,Z2823,Z4280,(R Z7097 u83 83)⟩⟩,⟨⟨⟨Z300,Z7453,Z300,Z300⟩,Z1847,(R u111 Z3249 111),Z4586⟩,⟨⟨(R (R Z747 u11 11) u47 47),(R (R (R Z7613 u54 54) u83 83) u118 118),(R (R Z747 u11 11) u47 47),(R (R Z747 u11 11) u47 47)⟩,Z2141,Z3684,(R Z6744 u68 68)⟩,⟨⟨(R u96 Z1236 96),Z7770,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 (R u111 Z2431 111) 112),Z4030,(R Z6853 u68 68)⟩,⟨(R u96 Z1547 96),(R u113 Z2930 113),Z4334,(R Z7120 u89 89)⟩⟩,⟨⟨⟨(R (R (R Z405 u68 68) u80 80) u104 104),(R (R Z7499 u82 82) u83 83),(R (R (R Z405 u68 68) u80 80) u104 104),(R (R (R Z405 u68 68) u80 80) u104 104)⟩,Z1925,Z3418,Z4670⟩,⟨⟨(R u3 Z942 3),(R (R (R (R Z7638 u54 54) u85 85) u89 89) u118 118),(R u3 Z942 3),(R u3 Z942 3)⟩,(R Z2210 u47 47),Z3760,(R (R Z6782 u68 68) u89 89)⟩,⟨⟨Z1316,Z7817,Z1316,Z1316⟩,(R u113 Z2517 113),Z4178,(R Z6888 u83 83)⟩,⟨(R u32 Z1582 32),Z2997,Z4390,Z7167⟩⟩,⟨⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R (R (R Z7547 u54 54) u82 82) u118 118),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,Z1996,Z3495,(R (R Z5983 u68 68) u85 85)⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z7684 u85 85),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,(R u48 Z2253 48),Z3842,(R (R Z6808 u68 68) u83 83)⟩,⟨(R u32 Z1414 32),Z2681,Z4234,(R Z7071 u89 89)⟩,⟨(R u96 Z1649 96),(R (R Z3103 u108 108) u128 128),Z4452,(R Z7230 u85 85)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z7433 u85 85),Z161,Z161⟩,(R (R Z1814 u67 67) u115 115),(R (R (R Z3205 u110 110) u118 118) u128 128),Z4546⟩,⟨⟨Z671,(R (R Z7586 u83 83) u89 89),Z671,Z671⟩,(R u48 Z2050 48),Z3620,(R Z6722 u68 68)⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R (R (R Z7726 u54 54) u89 89) u118 118),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,(R Z2346 u110 110),Z3886,(R (R (R (R Z6834 u54 54) u68 68) u89 89) u118 118)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z2839 u115 115),Z4290,(R (R (R Z7102 u54 54) u83 83) u118 118)⟩⟩,⟨⟨⟨(R u3 Z317 3),Z7466,(R u3 Z317 3),(R u3 Z317 3)⟩,(R (R (R Z1869 u68 68) u104 104) u108 108),(R u48 (R u32 Z3280 32) 48),Z4604⟩,⟨⟨(R u111 (R u75 Z763 75) 111),(R (R (R Z7618 u54 54) u83 83) u118 118),(R u111 (R u75 Z763 75) 111),(R u111 (R u75 Z763 75) 111)⟩,Z2156,Z3704,(R (R Z6752 u68 68) u85 85)⟩,⟨⟨(R u96 Z1244 96),Z7781,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 (R u111 Z2435 111) 112),Z4080,(R Z6859 u68 68)⟩,⟨(R u96 Z1558 96),Z2958,Z4344,Z7133⟩⟩,⟨⟨⟨Z478,(R (R Z7505 u82 82) u85 85),Z478,Z478⟩,(R Z1948 u54 54),Z3452,Z4690⟩,⟨⟨Z990,(R Z7648 u85 85),Z990,Z990⟩,(R u111 Z2226 111),Z3764,(R (R (R Z6794 u68 68) u82 82) u85 85)⟩,⟨Z1352,(R u113 Z2550 113),Z4194,(R (R (R Z6954 u54 54) u82 82) u118 118)⟩,⟨(R u96 Z1603 96),Z3009,Z4410,(R Z7191 u89 89)⟩⟩,⟨⟨⟨Z565,(R (R (R Z7567 u83 83) u85 85) u89 89),Z565,Z565⟩,Z2016,Z3521,(R (R Z6355 u82 82) u85 85)⟩,⟨⟨Z1101,(R Z7693 u89 89),Z1101,Z1101⟩,Z2295,Z3860,(R (R Z6817 u68 68) u83 83)⟩,⟨(R u96 Z1440 96),(R u49 Z2698 49),Z4250,Z7080⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3109,Z4468,Z7280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z66 65),(R (R (R Z7418 u54 54) u83 83) u118 118),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z3135,Z4498⟩,⟨⟨Z618,(R (R (R (R Z7573 u54 54) u83 83) u85 85) u118 118),Z618,Z618⟩,(R u111 Z2021 111),Z3560,(R (R (R Z6473 u54 54) u85 85) u118 118)⟩,⟨⟨Z1148,(R Z7701 u89 89),Z1148,Z1148⟩,(R Z2318 u47 47),Z3873,(R (R Z6822 u68 68) u85 85)⟩,⟨(R u96 Z1456 96),(R u113 Z2724 113),Z4266,(R Z7087 u82 82)⟩⟩,⟨⟨⟨Z287,(R (R (R Z7439 u54 54) u89 89) u118 118),Z287,Z287⟩,Z1821,Z3211,Z4562⟩,⟨⟨Z703,(R Z7593 u83 83),Z703,Z703⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3661,(R Z6729 u68 68)⟩,⟨⟨(R u32 Z1212 32),Z7741,(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2361 48),Z3998,(R Z6842 u68 68)⟩,⟨(R u32 Z1522 32),(R (R (R Z2887 u104 104) u118 118) u128 128),Z4312,(R Z7109 u85 85)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z7485,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R (R Z1896 u5 5) u33 33),Z3333,Z4638⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z7625 u54 54) u83 83) u118 118),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2182,Z3721,(R Z6757 u68 68)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7796,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u48 Z2469 48),Z4138,(R (R (R Z6864 u54 54) u68 68) u118 118)⟩,⟨(R u32 Z1574 32),Z2973,Z4366,(R (R Z7147 u54 54) u118 118)⟩⟩,⟨⟨⟨Z501,(R (R Z7515 u82 82) u89 89),Z501,Z501⟩,(R (R (R Z1974 u104 104) u110 110) u118 118),Z3464,Z4726⟩,⟨⟨Z999,(R Z7663 u85 85),Z999,Z999⟩,(R u111 Z2232 111),Z3773,(R (R Z6800 u68 68) u82 82)⟩,⟨Z1360,(R (R Z2649 u50 50) u51 51),Z4210,(R Z6970 u83 83)⟩,⟨(R u32 Z1631 32),(R Z3049 u115 115),Z4434,(R (R Z7215 u83 83) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R (R Z7423 u85 85) u89 89),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,Z1759,Z3154,Z4522⟩,⟨⟨Z634,(R (R Z7577 u83 83) u85 85),Z634,Z634⟩,(R u48 Z2032 48),Z3589,Z6533⟩,⟨⟨Z1164,(R Z7708 u89 89),Z1164,Z1164⟩,(R u111 Z2334 111),Z3878,(R (R Z6827 u68 68) u85 85)⟩,⟨Z1483,Z2797,Z4274,(R Z7092 u82 82)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z7445,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1831,(R Z3235 u47 47),Z4570⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R (R (R Z7607 u54 54) u83 83) u118 118),(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,(R Z2134 u73 73),Z3672,(R (R Z6736 u68 68) u85 85)⟩,⟨⟨(R u96 Z1229 96),(R (R Z7754 u54 54) u118 118),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 (R u111 Z2428 111) 112),Z4016,(R Z6849 u68 68)⟩,⟨(R u32 Z1534 32),(R u113 Z2921 113),Z4326,(R Z7115 u85 85)⟩⟩,⟨⟨⟨Z378,(R (R Z7491 u82 82) u83 83),Z378,Z378⟩,(R Z1922 u69 69),Z3392,Z4654⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z7634 u85 85) u89 89),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R (R Z2188 u108 108) u110 110),Z3756,(R Z6762 u68 68)⟩,⟨⟨Z1309,(R (R Z7808 u54 54) u118 118),Z1309,Z1309⟩,(R u113 Z2510 113),Z4158,(R (R (R Z6877 u54 54) u68 68) u118 118)⟩,⟨(R u32 Z1578 32),Z2991,Z4378,Z7157⟩⟩,⟨⟨⟨(R u75 Z545 75),(R Z7528 u82 82),(R u75 Z545 75),(R u75 Z545 75)⟩,Z1989,Z3489,Z5398⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u83 83),(R Z7672 u85 85),(R (R (R Z1038 u68 68) u82 82) u83 83),(R (R (R Z1038 u68 68) u82 82) u83 83)⟩,(R u48 Z2243 48),Z3829,(R (R Z6805 u68 68) u82 82)⟩,⟨(R u75 Z1396 75),Z2674,Z4222,(R (R Z7027 u54 54) u118 118)⟩,⟨(R u96 Z1644 96),Z3080,Z4444,(R Z7224 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),(R Z7427 u85 85),(R u3 Z150 3),(R u3 Z150 3)⟩,Z1765,Z3181,Z4536⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z7581 u83 83) u89 89),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R u48 Z2041 48),Z3615,(R (R Z6719 u68 68) u85 85)⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z7714 u89 89),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,Z2338,Z3883,(R (R Z6831 u68 68) u89 89)⟩,⟨Z1490,(R Z2834 u115 115),Z4282,(R Z7098 u83 83)⟩⟩,⟨⟨⟨Z308,Z7454,Z308,Z308⟩,(R (R Z1865 u104 104) u108 108),(R u111 Z3251 111),Z4588⟩,⟨⟨(R Z748 u47 47),(R Z7614 u83 83),(R Z748 u47 47),(R Z748 u47 47)⟩,Z2144,Z3697,(R Z6747 u68 68)⟩,⟨⟨(R u96 Z1238 96),Z7774,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 (R u111 Z2432 111) 112),Z4046,(R Z6856 u68 68)⟩,⟨(R u96 Z1548 96),(R u113 Z2933 113),Z4336,(R Z7121 u89 89)⟩⟩,⟨⟨⟨Z459,(R (R Z7500 u82 82) u83 83),Z459,Z459⟩,Z1929,Z3434,Z4678⟩,⟨⟨(R u3 Z944 3),(R (R Z7639 u85 85) u89 89),(R u3 Z944 3),(R u3 Z944 3)⟩,(R (R Z2211 u11 11) u47 47),Z3761,(R Z6783 u68 68)⟩,⟨⟨Z1317,Z7828,Z1317,Z1317⟩,(R u113 Z2518 113),Z4182,(R Z6889 u85 85)⟩,⟨(R u96 Z1599 96),Z2999,Z4398,Z7168⟩⟩,⟨⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R Z7549 u82 82),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,(R Z2001 u47 47),Z3496,(R Z6005 u68 68)⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z7688 u89 89),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,(R u48 Z2254 48),Z3847,(R (R Z6811 u68 68) u83 83)⟩,⟨(R u32 Z1424 32),(R u49 Z2692 49),Z4238,Z7074⟩,⟨(R u96 Z1652 96),(R (R Z3104 u108 108) u128 128),Z4458,(R Z7240 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z247,(R Z7434 u89 89),Z247,Z247⟩,(R (R Z1815 u67 67) u115 115),(R (R Z3206 u118 118) u128 128),Z4550⟩,⟨⟨Z694,(R (R Z7587 u83 83) u89 89),Z694,Z694⟩,Z2083,Z3632,(R Z6723 u68 68)⟩,⟨⟨Z1201,(R Z7728 u89 89),Z1201,Z1201⟩,(R u48 Z2349 48),Z3982,(R (R Z6836 u68 68) u89 89)⟩,⟨(R (R Z1518 u85 85) u89 89),Z2840,Z4294,(R Z7103 u83 83)⟩⟩,⟨⟨⟨(R u3 Z318 3),Z7467,(R u3 Z318 3),(R u3 Z318 3)⟩,(R (R (R Z1870 u68 68) u104 104) u108 108),(R u48 (R u32 Z3283 32) 48),Z4614⟩,⟨⟨Z764,(R Z7619 u83 83),Z764,Z764⟩,Z2162,Z3706,(R (R Z6753 u68 68) u89 89)⟩,⟨⟨(R u96 Z1245 96),Z7783,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 (R u111 Z2436 111) 112),Z4102,(R Z6860 u68 68)⟩,⟨(R u96 Z1559 96),Z2959,Z4346,Z7138⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z7506 u82 82) u85 85),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R Z1950 u54 54),Z3456,Z4702⟩,⟨⟨Z992,(R Z7652 u85 85),Z992,Z992⟩,(R u111 Z2227 111),Z3765,(R (R (R Z6795 u68 68) u82 82) u89 89)⟩,⟨(R (R Z1354 u82 82) u89 89),(R u113 Z2551 113),Z4198,(R (R Z6959 u83 83) u85 85)⟩,⟨(R u96 Z1604 96),Z3018,Z4418,Z7199⟩⟩,⟨⟨⟨(R Z588 u11 11),(R (R Z7568 u83 83) u85 85),(R Z588 u11 11),(R Z588 u11 11)⟩,(R u111 Z2017 111),Z3522,(R Z6393 u82 82)⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z7697 u89 89),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,Z2312,Z3861,(R (R (R Z6818 u68 68) u85 85) u89 89)⟩,⟨(R u96 Z1444 96),(R u49 Z2699 49),Z4254,Z7081⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3115,Z4470,(R (R Z7400 u82 82) u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14631 ok14631)
