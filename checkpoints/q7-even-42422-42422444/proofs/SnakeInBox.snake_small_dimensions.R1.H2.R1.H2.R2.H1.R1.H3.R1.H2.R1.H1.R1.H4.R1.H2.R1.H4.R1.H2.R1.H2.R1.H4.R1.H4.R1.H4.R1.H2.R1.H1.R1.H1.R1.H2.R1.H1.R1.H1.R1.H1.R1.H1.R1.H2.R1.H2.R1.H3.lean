import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s29238 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3211639) (lf 286725) (lf 286725)) (node (lf 131404458745999) (lf 8043600158137004769310) (lf 131404458745999) (lf 131404458745999)) (node (lf 1531274456747122770) (lf 9298122900026426048596) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 134706483601589) (lf 108861986488346) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10671497359) (lf 1135026961187029027) (lf 10671497359) (lf 10671497359)) (node (lf 16711622837) (lf 7527082324569524437036) (lf 16711622837) (lf 16711622837)) (node (lf 6241869907) (lf 9529729038) (lf 6241869907) (lf 6241869907)) (node (lf 114852675792889672658288700) (lf 135255903092846) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12416393367) (lf 6641539518842936737816) (lf 12416393367) (lf 12416393367)) (node (lf 1564849) (lf 954858786970566702) (lf 1564849) (lf 1564849)) (node (lf 729121) (lf 1157554859894734918) (lf 729121) (lf 729121)) (lf 3277079)) (node (node (lf 1319069) (lf 8043537106642709839900) (lf 1319069) (lf 1319069)) (node (lf 7315628109) (lf 8043699252721969889338) (lf 7315628109) (lf 7315628109)) (node (lf 130307900154029) (lf 84671790792716) (lf 130307900154029) (lf 130307900154029)) (lf 3293511))) (node (node (node (lf 9740205152083657170948) (lf 3416479) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11879686313) (lf 9298077834343338311710) (lf 11879686313) (lf 11879686313)) (node (lf 48934106587207) (lf 1117012562812010586) (lf 48934106587207) (lf 48934106587207)) (node (lf 1684415537923153974) (lf 137449960325156) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 26939175837705) (lf 6862891436130552741904) (lf 26939175837705) (lf 26939175837705)) (node (lf 1548349) (lf 7527172396562072010796) (lf 1548349) (lf 1548349)) (node (lf 999920078253867162) (lf 1157559254720086038) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 115457138711704186634616894) (lf 9076743949046417866822) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12550660251) (lf 7822239225953552613400) (lf 12550660251) (lf 12550660251)) (node (lf 1671368) (lf 7600896326860307644468) (lf 1671368) (lf 1671368)) (node (lf 1712289) (lf 1157562559026380908) (lf 1712289) (lf 1712289)) (lf 3490077)) (node (node (lf 12282355881) (lf 7896026204447548293148) (lf 12282355881) (lf 12282355881)) (node (lf 61028197523471) (lf 9298140900131284402234) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438094895) (lf 9224470992137856385036) (lf 69826438094895) (lf 69826438094895)) (lf 3277139))) (node (node (node (lf 1155085) (lf 783705503086960656) (lf 1155085) (lf 1155085)) (node (lf 12416622757) (lf 1134993975972691998) (lf 12416622757) (lf 12416622757)) (node (lf 135804116164807) (lf 9127075848) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445145505848) (lf 9224480012531250675748) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12080873624) (lf 774698309201002512) (lf 12080873624) (lf 12080873624)) (node (lf 16980091061) (lf 8855419034664868462636) (lf 16980091061) (lf 16980091061)) (node (lf 14832853197) (lf 1056818) (lf 14832853197) (lf 14832853197)) (lf 3285391)) (node (node (lf 14832345229) (lf 7896161310237346398232) (lf 14832345229) (lf 14832345229)) (node (lf 57729796874311) (lf 7896161325630509187124) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803241) (lf 7748272096877392019464) (lf 136905372803241) (lf 136905372803241)) (lf 3359023)) (node (node (lf 12416524425) (lf 8855355975473992138780) (lf 12416524425) (lf 12416524425)) (node (lf 5436465169) (lf 9298122893429356281928) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991998988336) (lf 137448483930126) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3473761))) (node (node (node (lf 13758734477) (lf 1080959575597105187) (lf 13758734477) (lf 13758734477)) (node (lf 3825655861) (lf 7600959370658021179432) (lf 3825655861) (lf 3825655861)) (node (lf 8120901717) (lf 1157507577001721868) (lf 8120901717) (lf 8120901717)) (node (lf 13946297033705294348346) (lf 127557442535506) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 100615985504407) (lf 1116971880881782800) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819292335) (lf 9297996778346138517550) (lf 12819292335) (lf 12819292335)) (node (lf 8523604047) (lf 17248927854) (lf 8523604047) (lf 8523604047)) (lf 3178765)) (node (node (lf 86441664369572614550765582) (lf 6715326497336932417564) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 15638077641) (lf 900819989488533558) (lf 15638077641) (lf 15638077641)) (node (lf 16040960235) (lf 127552476479496) (lf 16040960235) (lf 16040960235)) (lf 3506487)) (node (node (lf 130304812884109) (lf 8043537107742221467678) (lf 130304812884109) (lf 130304812884109)) (node (lf 16174948497) (lf 1135019264740130892) (lf 16174948497) (lf 16174948497)) (node (lf 16577880275) (lf 84672461881366) (lf 16577880275) (lf 16577880275)) (lf 3178861)))) (node (node (node (node (lf 2483134469) (lf 3408249) (lf 2483134469) (lf 2483134469)) (node (lf 3288719401) (lf 7527109338470707314718) (lf 3288719401) (lf 3288719401)) (node (lf 14564368595) (lf 1080980467258097748) (lf 14564368595) (lf 14564368595)) (node (lf 139104664330421) (lf 130852219371546) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 113811198713999) (lf 1135043453861691427) (lf 113811198713999) (lf 113811198713999)) (node (lf 1531963) (lf 8043591158634331406380) (lf 1531963) (lf 1531963)) (node (lf 67626341195803) (lf 1157533965415399438) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067245789) (lf 137455463252086) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 32437673631771) (lf 7895918115857467949080) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548465) (lf 9298239972726016966702) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 1157554860700041298) (lf 1827033) (lf 1827033)) (lf 3424537)) (node (node (lf 417827) (lf 7527046286976412385308) (lf 417827) (lf 417827)) (node (lf 14027432077) (lf 8043708259921224646714) (lf 14027432077) (lf 14027432077)) (node (lf 139104127393965) (lf 9224110704167666089996) (lf 139104127393965) (lf 139104127393965)) (lf 3457353))) (node (node (node (lf 110512261177481) (lf 3539325) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686377) (lf 927828393113272350) (lf 16174686377) (lf 16174686377)) (node (lf 65427317907479) (lf 1135043453995942008) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775308983) (lf 1098968476816916516) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 82209907429036952849072136) (lf 702640715162943504) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107771) (lf 9298077842039919706156) (lf 8389107771) (lf 8389107771)) (node (lf 1126021967331868826) (lf 10805788698) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 1056895)) (node (node (lf 981886983952629915) (lf 7896044216647034552344) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 47834058006599) (lf 7527172400960118521908) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990891) (lf 1126035157578367094) (lf 1990891) (lf 1990891)) (lf 3178789)) (node (node (lf 1491118) (lf 7527109337371195686940) (lf 1491118) (lf 1491118)) (node (lf 114912858267791) (lf 9298276008120105762874) (lf 114912858267791) (lf 114912858267791)) (node (lf 13503584176538449985582) (lf 8559964868217642598414) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3424597))) (node (node (node (lf 42333143965709) (lf 1134986279256350736) (lf 42333143965709) (lf 42333143965709)) (node (lf 16443154597) (lf 7379481348182792060968) (lf 16443154597) (lf 16443154597)) (node (lf 122609976533143) (lf 891801246032773128) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445854497302812360920) (lf 15838576690) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14228553884) (lf 7527109330774125920272) (lf 14228553884) (lf 14228553884)) (node (lf 9298010295745849426076) (lf 9298276000423524368428) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16980353237) (lf 17248600134) (lf 16980353237) (lf 16980353237)) (lf 3350935)) (node (node (lf 34636696870935) (lf 8043744270026546003992) (lf 34636696870935) (lf 34636696870935)) (node (lf 57729259986953) (lf 8043744285419708792884) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355549880488) (lf 82472499068936) (lf 136355549880488) (lf 136355549880488)) (lf 3162419)) (node (node (lf 8560118009301034107016) (lf 927827293601644572) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7583965257) (lf 1135017065716875336) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107217) (lf 1107963581577969678) (lf 132507192107217) (lf 132507192107217)) (lf 3162467))) (node (node (node (lf 112711552966797) (lf 1080963973643681827) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825639465) (lf 918826691416653864) (lf 3825639465) (lf 3825639465)) (node (lf 8120901657) (lf 10805673996) (lf 8120901657) (lf 8120901657)) (node (lf 1135045111048913082) (lf 135254024044626) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 100066162573463) (lf 6346382606463792283672) (lf 100066162573463) (lf 100066162573463)) (node (lf 516157) (lf 9150485876150976970798) (lf 516157) (lf 516157)) (node (lf 14967070927) (lf 16510099574) (lf 14967070927) (lf 14967070927)) (lf 3326221)) (node (node (lf 105014031999119) (lf 7600770212876601507868) (lf 105014031999119) (lf 105014031999119)) (node (lf 15638012041) (lf 927841587252805686) (lf 15638012041) (lf 15638012041)) (node (lf 68727060930637) (lf 135249057988616) (lf 68727060930637) (lf 68727060930637)) (lf 3350935)) (node (node (lf 1062952877965025420) (lf 9297933719155262193694) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 185823237144659) (lf 8855401038958056620110) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727597867093) (lf 115458787917846) (lf 68727597867093) (lf 68727597867093)) (lf 3285391)))) (node (node (node (node (lf 40133852209157) (lf 3506553) (lf 40133852209157) (lf 40133852209157)) (node (lf 7583703085) (lf 8043618172535514284062) (lf 7583703085) (lf 7583703085)) (node (lf 1745107) (lf 981902374967394390) (lf 1745107) (lf 1745107)) (node (lf 1135041812513849524) (lf 11006263332) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 113811198828687) (lf 6346364587667236257808) (lf 113811198828687) (lf 113811198828687)) (node (lf 138001394393243) (lf 7600878308063751618604) (lf 138001394393243) (lf 138001394393243)) (node (lf 8255135771) (lf 1157555955648282638) (lf 8255135771) (lf 8255135771)) (node (lf 9445872513900345000124) (lf 1107994367903711282) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1270046982769180699) (lf 7527046284777389129752) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1515681) (lf 1135002772065714222) (lf 1515681) (lf 1515681)) (node (lf 1810649) (lf 1157554862176436328) (lf 1810649) (lf 1810649)) (lf 3195163)) (node (node (lf 10773096719422698307588) (lf 774704906270769180) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1062970472298815628) (lf 7896161328929044070458) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1135037413930401964) (lf 127552744914956) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3260747))) (node (node (node (lf 109962438246537) (lf 3441023) (lf 109962438246537) (lf 109962438246537)) (node (lf 1378133375302656034) (lf 8043744273325080887326) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 103367511432038939215052822) (lf 141303619682337) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136356019486902) (lf 8560235096289913225252) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 7674566190327676371080) (lf 7526983229984559317008) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094009373) (lf 8043708252224643252268) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 1157559254988521498) (lf 6241869853) (lf 6241869853)) (lf 2105597)) (node (node (lf 10478020867438799962124) (lf 7896107267041817853976) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 179226167279687) (lf 7600977391653600460852) (lf 179226167279687) (lf 179226167279687)) (node (lf 66528037642281) (lf 8559919828922833928200) (lf 66528037642281) (lf 66528037642281)) (lf 3309861)) (node (node (lf 10920940896786848227336) (lf 8855274910680699322396) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 131406606491791) (lf 9150503904843137646664) (lf 131406606491791) (lf 131406606491791)) (node (lf 131407411798191) (lf 9529868302) (lf 131407411798191) (lf 131407411798191)) (lf 3359063))) (node (node (node (lf 9887797112474236461060) (lf 783713199668355102) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11437260579666835947542) (lf 9150368779262130241576) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 8191327264458147414166) (lf 1157552656710696968) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854496202495295672) (lf 16778215474) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 47830836387863) (lf 7600977371862391160848) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341883) (lf 7822230230848925761582) (lf 8523341883) (lf 8523341883)) (node (lf 16980353181) (lf 17248698450) (lf 16980353181) (lf 16980353181)) (lf 3514795)) (node (node (lf 52231030431771) (lf 981868290106933272) (lf 52231030431771) (lf 52231030431771)) (node (lf 14027399367) (lf 9298140896832749518900) (lf 14027399367) (lf 14027399367)) (node (lf 1117024664621220008) (lf 84671522357256) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3309875)) (node (node (lf 11068532865974057410572) (lf 8855419025868775440412) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14027448521) (lf 7896161338824648720460) (lf 14027448521) (lf 14027448521)) (node (lf 9445818464107210014896) (lf 9076689875064563744782) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3309923))) (node (node (node (lf 43432789811215) (lf 1080976068271767587) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639529) (lf 927833890671411240) (lf 8120639529) (lf 8120639529)) (node (lf 14564384921) (lf 1157540562351046668) (lf 14564384921) (lf 14564384921)) (node (lf 1130536563082215610) (lf 134155988795496) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 117659959279767) (lf 7526974227183351070744) (lf 117659959279767) (lf 117659959279767)) (node (lf 499769) (lf 8855364992568851546158) (lf 499769) (lf 499769)) (node (lf 14966972575) (lf 16778272890) (lf 14966972575) (lf 14966972575)) (lf 3375377)) (node (node (lf 8191210140627843104910) (lf 8855148809891132719132) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7181393999) (lf 963870384271835190) (lf 7181393999) (lf 7181393999)) (node (lf 13429788193594314408012) (lf 9076870015751124008968) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3473729)) (node (node (lf 1360147564766560303) (lf 8043564129339985739806) (lf 1360147564766560303) (lf 1360147564766560303)) (node (lf 133605361361107) (lf 9298140911126400680014) (lf 133605361361107) (lf 133605361361107)) (node (lf 1675407239156768852) (lf 135249997512726) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3457393)))) (node (node (node (node (lf 40134926082057) (lf 3277179) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702701) (lf 837756400565698590) (lf 11879702701) (lf 11879702701)) (node (lf 16443482325) (lf 9150666044325327929434) (lf 16443482325) (lf 16443482325)) (node (lf 69827109511223) (lf 129753378816036) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 26939175854093) (lf 7895891089861657165840) (lf 26939175854093) (lf 26939175854093)) (node (lf 1126004373065261210) (lf 7822257251347178405932) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122610245066907) (lf 10805755926) (lf 122610245066907) (lf 122610245066907)) (node (lf 69827243663423) (lf 1126029657402867762) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 10671595675) (lf 6715425574329711493144) (lf 10671595675) (lf 10671595675)) (node (lf 2105505) (lf 9297978767246163886132) (lf 2105505) (lf 2105505)) (node (lf 1777873) (lf 1157555961956515948) (lf 1777873) (lf 1777873)) (lf 3375389)) (node (node (lf 98967590600869) (lf 7527082315773431414812) (lf 98967590600869) (lf 98967590600869)) (node (lf 7449731143) (lf 9298122885732774887482) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929839) (lf 135249326424076) (lf 62129856929839) (lf 62129856929839)) (lf 3457357))) (node (node (node (lf 1171597) (lf 684626310546522128) (lf 1171597) (lf 1171597)) (node (lf 64324987412517) (lf 9298140884738121613342) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415303) (lf 1157502079175065608) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393817) (lf 9224434976534976888868) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12147990681) (lf 6862963493724590800912) (lf 12147990681) (lf 12147990681)) (node (lf 12685107373) (lf 8043735273822407524396) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 1157552658589745188) (lf 8389369933) (lf 8389369933)) (lf 3195139)) (node (node (lf 10537361549) (lf 7822347312344609701912) (lf 10537361549) (lf 10537361549)) (node (lf 13826064583) (lf 8043708256622689763380) (lf 13826064583) (lf 13826064583)) (node (lf 1621361844068098088) (lf 5534662808028219293704) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3506473)) (node (node (lf 11342749833) (lf 8043681221830785957916) (lf 11342749833) (lf 11342749833)) (node (lf 8781650092566125265038) (lf 9150512912042392404040) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131957436039342) (lf 129751902421006) (lf 131957436039342) (lf 131957436039342)) (lf 3318163))) (node (node (node (lf 11611021453) (lf 1080958476085461027) (lf 11611021453) (lf 11611021453)) (node (lf 12819292311) (lf 8043618178033072422952) (lf 12819292311) (lf 12819292311)) (node (lf 5973401685) (lf 1157559253780561928) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979451) (lf 130855172161606) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1252047977422454807) (lf 8043708236831480463376) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8523341871) (lf 9297969756748374245422) (lf 8523341871) (lf 8523341871)) (node (lf 6376087583) (lf 15838576673) (lf 6376087583) (lf 6376087583)) (lf 3211529)) (node (node (lf 52231030431759) (lf 6198817663272125448220) (lf 52231030431759) (lf 52231030431759)) (node (lf 128107132035271) (lf 8043618185729653817398) (lf 128107132035271) (lf 128107132035271)) (node (lf 893035) (lf 9224110701968642834440) (lf 893035) (lf 893035)) (lf 3506485)) (node (node (lf 130304007577741) (lf 1080949680932519964) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174948557) (lf 9298140910026889052236) (lf 16174948557) (lf 16174948557)) (node (lf 16577896691) (lf 9224317870850037137422) (lf 16577896691) (lf 16577896691)) (lf 3228009))) (node (node (node (lf 1216014782356914191) (lf 113258154016803) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12416639129) (lf 1134999473530830888) (lf 12416639129) (lf 12416639129)) (node (lf 16711885001) (lf 1157559254048997388) (lf 16711885001) (lf 16711885001)) (node (lf 68727329366109) (lf 134156257230956) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330573028833030774806) (lf 9150287705672744402968) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1056825) (lf 7896161322331974303790) (lf 1056825) (lf 1056825)) (node (lf 761945) (lf 141302814277682) (lf 761945) (lf 761945)) (lf 3490065)) (node (node (lf 270365) (lf 6346436651858344083484) (lf 270365) (lf 270365)) (node (lf 181426532859980) (lf 1116992771602710582) (lf 181426532859980) (lf 181426532859980)) (node (lf 132507057873101) (lf 9076437672385918910476) (lf 132507057873101) (lf 132507057873101)) (lf 3162439)) (node (node (lf 16040468655) (lf 7896017198347805163550) (lf 16040468655) (lf 16040468655)) (node (lf 133055538430163) (lf 1080977168723214414) (lf 133055538430163) (lf 133055538430163)) (node (lf 139104933028083) (lf 90170288537626) (lf 139104933028083) (lf 139104933028083)) (lf 3178869))))) (node (node (node (node (node (lf 17314365444) (lf 3252619) (lf 17314365444) (lf 17314365444)) (node (lf 1071961176731410574) (lf 9297978755151535980574) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12544308438262711230546) (lf 963886876946251860) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104933028053) (lf 115459056353306) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11745239183) (lf 1117024657037197347) (lf 11745239183) (lf 11745239183)) (node (lf 12416524441) (lf 7600869300864496861228) (lf 12416524441) (lf 12416524441)) (node (lf 51133398278171) (lf 10805690382) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672121417788) (lf 137454926381166) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14563877015) (lf 6862900447727854010392) (lf 14563877015) (lf 14563877015)) (node (lf 1564833) (lf 9298122879135705120814) (lf 1564833) (lf 1564833)) (node (lf 1056849) (lf 1098987168514752545) (lf 1056849) (lf 1056849)) (lf 3326231)) (node (node (lf 1319065) (lf 756690507761254428) (lf 1319065) (lf 1319065)) (node (lf 7315496973) (lf 8855355991966666555450) (lf 7315496973) (lf 7315496973)) (node (lf 139104396091597) (lf 90169349013516) (lf 139104396091597) (lf 139104396091597)) (lf 3342663))) (node (node (node (lf 9740205152083657228297) (lf 3441021) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 11879686289) (lf 918821193858514974) (lf 11879686289) (lf 11879686289)) (node (lf 65426781003847) (lf 1135026961321525338) (lf 65426781003847) (lf 65426781003847)) (node (lf 1684412239320891446) (lf 945846087204618276) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 44531361882121) (lf 7600761199080276983824) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094124085) (lf 9298059827641410191404) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029675162) (lf 1157560354231730198) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138711704186097745982) (lf 8781695123058330501190) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 14698143899) (lf 8043600154838469885976) (lf 14698143899) (lf 14698143899)) (node (lf 1736904) (lf 7896044232040197341236) (lf 1736904) (lf 1736904)) (node (lf 9445732885817342951584) (lf 1126030759531855982) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3359007)) (node (node (lf 12215238824) (lf 8043600157037493141532) (lf 12215238824) (lf 12215238824)) (node (lf 61029271330831) (lf 981886981804605498) (lf 61029271330831) (lf 61029271330831)) (node (lf 13503584177088541573198) (lf 9224479999337111142412) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3293523))) (node (node (node (lf 15944059559941) (lf 900799095143424016) (lf 15944059559941) (lf 15944059559941)) (node (lf 134702591025317) (lf 7527046293573482151976) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 10805641224) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955257345633878072) (lf 13288128562) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14228357272) (lf 8043591143241168617488) (lf 14228357272) (lf 14228357272)) (node (lf 12684992669) (lf 9298140892434703007788) (lf 12684992669) (lf 12684992669)) (node (lf 16980353243) (lf 2105394) (lf 16980353243) (lf 16980353243)) (lf 3293443)) (node (node (lf 8117414157133615939724) (lf 8043735262827291246616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 44535120453641) (lf 8043735278220454035508) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789159081) (lf 8559928836122088685576) (lf 132506789159081) (lf 132506789159081)) (lf 3457327)) (node (node (lf 15637881001) (lf 9298077833243826683932) (lf 15637881001) (lf 15637881001)) (node (lf 5436448841) (lf 9298140907827865796680) (lf 5436448841) (lf 5436448841)) (node (lf 111225898279995991730552880) (lf 891790796242960398) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3490145))) (node (node (node (lf 95118293082253) (lf 1116988373152940067) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825655849) (lf 900812292907139112) (lf 3825655849) (lf 3825655849)) (node (lf 5973385241) (lf 1157509776025010188) (lf 5973385241) (lf 5973385241)) (node (lf 13946306040904549089338) (lf 129756465823826) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 118208171548823) (lf 1134986279391297552) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819292319) (lf 837765196658720814) (lf 12819292319) (lf 12819292319)) (node (lf 6375989279) (lf 16375513121) (lf 6375989279) (lf 6375989279)) (lf 3195149)) (node (node (lf 105014032031895) (lf 6862900449926877265948) (lf 105014032031895) (lf 105014032031895)) (node (lf 14027399305) (lf 918834387998048310) (lf 14027399305) (lf 14027399305)) (node (lf 16846266603) (lf 129751499767816) (lf 16846266603) (lf 16846266603)) (lf 3522871)) (node (node (lf 846773498580074636) (lf 6862963501421172195358) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1728595) (lf 7896161339924160348238) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 90170020102166) (lf 16846315731) (lf 16846315731)) (lf 3244397)))) (node (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 3288719377) (lf 7600896314765679738910) (lf 3288719377) (lf 3288719377)) (node (lf 14832804051) (lf 1135023662786642004) (lf 14832804051) (lf 14832804051)) (node (lf 1135043461982863572) (lf 134150754304026) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 11745353871) (lf 136347898544163) (lf 11745353871) (lf 11745353871)) (node (lf 67624059232283) (lf 9297969755648862617644) (lf 67624059232283) (lf 67624059232283)) (node (lf 8255135827) (lf 1044923633766301710) (lf 8255135827) (lf 8255135827)) (node (lf 139105067180221) (lf 1044943972181000242) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 50029859676187) (lf 8043492068447412797464) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548449) (lf 1080959576537169966) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 1157559258746617938) (lf 1827025) (lf 1827025)) (lf 3473689)) (node (node (lf 1351717) (lf 7600833263271384809500) (lf 1351717) (lf 1351717)) (node (lf 15906611405) (lf 8855364999165921312826) (lf 15906611405) (lf 15906611405)) (node (lf 1135039063399416012) (lf 9395650572) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3490121))) (node (node (node (lf 110512261243017) (lf 3359103) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686353) (lf 7896161313535881281566) (lf 16174686353) (lf 16174686353)) (node (lf 65426780905495) (lf 88520082333708) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805995245751) (lf 1107975676205875236) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 82209907429036952849055752) (lf 6346391609265000529936) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094074925) (lf 918828890439909420) (lf 4094074925) (lf 4094074925)) (node (lf 6241869909) (lf 17248239642) (lf 6241869909) (lf 6241869909)) (lf 1056893)) (node (node (lf 1286173) (lf 8043618169236979400728) (lf 1286173) (lf 1286173)) (node (lf 1468220762757857351) (lf 7896107282434980642868) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1982698) (lf 5239505895649074839560) (lf 1982698) (lf 1982698)) (lf 3195173)) (node (node (lf 1384489) (lf 7600896313666168111132) (lf 1384489) (lf 1384489)) (node (lf 131406606491847) (lf 1116994970625966138) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507192090831) (lf 8781325797102559870990) (lf 132507192090831) (lf 132507192090831)) (lf 3473749))) (node (node (node (lf 42334217707533) (lf 79173293203472) (lf 42334217707533) (lf 42334217707533)) (node (lf 1098981675520925860) (lf 7600842277067709333544) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804653068439) (lf 945844441561317384) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445854497302812360888) (lf 15972810802) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 116560313417880) (lf 7600896307069098344464) (lf 116560313417880) (lf 116560313417880)) (node (lf 4228341815) (lf 1116987274044571692) (lf 4228341815) (lf 4228341815)) (node (lf 14832803997) (lf 14093533217) (lf 14832803997) (lf 14832803997)) (lf 3416479)) (node (node (lf 52228882915351) (lf 9298122867041077215256) (lf 52228882915351) (lf 52228882915351)) (node (lf 12101532535098593321030) (lf 9298122882434240004148) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 131957033337000) (lf 7305586267904576503816) (lf 131957033337000) (lf 131957033337000)) (lf 3195187)) (node (node (lf 1417261) (lf 7896161312436369653788) (lf 1417261) (lf 1417261)) (node (lf 5436416017) (lf 8855365009061525962828) (lf 5436416017) (lf 5436416017)) (node (lf 132507192107185) (lf 7748524301755060109326) (lf 132507192107185) (lf 132507192107185)) (lf 3195235))) (node (node (node (lf 918828892453732493) (lf 927851479636181027) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825639449) (lf 8043708250025619996712) (lf 3825639449) (lf 3825639449)) (node (lf 14564384981) (lf 17248124940) (lf 14564384981) (lf 14564384981)) (node (lf 1135045111048782010) (lf 137453047332946) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 117658348617879) (lf 6641530511643681980440) (lf 117658348617879) (lf 117658348617879)) (node (lf 516153) (lf 918829989951537198) (lf 516153) (lf 516153)) (node (lf 14967070879) (lf 16509837430) (lf 14967070879) (lf 14967070879)) (lf 3162383)) (node (node (lf 7010483411371519295630) (lf 7822131141761518780444) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8560262142083443769480) (lf 7896161326730020814902) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930605) (lf 137448081276936) (lf 68727060930605) (lf 68727060930605)) (lf 3375425)) (node (node (lf 1062952877763625100) (lf 6862972508620426952734) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 185823505580115) (lf 9298122896727891165262) (lf 185823505580115) (lf 185823505580115)) (node (lf 68727597867061) (lf 127553416003606) (lf 68727597867061) (lf 68727597867061)) (lf 3375473)))) (node (node (node (node (lf 22541666230281) (lf 3539321) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288670225) (lf 8855274911780210950174) (lf 3288670225) (lf 3288670225)) (node (lf 16443416787) (lf 1080981566769725526) (lf 16443416787) (lf 16443416787)) (node (lf 1135043461982617780) (lf 108862657576996) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 927837191354318991) (lf 6641512492847125954576) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 138001528610971) (lf 819749698637578284) (lf 138001528610971) (lf 138001528610971)) (node (lf 104576584825608357357961242) (lf 1157559254183215118) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513899808129212) (lf 1126008766681628722) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1270064574955225115) (lf 9297933715856727310360) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 2105529) (lf 7379517383576880857140) (lf 2105529) (lf 2105529)) (node (lf 1810641) (lf 1157559260223012968) (lf 1810641) (lf 1810641)) (lf 3244315)) (node (node (lf 10773132748219717271556) (lf 6862972507520915324956) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1695823) (lf 8043735281518988918842) (lf 1695823) (lf 1695823)) (node (lf 1135039063399170220) (lf 129751768203276) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3293515))) (node (node (node (lf 109962438312073) (lf 3473791) (lf 109962438312073) (lf 109962438312073)) (node (lf 1378133375436873762) (lf 9298122870339612098590) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 119311441748167) (lf 134151224172660) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805928128694) (lf 8707809048879858073636) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 7674638256168252850316) (lf 7895918111459421437968) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107757) (lf 8855364991469339918380) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 11006148641) (lf 6241820749) (lf 6241820749)) (lf 2105593)) (node (node (lf 10478164998020239958042) (lf 9298059816646293913624) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 179226167328839) (lf 8043699249423435006004) (lf 179226167328839) (lf 179226167328839)) (node (lf 62129453998121) (lf 9002641686692668473352) (lf 62129453998121) (lf 62129453998121)) (lf 3326245)) (node (node (lf 89464347826477860678565896) (lf 9150422815860589019164) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1071978771065200838) (lf 9298077857433082495048) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 131957436268750) (lf 108861181181966) (lf 131957436268750) (lf 131957436268750)) (lf 3424599))) (node (node (node (lf 9887797121270329483268) (lf 927828389891694622) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11437512784544570728498) (lf 819747499614322728) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 9076798002144061571222) (lf 1157554855733985288) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056315) (lf 115462009143366) (lf 2056315) (lf 2056315))) (node (node (lf 47832447000599) (lf 7896125277042280857616) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309023) (lf 7896017207143898185774) (lf 4228309023) (lf 4228309023)) (node (lf 6376087639) (lf 15570108449) (lf 6376087639) (lf 6376087639)) (lf 3547567)) (node (node (lf 34636696838159) (lf 1080947481909264408) (lf 34636696838159) (lf 34636696838159)) (node (lf 14564270279) (lf 981883683269722164) (lf 14564270279) (lf 14564270279)) (node (lf 1925227) (lf 90169080578056) (lf 1925227) (lf 1925227)) (lf 3326259)) (node (node (lf 90673421238059478307602444) (lf 9150566931048665137180) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16174948559) (lf 8043735291414593568844) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464107209818288) (lf 8560235084195285319694) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3342691))) (node (node (node (lf 43433863553039) (lf 1080977167783411747) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639513) (lf 9298140890235679752232) (lf 8120639513) (lf 8120639513)) (node (lf 14564368585) (lf 1044923633632083980) (lf 14564368585) (lf 14564368585)) (node (lf 2072701) (lf 135255500439656) (lf 2072701) (lf 2072701))) (node (node (lf 1253401) (lf 7895909108658213191704) (lf 1253401) (lf 1253401)) (node (lf 499761) (lf 9150512897748741242926) (lf 499761) (lf 499761)) (node (lf 778333) (lf 17249026170) (lf 778333) (lf 778333)) (lf 3408145)) (node (node (lf 8191210140627843072142) (lf 9150296715071022415900) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1486246157188972620) (lf 9298140897932261146678) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 13429734148749316948012) (lf 6051171644292049518604) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3506497)) (node (node (lf 11142328850567662002190) (lf 9297942726354516951070) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 133605361377491) (lf 981897976920883278) (lf 133605361377491) (lf 133605361377491)) (node (lf 1675407239156768820) (lf 137449020801046) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3482023)))) (node (node (node (node (lf 9740061028098951421956) (lf 3309947) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11879702697) (lf 8043681222930297585694) (lf 11879702697) (lf 11879702697)) (node (lf 1810645) (lf 9298239996915272777818) (lf 1810645) (lf 1810645)) (node (lf 66528440148023) (lf 130852890460196) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 44531361898509) (lf 8043465042451602014224) (lf 44531361898509) (lf 44531361898509)) (node (lf 1126004373065261210) (lf 7896044227642150830124) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003676356763) (lf 17248206870) (lf 138003676356763) (lf 138003676356763)) (node (lf 69826975227999) (lf 1108016358136594482) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 120407194837147) (lf 7896017195049270280216) (lf 120407194837147) (lf 120407194837147)) (node (lf 9445588753034933305504) (lf 819754096684089396) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105561) (lf 1157559260491448428) (lf 2105561) (lf 2105561)) (lf 3391773)) (node (node (lf 11544101029) (lf 7600869292068403839004) (lf 11544101029) (lf 11544101029)) (node (lf 5302181903) (lf 963872583295090746) (lf 5302181903) (lf 5302181903)) (node (lf 69826572574799) (lf 137448349712396) (lf 69826572574799) (lf 69826572574799)) (lf 3359055))) (node (node (node (lf 1269901) (lf 711647908310794256) (lf 1269901) (lf 1269901)) (node (lf 64325524299813) (lf 981871588641816606) (lf 64325524299813) (lf 64325524299813)) (node (lf 122609976631495) (lf 725157614459142152) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528306077785) (lf 9076870031144286797860) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14295474329) (lf 7600833256674315042832) (lf 14295474329) (lf 14295474329)) (node (lf 12685107357) (lf 9298113870836938735660) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 1098968479837356068) (lf 6241755165) (lf 6241755165)) (lf 3227907)) (node (node (lf 12684861595) (lf 7896134288639582126104) (lf 12684861595) (lf 12684861595)) (node (lf 14362935495) (lf 8855364995867386429492) (lf 14362935495) (lf 14362935495)) (node (lf 1621357445551554600) (lf 6051171642093026263048) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3522857)) (node (node (lf 15637749925) (lf 7600977378459460927516) (lf 15637749925) (lf 15637749925)) (node (lf 5436465229) (lf 927851482857455688) (lf 5436465229) (lf 5436465229)) (node (lf 131407344681134) (lf 130851414065166) (lf 131407344681134) (lf 131407344681134)) (lf 3375457))) (node (node (node (lf 13758505101) (lf 1135001672419213347) (lf 13758505101) (lf 13758505101)) (node (lf 16577454263) (lf 9297996775047603634216) (lf 16577454263) (lf 16577454263)) (node (lf 8120901719) (lf 1107974028146950152) (lf 8120901719) (lf 8120901719)) (node (lf 68727731871803) (lf 134153707094086) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10256777044239291973655) (lf 7896161305839299887120) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 8523341855) (lf 810743598894448686) (lf 8523341855) (lf 8523341855)) (node (lf 6376054863) (lf 15839010924) (lf 6376054863) (lf 6376054863)) (lf 3227913)) (node (node (lf 86441664234464075638292494) (lf 6346391615862070296604) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 114912455614601) (lf 9297996782744185028662) (lf 114912455614601) (lf 114912455614601)) (node (lf 8255299691) (lf 9127215112) (lf 8255299691) (lf 8255299691)) (lf 3359031)) (node (node (lf 103915460010125) (lf 1116978477951549468) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432081) (lf 981896877409255500) (lf 14027432081) (lf 14027432081)) (node (lf 16846332147) (lf 8781695092272004923406) (lf 16846332147) (lf 16846332147)) (lf 3260777))) (node (node (node (lf 1216014783430656015) (lf 116556688949283) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16711622839) (lf 6862972516317008347180) (lf 16711622839) (lf 16711622839)) (node (lf 14564270233) (lf 1125988426924900364) (lf 14564270233) (lf 14564270233)) (node (lf 68727329366077) (lf 135255768875116) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 84628054252200188107210760) (lf 9297861658262689251352) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 96718788214909369626001440) (lf 8043735274921919152174) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761937) (lf 945864784204152902) (lf 761937) (lf 761937)) (lf 3522833)) (node (node (lf 270361) (lf 6862945485923151052828) (lf 270361) (lf 270361)) (node (lf 181426532859982) (lf 1135007170112225334) (lf 181426532859982) (lf 181426532859982)) (node (lf 132507057873069) (lf 9224011624975863758860) (lf 132507057873069) (lf 132507057873069)) (lf 3211591)) (node (node (lf 12819226767) (lf 8043591150937750011934) (lf 12819226767) (lf 12819226767)) (node (lf 133055538446547) (lf 1117005965742243918) (lf 133055538446547) (lf 133055538446547)) (node (lf 136905641320661) (lf 7748371185964799000602) (lf 136905641320661) (lf 136905641320661)) (lf 3277173))))) (node (node (node (node (node (lf 872488965) (lf 3277175) (lf 872488965) (lf 872488965)) (node (lf 1450033) (lf 819742002056183838) (lf 1450033) (lf 1450033)) (node (lf 1531287651155116117) (lf 9298140914424935563348) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 139104933028021) (lf 127553684439066) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13892722831) (lf 1135039055815114787) (lf 13892722831) (lf 13892722831)) (node (lf 16711622825) (lf 7822230229749414133804) (lf 16711622825) (lf 16711622825)) (node (lf 67626206978075) (lf 9530515470) (lf 67626206978075) (lf 67626206978075)) (node (lf 114852675792886373586534460) (lf 135256305746036) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7969822190145161576584) (lf 7379409281792660979736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2105535) (lf 9298140893534214635566) (lf 2105535) (lf 2105535)) (node (lf 106390194915959185433296928) (lf 1157559257941311558) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3375385)) (node (node (lf 1319057) (lf 6641602571436743295004) (lf 1319057) (lf 1319057)) (node (lf 12249124504285802504204) (lf 9298077849736501100602) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104396091565) (lf 7748371178268217606156) (lf 139104396091565) (lf 139104396091565)) (lf 3408201))) (node (node (node (lf 92919001391241) (lf 3473789) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686381) (lf 8043708244528061857822) (lf 16174686381) (lf 16174686381)) (node (lf 47834326425623) (lf 1117024657439916144) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775538391) (lf 1044925280483164196) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 44533509398537) (lf 7895909104260166680592) (lf 44533509398537) (lf 44533509398537)) (node (lf 4094124077) (lf 7600977387255553949740) (lf 4094124077) (lf 4094124077)) (node (lf 1126021967399051418) (lf 1125988427595989014) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 115457138711701987074490430)) (node (node (lf 120409073901723) (lf 9297978751853001097240) (lf 120409073901723) (lf 120409073901723)) (node (lf 1736908) (lf 8043618184630142189620) (lf 1736908) (lf 1736908)) (node (lf 876579) (lf 1157560360539963508) (lf 876579) (lf 876579)) (lf 3408159)) (node (node (lf 1425576) (lf 819740902544556060) (lf 1425576) (lf 1425576)) (node (lf 100949364644900102929432590) (lf 9298239979323086733370) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503584177088541573166) (lf 82472901722126) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3342675))) (node (node (node (lf 24740152582149) (lf 927820693310300176) (lf 24740152582149) (lf 24740152582149)) (node (lf 12685058213) (lf 7600833269868454576168) (lf 12685058213) (lf 12685058213)) (node (lf 135804116164759) (lf 17248092168) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775554793) (lf 14093533234) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 116560313417880) (lf 7896026197850478526480) (lf 116560313417880) (lf 116560313417880)) (node (lf 16980091053) (lf 981879285223211052) (lf 16980091053) (lf 16980091053)) (node (lf 14832853149) (lf 13288128545) (lf 14832853149) (lf 14832853149)) (lf 3318163)) (node (node (lf 1302559) (lf 9298113859841822457880) (lf 1302559) (lf 1302559)) (node (lf 57730333745223) (lf 9298113875234985246772) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835670185) (lf 9076437670186895654920) (lf 136904835670185) (lf 136904835670185)) (lf 3506479)) (node (node (lf 15637749897) (lf 918820094346887196) (lf 15637749897) (lf 15637749897)) (node (lf 7583965261) (lf 981894678385999944) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279994892218925104) (lf 1044913185855258638) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3514795))) (node (node (node (lf 112710479126669) (lf 1135002771930857507) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825655833) (lf 7600977385056530694184) (lf 3825655833) (lf 3825655833)) (node (lf 8120901705) (lf 738678858970333196) (lf 8120901705) (lf 8120901705)) (node (lf 138004481663163) (lf 130855977467986) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 118209782161559) (lf 5829873772398985314328) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819226783) (lf 7600959373956556062766) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 17248977012) (lf 8523603999) (lf 8523603999)) (lf 3244301)) (node (node (lf 122606218076311) (lf 7379409283991684235292) (lf 122606218076311) (lf 122606218076311)) (node (lf 15638143177) (lf 7822347328837284118582) (lf 15638143177) (lf 15638143177)) (node (lf 16846282987) (lf 130851011411976) (lf 16846282987) (lf 16846282987)) (lf 3359035)) (node (node (lf 1062952877965025444) (lf 7527046288075924013086) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 50033618231379) (lf 8855392031758801862734) (lf 50033618231379) (lf 50033618231379)) (node (lf 1126035163149394130) (lf 10066739222) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3342701)))) (node (node (node (node (lf 13745036271621) (lf 3449251) (lf 13745036271621) (lf 13745036271621)) (node (lf 3288703017) (lf 7822257243650597011486) (lf 3288703017) (lf 3288703017)) (node (lf 14832804051) (lf 8855419057754612645974) (lf 14832804051) (lf 14832804051)) (node (lf 1135043461982863540) (lf 135250265948186) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 13892837519) (lf 5756068777307456864272) (lf 13892837519) (lf 13892837519)) (node (lf 67623924949019) (lf 810742499382820908) (lf 67623924949019) (lf 67623924949019)) (node (lf 6107586587) (lf 1157552657113350158) (lf 6107586587) (lf 6107586587)) (node (lf 9445872513900345131228) (lf 1062958370958917682) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 50031738724379) (lf 9297870665461944008728) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105533) (lf 9298276001523035996206) (lf 2105533) (lf 2105533)) (node (lf 2105567) (lf 1157560358258262098) (lf 2105567) (lf 2105567)) (lf 3490073)) (node (node (lf 29140078370853) (lf 8043555121041219354652) (lf 29140078370853) (lf 29140078370853)) (node (lf 14832738445) (lf 9298086856935755857978) (lf 14832738445) (lf 14832738445)) (node (lf 1135039063399415980) (lf 108861046964236) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3195211))) (node (node (node (lf 92369178460297) (lf 3383707) (lf 92369178460297) (lf 92369178460297)) (node (lf 32439284441139) (lf 8043735266125826129950) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038939215151174) (lf 2105377) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136356019716310) (lf 1125990074983792676) (lf 136356019716310) (lf 136356019716310))) (node (node (lf 79724190736521) (lf 6862900443329807499280) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094074909) (lf 7822347323339725979692) (lf 4094074909) (lf 4094074909)) (node (lf 6241869901) (lf 1157552657918656538) (lf 6241869901) (lf 6241869901)) (lf 1056889)) (node (node (lf 33537051025421) (lf 9297996766251510611992) (lf 33537051025421) (lf 33537051025421)) (node (lf 1468220762757857351) (lf 9298059832039456702516) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1908841) (lf 76974940848136) (lf 1908841) (lf 1908841)) (lf 3227941)) (node (node (lf 57727112224777) (lf 7822257242551085383708) (lf 57727112224777) (lf 57727112224777)) (node (lf 122609439662223) (lf 1135009369135480890) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192090799) (lf 84671925010446) (lf 132507192090799) (lf 132507192090799)) (lf 3490133))) (node (node (node (lf 24740957888517) (lf 1080949679992365084) (lf 24740957888517) (lf 24740957888517)) (node (lf 1499191) (lf 8043564134837543878696) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 1157540562082611208) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812229816) (lf 16375513138) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1237015) (lf 8043618164838932889616) (lf 1237015) (lf 1237015)) (node (lf 4228341807) (lf 1135001672554086444) (lf 4228341807) (lf 4228341807)) (node (lf 16980353229) (lf 14094180434) (lf 16980353229) (lf 16980353229)) (lf 3449251)) (node (node (lf 34636696870927) (lf 963853891597418520) (lf 34636696870927) (lf 34636696870927)) (node (lf 99135754527527676485877768) (lf 963869284760207412) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136355079848104) (lf 8559964864919107715080) (lf 136355079848104) (lf 136355079848104)) (lf 3227955)) (node (node (lf 59926403915789) (lf 8043735265026314502172) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965201) (lf 9298086866831360507980) (lf 7583965201) (lf 7583965201)) (node (lf 132507057856689) (lf 8560181040999756775438) (lf 132507057856689) (lf 132507057856689)) (lf 3228003))) (node (node (node (lf 1171471) (lf 1080973869248479267) (lf 1171471) (lf 1171471)) (node (lf 8120639541) (lf 8855364989270316662824) (lf 8120639541) (lf 8120639541)) (node (lf 14564384969) (lf 891801246301208588) (lf 14564384969) (lf 14564384969)) (node (lf 1135045110511911098) (lf 129757942218856) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 117659959230615) (lf 6715317487938654404632) (lf 117659959230615) (lf 117659959230615)) (node (lf 516145) (lf 7896134300734210031662) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 17248993398) (lf 14967038159) (lf 14967038159)) (lf 3211535)) (node (node (lf 8191075032088930599054) (lf 7895918118056491204636) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 6107553869) (lf 954863185017077814) (lf 6107553869) (lf 6107553869)) (node (lf 62129722466349) (lf 1071931485487251464) (lf 62129722466349) (lf 62129722466349)) (lf 3408193)) (node (node (lf 8707709976289488437388) (lf 7600842271570151194654) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 185823505596499) (lf 963883578411368526) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528305913909) (lf 130851950936086) (lf 66528305913909) (lf 66528305913909)) (lf 3408241)))) (node (node (node (node (lf 40133852274697) (lf 3187075) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703081) (lf 9150422816960100646942) (lf 7583703081) (lf 7583703081)) (node (lf 1777877) (lf 1117010363788755030) (lf 1777877) (lf 1777877)) (node (lf 2023543) (lf 115459727441956) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 6715299469142098378768) (lf 1187857) (lf 1187857)) (node (lf 104466222637210) (lf 7527109346167288709164) (lf 104466222637210) (lf 104466222637210)) (node (lf 138003542139091) (lf 1157560353694859278) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872510601273245884) (lf 1126015363751493682) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1270064576834273307) (lf 7895990173451506008088) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1450145) (lf 7600878312461798129716) (lf 1450145) (lf 1450145)) (node (lf 2105565) (lf 1126027460996972648) (lf 2105565) (lf 2105565)) (lf 3277083)) (node (node (lf 10773132750418740527108) (lf 8043564128240474112028) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436465223) (lf 9298113878533520130106) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 130851279847436) (lf 1957999) (lf 1957999)) (lf 3342667))) (node (node (node (lf 900812294652559497) (lf 3506559) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1482805) (lf 8855419026968287068190) (lf 1482805) (lf 1482805)) (node (lf 135804250415315) (lf 137449759055994) (lf 135804250415315) (lf 135804250415315)) (node (lf 2039929) (lf 9224317882944665042980) (lf 2039929) (lf 2039929))) (node (node (lf 7674638256168252850312) (lf 8043492064049366286352) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107741) (lf 927836089694666796) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 11007172644) (lf 8389369941) (lf 8389369941)) (lf 2105585)) (node (node (lf 85837127663781805736280076) (lf 900803496814116888) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211393167559) (lf 918833288486420532) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500509225) (lf 9076428662987640897544) (lf 66527500509225) (lf 66527500509225)) (lf 3424553)) (node (node (lf 11879653541) (lf 9297996768450533867548) (lf 11879653541) (lf 11879653541)) (node (lf 999913480378695822) (lf 918844283602698312) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 131957436268718) (lf 115458251046926) (lf 131957436268718) (lf 131957436268718)) (lf 3359067))) (node (node (node (lf 9887797121271134789636) (lf 1080950779503992862) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 11437512784544570728470) (lf 7527109343968265453608) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 9076798002144061472918) (lf 1071945231127920648) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827377979499) (lf 127556637229126) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 47832447049751) (lf 8043699229632225706000) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341879) (lf 8043591159733843034158) (lf 8523341879) (lf 8523341879)) (node (lf 6376087631) (lf 15570575464) (lf 6376087631) (lf 6376087631)) (lf 3383707)) (node (node (lf 52228882882575) (lf 1116976278928293912) (lf 52228882882575) (lf 52228882882575)) (node (lf 15638012103) (lf 1080962875072053300) (lf 15638012103) (lf 15638012103)) (node (lf 7449976939) (lf 7748371176069194350600) (lf 7449976939) (lf 7449976939)) (lf 3391797)) (node (node (lf 97318390243469) (lf 9298140883638609985564) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448465) (lf 954875279644983372) (lf 14027448465) (lf 14027448465)) (node (lf 9445818464106941382832) (lf 8781596013080202592270) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3178857))) (node (node (node (lf 43433863667727) (lf 1117005965339246627) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639157) (lf 981877086199955496) (lf 12416639157) (lf 12416639157)) (node (lf 16711885013) (lf 1157552656979132428) (lf 16711885013) (lf 16711885013)) (node (lf 68727732084845) (lf 137454523727976) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10330428900450345598984) (lf 8043483061248158040088) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 499745) (lf 9298086850338686091310) (lf 499745) (lf 499745)) (node (lf 778329) (lf 108862456250418) (lf 778329) (lf 778329)) (lf 3440913)) (node (node (lf 1318945) (lf 9297870667660967264284) (lf 1318945) (lf 1318945)) (node (lf 181425459019852) (lf 981884782781349942) (lf 181425459019852) (lf 181425459019852)) (node (lf 13429788191944845393964) (lf 78074720927756) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3522881)) (node (node (lf 1360147564766552078) (lf 6715425577628246376478) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 119861130461395) (lf 9150666037728258162766) (lf 119861130461395) (lf 119861130461395)) (node (lf 1675405039931916340) (lf 9002902903167637831702) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3506545)))) (node (node (node (node (lf 9740205143287027277828) (lf 3375485) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11879702673) (lf 8043699237328807100446) (lf 11879702673) (lf 11879702673)) (node (lf 2007253) (lf 1080983765792981082) (lf 2007253) (lf 2007253)) (node (lf 69826975031351) (lf 134151425392676) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 26939175854089) (lf 5829873768000938803216) (lf 26939175854089) (lf 26939175854089)) (node (lf 137451571470490) (lf 8043618180232095678508) (lf 137451571470490) (lf 137451571470490)) (node (lf 138003407855771) (lf 1157552657650221078) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138711704186634747998) (lf 1126030756914511922) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 12550643867) (lf 9297969744653746339864) (lf 12550643867) (lf 12550643867)) (node (lf 14295867593) (lf 7379535397975390371892) (lf 14295867593) (lf 14295867593)) (node (lf 1777825) (lf 1157560360003092588) (lf 1777825) (lf 1777825)) (lf 3440925)) (node (node (lf 12080971941) (lf 8043591149838238384156) (lf 12080971941) (lf 12080971941)) (node (lf 7449731087) (lf 8855419042361449857082) (lf 7449731087) (lf 7449731087)) (node (lf 69826572574767) (lf 9224416948942327840780) (lf 69826572574767) (lf 69826572574767)) (lf 3195219))) (node (node (node (lf 1269903) (lf 756683904920084496) (lf 1269903) (lf 1269903)) (node (lf 11363716799950966136882) (lf 1080950780444147742) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135804653068499) (lf 725162012505718792) (lf 135804653068499) (lf 135804653068499)) (node (lf 66528306077753) (lf 9224443983734231646244) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14295670937) (lf 7895981161854204739600) (lf 14295670937) (lf 14295670937)) (node (lf 12685058221) (lf 954857687458938924) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 409633) (lf 8389369885) (lf 8389369885)) (lf 3252619)) (node (node (lf 14832345243) (lf 9298086838244058185752) (lf 14832345243) (lf 14832345243)) (node (lf 14362984647) (lf 9298086853637220974644) (lf 14362984647) (lf 14362984647)) (node (lf 1621361843598065704) (lf 78074452492296) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3391789)) (node (node (lf 11879653513) (lf 7822338307344378200092) (lf 11879653513) (lf 11879653513)) (node (lf 5436465225) (lf 7896161336625625464904) (lf 5436465225) (lf 5436465225)) (node (lf 1974385) (lf 134149948997646) (lf 1974385) (lf 1974385)) (lf 3408225))) (node (node (node (lf 11611119757) (lf 810743593928343587) (lf 11611119757) (lf 11611119757)) (node (lf 16577388695) (lf 837761898123837480) (lf 16577388695) (lf 16577388695)) (node (lf 5973401625) (lf 1125988426656464904) (lf 5973401625) (lf 5973401625)) (node (lf 69827243630651) (lf 135253218738246) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1252047979033067543) (lf 9298122862643030704144) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819325111) (lf 7600896323561772761134) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 17248911468) (lf 8523604055) (lf 8523604055)) (lf 3260681)) (node (node (lf 86441664369572614550798358) (lf 6420178592157042720796) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 119310502125705) (lf 7822320307239519846454) (lf 119310502125705) (lf 119310502125705)) (node (lf 909419) (lf 108860778528776) (lf 909419) (lf 909419)) (lf 3408183)) (node (node (lf 130304812884133) (lf 1134992876461064220) (lf 130304812884133) (lf 130304812884133)) (node (lf 16174948553) (lf 1080976069211586636) (lf 16174948553) (lf 16174948553)) (node (lf 16443662547) (lf 8781713106670514438158) (lf 16443662547) (lf 16443662547)) (lf 3309929))) (node (node (node (lf 9961593105864873607183) (lf 1080981565829988387) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 12416622761) (lf 7527055302971760164908) (lf 12416622761) (lf 12416622761)) (node (lf 16711884953) (lf 1157562552583929868) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658419804) (lf 137454792163436) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10330573028833030774792) (lf 702645113209454616) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1564861) (lf 9150539919346505515054) (lf 1564861) (lf 1564861)) (node (lf 729169) (lf 1157552660871446598) (lf 729169) (lf 729169)) (lf 3211543)) (node (node (lf 270353) (lf 7527028272577902870556) (lf 270353) (lf 270353)) (node (lf 1679437) (lf 8043681238323460374586) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 82472767504396) (lf 139104127639757) (lf 139104127639757)) (lf 3227975)) (node (node (lf 16040583343) (lf 6863008537417445982238) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 1135020364251758670) (lf 1744981) (lf 1744981)) (node (lf 136905641320629) (lf 9224110711864247484442) (lf 136905641320629) (lf 136905641320629)) (lf 3309941))))) (node (node (node (node (node (lf 2483101701) (lf 3309943) (lf 2483101701) (lf 2483101701)) (node (lf 3288719405) (lf 7379535385880762466334) (lf 3288719405) (lf 3288719405)) (node (lf 14564368595) (lf 981901275455766612) (lf 14564368595) (lf 14564368595)) (node (lf 136905641074869) (lf 129752707727386) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 113810124972175) (lf 131949851967523) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622809) (lf 7896017206044386557996) (lf 16711622809) (lf 16711622809)) (node (lf 6376087579) (lf 17248141326) (lf 6376087579) (lf 6376087579)) (node (lf 139105067245805) (lf 137455329034356) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1269787) (lf 7822131139562495524888) (lf 1269787) (lf 1269787)) (node (lf 1548473) (lf 9150666020136072118318) (lf 1548473) (lf 1548473)) (node (lf 1827037) (lf 1157552661676752978) (lf 1827037) (lf 1827037)) (lf 3408153)) (node (node (lf 303139) (lf 6862963500321660567580) (lf 303139) (lf 303139)) (node (lf 15906513101) (lf 918836587021303866) (lf 15906513101) (lf 15906513101)) (node (lf 132507057627309) (lf 9076536751577721241612) (lf 132507057627309) (lf 132507057627309)) (lf 3424585))) (node (node (node (lf 110511187435657) (lf 3506557) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879653521) (lf 8855364983772758523934) (lf 11879653521) (lf 11879653521)) (node (lf 65426781003799) (lf 1135039055949430896) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775538359) (lf 1071946878650040356) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 82209907429036952849072140) (lf 8043483056850111528976) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124061) (lf 8043699245025388494892) (lf 4094124061) (lf 4094124061)) (node (lf 1126020867820241050) (lf 10335035418) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 2105473)) (node (node (lf 14698373275) (lf 819738703521300504) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 9297996781644673400884) (lf 1630279) (lf 1630279)) (node (lf 23757406242) (lf 1157562559563251828) (lf 23757406242) (lf 23757406242)) (lf 3490079)) (node (node (lf 1491112) (lf 7379535384781250838556) (lf 1491112) (lf 1491112)) (node (lf 131405666967751) (lf 1080966173606936634) (lf 131405666967751) (lf 131405666967751)) (node (lf 13503521126143666798638) (lf 7305586271203111387150) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3391829))) (node (node (node (lf 24740957921293) (lf 1080943082922598416) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702859460773) (lf 8043555127638289121320) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804653068487) (lf 88519813251080) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775554777) (lf 15570108466) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14228553880) (lf 819734305474789392) (lf 14228553880) (lf 14228553880)) (node (lf 16980091037) (lf 1080958477025542188) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 13288874054) (lf 14832804045) (lf 14832804045)) (lf 3326211)) (node (node (lf 17044242358287) (lf 954846692342661144) (lf 17044242358287) (lf 17044242358287)) (node (lf 48933166964745) (lf 954862085505450036) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355549880520) (lf 9224011622776840503304) (lf 136355549880520) (lf 136355549880520)) (lf 3522863)) (node (node (lf 128104447385737) (lf 8043708243428550230044) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436448785) (lf 1080973870188331080) (lf 5436448785) (lf 5436448785)) (node (lf 132507192107241) (lf 1062927584633176078) (lf 132507192107241) (lf 132507192107241)) (lf 3539297))) (node (node (node (lf 112711552868493) (lf 95665967710243) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639543) (lf 8043699242826365239336) (lf 8120639543) (lf 8120639543)) (node (lf 5973286937) (lf 9395511308) (lf 5973286937) (lf 5973286937)) (node (lf 1135045111048913114) (lf 134154512400466) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 118209782210711) (lf 6198808653873847435288) (lf 118209782210711) (lf 118209782210711)) (node (lf 860289795624386718) (lf 8855337970971087274030) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14967070935) (lf 16509747233) (lf 14967070935) (lf 14967070935)) (lf 3293453)) (node (node (lf 122608365592731) (lf 7526983236581629083676) (lf 122608365592731) (lf 122608365592731)) (node (lf 14564270217) (lf 9298086854736732602422) (lf 14564270217) (lf 14564270217)) (node (lf 1941613) (lf 134149546344456) (lf 1941613) (lf 1941613)) (lf 3391803)) (node (node (lf 1062946280693858444) (lf 8043555122140730982430) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1522266157846528083) (lf 954876379156611150) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2007157) (lf 108861718052886) (lf 2007157) (lf 2007157)) (lf 3244399)))) (node (node (node (node (lf 40133315338245) (lf 3473785) (lf 40133315338245) (lf 40133315338245)) (node (lf 3288702993) (lf 7896044219945569435678) (lf 3288702993) (lf 3288702993)) (node (lf 16443416787) (lf 9298140915524447191126) (lf 16443416787) (lf 16443416787)) (node (lf 1117027414004367540) (lf 137449289236506) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 13892968591) (lf 5829855753602429288464) (lf 13892968591) (lf 13892968591)) (node (lf 11585104751533025091610) (lf 6863008545114027376684) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626072694811) (lf 1157554856136638478) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445872513900345131196) (lf 1098987168514752562) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 50031738740763) (lf 6346436649659320827928) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515697) (lf 1116988373556199470) (lf 1515697) (lf 1515697)) (node (lf 1826977) (lf 1126015366369067090) (lf 1826977) (lf 1826977)) (lf 3522841)) (node (node (lf 10773132750418941878306) (lf 9297933718055750565916) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 15906480269) (lf 927843786276061242) (lf 15906480269) (lf 15906480269)) (node (lf 1080994218401956012) (lf 115458116829196) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3244363))) (node (node (node (lf 109961364504713) (lf 3408255) (lf 109961364504713) (lf 109961364504713)) (node (lf 1378131176279400482) (lf 954849990877544478) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 103366625961301253300994070) (lf 141302814277665) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136356019716278) (lf 7748524313849688014884) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 6493974569610265067656) (lf 7379409277394614468624) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8389107765) (lf 7896134299634698403884) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 1157554856941944858) (lf 8389369947) (lf 8389369947)) (lf 1056881)) (node (node (lf 51129237069837) (lf 7822320290746845429784) (lf 51129237069837) (lf 51129237069837)) (node (lf 179225630408775) (lf 900818889976905780) (lf 179225630408775) (lf 179225630408775)) (node (lf 66528037642313) (lf 630578717978099720) (lf 66528037642313) (lf 66528037642313)) (lf 3260709)) (node (node (lf 10920724719606218129416) (lf 8043618171436002656284) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 131405532684431) (lf 8855355999663247949896) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507191861423) (lf 90169483231246) (lf 132507191861423) (lf 132507191861423)) (lf 3539285))) (node (node (node (lf 42334217805837) (lf 1134992876326117404) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633258007) (lf 8855220874082240544808) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061571270) (lf 1044923633363648520) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302006923448) (lf 16509747250) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 30238650343447) (lf 8043681215233716191248) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341791) (lf 7600869301964008489006) (lf 4228341791) (lf 4228341791)) (node (lf 14832738461) (lf 14093918290) (lf 14832738461) (lf 14832738461)) (lf 3482023)) (node (node (lf 52228882915343) (lf 9298140881439586730008) (lf 52228882915343) (lf 52228882915343)) (node (lf 12101532535098593320968) (lf 9150566944242804670516) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1117024664621220008) (lf 9076473698983914684424) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3277107)) (node (node (lf 11068316686594672459788) (lf 9298122869240100470812) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027448525) (lf 927853681880711244) (lf 14027448525) (lf 14027448525)) (node (lf 9445818464107210014928) (lf 8781541969884674048014) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3260771))) (node (node (node (lf 25840603766799) (lf 981896874993221667) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825541145) (lf 9150512894450206359592) (lf 3825541145) (lf 3825541145)) (node (lf 16711885015) (lf 945844441829752844) (lf 16711885015) (lf 16711885015)) (node (lf 9298289549712696230074) (lf 130857453863016) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 963870386419859607) (lf 6862891440528599253016) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 516129) (lf 8043708253324154880046) (lf 516129) (lf 516129)) (node (lf 14967038111) (lf 16778215457) (lf 14967038111) (lf 14967038111)) (lf 3244303)) (node (node (lf 8191210140627843104918) (lf 8043492070646436053020) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7181393997) (lf 9298122883533751631926) (lf 7181393997) (lf 7181393997)) (node (lf 68726792233005) (lf 1125974681821003784) (lf 68726792233005) (lf 68726792233005)) (lf 3440961)) (node (node (lf 1433647) (lf 7822203200455068467230) (lf 1433647) (lf 1433647)) (node (lf 120410953392339) (lf 8855419053356566134862) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727329169461) (lf 134150485868566) (lf 68727329169461) (lf 68727329169461)) (lf 3441009)))) (node (node (node (node (lf 40134926016521) (lf 3219847) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703057) (lf 9297996769550045495326) (lf 7583703057) (lf 7583703057)) (node (lf 16443449557) (lf 1135024762298269782) (lf 16443449557) (lf 16443449557)) (node (lf 69827109511255) (lf 127554355527716) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 9346855575561) (lf 7526956208386795044880) (lf 9346855575561) (lf 9346855575561)) (node (lf 137451705696443) (lf 7600896322462261133356) (lf 137451705696443) (lf 137451705696443)) (node (lf 138003676356819) (lf 10066599958) (lf 138003676356819) (lf 138003676356819)) (node (lf 69827243729007) (lf 1071986461069115442) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1270064576834289691) (lf 8043564126041450856472) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 2105521) (lf 7896026217641687826484) (lf 2105521) (lf 2105521)) (node (lf 1810593) (lf 1157562558757945448) (lf 1810593) (lf 1810593)) (lf 3293467)) (node (node (lf 99517413531813) (lf 6862999529118679597084) (lf 99517413531813) (lf 99517413531813)) (node (lf 6375989319) (lf 8043744288718243676218) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574827) (lf 134149814779916) (lf 69826572574827) (lf 69826572574827)) (lf 3391821))) (node (node (node (lf 900812294652559497) (lf 3539327) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 31339638579237) (lf 9150566932148176764958) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748119) (lf 725156514947497992) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440393833) (lf 9224416962136467374116) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7674638256168252833928) (lf 8043537100045640073232) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107381) (lf 7896161321232462676012) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 17248321572) (lf 6241820701) (lf 6241820701)) (lf 3162371)) (node (node (lf 10478164998020239958028) (lf 918817895323631640) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 117661570236615) (lf 7896134304032744914996) (lf 117661570236615) (lf 117661570236615)) (node (lf 1621361844068098120) (lf 9224002615577585745928) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3457321)) (node (node (lf 12416524453) (lf 837755301054070812) (lf 12416524453) (lf 12416524453)) (node (lf 1071978771065200782) (lf 8855365006862502707272) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 1080995317913600174) (lf 127552879132686) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3391835))) (node (node (node (lf 10537279629) (lf 927833887449874467) (lf 10537279629) (lf 10537279629)) (node (lf 12416639127) (lf 7600896320263237877800) (lf 12416639127) (lf 12416639127)) (node (lf 1777753) (lf 1098966828892192776) (lf 1777753) (lf 1777753)) (node (lf 69827377979483) (lf 129755660517446) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1252030385236410391) (lf 918813497277120528) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228243487) (lf 9150395804158429397038) (lf 4228243487) (lf 4228243487)) (node (lf 8523604059) (lf 17248878696) (lf 8523604059) (lf 8523604059)) (lf 3178761)) (node (node (lf 52231030431767) (lf 1134990677437808664) (lf 52231030431767) (lf 52231030431767)) (node (lf 13490512009) (lf 1135006070600597556) (lf 13490512009) (lf 13490512009)) (node (lf 8255283307) (lf 9076536749378697986056) (lf 8255283307) (lf 8255283307)) (lf 3424565)) (node (node (lf 130304007577765) (lf 981870489130188828) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027432137) (lf 8855419052257054507084) (lf 14027432137) (lf 14027432137)) (node (lf 9445818463007429755056) (lf 9002956941965119864846) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3211625))) (node (node (node (lf 1215997190170869775) (lf 1135020364117164067) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12416639145) (lf 1080956278002286632) (lf 12416639145) (lf 12416639145)) (node (lf 14564368537) (lf 1157554856002420748) (lf 14564368537) (lf 14564368537)) (node (lf 68727732084829) (lf 130857722298476) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10330573015638421454856) (lf 8855139800492854706200) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 466993) (lf 927837189206294574) (lf 466993) (lf 466993)) (node (lf 778321) (lf 141301337702450) (lf 778321) (lf 778321)) (lf 3457297)) (node (node (lf 270367) (lf 711654511487467548) (lf 270367) (lf 270367)) (node (lf 181426532761676) (lf 1080963974583681078) (lf 181426532761676) (lf 181426532761676)) (node (lf 139104396091627) (lf 8559928838321111941132) (lf 139104396091627) (lf 139104396091627)) (lf 3547567)) (node (node (lf 11879702671) (lf 6862999530218191224862) (lf 11879702671) (lf 11879702671)) (node (lf 133055269994707) (lf 9298239990318203011150) (lf 133055269994707) (lf 133055269994707)) (node (lf 1675407238955171892) (lf 9224263832052555104278) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3539313)))) (node (node (node (node (lf 9740205152083120300036) (lf 3391869) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16174686383) (lf 8855355976573503766558) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 9298276025712291807322) (lf 1761367) (lf 1761367)) (node (lf 1684415537923154006) (lf 135250937036836) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 44531361898505) (lf 6346382602065745772560) (lf 44531361898505) (lf 44531361898505)) (node (lf 137451705688218) (lf 9297996777246626889772) (lf 137451705688218) (lf 137451705688218)) (node (lf 1126021967399051474) (lf 1157554856673509398) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 115457138711704186634747966) (lf 1126035154961088562) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 14698127515) (lf 810731504266543128) (lf 14698127515) (lf 14698127515)) (node (lf 14228750536) (lf 7527109350565335220276) (lf 14228750536) (lf 14228750536)) (node (lf 2105553) (lf 1126029660020228204) (lf 2105553) (lf 2105553)) (lf 3473693)) (node (node (lf 12081004709) (lf 6863008536317934354460) (lf 12081004709) (lf 12081004709)) (node (lf 52232104501263) (lf 9150566947541339553850) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129856700463) (lf 9076870017950147264524) (lf 62129856700463) (lf 62129856700463)) (lf 3227987))) (node (node (node (lf 10335928460) (lf 774698303698001936) (lf 10335928460) (lf 10335928460)) (node (lf 11363716799950966136868) (lf 1116979577463177246) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 122609976631447) (lf 738678858701897736) (lf 122609976631447) (lf 122609976631447)) (node (lf 113643749955258445950812216) (lf 9224471005331995918372) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14295670941) (lf 9297933711458680799248) (lf 14295670941) (lf 14295670941)) (node (lf 12685058205) (lf 9298122878036193493036) (lf 12685058205) (lf 12685058205)) (node (lf 14832853205) (lf 1318962) (lf 14832853205) (lf 14832853205)) (lf 3260675)) (node (node (lf 12684861581) (lf 927825094578389016) (lf 12684861581) (lf 12684861581)) (node (lf 1646665) (lf 927840487741177908) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 639585917232857096) (lf 136905372803273) (lf 136905372803273)) (lf 3457325)) (node (node (lf 15637815465) (lf 8043699236229295472668) (lf 15637815465) (lf 15637815465)) (node (lf 7583965263) (lf 954873080621727816) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946281) (lf 135249460641806) (lf 62129856946281) (lf 62129856946281)) (lf 3440993))) (node (node (node (lf 13758603405) (lf 927837185984806947) (lf 13758603405) (lf 13758603405)) (node (lf 1107989974287310998) (lf 7527172394363048755240) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 5973385289) (lf 725157614727577612) (lf 5973385289) (lf 5973385289)) (node (lf 69827243499579) (lf 137452242026566) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1252047979033116695) (lf 1080943083862753296) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819325087) (lf 8043618181331607306286) (lf 12819325087) (lf 12819325087)) (node (lf 6376054815) (lf 15973228654) (lf 6376054815) (lf 6376054815)) (lf 3293449)) (node (node (lf 86441664369572614550798350) (lf 6641539521041959993372) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 128106595147913) (lf 9298059833138968330294) (lf 128106595147913) (lf 128106595147913)) (node (lf 1007723) (lf 115457848393736) (lf 1007723) (lf 1007723)) (lf 3424567)) (node (node (lf 130303739076749) (lf 6862945487022662680606) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399313) (lf 1117004866230616140) (lf 14027399313) (lf 14027399313)) (node (lf 16846348531) (lf 9076870019049658892302) (lf 16846348531) (lf 16846348531)) (lf 3342697))) (node (node (node (lf 1216014783430770703) (lf 1080983764853276707) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416622745) (lf 6862999537914772619308) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 1157507577135939598) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419772) (lf 134156391448686) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10268893321) (lf 6346391613663047041048) (lf 10268893321) (lf 10268893321)) (node (lf 1564857) (lf 9298113871936450363438) (lf 1564857) (lf 1564857)) (node (lf 1056857) (lf 1062958374515998790) (lf 1056857) (lf 1056857)) (lf 3227927)) (node (node (lf 1319071) (lf 7600815248872875294748) (lf 1319071) (lf 1319071)) (node (lf 7315529805) (lf 7600977394952135344186) (lf 7315529805) (lf 7315529805)) (node (lf 139104127639725) (lf 9224047653772882788364) (lf 139104127639725) (lf 139104127639725)) (lf 3260743)) (node (node (lf 16040452239) (lf 7822239229252087496734) (lf 16040452239) (lf 16040452239)) (node (lf 64327672045651) (lf 8043744303011894837332) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664576181) (lf 10335174682) (lf 139104664576181) (lf 139104664576181)) (lf 3342709))))))
set_option maxRecDepth 524288 in
private def p29238 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x231c0be878496eb0d2c5ba4fa384e209cc529802b124d3e7610a821714a600a44634f9986961ad45bb86b116f60c745b1856916eb314c1b48d108f0b0f34055434b9f321acc5bc86b50d62162c1a5846108ca2db418e8b6086973e8c35a86b11f32162c7ce85670d662de45bd86a70a2a14347d885e90bd62db458d80bd017e0c7449389a516c205ec25e82b506961b2c38d881f02661a0c08384a109222dd21a5c6b516ee0f243598b7904e605ec353851b0a1a1c1c3c2880901f20d2c32080cd085618542298b709f633e742b386b316f21ad45bb86b116f61a9c28f8319062e3ec44d28179097a0ad47d6868505ee09c4139881f104e294c49386cb0da21fb439085c5026e0f241e6804116c2231c01580b69f631ad43588f990b1616347ce85670d662de45bb86a71f62190c404880b10221b2c36686d1103e1fbc3868fb5124e05ec07e800b1f5e231c7dbc217079a17127dac6b116f61a9c05d80b916da2c6c25a8fb3855e1a127d8c27304da249c05c8b1a9f5b0ad425e86430d0a20247d5c821103d3e8e3598b791f46294c13883e30d623e745bd86a71f5a3eaa7d7c51f06320c5c03380b69f5b17a423084b50c86100c7a588089f5710445b64fa78d661ad42a44ec58bba3b127d1c6b50d623e642c686b316f22dec1898fa91f4d3e767cc8f9d1f463ea62ee852a9f4f3c7c7cd8b1a9f4b2034411470f8da61c3a7cecf9d1f471ad45bb86b316f214bc5b0853114a63e642b386b116f61a9c189858d0b163c7c58d85eb055e0c745b68461096a1a144118f9f8d9a1ea42024f9d8d6a1ac47cc858b0b1a2ddc3598b790a5e2d842988a530a5a1a9c28d85150a1a0c5c189831d0c16184c5b685d90bb6065c24f81c916ea00a41ab88c7089e05f41e68f4f16e13e662b386b316f21ac45bd86a71f32062c7ce8b1b033e17ac157826d0b0208fc5b1875709721b3441186849f3b3e647ce86b316f21ad45bb86b116f633942f48b6d1f3e0c742c9819714a615247d0c53119ad3e7e3598b790d6a2ddc5b085470a5e335a7cec5290d661ac4124860c9f3717ac6724f998a521acc3588f99083a182a7cccce50d662de43588b7b06260c342f5824b16353e5e25e81369f2b1ad435885610b153e4e1f687a180061e843f486be8daf205436b4f9188860cf27c7c4c5023e050a7c6c5410ca13e2e25884d31f11263e7c582a9054a263a7c5c987056626d27c4cf59026d3e1e28683b49f0b0c1428681709f0711ac1914f4d8a0a3d342024f7f8a0a3dfc3504f818a0a3bfc7bfcf430f753df63658f7b8eaa08fa7bccf451e0120ae415882d10393dde0c082bb05ba0c6a7bac41d018d3dce7b284a09ee309d40d34f6f8bb614aa2ebc6b507ba175a7b6c6b50bad3dae25f84c106493da63b682fa9ecf16fc2d34f5f87a23d7c2914f6587ea0fdc2f184a49ec70cec1da4f459e8a0bea7b0c19703913d7e1a983b49ebb1b4c3e34ed5850609e613c81a68dfb3b5437e4f5b8d9a202a7acc5050e3620843de4f5785c63d5617281a89e9f12ac7a741cf85f6073c3b68f5390421cf27a7c4d31e9d3d260c08f4880d30604267806902853d460cf81c89e9f11641f2850508023d363de8f4b90421e9a3e1c6d10f8614127a4c4cf00be050a7a3c50907693d163b58f43905a20aa7a0c8170df938d62468e349e7f02fc02f83249e7b20843aa4f3b88f2193a79cc28d12053cde08b879f0e27200c3894f35863a030a799c46108093cc62a286509e5f158c2c74f2d84420af40cb81e29e57060c785851b06353ca62a2860a9e4f04dc11f871d1e4b20343ab4f238bbe14aa790c31d00d53c7e0cb82bd04953c762bf852a9e371074125416b82fe05aa78cc5630a553c5e141819c9e2b330c65f831a9e270b7414a4f1184823c3e0db819c88ef030406484771e153c360c1847b02093c2e0c181049e131ccc3cf4f078dde1df2782c2b51df91bbe40186ee8d4b1aa426e86a48ecb20b43b24f038aca14aa780c6a909c21a9277fc6a90d493bf635584bd05f604dc3b68efb90421c6a77cc2fb0fe21fcc3b84ef788220fe2360c1170e2a1b043c8837a9deb20843f647b58a0a1ed441687ba9de720b43d8479b905a1e6a3f0c8150fc13bc6124819e8f971f2c29347018fd21c02777c6b50d622ff42ce8bf69ddb147c18c831700ce02ca3c0c7b90f013b06760837a8d771aec00146c580061b0e36286c29dd73ae419746ed902e1bb23c7c39b0f1d3ba62b28ee78d6a16ca772c42306660fb4771c77b102e1e723c7c5591d791cce401878e8d6f1adc00146c98d921cca75ac0031d6a0652770c5eb0bd208c476b83ea8f471ee43d147cf8f9e149a76fc52707d61f3e3e78edd8fd21e8276dc3550a8d3b661f682331daf1e8c3dc87509dab205c3a54ec38a4e3b0c1194ed3873216fc5e54ed18f9e149a767c7490e5320543944ecd9d963b0c2934ecb847208c2370c8150dc13b2620880c89d8f3aa43c74ec58d661ac4209860a9d871f3c3a7c7e90e9d3b06001878f10061aea75fc41106493af635e837a8f271ee43c94ebb86f21af635e878e9d733abc3c64eb78d6611043164eb58e52205435b4eb3861a0c1414a4eb18f963abe40b877a8d7b1af43e6c7cd0a4d2b3e35986b1159e2bcc2f58af49d5b14a422183fa9d5715b42b78c1a9d53200c3e64ea78aaa3372752c189045d) (q (ReplayFast.packedGroup 6 0xbec0a68f971389053603686b30d620c6409c80bb1f0a184c511814d19612bae3598bdf08d209b43588be1055e1ad45ee83cd042e05f41a5804103161a9c2868319060a08fc3aa86cb0de61c1c3b680a701f20bec03680cd02a605cc511434b8fde0c5c18681e90695281623480fc86970d2c35a8bdd0fde1ac45f08aab0ad63bc468d434b8d662f7c35a8bdd140a14bc5da853114d22a4c46b87ef0d622f842f585e9166a2f540cb8aab06962baa549c51f06320c5c01480b6940b2814529c6b30d6a06ec2a44a05861a1fbc18b86b517ba1ac45f08d110ad607a455547c98f92149a4d2c5271d8e0dda3f7c6b317be1ad45ee86b10b261fbc4d28f2d0a923e8453449a58d621acc5ef8be1166a2a4c7cd47858f0a164a3f7c6b50d662f7c5ee80410fde002c5298a05134a2cd41368a931a2630c42978531176a29a4014802b11ae24dc10b83cd08d23e62549c6b50d661ac430685290b15269602086b10d6a1fbc0058a530ace1acc549858b0a52158c30589a515d702fc4e24a9380821ac435a85930fde002c5298a050d662f7c5f08bdd0632344c618852f0a622ed453480290056235c49b803b0072017410b82731f0a32c464989c51e0a05345114a538d662f7c3588be10bd617a459a8bd5017e02f44e2893702f212f415a813708d209cc07e88c78e36208438347ef8d662f7c3588be10fde17ac4638b348fdf1ac435a859303be1acc5ef8bdd062e0c4c50281c914d214c42c585630fde345a502c6b10d6a164c020856717ba1a9c28f850d062e0c14296858b1f2a158c4d289c500c6235c0be8217079a17143fa86d10df2029c0368203076e2bac0398bce934b1ac45f086a70a2a1434186830502f212f415a8685104e1b443908135020e0a6c2528b87021a2f6a493c6cf0fe1231e3588be10d662f7c2f48bd5017e271415a8567097a1a9c0bc8041026e1c8436888270d061fbe01d86530d622f8428a850d061a0c1414d84a5170e196c5ed4785862e0c340f14551862e0c340f2434b8256072c2b5804700d631da0abc6b50d661ac43538b7b16ee2de43c28b61079211942978b69124e05ec1398551152608442b585c50fde1b3438480fd02ae01045b489270f0a2d8428f8319062e002c00a80b7118d055e35a8b770f0a2d841e486b316f214bc3588b7b0aa22a4c2b586a7042217143f886cf0f821dc43f786cd0e121fb4365871b14a60d2c68d85eb16362da4493827302f6281423280bf01f2055c4d245518d6a2ddc3598b790f0a2d84297834b0d622dec18b830d16e217ac58d8c5316c615a468881e50d6a1acc0cb855096e31acc5bc8b69124e09cc52986b516ee1e145b0852f08ca0f241a586b116f61a9c68d86430ad2203c5b186cf0f120d3c5b489270f0a2d8400580151f5e231a5b4ca050d6a2ddc3598b790f0a2d84297846506961ac45bd86a7062e0c346808b69017a02ec58d89a5055e09b43218b71101207b4365818b1ef52da650286b316f21ac45b48b7a9a03294c50286b516ee1acc5bc834b0d622dec549856b1a362da62f58b6896e3010435a8b770d662de43c28b610a5e11943588b7b0d4e3eb47d18569118e019c5b14b69817a2c6a529c41d140b1e1419147978d6a1acc2a347858a3e1e14005851b140a0dac29686b516ee294c5b183c50d622dec2b484b90d4e0c6418b8b6900820e143cb86cb0fda171410b88c716db00e405a4a05940a2da65298b630f0a002c28f8319062e02dc7d888c6940b1ad45bb86b116f6294c5b185690f0a002c1a5851f06320c5c01d80391f0a32bc05a8c8f140a231c0a38071193e2da419a80f094a70c7435a8b770d662de45b88a530a6209c43588b7b0d4e2db42f48461096a190c40486cb0f4e10125b8c78500160d2c35986b1062e0c4c7ce8fb51a362dc429681c9063a09243094b719f3a0d2c7da8d1b1a220c741a586b30d62146c286860b0bb2177468e8d0906aa3404227842316e13ed63598b790d622dec2f4831d16d93e8e3588b7b056a12f435a8b77079a085c0be86b316f21a9c18c86431012202c36586cd0e361bd43df8135014e1414083814f00da3e145024f9d8d622dec35a8b770ad62a4c629c34b062e0c3403081e88f0b0d2c3598b790d6a2ddc3588b7b062e0c4c3c2852d0a62294c7ce8c53039215ac2b48a9316c6065c18e8b1b0c2617ac62c4f9d8d6a2ddc3598b790f0a14c452986b116f63e740158029124e231c0bd83cd1f462d8c25c85691f62010405586f30d961e5c1c24fb18d6a2ddc3588b7b0ad20d2c18b830d18ee012c0f48a929f471ad45bb86b316f21e142988a530052231c01589271f463e741a5851f0a2a0e4435a8b77079a1acc5bc846902f601047ccc0ab16eb1bd4366870901f9055e06686b116f61a9c2868319060a12f415a8505026a0bec0ab810702de28123c2cb751f623e643c24fb18d6a2ddc3588b7b0ad22d8c2b58a9306961acc5bc8317061a09c41368a531636065c03081ec8f0b1acc5bc8b6d08c21ac45bd85e90d6a2ddc5ba856916c615ac549834b0d4e0c5c186864310161b3437a8fb118a23ebc62c88c7042e184c3c281ed032e15227d8c6b316f22db423086b116f617a43538643101e1b3c39b880b0d9a1bd435a8b7716ea15a45b1856b15260d2c18b830d1f3a1e140f683690316344c0d98613032e294a3c2c04100ce) (ReplayFast.packedGroup 6 0x309c1598bdd147a1acc612802512a609cc0bd80410d4e068458582d7040e073a7cdc2fb01f61dbc7ccc80d0e113e5e4ec84bd1a0a231c07c4f878ede0bea5eec31900722f727c2c653094630727bec5510b262da466e4f7b819e055a7b0cba71eb3196c60e4cb18d6a147c7c385b88f5b12e4282476382f63e6238cc709101a1bd236acc09017e2d5209ac6d10f5902ee35986b5184a00944a9827308d205ec02086b1184e328407c85e90bd61c1c6048b550d9602fc38d8d0513b100960208025019a1ad43588c270d66309418c8039007602ec7c289d9147a05e425e8d050e3a1b343d486d3026a32c40ab80e51826107422d840518111b4e35886b5184e1acc61285e90bd6302405e8b5482bb1b4c3b141358d621ad461382b5097a05e435385150a1a0b4c7ac81350e321c8436a86d10e46209c0ae868109b2194c2528c1c9eb31ad418683051eb11d6e416875a99631ad418c8f85147a0c341828cb11eb3042414a8ba6804b0c5c189830d060a009479540bb8d621ad461386b301763092012c3190d621ad461386b3184a1434182803902e628f401289d9017702ec5e7805f00ba30242a88593158e17a47a7c56f1a3500960bb803b00821ac435a8c270d663094353830d097a0ad4682871b0d961db47a78ac7004a29dc138820d05f60b4c16781571e262e9a012c6b30d6a30940158025178e237c10781589e9f1ac435a8c27097a05dc0208d050e361b2c379803900160c5c186830500b2018446f8551078e02ac1058213161629dc10181b91f2a07920acc6b50d62309c25e83cb0d4e11940bc87bd0a0a137c609876d0de60ad428d83130156029c005801502b2254c17d8f0b04ce03940ab4f2782f2042c26c8f5902693c6e3e2870c976b14cc5da4ef58d6a07fc2da4eeb8ac216ca682c2b5026d305635a83c507762fe25eac5eb1f65298e368817b0e1a03f251fc6b50d661ac430585290b19255635a89550a5e2f524aac6b514c62f1a470c31706263d8226ac50507e71c2440687be877f0ff406143958d9e1bda17acd1107fa1acc28f8319062e0e3c19182f5072a05ec0be895511c2009c05b43958d660bd41fe83231a220e3c25a851f0a36143418c8313061a0e5427a84fd08b2118c60a895507e6041c1df845508a23c2c2f0802707f223840918f8f024e00f451f89db17560ed416782b502662fec38c80710daa1c8c0af43bf8d661ad461286a70a3e146c18c8317019a03fc07280e3016e0dac0ab8a3f11c214b416983be87e70bd4359839508b23054231895509fa13d41fe83231a220e3c28a850d06320c340a189db09aa128425283f31e311356359851b0a1a308426a845508a217841fc44d58d661ad461286a70a3e146c18c8317019a03fc07280e3016e0dac0ab8a3f11c214b4169810b077f085c2e2815d0fd620b439143958d660bd435a8c251a2212d4353851f0a1a0e5468284d5077e141226acd1105ea0e541c7851506320c3427b84d502863baa26ac6b30a3e143426a8c21024628fc2718bfb007a0ed226ac6b30a3e143426a84d917f628fc04683b49dd712d435986a70a2a14347758c21094212941f1865308021a0c7d287a89dd70ff435986a70a1a0c641828f4f09b2305451f816f1d8f038c06143bf877e0f345fd88e107660ed40448d1d8ac216d2682c4b50d661a9c28a850d0f7a1b2c3d3881f08021a0c1f18653093e122c61043958d660c3415a82a90566276c5d58acb023a01a217ac3fd06460cfc688838f06fa12d435a86b30d621a9c18b830d0bd2118420287a70f521b2c36687bd10461a1433e82f5072a184c30582490a52078c2c643958d4e34142af83951a2f3bac1bb4395872a0e5c2824d1187fa0c92680c0fd118e04da629c74b1003205c4004bdf863206a4074808b17bd30c618c833d01d602345efc1191f0908be0c486b30d621764316862f0c1a107c126823507d23b5c11746bf8d7e000a5eec03b1f092f6e07f80ec96ef06e40ce4b698d6a1ac45b48b77184d2f5629a8a7694c714c45314bcf8d661ac405d80b90c252ed600b8c50970f186c6094b798d661ac4614861b182d2dde2b68acc96d31ad45b44b718d6a1acc2a78c2512a629dc5e38535003231425b4c5690ade2b1a5b1c41d06492d86189830d1e3524de1b483208fdf07142a446fb8da61bea0a6c317029a1fbc3588be10d6a2f7418681ed126d2bae0a38c8c8aa3053457587ef0aa12bae3f786b117c21ad45ee8937955615ac66e432b86560d2e7588526829b1acc5ef86b517ba053453485310696335a39ec317060a00e4101434b8d661ad42a4814d869601040c586b317be1ac45f086b517ba1a9c0a68bb508ca0f24297873d1556065c59a85eb055e09b43218f7d10111cf6108856b0566074c2e28ef50e7905361a5804103161ac45f086b517ba0534005802911ae05f410b83cd01561bcc365873d126e2cd40cb8aab0ad60acc0e94937829a00ac49b802911ae1acc5ef86b117c217ac575414d86961acc5ef86b117c205342f585e9166a2f540cb80bf1637147c18c831716da01aa0a6c34b0a3e0c6418b814d16da235a511c1791e4d05363f786b117c21ad45ee814d032e2aac2b582491a35053635a8bdd079a085c0be834b0082062c3598bdf0d622f843538b35055e09b45758937047e1d543ab86cb0d9a1bcc3b6871d014e))) (q (q (ReplayFast.packedGroup 6 0x7a40a6c39116d2154205dc6b10d6a309c15a84bd004a1a9c28f85150a1a0c34182803d0722159c2c686830ac6129414d8f60806f05340c580630d961d5438d86b10d6a309c15a84bd02f200943598c250a3e0c6418b830d060a3414099810702b22d5401b88df0166020414a80bb147900de35a8095008e00dc56341598bd609b411f4037832e02f401b414d80c61b2c38d86b10d6a309c25e8179004a1acc612851f06320c5c05b88df02b230240ad85eb16aa34140238ac7032e053405e8b70829b009435a851f062e0c6405b88df0d62309c25e817900c61b2c38d8d05009205340ac831d1811056e35a80630d960564604881f0e361ac461382b5097a1a9c34086530d6a1ac461382b5097a05e428a850d0266041c20e84110946342c2478c1c82b31ad43d386b1184e12f43598c25013f17a4799409b897a02660bc813680c71ad40bc86b3184a1c1c031895308d209cc07c40638d6a018c5aa88090d6630943588313060a026436980bd19423024230809b04ce055c12f85d90c15026e18986d319420c1435986b5184a1a9c31f861504be055c7628b868133009435a851f06320c5c04c88df01fe02da04cc6b30d6a30940ac8c1308b61ef439286b1184e12f40bc80250d4e0264175826702ae038407f8a3d09be14140b0809f013630e204cc8090d6a018c5aa86b3184a0564609845b01321ef43b687250d62309c15a84bd02f20094353830d060a0bec36980ff0c7e186c0ab80e1147a137c1678505174e0a5408381af02b6027c61c40998d6a0bdc109820f14ee2b1c35986b5184a1a9c36980ff0132190a0acc6b500c62d54404876d0d62309c15a8179004a1acc61286a70a3e0c6418b80e301ca28f40ab826705a60bec36980ff017a02dc60488df08c2084c107864314ee2b1c04cc52d11c1018e3b687250e0e1ac435a8c27056a05e401286b3184a1a9c28f8319062e17ac136806312a6056427a845b08c211946098c09178e180407180e5147a055c16982fb02c201b405988df01321222300c41d1941026635a851b06260bb4109809914ee05840158a3d01c63c2a244c6b50d6630940ac8465178e116c60984f50e0e018c4a9826d0eda1c943588c27056a05e401286a718c2038c0728a3d02ae0b4c17d81610426027453b802b187106be3de87250d621ad461384bd02f200943598c250d4e147c18c83170c36055c0708a3d09be14140ad806d013602cc46f41598d661ad4612826d0d62309c2f586a71012190c383806312a61ef40ac86b10d6a309c3598c250bd608d40d78ca1039f107430941af8a5a1acc35a8c2504da1ac461385eb046a0ad425e817902560094353851f0a2a143418c8317062603fc05b88df009205340d78bc712aa0f2c0e485050316032411f875708221b3438e882302661a0408384891f0906be18e80c882b314b435986b5184a09b43588c270bd60ad425e8025062e0c4c6308a2301fe062c61c81c9035a29da031c26d02f211a407c40258d621ad461386b3184a0104012895302f611a4139806302b23e5a031c6b10d6a309c3598c2500c62d542f58bdd147a00944a9827308d201043538313060a0334067815704be185431f88090d961c6c0d7815913b106be0bd84bd1a09056635886b5184e1acc612806316aa17ac02e805f158e164c2a88b631e9d02ee0848ba680c71ad435981590a921ad40ac8a7717ba28f401289530d663094189830d00c6092c0e7819b01763e8a031c6b502b2147c39e851b00c60dac0d38a7717ba28f43598c25004a254c139846902f61ac461386a706260c142f38601031606bc12f86150bb218b431f860b066a202c18e8bf90d9a154427183bb0f7e1eb20d7c6b30d6a3094012895304e611a40bd80cd0ede237c009821301f606bc39bc70b0fe61cda3b7c51f06320c5c5b646018d6a05643008a7680c7056435a8a77004a002c016876f015a018c300c1cf1f41018e76281590d6a066c0318eed13b2154419286010d621ad461382b5097a2f7451e86b3184a00944a9846900821a9c28a850d062e0c140d2852b040615942d8849f182a3c9c60e4b0b82f634023b7c6b502b229dc5ee8a3d0d663094012895304e611a40bd8313061a092c0e7818b01fa3e8c38580bb0d9e2b1c39b820d035d1cf6012803316e102ee35a81a717ba28f4012895303be02ec0688c130c5614ac35a81a514ee1acc612802512a609cc23480410e7a16c402c806117f2237c2a883bb0026084c3b140bb8d621ad46138ca1017619e464f41cf8d6a2f7451e86b3184a00944a9827308d205ec3588c270d4e0c3418280cd01f21c2401d86cd052a1dbc5d382a9059e0bec109820d11be016456341598d6a2f7451e86b3184a00944a9827308d205ec3588c270d4e0c4c7ce8f1f158e0acc0ac80cd01f203a438481a10d9a2c2c3b782d7040e0bea0acc6b506263e7478f8ac7061a092c0dc818b17ba28f401289530d62309c0ac8c09096a02ec0e78f7a82b31ac435a8c27158e0acc5ee8a3d004a254c0bd80410d66309405f89d91636016c25e8137063a237c38d8bc7041e20840ac4fa386260c1412f8157019e328464e863719453e8635a8bdd147a00944a986b30d620c4c1828b611d8a182c2ec825f02ae033c5c34f9d96c6009402f841d01852e1e35986b5184a146c2868ca308a62e1a0e7c6b10d6a) (ReplayFast.packedGroup 6 0x255c234827302f6147c3b7800b06321454286830d01fa1c2440686f50152153c0618143076a04643668bfc8a9f01043588317061a0c745f0804b03c62b32271c6b10d6630a42a784e30a9e1db4358878511c605f400587a70f8a1c343598c290f5a29e40158a0512ad1eb60d58fa68f4f1ac42a7876d0ede002c3598c290e72071453c827103611e162a7800b0d621acc61483190a3e0c5c0598029004e29e44ab82710d62016c5f086b3185211a4020805700b2277456684bb0f0913f600586b10d6630a401283190a3e0c5c27e84fb079a0f144718be1016600a4013806700ca010453c8957159a2774138878585622c2a3b7c0250d62085410b8a790052238a2a7c6b50d661db40e2854e8edb1ac4286851f191a33f41da839b17f91cfe3588bfd004a2c442cf86b117fa1ad458885b900e63242391c7c50df11c6e10b83cd014d1bde2ec862c8da31ac45ee803b007229045758cac8d9f1284656848d1845138e138827314f200ac4ab41d3883a0c8a01bc03703a61ac4359851b0a2a1434762841d1816182c2ed85d9089e305c24f8c2307ca33420afcb7b0c621c6a01bc41d02be1acc3588317061a00dc309415f80c22d8a098c17d00e2138c05386f10dee20b43f987230e3e057c17481308d9b01c45204211804a1ac428f851b062e0c4c0e4836b14f22ed45e441d396c6028c020803b00be016c0e986cb1de2084466b46cb8d6a1acc76d42118d621acc6148025062e0c4c298852f14f22f241ab81c883a7179c01286b30d4e0c5c18986cd13b626444548211056615ac0be83cd0da2207c41286cb0d9e1bcc3f6873f01563edc0e9800b0a5a14c40c581c913051b362f380250d661a9c0bc84bd056a04dc39e871d0ad61b3456587a9083a3ccc55e473d897a341439e86848eaf110c075471b8d622de438d8c168eab12f415a868502661cf641387218f8a1c82392c5d90a551c6e0698ca285eb0bd44eb89b7021e25da17ac2f51432042c5d146d5995633cc1468cc2829b1ac40a646d38d62145428684a50942158c2f18668810b147c28a8319062e0e440ac80b7010a0d5c19c41598d6a1ac42a8859316d20562368c6b113ba1a9c28a850d0d0a19fc2578653094a275a31fc53104e2180677c85c489130d5c0184429804a1acc5d5853114b90bd608681091475056618b830d18ee07a4065c0cb1152013c46040cb8092012c4c840a38d661ac428f8515062e0c345b18391083a184c51f80378492078a012c6b50a3e145418c8317061a009401b89d90286028c0658bcf02b200f405981cf86ae00ba0acc0250a2a1ad40658b630d62309c28f815b0722107417a8c0881970c34012851506321ad401b89d90196050c3588c27023a056c7c78ba71a36307432d8d27029b158c33640a381960094051814d18f1028e35886b3039e1ad401b89d9061a009428a80a30a3e0c5c05f82490722078c51f414d8d6a147c18b8319004a02dc46f80cb18b2025c64986b50632009428a830d006e276401e814281471ad428f83170632009405b88df01961454186803713b2050c5b180a281971ad401b89d90d62309c3598c250bd217ac36a40a398b231e404b803d192500de01286b10d6a309c3598c250a3e0c6418b8313061a0c1401b80cd029a02dc79588df12a6028c2a880491872004c53b8b6318f217ac5aa8f2d0b262da463b40a38d661ad46128317060a0c341898037019a0534795895304e611a428f8319004a02dc46f86b1184e0ad425e80a30bd2302438d831d178e00540ac40a38146147c01285150722159c35986b5184a0c5c182830d062600dc066814d1e56254c1398469063202dc46f812b0d62309c3538c591f5a31e400a80130a5a011c5e38a77158e0c7447080ca8147147c01285150722159c35986b5184a0c5c182830d062600dc066814d1e56254c1398469063202dc46f86b1184e0ad425e81790d4e146c28685e71d8a1a1440f86cb0f7a202431f861508a6304c213842918e231340518504829b1ac435a8c27056a12f43598c2500161804604871b029a254c2348488835f0e0c631415982f206ba0a6c71b0d621ad461382b5097a05e401286b3184a1a9c28f8515062e0c3436980bd16aa04cc38e87210d9a1b443ab882702b21a140c5856703da053238dc037019a1ad428a850d06320c14083816f147a042c60e84110941180601b80cd0d621ad461382b5097a1acc61286a70a2a143418c83050bd21184300810702de28f40858c1d094a128432983e30d02186e411809f8d9a027a300c6b30d6a309423086b1184e17a415a84bd02f204cc7cf871c891305e413981af81fa231c09940bb80e2323a04fc7a90805018e186831703c61ad43588f7c806f1ad40128317061a00dc03181e3158d018e35886b5184e12f40bc80630d961c6c40f8d05013e009428f8319062e072c02388df017602ca04fc037004a1ad418b830d0aa2027c0f68ac716d2013c63b409f806e1ac435a80250f0900de03186cb103e1c6c35886b5184e0ad425e86a7006e159c34186530d621ad461382b5097a05e428a850d061a0c140998297020e2e9c2528f58806f00dc03186cb0f4e1ac435a8c27097a1acc61281af063a027c60441af8d6a1ac461380630d96154438d84bd02f2009418b830d1a0a013c0f48ac6806f00dc191415b8ace147c28a8317061a)) (q (ReplayFast.packedGroup 6 0x1e1e5f6859d17d11e160e5858c8edf34947628d0c8edb303c32c8c108e7f1f4c293473b8d62055c5ac865716b51cde32f865b002d1c363848bf30cb22fc2384c6b117122e3c32b8b8c8dab1ac42a88b850cae2e02367c6d509221b3a37cca950cbe2a9a36ac1af195d1b4654e865915851b3e63e83831a411b362d0859f0049170e35a8a29144e16744f6454f97b22f5c2b58aa689fb149c758832e89c7154435a86b11796166c552856b179911960bc826f01f9116e00a820f008e1d8a1f9c22301650f261f0822b01690c66163869284e30f5c260852284db1abc2e1423b87be02ca108c60909921a420afc6b105021814326415b856a1a0a0aac46d09da0f4429141538ac216ea0a6c589064904de22e80d101f104c60be8049097604da071c1790562011c09b40858d5612d42f7868480c7177420983f8806f09cc234850507e603e2013c5df0cd1005e3588515002e00f418683190072050c4ee851f062e1acc35a80270fde02dc471802502f201b4353852d00c6159c7db87f50f8a1be438d8047159a01245f080370a920c7479680c880c7147c28a8317061a07a41c88158806f1e5c013402b82fa00da013c027002e01b435886b31852009418c851f0a3614541868039007a050c4ee817919ae14bc2988bc914f20dac014800b0ede00ac4718957079a00de139846916ea02a2013c0170d620c6428a8317061a0c1401c803d02860a545d686d5004e07a404240278da6053200bcc8700c6005c1aa8017004e018c35886b31852009418c850d062e0c4c18280e30a6229e40e480290056238c4ab803702e62904037807116222ff40d0833502bd00de0128027062e0c4c0e480630d6200a4471876f09fa002c3598c290056255c23482730ec6056c353817d01fa1c343e287f50b82165401b830d060a04140d0873f04960cd461880c0820b080c0d440e3804e00dc6898cb90d620c4c186824b19f208e45ab401780c60c9c35886b3185200945e483c90a5e119400b834d0f121fcc3858797185e038c4ab827301f9038e35880e316ae00943598c29179214bc00b8797185e31441e4846500c60c9c1a68787101a1efc35383190a1a0c1407f80bd017205cc64e8c0b13ba29040aa84b70a09038e00b80250d621acc6148bc90a5e1e5c6288027185e00dc6898cb9079211940318327069a1e243f9870b0f161f143b986a70632147c2868317060a09b411d80fd12ae03fc0b98c9d0da229040a980b305f6085c47140178d622f2401386b30d6a0c6428f83170626002c05a88e3002e29e42a381c8804f1ac43598c29004a0c6428f85150a1a0c5c01380b511c608440718bc90f2e14bc646809718ea04c401d86cf1a0d038e13886b1020a0844012851f062e0c6401380b511c60f340be8063006e1acc61486a70a1a0c1452980e3066a305c22d854f02e2046409080e1024627745d6863118460a9c27180971f15153e52982710d620414108851f062e0c6401380b511c600dc3598c29004a2904078825d09c6025c0378b11034229e40ce819b0a6202f463a80610649038e529806304e20414358851f062e0c6401380b511c600dc3598c2917fa0cf4071844d148201c4271cc93191a18dc64a42718d620414108851f062e0c6401380b511c6018c4ab801500262f2453c81bb09c60cd439f81a101d22f7c13844e38a3e0c5c18c80b501d630c4138cbdd0186030418e88e102b1041610886b10a3e0c5c18c8027016a238c0be8063064e146c2868313060a04140b98957148200540098bc914f209c419a8bfd0e7e01c463f80cf08c306845bd42718d621acc614846904e600dc60b80d109be328407c8705105a1ec4218863714a63272108cc45004f062c35886b31852009400582110ede1184014802714f2255c298827109c605ec234873701f9118635886b3185200942308531037229e20adc04102b5118635888e302fa084427e876f0016062c3598c29004a1a9c23085950b861fc43fb87f30eee1c2c39d84e314f200ac4ab82731409138e13881b288c30c5c18281b904060692108c211080306e401842118632147c18b8211016504c603181310675084602d83208263018c3cb80250d621acc6148bc90a5e110c3688c9c8177178475b40638d62147c18b831909c602d447186b50d6604c410880bb00c6151a05dc317060a1ac428f831909c602d4471850d0772080c39f40638d6a1ac428f83170632138c05a88e30262084435985490a5a02ec01283cd042e05f461486a70a3614342ca8cb10b8606843f88b7b0fe6099c031880f0e161eac18e8c0b08c21904321861516f217b422a844f16ae03341f180f90802255c25b80b913b904c628f84e30a3604c4529836a826302ec358851f062e0c6427180b511c61acc6148025179214bc3cb8c8d18a2025c63a40bb8d6202ec5ee8a4081771ac405d89dd0082009428f83170632138c05a88e3079a085c35a85150a1a0ed45fe80710262041c085810918462eb42528c89073219942d98c9081771ac45ee8a410d62147c18b831909c602d447180250d6a143402e805f076a2b342c98be117fa15b405d44e38d621acc61480250016138c2978531179229e43b7802b0052255c471827308d20f343b186b1004a1acc61484e30a6229e40dc8041004a1ac43598c2909c614bc5e4853114f200a447183cd0056) (ReplayFast.packedGroup 6 0x346a690c2c303d1070e0e181a69443087c2e949c3944204244e14d1b85ca05c260ec5bf183a15ca689c5e3093a0fe23bdc77b065d14e631b85389a1b0e641bb4d0b88460cca682c2e104bd3406284836a8dd31ba43ca4cfd8d0233e67d58f68997316fc29b86170b4532c612681a6995f08640cd4cad893a3052651c24f0465328615e8219063531c66388c6f0635327e2b281fd0b69327631b853c992b18dc2f94c7998f208a419083d91ed9324e11285d297f32fe40ce47b58f6a124a648c4230661323e1e98338991b06ec0d24c899e8a1a8a63fc7cd0a4e1ccc3d1837707d20e4c20f833698fb2b9c40b4c798bae08a4112819a98ef0f6c1f94c75867e318e20f833a98c30cfc1914c598bc60fe41fb8433184931461d38bd6989b09ec3264c398bc60fda618c1a50a8616da4eec39b13ba0cba617c40f064530a623f841f1829309e2088322984b125424b8522983b1f843e44c1b881e0fda60ac5e307f5304e19f833898230e6c604c78106652fee0e18257034d2fe611a8ea497e70dec78483ea837f0c0418781f9037e097c0d14bf18f020cc25f6c5bf0a752f860fc81bf03492b2e2468aca97bf093c5cc4bdd86ae0c8a5ebc351067119b61aa83388cd719b4294866a97ab0e641994bcf87320cb25e6c0070d892f2e39382fa978f3ae41bd4807940a201a5ddcf5b10612ee61aa833a976b0df46884bad86460c8423584c70a452e9e237864c973711fc1f64b9984723a925c7c33f171b0ff41914b8b8d520b5451486a2970f09340d581a696f306e40cc45f58c6e17d25baca050a4d2dc61908325067e2db61fe833116d33b8c1f44b5b8ea23a925aac27704bd0a461488b548487090c7874b5585260c6a58dc245033d2c460fc8af3836a0692578c38d06492bb604b805295d70cfc1984ae987a608a47b64ae7883e2b961c9833c95970dec7848816958f06ac0d24a7983fe069253bc3e91dae3a92537c393067129861be83fd063d297604b80050d761b940294a5184723a947678194949f00240c84a4b8f9629264008622947f15947b74a3d81fe030a514c7c31069289e127853494471d0c3634a058f460fa24f6ceb906ed27761bb89db867e27661be832090430e0c1bb4817891a0fb240ac39b066520362e0863f924e1ef210ac2150c7d200e0bc8f8888b70f2c22d403782f600da39ec1790e791fee1568a228ff31aac7d647f382f23bf23f4c1891dc10a6632982988eab05e43aa47e3807a3d8a3ebc1791e0911962318464826f05ec09b415b8d56056a3e2c6ad17a91ee60bc8d048f171acc7c647778d663cc2321c6ad0c8519063568640826705e409946a18d521a82351c6a90d451a76354869c8d3f1aa434f467f8d5619fa0c8c187032106560c381948327061c0c9418f830e063a055c17d0155029e0be80a68b8b1abc2e240fd82f603f207bc17b01ed03e60bd80f881eb05ec07a40fb82f603ea340c6ab0d011a1635586848cfb1aac33e46838d561a0a2e0c6af0b811d1e3bb87468ed31f143c547278f8a1c9a001c76900051d4e3b487528e071da438146e98ed21ba238bc7b90e2d1b9e3dc86e68dbf1ee436f47998fe61e623a1c7f30e851ece40687b28f5320343d4475f901a1d7a3dbc8210f6d1d9e41087668fab1fa43fd47158fd21c523e8c8030fc51b9640186e48f8f205c3eb46d9902e1b623e0c8150ff11efe40a87d48a4f1f4429345058f8e14123dec7c10a091eee3df85048ee71ef428247718f76141217dc77305f51b1e3b882fa80071b1c00146b98d72000a054c17d015126de0c48eca84630624118416182ee0582108c6b1042126463598f3a86331ac418c43f3830a0fca11dc1850475021615780848e3705f438d49838d5e3eda4bbc1811f1d255613e8f1e92a71b3477740b7830a02da058c185016102be0c280ae816b061405a40b3830a02ca0a1c181028505ce0bf817282df05fc0b745d58d6a17522e9c6b50ba5174635a85d08b9f1ad42e746958d621a52328c6b30ca1193e359864e8c9b1acc326464b8d66192a324c6b30c9105b60bf816c82e305fc0b846938d621a4a348c6b10d211a3e358868e8d1b1ac434643c9830a0f22034c2c300d11cd640687348eeb0bec2828f5d0ee91dae3b582fa905b0bec3bb87748fcf0ebc19e47098a4e3aa43f342998a2a14341868305094a0a6438445a98ab616a23a0c82d0e81238e0c48ed88e1b1acc0128bfb0a5e2eea013c6b1004d1c2638487370e19237e01286b50d62237a386c6b10e19237e5c5865917ed23060c48239031d1e9e21583328a6b18dc31145338d6a1e9c29985350a622eda299c6b50d662fd42998bb891530ccc40fc6230efe20163f4880490331fa440c480f8d6a1acc5258af30a622bc23d8c6b30f611e9e35a86b30f4d1f3e4078cec8f631ec43e78a510a5e2922407ccd108463322119c18904651cee3598025184214c453a41578e761cdc35881570e7619645b9480b8d6a1ac40128c1b0cb22e723f8c5a70fde1df23b6c6b10eda1cdc5cd865717311fbe40187e68fdb1234772476d8d621db45cb47d383123b0a3d8c6b50d661ec2361c52700061b0c3e847878d6a1e1c57647cf8a6214cc57447b1960e293c29a8ae68f5b0ccc3bdc0030ef6205c35c47ab8f9e0fb23d3ca6d14de14bc53045a98d2e16a23c4c6b50d662bcc578852f15c9)))) (q (q (q (ReplayFast.packedGroup 6 0x107c1f38cd08def009435a86b3181a185c37b83eb0edd1b4e32985150a1a127c366cec519c9188635a86b30a2a143460c8c27093d15c635886b502ae221419f80a30aae1f243f089d90ae1122620f83ec82af055c00b8cdd0a5e19d4244865719ca194c1868305052e194c28a850d0c423b1424f44898ca61454286830d060a33947628297093e2b5a0abc52f0ca60cfc35986b10a2a14341918157093e307c14cc48b19a1055e1fe86b10d6622242af8ec50f921f042f88ce48147005c66e408f832e0792013c1a10335005e05180270726005c0478cf30abe3e541be88de811f005c18b8313061a0c1478a81890911005e00b80a3004e147c286808f076d009e60980268147332414c8a7302ae028a299c1b90335028e14c8a730146009c19f8cd706420d241be8c450a6633840dc855d196e061c4d242998a3e14341d983b50ac23bd2051c027067e1e5a013c6b50d620c5c1868027014616342c5838f14a6078a051c0270d9615840518cc902af0e6467040a3804e005c18b86cb060a1584366851f0a1a0ecc101803d0531009e66b80a30da62b4456c8027002e2b6c0ab873719e60684214473795b2009c52d86b50d661ac431785e10b1a33cc214895519ca334435986b109161fa45cf85eb1741055e56d80a30da62b4456c802714b61ad435986b119ca2b7431785e10b1a33cc39b815719a208b43f4895508511fa635986b1169e2d443f48b5295bb005c0d08ad101461b4c56c802715b610a46794adb81461b4c5688ad9004e1454286849f0bc214aa56cc1890d661ac4186830505120a5c14a85df0cce18b4317847f093a107c1268ed919a12b4618b8313061a0c1478a46d38146005c3598317061a0c1429485610ac618bc10181a1052e33cc214803d0da5296e762822f8d661ac42ec860b07fa33441178cc294a3002452840a394b6028c56885250aba3384244ca730ac6005c35a86b10b1a162c0ff830d062e0e3c0f18c6b06fa072c28f850d190e0ed47768a5d188a06e42444ad18ac6005c35a86b1062e0c142c5837d198606244d28ebb072612345398cab007a080a051c0a319e5296e0518a5b19e529ce35a8eea94b733442b185e30d6219a418683050cce127414a473b8ac214aa214ca5b08521cdc39d4a5b8d6a1acc3588a730e6e195c5d28ba90a62296a539c6b1101618842988a730cb22962310c6b30d62307c32c8b9e8147005c18b830519da18846728ad1040600e40514ad78d66308439b8baa95a33e541be85610d6a16cc1c9855f11bf0c5c189830d060a0ddc3998f1503121f32310c55f0d6a188434b8ce10ac216cc1c988df140b062466148df8abe1ad435889a506fa162a310c6370d66222c76887cb100a1f1c3108b870a7921963588b7d178a19645e147878f0e1702431cb690665187e31b861e8e1b1e04197462b9f561dca00bc1a9049a0694767862b19ca005c35a86b30d62182c30680a316c2065c1c785928d9b158c679462b8d9a185431546cd802e14ac2b18cf319da1c3400b852b0aa61acc18b8313061a0c1405d862d083e3c5466881890d99217663a853c8f57122c1f646cd89161eaa315c70d0d96335c00b852b0ac6154c6798ced0d6618dc34b86211116201476840179d9e005c35886b50a52162c1be8cc30aba1b340c489a4802f1ad435885290b1a162c35981a5071e18ac00b8b0f01462b6c672462b8c5614a47678ce51ede176456e462b8e1a06940d486b50d6214a42c6858b0d66179c42e862b12aa0cec18e8863161a2b642f68afe90c72b5c432485d8bce1ac435a85290b161c340d48ecb10ba218a432caef15f9218e28f85150a1a0c4c182825f0bca237c7c8833b076e0c7401e8f6490bb179c35886b50a52162c38681a9049a0694767858d0bc6255467686cb0d6a1acc358885d16122c344328ad90b2e185c31b85ed0a4e2814683485d8d960df43598ad710c618dc2f58d0715a221742ae831d18fd218e3598ad70d6a218c5838afd0b2e0c74768833b100a107c3114ad78bd217bc56b4adb8bce17ac4aa8ada91bf18ac46f84430bc92bbe2f58ad095bb33cc34b8cec959f165c29349539e863bfa3f4c6590fd1237e189830504bd203e3e3853c8e1b3b2c670870d0d6a1acc2a3833f14a633241cc855d09fb32dc0c384fc8e1b3b2c3868ce08f0f249c419470d8e1a0e64664470d8a3e146c765850d07661c342b1852b0bc6177c22787cf0f0d1e260dc81a48e1b1e2428f8ecb0a1a0ecc386855d199233cc407887909f9203e4a986b5061a0c142ce88de8f633e6407e47898a3e3b2c28683b319ae203c3c487b119e5298e53182fa8f631ac457a8af7061a0c1432c865715ba349457747898a3e3b2c28683b30d6a1ac42b1858b0b1a3dbc672838f1e5a2b3a386c51f1d9614341d9833f19920e64386878919ad1c3666b851f1d9614341d9895319920e6419f86b5061a0c143d8870d0b3a2fa467988df8cae237c5f78d25824e0a6a5f4c6b30d6a2fd4358851b0a1a158c2c5858d1ede14ac1c785e30bbe3cb42278b3b17d217ac30b8d249daf158c7b74ecf9d9633823d8c7b10d9a14ca765c6b51a391a6610b83cd056a12f40bc88270fea1a0c34285c10b8a18f434c82fa9d8709ec3274eb9843a00ec0594eb782fa1ef43dd83951f3202a417b80fc9d63050c15f80c69d5312fc2524d278122) (ReplayFast.packedGroup 6 0xc4e00b8f76861b005c7af4305802e148a14fc01706350a7614e82fd053d08be211832c84131d3c4db40678a6606e40338030835f1f3c51c4157821626d205dcae115c6195c56f40a38f461ff2012c1b9034d005e27e84e30146005c28a850d062e0c4c1868305045e00e401e81e9004a0e0c0d7832508221284638848d02ad0096012822f007a147c2958317061a005c01c81e90ae2028c27180bb04123e44756808d0cca146c6554209845e00f418b830d002e00e40f480a309c61454104451f8d621454286830d060a1b32117c0a30ab208bc77486cf140a0e4c01d8c6b07062692117c51f007608ba28fc0250176147c28683b71f220c143588515061a1af2271c6b50a9e138c64346b58a3e145400b83910d6a3ba2271c0a309c6338205dc0bb19351be627282db1efd1bde16d86a28d971fbc3ec44e3873a138a35ac51f0a1a00e401d86cf076d1ace4b680cf11e5170e4b080d111d90dfe7a186a2869726fc50e81091701082628684a10b86055a05dc6cb0d6602ec27e86b5007a0d2c23f81290512028c2ac831706260c34182837f045e3ba41c983770f221d3c1048ca31e290d2e05d84fd0d6a0c5c186801703d2147c28a8391014615640ab849d06fe0de43c88edd19a234441f5422f8a3e14341db8c87014608bc1a5437f86fe028a35ac0170a3e14541c886b10a1a3acc3358ebf0941146e35a86b10dee1be428d8b828df31ad435889c30ad6287c08489c08def2a544c4810913c9170e668848d195502ee05d803b0b861b3c67946d392b6279c08689e28d9f1ac428a850d061a0c1478186cd8bc61af22e1cce100720c5c18282030a3e14341db803b0d661b342e18c87028e32aa366c39d190d1b2e012851f0a2a143418684fd0ae21b2c4bb811f00be12842f18f03076e0cf41f783248d971ac418683050cd6047414a46bd89421bda359c0cd0a1a0c140b98551807a05ba2a7c0170a3e145401c839089fb02ec6794489904e1c8409944298bc63c0a14cc1ab0a7905663e388010a7a2e1c31140bb804a1b2c05d41578d6a1ac40ab8aa7158615a4560415783961ad43588eab0a9d02ee00b8cdd01761b340ac40bb804a056405d8cd702ae157c35986b10cea33b431b88890f963b443e387d50a7a32540d58235033a005c35986b1062e0c340f28cb7031a2b220acccd7002e33740ab82990a2a194c286849f0abe009435986b119a2122c2448429101621940ac86750ad215ac672855106ae0c7430988e10da22b120acc0250d62220476f83fd02b20dce1be832482b31f343998ed11dba05641b942998a2a194c286849f002e147c1c8829909fa337400b851f0a2a0e442af86b50d621af46888edf110215a443f46bd802e0c5c18681e90a9d13f62af8017062e0c4c18683051a1231c41c1837910de1af2244c30d060a0ece01d829a82b30e4c244833c804b147c286802507660ed40ac85651de9056667984fd0d6a1acc44285470a92147c2868025076a005c18b830d14a61fa40f28039007a005c28f85150722194c358850d061a0c1414d84a50286056437c86cf0da113f6442851f0a1a00941da801714a600e439b4025804a335c35a86b30a8e0cfc52986d30b723b9c0ff85531992321c1cd84fc8da7294c35a86b30a8e0cfc3698cc919c20e6427e4885804a335a43bc5df1e051fa601c8a928f9f2e8408489d48edb0dec3c686d58dda01ea2a8c6b10aa22f6432c86d48a9f1ad4358854e8e1312341f546d3802e15647538d188b531c242d446a79da218f63a78ea48adf283c4fe80d3120515b632b8a188a3715b42b58b8489c7147c1be85590a1a0edc35a84e30b7e1b4a271c37d0ab21ad43598cd70d96151c664833f089d0e062ac89a48697005c28f8515062e0c340f4839118d60e0c2718ce0845f0e7467042099e06177c676402582ae1ad4051822f004a082466483810b66159401c8cf30ab21ac433a8c8707360cbc43b834a889f0e6c68b43818412147c286803907690826012822f0146055c00b851f0a2a0e441048393199215641bf8d1684131ad42d9856504120dfe1c18c6a841314b428f851b089e0dac104867519e5082618b830d002e07a43588aa90a661cda012c51f0a1a0ecc11780a302ae1db46648ce107020dfc2ac80170d6a1acc35886a7062e0c342df8399004a21cc5fa8bf70c7a18ec2b785eb0cf62acc59d87cd0f9607940cb87ef1d5e29b47b38bcf04120b6426e8c2d0ee91db635a876d19923b4c670476d99921ad435986b119c216fc1cc8bf517ee2edc2f4831d17c908be1178ce4889f005c35a86b30d620c5c1868baf17662ec444285eb0a622a843f48b28845f055c66486b30d623b14668844f045e182c3e78b6c889f146c28a850d061a0c142ec85db089e1f3c679849f052e1db2442c6b50d622ebc2b58bb28fd3023c52f432b8c2e0caa3f0c03b03d11e5e1278a4a8edf1854350473799ba32dc0e68c6a8def0a5433545718a2a0c3401c803d0285055e2b8847f0d620c3418281570cd60a5400b851f0a2a1bdc01d83908def0cfc19046d390e626920abc15719e518860dc80328ae3028c2ac833f13b20cfc2b88ed11dba0c8c1fe83eb082233422b8c18906f20c8c3c883fd1dba0fac2088cf682af0cfc3298157004a028c2ab85710cae19d431083230da6339435a887f1da23b741fe8ec50dee)) (q (ReplayFast.packedGroup 6 0x1ccc3bc89dc80cf2c440574059837214cc3c48b11033a07f43108016804f06246d88e431432392c1d0802700b2019c1ec83f30a6602c21ecc3df07aa21aa033ca191112062419f80671c8e06ec42183c90a95019e19f8a1903120d246ad853318ee0c8202cca19111206240a28e4700b20cfc1a48d5b00ce0c8202cc8891432051404a81891b62392c1d08001065e1de436b87bf00b2077c299819b1ab606ac00f41458376210c0cd83c903aa152c1ef80b480b306247248a191c96391c5f681ab00b2066a013c1891432009c6ad8533031236c47218e4b0742009c6ad8a19108a06e4018833f065e1df43f788891086391c29281df03aa39242e887770b7e3d9c42383d103de0ee403fc4f10b41009e42281891c8620ec0138a1903120cfc1a48e470376152c286832107b22882013c1ef031236c472583a114320cbc3bc877d0dae1bbc03f802703be075472482030d96214a013ca19004e069c0a28189000206ac01080f301d2379442ac147007637fa41dc845031236c47218e4b0742215441d484984b206a241dc1891c8e0d2419787790f7e392c41d8e49158e2fb241dc7790f7e28640c481df034a21240d581b50a7614f42de8a6d1e2a3bc472686371c9e096c0d447778312391c7258e490eee20ea42acc8d143121160c48db11c86392c1d08a191b16100419f832f0efa1bbc42a8d5b012e211403d83d1077207bc2848c8d06d5215650c81b9005a0674299827f034a222450c81b9002e214e17081a6908706e4646819d0a6621060d382e1107309d400b44019432062441c84011ab520e650c8189012e210c1a48e4703760c8c0ce80bd1071188613c823b805a08ec310483d89861a4a41dc5bf10e500965bc8275004920e604b88391086006441e45a190c201bc42a407580ea214c428883a80eb1684420807510891686037885110bd167e0dd827b034d166e2cf859b10c21684439459b8b3a166c42f459f90f2221c2cf886694e711e423a832294b719ac33885db0d2921a627388690609278e0aa84ed064611ac182488386720cf4138c4e704e12146039807110a121f62458bf2909f18ac340484d89160faa424c19f04fa066a2f4c3eb0147028c2fa42c394e60e4c1848a19031216946ad82c31b6217a47248aa703960b140ed8d8b015e025c424884d034e210c00081ab0376014c2eb8569108d21360c48a190b4a356c19f83391c860d2472381bb152920fe0c48e491b62356c6c580af012e213c41f88430ad6175c42345e994b629cc0c482c31b6217a450c81dd149616941c9858d0b2216f4426839b1c8521360c48e471ab6000419c81a7067e06ac29d87dd071e1b7c6c58097003d17a60c48561073a392a161c1891432169453983930612216c72582c31c92077452581a703562a8442683991c860ce419e887b0bd2164c1ef838f016d17a62f4886988da3e0a2f4c41f0312391c50c81dd1c960e4c18485e90fba1e043c983311c860ce443d8593071621a243dc3dd0ba921a644481890a4a16342c9856306fa0f5c728830506f210ec2458e448bd328640ee8393031214ec29e85bd0b36164c1cc8e43071e0ce40cf8d8b063a091c15f884f1c9a17a443d484d831228642d282c314b639222d2c1b915290b0e2b3818910b6392c53983070612286400085251ab62a540d581bb1542391c2e88bed0b7e1f743ec886910da1e0436f87a30fa21fbc00f8021078206a40f785a509c20b54554887d066211b47218883048e067c0e582c303b615cc42680491b15220e43e886904ca06246608cbd1c9a194444189e308d2393c12984410ec239143e183ff07d12aa60c4841f0c3a393c31986310bb211e4328485b83fe06a2427c85b109e011c4244a73834e06245398e4914322a840d48aa91b16076c5534aa9831228640dc8d5b035607bc3658e4b03fe36c404b89e6954f2c6c50c4aa1831228640dd8e470372356c444833f0692390c19c833b06420c8c1e7846b09da131c1824a9583362a4e15e819c94e728640ee8b1a94db28640ee85250efa1ccc52d859314bf0df41bb4a5b94320774160819e94a718dc7264a4b8376069a50fc3cf076d28660c381891c212816317863308de19424f3c00100f6007c36b86ea93c721a444386191105276631b880b0a79270e0e281a48fb720143ed427188da09c24e0c37b136b3c241f648f39d86189c29542b984420ae414f46cb831214940d581bb1c8e3d9c3658bec91c306ec2a64859909a011c42c48df8376066a463c185030606e40164889831232fa442c1810306030a440c185030600b243fc2c10b060844192486f8b1a163c16084cd0d2121961e985af043e1752405c7810fb91fa629280050d711dde1ee85ce8e6f13bc0b640df81be0ccc38187828dc716d42dd8ae90349014e029801f0db21b8a16fc2df09d604940b746cf8abe12441bd46cd989a189c78c46bd8c52313235ac46f0c9d140627c84ff0a0219641688cfc8d6311142f083f68ccb0a143bb45ad88ba03e20e8cf5303a1154604984ef01ce0b8c2a8457b858a162434945718af616b42e9454f8ba6148e34985651ede1a5228fc44d0679146e46380f88a2b11f4328450d871e0c820a0c5110282103620684fd8192030c13f8f0a802f005c65044e3802e2eb218dc01718b10c5e00b8c248523005c1484271802e09c20aac01702a9) (ReplayFast.packedGroup 6 0xc8c192833f06fa27b45e7484582f605dc21280d890871c4c089483f898a050a277c0e709de05ba41dc2810c0e194241cc25d10b51fc619d83d106790b16162821903c51f662ef85630ce119be2b185db0d0e19ba395c7c70e551e9e0ef830d071e163c43f85908eef0d5c19d4757873a3b0238cc4c106460f5c43446df86a60c8a365c40706451026204843707e918861aa854a8c27073452745d7830a060c01745d18aaa30722dbc17f03061d5a2d3c0f91f323e1a28dc2e905d6146c04c459b856a1a02292c3fd0189144e13e8f7087e714a415e82c10b210c360ef819e83d722cc067889883cf079c18481ea85870e6c3d6427984ea0672019c033005a11b41ef830483af157468641d5842e0f3413640af84e611a407d87190151025624783ea80ff11cc235833a80eb129c25284e908760cf2033c5070a260eda029c1dd03ae0a7a012c1d503b60a7a000c001034a286465780668003025401288890312014c725807f00ea00042cd80ad87520eb41ec830506a60cea000c00107160c9426480ac80eb01d403f40ad94320c8403f80010312014c72581bb1c8e06dc0da80950b16164c294856303ba065c7288f1503f606a412d8e4f13221a5c3068a53111501fe0c48a190372356c0da8db1015a362c057809700fd02b650c80950002077c1c780ad033e164c192856304230b04108407f831236c40298e4b143202541ce8aa10372356c0d5884713ce1674425407583f601d2000c001035600945508189143206e46ad80531c9606ec7238e4917da1f7436f801f0fb21f4404a85bf10da0d44292807f0072362c1c188710ae60e440e584cf10b101fe00081ab004a2a840c48a190372356c0298e4b0376391c7248bed0fba1b7c00f87d90fde02542df886d06a214946d8839d0eee3d9c1db81ef00fd014e01282c3012a16e41d783ab1112014c190832508360c32029c025012a0b0c2dc83ab11120ebc0c48db1143206e46ad827915420e9c1ec833b061a06ec0da81ab00020df41c684cf099a362c41f80970396014a1ecc33513c60c842638322858707f403a4279943200942b08aa1031206e46ad81ab012a0e4c1d78db1015a362c04b89e703de16d2056ca19012a077c1c7858e812b009450c80ad036a06ec0a28095034721ec64785d4828b175c6478f6c812b062450c80ad0372356c0128aa10b7a06ac0dd8e470a761f7400086df003e02543c981a3067a05146c580971b6207fc2a8885a828b077c1c7806b028a067a0d1c095004a2864444818907260ebc1d585d11b620c841928097061a362c26581df00d502b60d2821f00cf06940d382e11432062454a83d90339009e10f886510f60ce2012ca1900ce009c01281fb0f1100960128a1900ce06e42d283f3034d009650c8067004e02b401281f70f11009650c80670372009c01281fb034902b650c85a500cd009650c80670372009c0c48f15004a07a405682790059019e0138a191112068c0dd8c8d03f607dc03385490b3e1e9a033ca19034632340f781891ab618840338e4b1c8614942de83990fe20cba0d1c1891ab618842d380671c96390c30985b70586019c50c887b06020c240da821f07e6068a2dbc2c30312391c6ad862100ce392c72186cb07320cbc41c877f100a16dc0d4483994da0cba365c027143222240fd81f700ea1b2c3d3ca95053d1b2e01381fb00ea062472385a700ce392c7218a19073221cc42b853110ea0a040ce42c38312169c0338e4b1c861b2c1cc877680eb01d40d082c28d9706240338e4b1ab618842d38e430c270e6443545a7872606240338e4b1ab6390c50c85250c2616f41e98621065e1df43f785a703de323457985d48c43009c0c48e431432222419f83491542391c4708a950c41184e0c48d5b1c86184c19f83491542152c723461387260624721832f0efa1ccc3094621837632342cf819b03f6086414f461394320e4c01388890ba20c8419283d108e60dac0dd8c8d0a9206740fd859f002e066a2e8c52514bd16de50c8189049a0fcc12d82591c9e379421585351152393431a814d883a3bc4124814d0c250fce50c818900ea066c0ce81d707b309d478a4075943206240da81b71e29019e0c48d5b004e390c50c81ff034a32340d58e470692019c3ee853b0b7a01d468e8e4880eb286401381ff191a159c37181891c86286401381ff191a391c1a485651ca20f641c9832f0efa1ccc03a43d9804e037e0ff85b880eb0624292803d007237fc6c5849107060de2033ca190312390c01381ff191a391c1a481a50a4a1e043c9832f007a00e41c98dff1b16054c7248c79070616dc1bc856509223942013c0271432222403381b90a661e240d3819d03fa20e2033ca1900ce009c0c48db11c86356c03a819b033e06d40dd8e470692037c292844f06fa01ac0a2c0bf0649037e0c48db1016a0e6c1ec40758312356c6d88a191112075403a8145016a391c1ef83d506920e6c43540758312356c0c48a1903b607541f98f1503fa21246f28001034a06a40d58aa105c6096c03a8e4f07261e9c3bc80df0b431b5c00f40df831207f40d4824d05c6096c4288e4f0856215406f4401884a0fa2033c0271432019c54a83f3162206240138f1503fa06921f9cf111431019e0c48e431b62362c50c8027111201640338401067e356c04b80010a4a06ac00f86db0dae))) (q (q (ReplayFast.packedGroup 6 0x52401b446590ce0b340c1892b030226bc0c288cd02fe284405d851d062205d418585170ae21194137826b14b22c9442b8b9d05ea0f34272884f0d2a193433287cf0c2a2df425e84670df1213e0c1892b030226bc0bf8a1102ea179c303860517261f3c25b8463109d219e0bf81810cf31aa417a4465859a221c2b88679030624ac0c089af030a23340bf8a110176147418881750616145c18a82fb1ed23e1c3918f1b10f23eac39a8b7d10ce29640098465172621c434a86510f9e14b429f84bd02b606cc5ce818b079a15ac0558a9d008207b2433c2cd110e15c433c8185119a02ec42b8867079a2e72443c17f1422060443fc2db05e915c60c082cd135e05fc508830b0a2e0ab415a8b250ae21f3a433c183125606044d78185119a05fc508851d02ea0bec7b48f1b1f5621e45be866510e22e4c25b846310ce1dd243ccf1b08ce21ca438c5e70c061f3c25e86808cf306144668213042e296442b8b9c859b02ec0c2817f02ea0604195867902120a9c45a82cd09ea13fc27c846308ce11a45168a1b146e17ac17a869b10d620b4109821713c221d451a486b8a3a05fc137826b13c227ec30386648d371474188817f106e20a435086150c9a179c30188788bd705fc0c082d105e90b360bf86790212060416689e105ea0cac137818502fe042445a82a702ea1aa4168886a859b05fc33c8109030a22d419580bb02ea0604185851710e20b34175826504e609ac5008a3713f6215c51a83cd05ea149430a86291462137435088350f860cd42b8c6050d2914960bf818102120bd40c288b5079a0a9c28e831102ea057c3278c4d066a28e4335852d0bce34a43408825104e249c3e1869b03a90b3633c810902fe149416682cb13e2068450045258cf20424438818502fe22d405d817503020c2c2908517062a1494107820b042e1b4c4f88a350ae2174c43a85950b5e286c51282f514b60f2c27086930d460cd451445258cf20424438818502fe22d4153832b017614740ba882d1f0e20a47cc8873143614944fd85eb146e19942f38605066a21e63408a388bd719e4084817f0a4a27ec1958185116a05d443882a71f0e3e644398a1b10ea28d441687af10520c2c28b85eb0d2a179c3048a2d096e1012292c1750cf2042443882a71f0e3e64195852501f917ae33c82a7021202ec0bf818106160c5419a8a3902b61a042f5856b13f6023c36948758a420c542a18f6c90e7005407e487182fe1abc3568a3510ae28da292c17f0cf2042418585210a2e0c5429286af0d5628d42a78a388a4b19e40bf81090656061445a8015143608d4153817503020bec39081310696149442fc31d145914960c081830a4919e60c0830b0a2e060c33c89d50d2a217c436c6050c060312435c0130426298a42fc181062a148433c89d50656274c139846910be3db44e8851706161a4c34a85db0ce21594434ccdf19aa16fc66d485f8302274c356851706161a4c34a85e702fe25bc1678185114e05d429083150a5a28fc32185d31026274410b882d054a0a8c4c6899d011e152233cc17f030225bc167832b0ce60aa442f89d304e611a4335867890cf052c07c46798d5606040c288a702fe25bc05d81750a420c5468f82f509ca19e42968f6d13a2085c2df8c888cf305fc0c0896f09ca1aac0c288a702ea219c4e88217079a20b43ba88130cf2190a433c17f030225bc27286ab030a229c0ba8521062a174c2ca86a3106220d441b8f5b105a190c1058679132a1f0c2d783c1138d217e15486ab0ce605fc0c0896f059e0614453832b0176147418881750a420c5433582f51a3e217c7b6864f0ca234544e886150bce16fc10b869f105e20dc7d5882d0d0209ac25a899d10c3181c4e6485f817606040c288a70bae317400a8013137215144c045d7830a060c2eb85450059216601a801318b921560c2817f115a085c50946d182fe060450a810b1365055e0bf818102ad19560bf8181030623bc08589028c2f274c0848a36866b042425e8a38865705fc0c081831216042447a40bb8a2e0c2c3298693030a05fc0c08521062a060c17a86a910a2212c50888cd174226bc49584e5097a2154195820f042e084c10586d1173a296405d8c931eda15042a185af173e2df45c48469002a0f2c0388eb6865706044d785170616194c3498ba1097a0ad40bf8a1109ca0b6c0c1892b030a233435481750a420c5442c82fb105a20dc4098eff0c2a217c5ce8f6d0a5a0cac5cf853f16fa0f2c2338774865706044d785170616194c3498ba1097a19540bf8a1109ca060c4958185119a1aa444481750c2e11a45cb87c30c860f2c1e0867516fa0cac5c4833519fd217e0ba882d0fee060c4958185119a147418883cd03aa1dd429684690c9e2e7a42cc17f1422139416d81831256061446686a90a3a0c440ba826f04ca09cc1358a5916b22e7c5928857173a0f3442c864f107618543148b931dfe2e5c22c8a2890b314b42a2826d16fa1fd423387c290af148418a85411ed9215628b830b0ca61a4c0bf818105ea214442589af17420ad450884e505b6061446686a90a420c542ca85d3173a167410b83cd0176060c4958185119a05fc5088175062a0c0c101806d10a62d640d08a59002609bc05483950d8d214e067826517960582428c17f0302197c32c81ae909705fc0c0865702af055c50b48478732) (ReplayFast.packedGroup 6 0x7562b085c70b6906ce10b83cd1019023e0bf81810252023c65440bb936a0de204dc09b0cb6196451d409b8ada2842047c51d062206140bf817503020c2c28b81830176023c04d810f021a239444e81b312e21abc10b83cd03da07542ca82f50df20b4434986a312ea20bc4198f43095e0aa47d589270ee21a0413684690bce14b43288972859b1ec43dd41d583da0604047809b021e06140bf810d113a06cc4b883cd042e1abc0c188e501760c2c28b81d50d2a25d425782a905ea19ac1688d1f0ad2259c166846308ce25ac174c31d12c90b360bf81830302239428e81750ee21dd47a1826504e61a844b089730c2a31320eac1ed0302023c04d810f030a05fc086889d036625c41e682170d5e060c47280bb02ea179c0ea8975095e0aa434088270f86118c234896b12e6181c4af82f504d614020eac5e703da0604047809b021e06140bf810d113a06cc4b883cd0d5e060c472817503aa1814304897312d609cc23484ab0f763d6c321852d10d1075628b830b03da0604047809b021e06140bf810d113a06cc4b882170d5e060c47280bb02ea148418a830312be0a8c13582f505a20bec4168723106e1a8c2ce895d040601b438d8041072207a44b3804b0da506ce047817f030219ec047809b021e043416681d502fe060429083150ba6148c4ba84af0d56061444e818311ca02ec0ba85050e1e06cc4b2801505d225cc42b80350cd63172174c17f03060604472827301f906ce166817f0302061444e818311ca06cc43a897312b209cc00980fc859b05fc0c1818111ca119c2348965036625ca0eac09b02fe023c087810d0302148418a85d30a4625d415486ab0b2a061444e818311ca02ec0ba84f707820f2c4b489650b5e06cc17a895d12e60b4410582731911026e04780bb030a05fc0ba81810616148428b83150caa0b344b188ad10ce026c368827303aa13dc1e683c11426282c2e985af0a9e165417a89eb02ae0b6410582b519110756047865501361b44234827310ce05fc0c082cd12c612c40c288ad02ea0bd426b85050e1e07544398487140e004c43a89de83ab023c32a809b0da211a40ba817f03020b344b184b110ce0bd426b87c30fea209c41a850504e6061445680bb11120c2c28b8a13090e003436281d50ad6165437c86a30d3a1a4c17486370d02055a0eacacf03a915ae0bf8185059a22b404786550302258c04d86d104e611a443384b102ea0bd426b8505090e003450987c30176222418585170ad61a4c52d85530d8515ae0bf818105ea055c33586990b7e348a243c70f01f907b6243808e8137219c0bf82cd011e06040f6856b013619ee26b82f48ad705fc166818112c6023c32a851d0622118c22e8467141a283c50382f5036621542b5867b0c9e194441d86290c0627dc4fe8157055e09ac16a87f28cf706cc42a817f03da0614456852d0a8a277c009826f01561bd439a81b08ad705fc0c288ad0302258c024831d141106ce2908315036507b60bf8185115a148418a83cd0796284c50381b38a7e3db204dc08f02fe0604166896309620614456865502ea148418a87c30ee6141441387391df63d2c387809b14263db442b853f13be281c13788728137023c0bf8181059a258c2588185115a195405d851d06220c2c28b85bd042e19ec2f386950ca2055c296815b0ad215ac50486d30366283404d89f704d621cc18e8a06813705fc0c08963056a07b4020809a83db0c2c18a81ed032e0c742a541b382fe0614456818112c60c2c18a85ef0f7227dc02081ed0316065c4ef801304de06ca33dc17f0302258c18585170b36285c34a860308cb101450642cd811e0604185851703060b3434a846510da1b42232c181011e042c23289b109b205fc17a86a90a2e0c2c16686950bce195413984690cf61bdc434467b8c6a06140c088a113620f340ba852d0a8e190c40887c30baf12b425589a9063a26b2166c6f7030a0604047810b114211944d883cd042e05fc17a86a9059a136432a80bb02ea055c33584af1a3e348c2df8d150bae1b4413984690eea1f0c33d88110c85175e0c281811142175c62e80150026269c2a2897a8def06140c0808f0216228423289b1079a085c0bf82f50d520b3426c86550176147418881750616145c2ca86a3106620d4493826d0a5a1be43498157095e1f0c23486d10dee194237cc30b0a2e159452d46f78bce20bc7d5883502ea060425786810f860abc23189970c0e26b2232c17f03020bd435482cd030a023c08588a109b2195405d8521062a060c2e98f6d0b2a14b429186a302ae19ac4188835106e12bc68f8f5b08ca1b4442b853f10b225ea232c185030222840ba827308d2190c3e1867b078220b44d5820b0b5e264a166c18102fe21fa047c17f03020b34508887f03020b344d7817f1422148418a808f173a174c29187cf056a12f42ca8183125611945cf846904e6219c0c288cd017605d417a84e50d4620d441b87c3105a0f041058b890b5e2b7a2d3c4e50ded148e18585170a45023e0c182cd125611945cf846904e6219c0c089af030a23340bf8a1102ea0c2c18a8217079a221c0a882ad056204b45928a9d0ec6004c0478a5882a305441e682170eea0bec09787231e361c6c0a380f882a3085c0a84571842e11a413982b50ae205460a8814b0b4d15c615a84bd079a085c23482730eea)) (q (ReplayFast.packedGroup 6 0x30aa098c18502fe09b404c8109116a085c34c808f0302083c3698587143a161419a81af054e159c04d815b104e1c84098412d82fe09b404c8109054e0cac0ba81810616145c09684f509f2118c2348467145a153c50d886b05ea20b434d865310a2180c348412d82fe09b404c81090656023c2b38181025a0994139826b1402153c4fd82f5025e06bc19a866b10a2056c413881d1e86054426e8a310c521674292869882a306140bf826d0132042445a81750f860f3435086990c2a1672097c08f0a3a0c2c28b815f0c0a1f64348412d830a05fc1368099021222d4153832b02ea0604363882d1ed20bec49388291df621e450d812d025e05443ba84bb096e217c1a5415184da0264084817f054e023c2b384f3031e170434c8151030a05fc1368099021222d404781810b0a038c369418f80da05fc13680990212143c290859507460edc512412f82ea02641538f69025a20b441486c7072a06140bf826d021222d40478567030204bc05384f3008e0124369834b0b1205460d7809b0d0504b60c2817f04da026408488b5054e023c2b38181078e0f341a586990b0e1b4c02381d0813309b4047818502fe05d40c08521062a060c508892b119a04b404c818f05f2153c356846905ea0b6c0a88b9d08b614b42ea85950ae22e244328adf041601bc363874303e515c60ba826d02fe28440c288cd030624ac17c854f0d5a11a40c7812d0302023c17a82db02a22e7427280990ace0f04038812f041e2a742c281af097a1f0c4138684825f1b1c3ba8395025e029a28dc5df1e3113fe25e868488b71ab42b387f90c862e844098585105a083c54e42f9831e02640968185119a060c495826d011e159c28e831102ea221c17c8c330ca214b43008b9d0f1614fc52c80350026315a17cc26d110e063c04c812d030a23340c1892b02fe2844047856702ea060417a86a905f22e7410b8151105a13e4231882917261a143018ba085f305fc0c0826d011e19bc30482f4831f02640968185119a060c495817f142209b4047856702ea060417c827304d6153c59282f509ca063c3028607035e2e4c25e84630d0a1cf4413804700921f0c54e834b079a161c5ce418f830624ac139854f04ca148c1378a5905ee023c28e83110616145c3c586cd173a1a442b881ae8133060c495808f0a3a0c2c28b85e7031e2e84348809904ca09cc29186cd0a9d02660c288cd01322a74107812d04da05d422d84ff09f2038c390888705f5116e0c288cd01322a740c1892b04da05fc0c0845b16fa146c25d84b706960c745c9451b830a23340c1892b01322a7422d8b7d008e083c2f3812d02fe2844136851d02ea038c585871d0e42004c7cc8a5901f219940a4854f0d5a0bea0c7c185119a026454e8047041e060c495817f142209b425e818f0a9e11a413987d70292146a0c7c5e7030a233404c8a9d041e15c45ce86ab025a060c495826d0a3a0c440ba8651110e1e2c29f8a5916fa09bc43c82fa8133179c0968185119a060c495817f142209b4047851d0622063c0d786ab097a15fc17b8213042e29645ce878b0b0e153c5c08469078e012404c88030e3a052c7cc80f88aff063c0d78185119a05fc508808f0a1e14842b88b9d0b0e2e041e380490afe0e54053806d00de01c456f8b890b5e0eda2bfc185119a023c0c781af0ae22e742c38b81025a1c7c0984571897a1aac0c288cd030624ac0bf8a1104da023c2b3851d062205d40c08571079a153c32888870a5a260c3fa87f7124e1c8c30b8a590cca2df417a846709ca1ef20c7c12d030a233404785850b122e745c080490976063c38f8098831f061446683cd042e023c2b3850f0a420e54493871b0b8201b41ce8595076e2e22096c26d030a23340c1892b011e0bc417982b1025a0ab415a8a9d164a2e842c28b9d0afe004c0c78a590bce25522bfc185119a0f340c1892b011e159c28e80ab0ec61c8c23184690fea2e4c2a785c50a5a20ea0c7ca9d011e15fc5928185119a060c49588890026003452c86c5032e1cc40c7852b0bfe32ea315c685078e18aa300c217079a18023d8c181030a229c4d7826d011e083c10b898d0b0a1a6239ac583109518fe1e6863f130517de13686f9011e19bc2f3856702fe06040c182f510da05fc0c0896305b613640c288a10caa1474188818302ae212c257867d103a20947a189270d421a8c30a85950c9e14b44c189b10a8214fc2fb897a8df3023c33785e704da159c28e8311030a05fc0c08183021a043c44e88e505ea197c26b82d10dee25d4154867f103a20947a189270d421a8c30a85950c9e14b44c189710a8214fc2fb89588def060c0c0886c8d3b05fc0c0826d05ea25bc167832b0bce05d41458851051a18144ce826b1ed23cf411e469982fe06044e88109146916760bf818104da0bd428e83110c9e0cac04781850306171c2a0853f006a1a042ce80130032233a340c17f0302260408489e08c1315b43044617802609bc055812d1059182628e83110c9e061446681831256023c2e385410a7e29642fbc0350026167662e8c5b0d2e31522b6c521062a1764322873b0ba915ae2b087248a9f09b42a78b9e835f09b40bf8181035d15a616886a08a9f05fc0c086168a4709b40bf818116b227f4085899e8a031f042fb41598c6e0562243c42316e109b60bf8181025232a20f6c3931d79) (ReplayFast.packedGroup 6 0x27405780ab008e01243698a090b12160429581570c4e18942ef809b0ade03bc65240af82fe061445683110a3a194404e852d0306240c009821304de1bd43918f990fea1714509853f025a281a04ec3cd0796284c29f8a06813301bc136808f0ace14741888185030202bc2fb809d0ca202640848655114203d409783cd079626c429f89a6825f06140c088a112f6004c109812f015103d60c28181114225ec009826f02fe258c188851d0ca214b42b3806d028e01c44d581311362260c3fa8f1b01e904c628781850a42060c29f85c7006a0ee461e844d067504be0c28181114225ec009821304de0c4428e86510a5a1bd43918f990fea17144d8853f134e04b623380fc82130c4428e806f0bee1944296809d0c2a09b4047818502fe06040c1810f113a2394084895904de084c009812d12e214fc2e3803512ca31540978739036104be0c0818502fe22741e5818311ca119c28785210e461da4054834d00da0c9c1d083b912d104b60bf818104da01bc0878185113a023c2b389830fd63d0c17a865f0ad10266136806f015e0c4428e85f70ca214b404785670132199409781850302195445089b1025a269a097c3110a3a01bc2fb86510a5a09b40478567030a05fc0c08183021e2274472897112ca04b61e6898308ce00543fa8769069d0426037826d02fe060433d40af82fe0604368810f12e50276037851d062217dc326409980de14741888181013226cc2fb878a813301bc136851d062205fc0c0810f12e61be43c5406f84da023c28e8311030a060404c89af114e01bc109821713021a6404e854f0f1615042b6864e813b023c04c806f04da06044d78185114e085c34c809d04262604105899505ee05fc4b7818311ea11a405780fb019e0742057c09900de1ec40d78181030a229c107898d011e09b44d782170d32161c4df84b905e6159c3838fab02a21a0a050c147029e135407d409d8302061445382131302082c4ca820f131a060c47a83110a420c540058015014202744dc8543039217540ef81ff18bd01be0bf8181013225bc0c188f5135e09b408480af028e04c417882a3133a04bc2a7846901f2023c0c08099021202bc0bf896f030a229c0378995135e04c4151899d025e153c13682a5131a161434c82f502be053c09682cf0ace1c143858f43124e0a2c2e285310d0104c60bf818104da026408480af12de0bd4354815f029e051c4d782cf030623d428e831102ea04c417c854f031e1dac7c38f431f321a8407d861508c6193430189cc85f311a41398f9a8263057c0c0809902fe25bc0c288a7015e01bc4ca826d029e04244d782cf030623d40ba8013002a26044dc81310a9e1ab4139876b1e860bd4145c1810d4218640e8c1a11345057e0c081850132229c0bf896f015e09b40a38109135e0b3c0c188f5111205d418585170ca60a2c34882f50d52197434e854f08d209cc7c38f99029603ea057c109025a060404c89af04da05fc4b782cf030623d40c288a7111205d41858517015e194c145869105ea1aa432e869d0a9e09cc36383950152052e00686c2815f060404c89af030623d40c288a7111202bc009800d13021b14398814b054a0a8c4c68191133a065c65a414b8306060404c88f50212061445380af0026260400a89b90262153c13986ad135e05fc4b78889001a1b14167817505f61dac7c387271e863d6c0af808f030202644d7817f12de0b3c0c188f504da0c440ba830305ea1f64272816110a603340a5415f8306060404c88f5130226e4098854f04e611a43ee89af02fe25bc167826d11120c2c28b86910bce190c17a84e50d462b3c29d41318306060428e886d0cc902be084812d030202644d7817f12de0b3c0c288a7011e1474188817501521c8c09880af0a9e19340c7815f0cde267461a82a305f502be0c081850132229c096817f12de060c47a8311060602bc06680cf0297097c4d141318302061404c88a7025a02a43788f430e4626bc0bf896f059e060c47a826d0c2a04c42a780af02961a8417a41318212060404c89af02fe25bc1678175031e074417d82a3026107460c0826d02fe19e20c7c1830302026447a826b026304bc4ce4109825a060404c89af04da05fc4b782cf030a229c0d7810909e612e425a834b139a054417a813103a202a4378818f1e861dba0e8c183030223d40c288a7002a0c744dc418f82a2060404c89af035e0aa4355817f12de0b3c0c188f5011e159c28e831102ea1bcc3918fab05f619fc13985e70c9a153a098c17f030202644b78185114e0c54181806d00de26541018099030205fc4b78185114e01c44e3806f132a09b417a8151025a26bc04785670b2a16bc2d387870d3104260c08099135e06bc0bf826d021204c20a8c17f030209b40d78099021226ba098c181013226bc15486ab025a05fc4b782cf030623d4136808f0ace147418881750d06207441388291e8620b4139826b0a9e267417a84e50d421f0c30a846310c21932096c181013226bc0bf896f059e060c47a8185114e09b404785670a3a05d428184fb078e0f341a586990b0e15e42c181af131e04b43418829105a09bc13282731302268c2a7854111e504b6136817f0302042632c82f4813309b404c8131021217ac0964109830a05fc1368099021222d404781810d5e1aac34c8a390b06161450e806b0092))))) (q (q (q (ReplayFast.packedGroup 6 0x2224188817506061dc42828f430e1e1a8c35086150c3225842ae814b01f6033412f402b830206140bf889d078e0f344b3858312e1004e04c86ad00de09b40c2817f02ea060432a846904e600dc08584b1115a0bd426b809d00de05fc0c0826d011e00ac337803702160bd426b8185115a12c42f380990caa11a4356856702ea004c1be83c700921f0c248848d104e31ec687867d00d6177478e8156802701bc1368037021605fc0c0808f00560bd426b8185115a12c42f380990caa09cc23486ad0ace282400980ef02fe0614456817514260f3416640459e961c1a009c17f1412281c0c288ad08d22224009800d0d8a026c404831d1e96119201bc26d00de19540c28181114200dc00a89a70bae01bc136817f0302258c44481851142195401b800d0d8a0054009808f00560bd416d84d90bce026413984690d5a159c0ba80450136204440987c3105a0f1c1e689a91362161c2c1898e81371f7413984690d5a22240ba86430a762b3c0d9404583020614450826d00de195401b801312f605fc4b1808f05ea0b6c26c809908d21ab42b38175042e083c10580a51362261c4c987710f8616143ad882702ae1f14097403782fe0604136808f00560bd4037896309b2061445085e70132195413984690d5a159c0ba8037008a26c404d82f3041e261c2c38585135218ac0ab409b830205d432a8185114205fc4b184d9008a26c416d80f5078e026c39a89a8808b085c1e680f4806f09b4047802b0cde01bc242848300c6343a015c09904da01bc32a827308d21ab4047818502ea060401b84d90216228405789b1042e0f340158987008a03d425784ad02ae16244d44045830201bc1368037021600ac4c38185114219540478889001a01140ab858913520dbc361404580de09b401b810b030219540c288a1002625ec005802b130e02bc4d883cd042e136404c827308d21ab40478567062205d418a84af0c7e1414096852d105a07241578197132d00ae0c0806f04da00dc0858655014212b425589ad0152023c136806f006e042c0c08185114202bc4d883cd042e026432a827308d2159c444817f0056051c07d870b072a249c17a80ab0b82165c02286c2815306044d481851142005418e89a6805706140c088a1079a085c01540a1830a0604037826d006e042c45080af13620f3410b84d90132195413984690d5a023c2b3888902ea04240d987710a0a1f0c4bd875b0df604b417d82ab0142003409789930b321b0a050c0a1015104be0c0806f04da042c0c288a1013219541398889001a068436285230ea2033c1188250825b0264136806f0caa11a40c28181006e042c45080af13620f3435684d902ea09cc084897b05ae0b4c4c981a10a4502be0c0806f04da00dc08584d90132195423486ad011e159c0bf8175025a04bc4bd80af0a0a1ef43e1870f0f32209c0a88987029e26a42c181490262055a0a8c12d030a0604450865504e611a42b38311062a16140ab87c5132e065c07e800b002a07242a189a6829f06140c088a100960e120a4c12d0ace06042c38583131e1a0c0ab40af80de09b401b810b0302061445080990caa09cc356808f02fe0f1c4d48587130e083c17a82db015e026a097c08f04da01bc085812d030a060445084d90132195413984690d5a05fc0ba8109078e26a42c18157025e04c632b82f4825f042c0c08185114205d432a84d9025a04241e389a90b06055c2c3898f0026084c2b3809b0d0605244118f9901f504b60c084af095a055c2c189a88213004c10980f58142141437d80a8813706140c088a10ace05d427d83c71352161c2c1898f02ae20b44148682806f0264136806f0caa09cc234808f030a05fc0c088ad12c612c404d89df002600dc1e383cd1412284c077c5870da60ac40238b0a813705fc0c288ad04da023c0c0809b10aa083c369858714120f1c01b409b80de05fc0c0896309620614456809904da195413984690d5a023c2b3817505ea135c04e8a07013602bc01b83c7079a0f045048a131416161c2c188650da6055c4f582b10d060b6467c403784da01bc0bf818105ea02bc26b89630962026432a84690d5a023c2b3851d0a1e0c440ba830b0a2e0c0c0c187c3104e056c0ab86910ac61f6433885e3006e033412f84530add02be18585170ca61a44425409b82fe061445681750a5a150c04d409d802a0f2c166409b8c7e284a04cc06f04da023c2b3851d062206140bf81750302060c04c810b096204344568903142a026c05786650ca21e2c503852d013a284c23386af13061fd433d87c2815f026c037826d0132042c0bf810d142a12c404785670302148418a85e70dee0bd40ab84d710960ad4342881d1e8602bc17688550d4615042ca85d4815f179c04c826d00de0434085817f142a1bdc0ab82b50962023c2b38685104a249c40e8f4303020bd442584d701360614456851d062202bc17586a10c2a193c2968541013a171450940af8bce0264136806f021a042c0bf8a150dee055c15a84b1011e159c342882903020bd4354809b02ea20b405782d50a4502be354817f02ea20b416c81a113d5026e037826d0132042c0bf810d142a060c4818185115a023c0c089df0026026c33786f705ea212c4408c5c813709b40378099021a060c0bf810b1206061445680130426285404785670a3a0c440c0864d0ca2) (q (ReplayFast.packedGroup 6 0x86465940b98172331442284250e021dfc57588451e821e745c68400817305ec0bb835718c6036c7a0879d171a0fa2040c17b02ee093465e80b9010202f464b80e7196608e467185dd0826018c06483f7083e036c37f871308fe05e40bb811f0226329a073c0b916ed02f605c80ff0822031a040c24d197a02e40bd817d02ee042464b80ff01822404449808100ae046401f40b9846a32f40bd817902ee093405c80bd022202fc4728109192e039c0908123195a23bc47a8cef0422196c47d4111849a32f405c80bd1a26030c67782bf0186344c09c813d02f605dc08e811912ee240c48580630cb61a44486410982f605dc26540bd846a05ec0bb80ff0996325a05cc235197a05e40bb824d194e044405e80b9021211fc08987130e9a3a92084cca7197a05e40bb83f907ea178c084829d19de0a344b14111997a329c11a817b02f205dc12686f711ca042475287510e2e0444089828d08fe305467746f7997a02fc15f8f130df2131441f86f7021213ac7b946f782f605f40bb86f68df3329c0bd817707f20fd42f181091e7233ba37bc057111d1bd60fb8af28de707f442444cb9d4a1bf406b43358182031c265814286330c6419a46f18de237f42458dfa8de3124471a46d385461b4a0aec15d106d1b4e134876a8da31d1c41b46cd81fe03aa365c22b01651b1e752874b1d5e026a35ec2e1043e0a7a305c4790c910a062ed86110c1611e4140864e8d6b0eac2d946af86921dea356c3d5067109c6191832504e20fe21acc359191e151a2b9c2490339061e0c3857288cb11ac23246a78e320c922cec5590b39051611481448d3b158c34385db0cd11a6e1ee8c928d33154c29546078bb6181a346c425031306243d68371035d1a06308860b046a18d4752867f98a6188a33ec765051d19ee0ce819f036e00922e9c25b03f606a22a6c54d0452174a33cc42307d119c624681ae8783155c1e0466f8abe397a332c55d0abe3a7232ec48d06f5195611380b48c8712343d2879518fa0dea31fc6370be118f62ae8dec8c57157472546258abe37ca30bc55d1cc9182634386668c0f1a1c30841ed8a4e1e8c0f646058942004a0f6c817091a07b2300c55f1cd517fe2af8e868bef157c73e45eb85063c2a1dccef3086107b620f81ed067906461dc81908baf3a0c2ed8e7e8b4b1b241754219918e16943c481b90a66069c0ce821905c2144c14f45c5991a06ec0ce88410335005e289801681bf0ebc06f4247848e067a2e0c6110c160a0435a45af851a38821a5c257069516b61448232875b157439f43a9875a0ea41824117822e08ca2d4c55d073a3af22cec55d1ced166e223859987560cf22adc55d0a4d15462ad85a889eb1f9c1d781ff10b629e42cc84f50aa116663f383af03fe216c53c855100520ce22cbc427049e201c29a45858c6e109c0d8457f9e6e0faa2bdc28d1cbd15e621c833a8ae7073452e457187363b022b7c27b0ca115b61cd8bc7102915a621288168a9f1a5433445318d561ab42f9452f903e026a292c70f1051148e3768078822f045c38b87508a2b18dc215824f1151140e126885a89f7155436144f9835209dc0d244f5844e1362279c1b914f113be03280c489b306940d4827703910ee61dc857289ab09740d342cd884a0b32253c37d094d085624682148953109419944a7867e0c7a242c5070a221142241c4e91d5111a6221833a88cf092c15f80c288cb11c423680c300ae00ba095c12b0229116e2ac8db8878319d433043b98fa21cb21d1c78306610e1628c845486df06a45aa81a486cb0d6c017435f85fa0c24183825f0392069a1a7c6370361040607f810101ca069c0d4821b03910d36590832916390d2e0e081a6866b2c5c4fa80d112310cae1cc8dba86330c644fc80cf12350c6606a80d312010be60c1818101810bde10e80b485eb064c31e872e83c3130c34641d983c2076414f42f38d921d4c17542f184720baa176c7310ea20bae0c981ab19623a92174c55d1b750b4e219833a859f108c5ba42cd80061e9440b42c18e521d244db428b86be0cea13ccf4101b909ce2af8dc084df122c2af8ede84db08cc126863284a3109411dc28d091e238a10bcf0b1e1a11c419b42158f420faa109c55d108d082e0dc823a83a315743ab41b383121a9a0d8c1890f2d06be0c48f92831f061c766415f8d5a08520adc18900050166463805882af061c5e641518bba306a0a7c27704f1052e0028aec829309ac2d641318d561d52047c605011d01be142806e825f12f42cd412d86ca1b2a087c5df0c65042e142878a82130b8c27740fb88ea20ea07ac4790cc903be1438514815f11bc35e40ab899a15ea054c4d10631029623f841f07f502862e38548813b12a428384a6813710ac198409984ba06a2047c2c105021a44288865080df11d43c5403783be066a015cdcd0732376a009c17f030209b417a809904da01bc009810d02fe060c0c0810f11ca09cc2348185113a1ab4047856702ea197c26b82d1005625d425782a90d06209c41487c3105a0f1c1e6820f12ce25c42c386d28057004c168806f013209b4086817f0306060408788e504e6061444e86ad011e159c0ba802b095a12ac4b3896b0b0616244b886d3054a180429782e88057023c136806f00260434087802b05a2135c32f809902fe060c0c088e504e611a40c2889d0d5a) (ReplayFast.packedGroup 6 0x1c1c6248451001e10940f586b2820b00146258c470e320a5428e850f06220c0c12f845318b6109c12786b280870c841858712806b06140c18369038e00d2006c743001a31a438c82950a3a143c188818502fe060418181830616041412f8453008504161858605000a1c1c082404383d61acc06885c300862252383c1830302030c1fe80c1046a0c2c38c850f0a4209344638c4b188e3a943a887a308020fa4624841f067a00f403d83b6820b0c2c08288770e0d1ace0c281811342010c46241eb8e3206140bf818103060354359804303d5041618a8303007a0412006c7430e9a003419183fd06421c644638c4f061610746258c4718ae165c62d87138eaa1c1a007c719052a14742878327084a114439f400d82fe060c389800d001e24123aac5df0a42145c78c83908e9b31a40c0818301860c74030871c8e8f0c2c2284743996a0024634473f830a05fc0c088b3008625b239ec55507c11ce611083748e6b155c1f0472f809e2242396c1850302060c39188e900962232390c42506e51c76390871c8e4706040c188f1030a060c4888047112d1c860c2817f03021c844b3804711611c860c2817f0302013c025889c8e3f109c1df471d830a05fc0c089e512b6012445546e5830a06044688aa5008e26ea028c0510dca1aea38dc41f05851c6614a8c988e2706140bf8183115e004444746fd830a060c1b4802e8d5f08e417a46238ab220822dbc6d70d6d16b645288bd009e234a2c0cedd0a4d153e75783b2852b0a5465f43e783c60f9a1dfc1e307d90e8e1d28b5a852b0a54185c1810306104406141af8d5e064a009c1af074a11fc3a885ad00250be61df83ea853715741cc8d16852b33340c0818301860be41fe823502fe060c07480eb049a107c53b4227800a0e920f1c0030f4903ee00183a280f721dc311873b00c20a6c01d819b033e01ec38340b9830a060445d804f114501ee29981bb00f611041fb80fb0c5901ee29081bb0a2e0e4428e836b06410186030807b10ee018403d87070bc202e2030c315060614841138295040601ec0f188c70a3a32341b586230a560184190429580f60c2c18a803d00720a6c28d81e8844f01ec18583150606188c11385b70529089e113807b0c460c2c28b83150e7607a401d829b0aca28fc2a742278a1e148403d86fd08820cf41db86230b02089c14d46fd80f6181431187071e320c2c18a87e08c4717842ef87068b6f0a5c78c87e08b03143c290803d01720eda03dc07b0b0200f414d45818b02178c113807a8b0301ec01e8604844f0c2c18a80390df9088639986ba80f701ec11381e280f705fc0c1822100f603a2110c581193101ee0f1807b0e9632fc12681a117f101ee376822103de32fc2c081e3118e072c0bf8183198e320c64c8c430b6e03ac0f28ccd083e31a404b8005051601ec1b681ae8443160464c817f030603a4075824d19d2107c0f781e3118e188c3c68c83073620543be86ef00f6310c04b8c6903be088466d847f0ab20dea311c8c71d5e20043118635102a30ec198833f069223846454227844e06922c0c1e306220c0c066825f044e069a05cc0b90a55088e29a88050a4d0186185831500c216040f440b98a1e0c2c28b83150e7615940f480b904451c2e19780030f050a6e287830b0a2e0c0c14d47078a1e0c2c28b8303052e127c00946058a1e0c2c28b83030c090a6e14d84a500251bf678c81e883cb143c28b803b0e0d078e18a830b03c6079401d86fd0ac614ac37e850f0a2e178c383c4a104411bfe1cd832e8dfb143c28b84a50445181614a86048d5f0e94398400180021aba167c001059d07b600081ec84df000413743ad80020eb22d4c0010b5113ee00084fa8ab700042ad4571800215c237dc0011d6908560008214859b000416646c380021b0a161c0010585074600081d08df3000476f46f780023af21c0c00107011b9e0008b748aa300042a846cb80023aea2e8c0010ba11b1600089a48d73000435c46b780021ada35dc0010d751afe00086be8cb7000439f452780023b42265c0010f91105e00087cc87c3000429343b380021f2a1d2c0010d89000e000800286e700043d6435d80021e3a145c00114b9089e0cb82f88447004c1858303076508861858303002600ec14a41f18206105c061416582722bc436f83048273105420d830482430d2429e880b0661047651181f08223011c3fd40b7844e02da084c5d50ad63db205cc03b0949020619483a480af0f84365402d8172325c07f802d02120ff40bd817902fa05dc12680c7046a09246598cbd1d4a1d443738081111e015c633800906e60142040c081199600b408483fd0172325c17180c303a60c941b1836702ea133c18281651d6201940884109805a02e464b80ff1eea093465e80811996042467382351d4a1d443d183e9083e108c3bb8cc4822305ec0be8177111e00ec01c8ca702e213ac246889a80af05ec0bc817700ae2392084c0b904ba325a073c2211a41036e421879e805b02e464b80811996093412b825d04b2339c65e8ce302f605e40ba80ff005a036c20f842301d63314145833b067a1fc4669899106ba13c40468637060a05c409e88f881b7036c1f4402d82ea0ff406380c3057e092c14f81b90a66088c01640db82ea1e743d288010ea614d47528cd30472171465940b98102332c12680b8817b))) (q (q (ReplayFast.packedGroup 6 0xce2058c17b02fa0cfc1aa80230232334a016c17b02fa03940588bb901da03ac669824d005a31043f8833b067e0d4c19e84f1197a049c08986dd004604660d581ad07ce32ca089c74f1d4a08d420d80c68163039408980b081b7036c653411384e20602058c0e506f2329c058844902f605e40be83f3023204e4089888c816305ec0be8177111e00ec01e80b102270d441ed832081cb039465380ff1882044c1bcc41f01b705e40bb848d01b6205a089c17902ee0de4633848d02261c5433d437982f205f40bb80391902123408987110dda2b9403c40e582ee03fc62080e506f200ec633803d19022b942174379800a00ec63340e581fe3104072817b02fa00ec0d38c67035600141bc408987aa022238ec68d0d851c6612d8a048e2715646b146c79e221b1a383c4e709491bf60fe86e28d8f0a542c7c245017114be12786c6879318dc215824f0a5d02d61e480b507b6163a291c39b07520c9225fc5191e8d07163c0879313b900c60e2803088bb13ac68d442f812e148c35c407f88820fec1fb833d0fe213a425f807f024d0da613280d301f10c6e0bd831a843b136c22e817b077a0ca43b88ef3085d020e23c864c80b7078c1f44031834a0da449b803107b6020c02d821c8783155c293881907811b965dc866d06aa0c4217bc07f0645022604482f68da318dc40783b28d7b157c24886ca87e70464763427586720cf41a98449024d050e063827508cd017e03484cf033e017c0a1427d87e6067a0a1c2bf0285092e424825905ca03a2080c101018e030c28986bc806703fc1fc83f7018e030c21f82bf098a092c13e803288cf119c06346bd857e092a359c72b0a791ab607f80c3018e04ec08c824b04ea03a2353c3990e1a156a1c0c39b07011a8675880c28cf7001435f4619845209dc05c42a789ae1aa40bc82a70c311906114810b0a8204222dac5650b6905c601d817081030ef404046218d520a8c30cc65f1911181677f86d103e517de26b82d50c321a845dd86408b8b0bf41848202843b087405945c388160c92162c58b058a163a2d8cedb0c420a145d38bb883030d5c3bb8449030116b6236812683070b740c144ff856a13fa2a2c4e10a7f0ef43e145218452150c43d445f88be3d3225dc53f132101260248802896312c425d89bd095626fa25dc4ad09662732258c4b7097612c45e9451d898e145e1eb812683cf08942c381e91526079a040c4db0101143e19480d30861138e7098e57039a3632254ce551cae16fc72c44838a8a03d432785d90c21114e257868488a3122c3654191801215740e683830b7e0642200c74f1dba206411883eb0bde19821f3c1a5034e06740cd801785c2005a1ecc54f19210f361468d6a85630a9c15882ad14fd0ed60c687fa87530df436243a7874e049a1b2c38f06490d6e21d812681fb09ac07e409f89a60f9422c809f0f750c6e22e8772862f11d40624315882200320e0c5e104ba1114078812307f506f60de81c101710c462768321079e0602185c3f709060fea182c5e31e310c0e183827d06690be624586f6857315642fb427186b61ab41b2400d87ee00341384017801a005a09cc00d02710a7e00686bc82cb00340b24295801a19ea148c00d0b8907ae00683a883b300340ec41e5801a220a056c00d01590096006802480a700340294033801a00ca0e7c00d0d4d061600683d88307003415c4181801a138a0bfc00d063505d6006831682bf00341484155801a0552093c00d060902e6006829e80f730146038659172501860cd83210b0e152a023c55d091a1b2a01ac55d0ded004e1ab8468801b003401d8034801b003438c81810306030c1fe80030f4a004c20081748027004c0308035001a0e943a881830302030411a817f008e11fc0948289046233d2009c00d006a0c2c00187a50026060c0c080c3063a0ff428785210fc6107c0f240618026060c0c080c3063a0ce2009c0b91906004c006871900c231b41858c6f00e310941614061802602e414a851d0a1e148403083b50e3a01ec03887470e321c740af80d1030a06042d64013830a060c0e7812702ea31a4030871d001a1c64621809702be03440678013197d05d61858ccc82bf06140c187230e5e1cb2093cc83017300f401a407b83021b9405c804b0092262a023c00d000607ac02387a50302060c18582f919f5011e20f80350e3206040c1803b00c20cec02380d118d23cd438e4047806a018401d818502fe06040c1807b11ca223c02388fe80f7107c19e8393006a018401d8183030a003438c818101aa01ec446889100061e54634804f06e901ee2878521006a00f419e83b707262ee401d8183030a073c1888315024e072403d8c6903060a5418881810606114c12f88ec824f143c2908035007a0edc1c980610076060c0c281cf0a3a05d40c08517034a069c0cd88650b620f9c228845311ea23f447488f70e5a049c16d83cd072223bc2b388f3054a057c47c4453801a012439c4451986e31cc0d68c6487cf01840c0818311ce243c023c04718d10de62db801a83d70c2c44283fd199a00341f341e587d233320e3c54f095104161cc86ce8087122c1bc403586161812006c30b03ca0032007c59d06ed0036006800f006a002400286fd187d00d60078c65000e1bf461b400f98d200d41858719052a1474287800518960414021860506aa) (ReplayFast.packedGroup 6 0x2cb410e8b3c8153033406880d302e6280a04fcb7b16ae255c0698044811b0f9425580a880f7115c28485950ace054c0d4810b00f612ac1f2808d013e02a630d8452814f2cbc0848934813f0f9404f8b57014e0c4c06240a7814e2c9a04fc08d07ca12ac04f811d04be0b7417180ef02f609ac022840301a21ea452089f3040e02a2077c0ef12ad04761f284ab019a01144ab80c5062603be49680a78cbe39aa022c26b0806011407c409f87ca12ac4898acd154605ec13586a9013e100c1e587af117e1c3c09b80f913d20334171808702e5023615080b905ba023405382ab05462a7a053c08d15160a94593408d85660abc1548a7e80f701ec04682b3055e2a22046cac305562d4203dc07b160a253c6118ac316a20b64103817b04d61aa408e407b8ace12d4342881d1e861d0403d8ad516a62a2416c820703e601b425f407b8212245c4a882d909ba1a8c32c892b053a0c4c08380ef11e900be11485d51eda181c308833b0bba179c2ca8567005e068408581190262023455c8943180a2d0c6038afb02f61aac13584dd05b2081c41680a7105201ec27f8313139904c60988abb05562d12098c2b3055e2a12046c13102f60232098c94702622512046c2291eda179c2b38149157a302c5a38b010d56114c1358207105220b416b808d145d052626982290baa1654354813115762d1457f826b05b2081c17d86211e362e5416e825f019a0522098c4d304523db42f385d50b2a159c32b8453103a3d0c2d386a305b202344f7411998022adc5a08c0312822be45ff82b302f609ac16c820709ae195c053410b8a12144424f408d84523db42ea8153011a12fa017c2290baa3db42b0859110b6067c01781c8816703b40b9402f805e13bc05940f581a2034c4ff408f850a03d2037c2290baa3db4047806e81eb042c2b5864e811f0a1425d856b01e901be1148f6d0baa0124037808f0bf61cea047c6110bb2023c063410984d6021415781091046002c79281c9031608fa037c2291eda161c037831e82231aa40718f8109ae2d22086c4d709ba303a084c0cb0a4a021207ec17702f6241a077c5ef0261038e26e80db8d523e0206cc6a909c21412065c46301f9026e2a7809a81531aa416c8f86814f1aa4644408f88fa0a1c3274073878612cc22f404f8472132c3e085f28093036c02485df00e60c24187808f0ca214440278694811f012406d868710ee173a039c04901b621dc2ea404981b6023c02485d901de01cc18382c7062e1942039c0ef011e1a4426484d10189012e16a86a480930124025804f8aee14aa025cf6d06121a3a024c08f01b618542f386470c060424320852b060208141848225043e08ac2bb80d90332173c054883d0b2a16ac06586a90092012c53e8a811312290c55282d902f20ab41348f78809712c430a804f052e012c039404f896226fc5998a6702222352025c04f009501ce58f8a5513520444464404f8d520b4432f8f01105e3d0c3b3807312fa04644cc404b94ca26ec5988b7f04d20b4415340498962066430a82970092013c1b680a711962c844d5804b14ad029e1b684d70d520b4432f8eff105e3d0c3b3807304e204644cd4073854a0434147404f80e6013c16882d915bd013e3548f01105e013c77d89af01c62332039c8d9138e2ce4535804b80960602027c833072a3d0c1dd80730232260445b804f149901ce1dd899d11862b54027c04f00e6029a08cc18d19661b4a024c6a90c2a01244c68a9d1512291c558817905a213844a986d28093185426b80490c52046445c8a97151e29ec03982d50c09046626b82d11dfe20c43af836d150629145488269045a094a024c4d70d520124168865f02323bfc41787b709260db455783e51559012654d88b9130e2a6422c83c70562012208cc4d70cbe04344c28979113e05f408c427193020db44bf40cb8962032c53489c5065e2cd2065c0cb06220ccc138836d13ae060453a433396a60db459f432f91ae2aac088c269031a0442188cac506da2ad2138c9c914e2060613483b481b70604327864b0a2217e429585771eda173c184856501b506061878f6d0aee160c29585f90c16192423a831e82331aa4168837f0da5036e34886930bf21cea06cc4cd0afa1a4a06bc5db0ac6182203fc5e100fd02f620883f48163155465c40918a2602e2045c5dd0629022619183d7072101f6294860e80f31cf41d08c0880a3178c18a402d805a01e46338051001202f2028c07d00f2319c192837d02f205f40284079811201f40be81770072320403c86ef0efa318419740898736022203ec0230822332a016cc410046332c2088023199600b420f83f70bc633bc03e8c6706460c9419f837d0abe113c044c039190101f60bd817d000a0c8c19f85b7003900b6192802319960df40168c67071e0c8c0068cd9067e178c1988cef0f021cd2016c17902fa001402840238046036c011802d198a00f4640839b02fa05dc03c8f07066501de2af82f8804700b4662842319ce109464b84d5035602640f7825d083e05ec0be817717b603c4620808b190201dc37586d70046006c1a4800719a60a44659402d82f605dc0168c9701d60d5c1a98c4101621b6c36e86ef0e02036406b841f049a05ec0be8177067a069c0d4839303de022403e8c81012217ac447411387560e9a072c0e50eed03ae19d80e58622)) (q (ReplayFast.packedGroup 6 0xc7a08cc5590cb904467aa816a821f12342d440f581ea055c398410d8ab2196a085c48b019504262a6854681fb08e407a40f98bb61cea06ac60d0c2211d4761408189d2035404084c11ec903de12e80f081eb06b4003819281df0d4c17b40ed8abe1142072c55f10f90346068819e81530ad405440e386ae039202cc4f300b1031616d80c4802b150400a40dd8aca1ad206dc277030503661d7833881ab11cc28e40238046332a016c02d1989034e286838f03be00dc18685211e5e0342014c3df00521952013c027034903460cd8325064208442c985910ac21482008c01101b9033e27685ba819716041f640c589ca058205ac439024d02ce3458668815304bc25e8488814f38042118e02813f19f43b5408f82ea3052046c3b90ee1021e24d81268103130427484a080f70adc789406f97e20f82032c499024d015e24681d0809717841fd404984920322022c5e10e7500be0e6838302950056024828504523db42ea85670b2a01bc04785110a12115c237847508fa11e4017864b0c2a005403284dd0676011402b8865034207f40ff8a05021e1784076817300f603f40408921127224bc483804b0652035441887b30861020606280f516ca27fc5ae82db077a0ca40718df50cee37da03dc0b90542020403d800b1ea1020605385ef011a027a03dc4b501da05cc15084dd00f63bfc41788311f563bec7cc87b30d06196418c8431069a0aec14e80f711d6041c099407b85b60b5405989f4808b023c22b847d08f20a143258615002a0194284804509ba165443281a103fa07fc03d82d500960314418891d0ebe098412a80cd01aa05cc486407b924a2c645b38b5f015209ac19480f908623bcc3824065850a192c00a8615011e11e423e84570a1216540328957179201144328bfd09b60ca403d87050f363bcc040850f086201b45bd80cd01a20b840b98a4080f70da42304065850a192c00a808f08f211f423a846f08ae159c3558065128e24d448f84b50bde0214413805710ca0cdc49f84db06520ef468187c280cb0a143258015011e11d40328131008a023c23c8475177e185422b85090a22159c4328be700f6301c39d88770bc2127a03dc3bd0652136c0bd86ab095e0c6c3b88fab1de61a0c245842c80cb05ec35582850c961854047847908ae14242888567045212d40538a8d165e0acc02b8865167e136c19483bd06361dc47d58ef30d0610b432983e307ca127c5a94057850a192c022c0d903510056047847d08ea11bc2b38229050a00546018c17169a029c4a640158c2a023c23c847d08ea11bc22b85090a2216542b3807b008a30045a58bc1002a0b5416c8086802b2afc0bd86a90b2a08a405a8a33002a015c5818c0f021a2194255806517d502d613582ab02f61aa42728eff106220dc7cc882d01f2081c0678087960606845b7405784d605ec354859504520054581886505ca2fac27083bd1e02036c41884b71f32273c07c811b019a05ba00ac26b157e0aac0bd856103de081c0a982fb1e36032c005801511ba021c05a40458ace165404785110a12115c237847508fa11e403d817b0d52185411480d300ae07bc0778131156e2d0408c820704d61dac7a18eff0d3e13943298659145601145c840ef8452023c237847501a605ec30a84570a1214442ca8567050a12d40538a870566081c07784f709ca04444fc81090d0620ac34f41098ca619640228b2281df023c237817b0d5218542ca8eff106e20b41328b1701b3189c39d405782f61aa42ca856704520a1402b84b5014e2cac5698865166e1384032c3bd1f01015e0bd86a90b2a04c455b8b41177a2be4135886517c613841de8f0101b620dc25c84bd105a2f444e5820f11b601940ff805681a7159c14282d505b2034c0538b6b03422be2069cb1703422b4a053c5ef021101ee3548941123624c44a58085096a20744138f4300f60bbc16c8545122a219449d407b8c2a3bfc34f84e509ae194c32c8909129224a4022c2df024a1ac4251402f84523db42ea808f08f211f423a846f08ae142403785610b2a159c14280490bce191c30886070bba00bc022807b01a6246c498894b010a12d440e88271e860364432810b122a029c4a440d98d5216ec49d81ff0a8a05dc0be890911323ae468d40d38452159c2f3807b0ac2115c28485110b2a034c55f8b4b17820aac07785bb17d606840fe8b6f0172036425584b7181e273c09d84a281b30b541de84e104d605ec354854501b23e043ac870f047a093c07c40ef84d60aac0bd86a908ae21940858b03181e0b6410384ab105a1ebc20240d382f61aa422b8229096a04245438b2b056603bc40e88271e86151459b886502162b4c5a480a785b2135c32b86a280f7305c5a6810912990116024828500de08a47b685d5011e11bc23a847d08f2191c01785090c0e184419d85dd0bce115c28885950ace01ec43281a103fa07fc05c82a1008a027c06980a7093e308a053c17b0d5612d40778109014e209c59f84db0a7d034e05c82a1018a034c08e849f16e50476354817b096a03bc08488270a8a2c52069cb5f02122c4a062c61d05aa0994069804b02ba095204fc09f018a2074077849f129d03be25a8684818b3d0c025849f1245027e24f895080971874025404581720a8425583e5011a027c35480451266249449e861d06523a82022c0a9008a) (ReplayFast.packedGroup 6 0x1b0a177c54f02f50bb62ce86c285a7123401ac39900690b461ce855d06ed0b1e1cc855d066d0ade3ed853482ff10440bf40738d961bdc1d986f907760e5c75784b300e60cc42108f4c856b157436241c5838a0f8214bc48d0ae10a1e19f801e84ef168435b412b87fa0f9409542698aaa365211ec0091a5908be0048d7480f3108c6ca80791b2508ae00480071a59088e2e382c503a9086e0048d8c84230cfc64e41e383c60faa0f8c009044107260e5837d0ba1071e11c85f482eb0cfc117410b86921a9a076c39b0175006621182c2802703b416380190026378470781751c020bec212810a82eb383c16382ef02df122c18840ed9bf200640098dff05a6177c78c82c11bc203b470081c705da09dc00480391b0103b62ef8f190dca381470380ed01c63542076c00701ea13ec11c8e09147e382a05dc41d03a60c9419f837d1a2d029e2ef841107ee3bdc21e8435092a05d4108816e8033004c1558e030032383c03b807d1c0209dc1cc88391c1101f604c825d0a3e09a42788d26803337e426a81ab04ba177c78c82c11c0e006432d86c90c2605c46c040198bbe3c641608df90132135410d825d1aa200640e482850c5d00660038dff04ba0ccc15b82391c15004e706801300fa00641638df91c1e378424584270f561e943a9832f083a0c941be80ba803301f400982c71bf2380c6ff8de1049e029c700842b0032088c1688c2e803300c46a880190116382a053c24f1bf20b1c0c682971c15004e706801300fa029c076807d00260b1c7018e0107c21e4c18a84110a520c940b9832306fa36b436586c503ae11fc1c98e09017a07fc618810081db01f400980a701d9040e0e9841d055e0c941eb836b0a22040c0f886a1027e3d22107c0070363108c1df40ed80fa380c6ff85dd02a2103c617822b00c6107c1b0828709861a0411e8cb08027383403e820f002601f40768e0e802706c415a8e03088611a40098bb906cd0ad60408dfa814f0f8c16380a70216383a140cc1107c1083e6fc80e3058e382c6a886e51c0a06b415a86d08363380c0c6c20f054501f6169807d1c1a06346ff8df90362382c11c82c11c020f840d987810f2609340bd81a91b5a07fc18041b187c628fc0e98e09067e029c7008e07179e1e0439e418d9dae37e40d88e011bfe382c0c68e05047204746f0834b01fe119c051c3fd014619e20d8ced7006206361f180a71c0237fc7058d510472001c16182051b5a0b9418e885a80fb38341b682d31bfe0da41608f6f031a3784213824f083a06c40d98635046a01f20c6ca3f05821b940e9841d06a60c94140841706fa1a24399800f072606321bcc0070d850db676b83699bf2038c37280eb06cf0cfc6ff8e0b1aa2381407ec63701fa06b435942ed85821b0a14bc2390365055e2458220828b0a5c11040df8472001c0ab82ec81b3036406f814514f10d8e03b8ae70f550d7611c8332869b0e943a8433786e630a411042ab888a0aaa199c5270cb61d3c2d2432f9bc237fc5ef8e0a865308e41d282ec844738141118e0a863f08e418c431d849a0e8a18dca4907650c6612783a285bf0df416f832486231be41fe8310862f0e6403b431386ba11fc77b4311864a0df4365430f8f8e0eca184c6c90cb50886110837a8603381c7048dad073200e43118d8085f7066470142f78abe1b0a177c07f1c050b962ae8e0885c7107c23f80bc85bf0ff437c40ed883a0c941be80ec84df03b45da826e85bb03fc350408181023afa115c40f02a2018c115870685b70cfc61342d988460aca169c0511c0505fe10b817e85470a8c0a842d1867e01ba163c55f1c1d09ee13d833a8583156470342bd80a621bc0cf42bb81a615843d3424b86920f620b8c0ff17b600e412580e9089605c215bc6450bb218ba15ac33f01d50816211820485670e3c5b842b187fa0b3a157c0ff083a0c9451e80c7057e3d22156c9d919210aae2f082a984ba18ca13cc0bd184e1b347b584eb042100660038239049e10ac5ef852f05ea1d2c00c82788067104401942a7898a1292151c441087610cc207822b042e049a13dc27b06710a86211822284230d9c108429b86fa0cfc14d429795ce0efa015c02b073a0e6c751428789ce16b213dc43303d509de1cd8dac84e30024357426b8c5a15bc3194269889a03c20aac40f02a2055418f4265851a08c212fc33b00cb094c1eb831d06a601941fa408188860cf4221833b063a02041fa42538982131c1fa423f847e390a0f4c2bd03d108fe2bd8e00847b3ca42e0422d88222f720c9c325099e064a115c5dd0b82130c031422587120c8208dc40b0235087e2058af0843b3144093421786a20c7c1e78bd6816b111c05a412b82560322108c363024d083e1aa8c2e840f177439d42058dce2e3c1ec41f38bc6049c0ba843f07f507462ac86c2837b1cf41d0870c8333178418a41938192064c06141458a8605120c9c27f042d063619c833d0892145a0c1c1b5036e02e20c0c4f506aa0362057c0af04f6020c19d417d8da231d4111417b884620520bcc55f0cb504860d6812082ef0e6c38541738822148a0b7c389063d05b616080fc82d706f40d2415d86a60b4a010c5b7004105260038d5a826f001c0048d2e82670d4c2bc41318e6e05b4278833c825f000c1d64125835213e426c830104bd047631b8427049e19fc5ef411b871a)))) (q (q (q (ReplayFast.packedGroup 6 0x3a02095c28d091e0e6408289c101ca1e4438a812a84a300f411480391cbe383c6cd848d00120b346f98251107206c47444229807a08a401c81810722004c0718d831aa6190c0028002845300f419c80130452384a19cc03d1c42384470f8e131bf2108c13d850304750cd612c80f0855b0d240d682ac81fb03f4722431581fa388a184c27b1c5d0bae13d8e1285cf00e46c6425185a63a0a114c27b1c42384442d8839049a09446f1406f869201ba03ac0750a95068e12c81fb05cd009e013822903450b8e2488034837b0b6c0de41099c72188c6c440f787320422025c4450132012c22e80f684f709ec70d404b888a012a13dc27b05371044192829b06450ad600280970daa1ae213dce150aba09ec0e28dae84f715741cc803d047b004c24686f6845b360c01d8df8811f101c04741eb890e387a0f2c3a10e1505b61bc80fd03da004c01d80e3047a1b0a010c16d004207942a9855f1d12037c7b78e8483cb0de40b6c02101c635a2010c6e50041043601e81ed002500860b681e5000e008402f85e706ba179434c402183ca001c001810d074a1d44398816d00be0de42a982eb046a14ac2f281eb01d60cfc01041eb8abe07aa010c007035a00840798f74842f000c02d8795045905b637281e501be05b40f280071ce2176c34c86c282db079400380fd035a085c11c816d05e60a243d287df0ffe327464a833f0ce60cec20f8b9b0cd5085e10b81e484bf03ac19f8276842f06b400383790aa615742ac8f6f1cfe060462880eb042e0cfc1d282770fba025c29d8d970b7a03740b2422d94c20dda0f2c0e303ca094c12f41e5845a097c2ae80e30e26359437281e518a203ac6b082390c6e0cfc1a982f30fbe1ffc29b85f50b7a0ff406e83150649097e361822d84be03f4372800901c61c4c6b08d2d045a0e3c0f2848d064a08e4136c3fd0bd1097e00480fd01c607b411642538abe35aa116cd2d00763542112c48b0289085e17482731b7a03e46dc41eb9ce239b476b8e7483cb157c3898d671dae35aa07ec05f1c2a017c0718d5f03ca18040928ed70a36399c73486e501d6398419f80fc83cb017c07183791abd070e1848612831b09241dc417f87fa1ab20aec39d056905562488e6a826f156472441318aba156474b4109821209b2092c5591cc5046e2af81ec8213107c56540d98aba386a032c0ff08cd017e032805f08860cf40ae81eb04a63afa03fc3830d95017e03f805e8123157c6cd405f8122042402f409180ca0ebc06c81ff02a5017e032815d01c6035c02f8039007a0242084c06502ba06340e1835506b209ec084838b0b850246092835f03ee07ec048833481af3b5478540bd893a035a040c34d046501d6041854880cf0d44112406582fe01fc032805f01c6019c040811b0076057475f8141071201d4093843b0179046e08d8007001234aa08dcd3b000a35ca033c06700bf085c02f406780ce378c0c680e306d1019e08d81310cca04dc7138e2d1c56019c1ce81551c4a154471481ef02f904de04081310236001c07186651ada0e741d48ebe8263046c0988391026e38f4720806702aa38dc71f85a905c60d3a09bc1e5026e38ec01d85a90922004a0f2c08103ca361c002822d1aad079612783bb002608b41818ebf04be10cc21d8127143e2f5a098c13101c602040038d6a8263020400480070abe04c409b81e506ae00ec0098147051a124453786c083cb02040038d68826f093c1dd803b002504c61de83c2823702040988e11000e04dc08d8ebf00760df400986bd1add04de0718136826304c471083bd1c3d04c60408007001204c40f28d6b02370d5c0ae83390236044a0f2c0e31a6d04c60408009000e157c1de83c30076004c14e8131028e0a3424886c114220e4c03a81e50b850f0e1168d34877b093c1dd821700250eee0a3828d0922045a1dcc0e701910ed61c186c4875b171c2d840e7833a039c0cf43a78aba157c74143978abe3a22151c5590abe38e20aac15505450e462ae855f1c790dfe2af8e2083f315642af8e9882d702e40fc816a86b70df435e405f81c6057402f431f8b1e067a02fcf1108223afc785805f018505f60d481a5049a06ac0be421781c6104475f83030dbe085c1ad825e81030c7c040437b8ab215746ee431f8bc610a478c82ec810301fc040426d8d9e0a343c8874f04d90206040828785ee3702040c37b0dca0204151828705ee0e943ee83e701d606ac19f8e87193a3a22143c3a506fe0c7a040c6e50102074410c8e6d1cea1adc36b83a50ea20e446b083e701d6025c0d58286872b157c73a43919b220c3401d823504ca38121bfc5dd0d320f821bdc6c306cf157c728431f874a1d4439886c30abe3a1c18f82eb1c410c7e11c8e20860714441b3417184ba05c2133c2670bed0a0e14183028387070c3244285850a120a040c6e5063e0196221833b00ca020218fce47054601fc70b8deb1ce60c7c738436d892208821b4cde51a92037c6f740658886019475f41c38c9a31340e14367827a10320aacbb90cda103c21d8217076d019e5dc866d0876019c50f83b707a605542d84361891a0c42039c18f00e5032e21180ca8663108c2c08816839b00e46cc40a9831e36f202ac6b70dc2000c3f28559070607342ba86fb00aa08e4054432f8012362a18ec1d11c910c561c5812686030bbc74d42fb8c56) (ReplayFast.packedGroup 6 0x7472f407f88f60daa010c02100be007403f80e31ab60d9c7228007044901fe010801d1ca101ee245855f02890086071801d00f600840b680df0aa61c942ff407b9ad6157c0b64057822609d202ac09704ed007e0d58210803b0074721801d1b62007c02a86e51c8d015651f8e4d00be038c6ad8e451c220154009803b1b16025c0d6800704bd01560d68007091a08541d280f5077e17b43ee885c803f0074708805f01c6356c0038db11c8a392c315839d00ae004c01d801f06aa2ee420f8216803f362c3158e4b01c6356c7088e47004e06b40c88e491dae158c28d8e4d1c9e05f40ae837d0589007602a8e1300be38546d780e31aa61b9470b807b1c3628fc6288e1d10ee387c03f80130076360c00280970d721b64075833f003e00740ac81ab01e6107c0d385990272050a03fcc510dca385c02f8e15020e00fc0f685591c320e3c0b283250a0e0eac1fe82750b2e378a03dc12f021e0014116405580f601546ae800700fe396c76b81d11cad01fe06f8d5c80ab014472980551b1a36cc018803b1caa3804087848d1cb228fc72d823900fe0d2c07f817108ce09b472e407f947e396c2b280311caa394c6f3811d1e46397202ac05500f7038c03d802102da146c2a985590e4a39e203dc0df004205b428d871280ab00240208653007e041c1948e5b1dae015472b404d809a014400a404f873215740038336809b013400a805f1c8601341b3807b009e07fc53c803d0356004c01c865b07c21b243c98e511b161b3c309839302a6392203dc04d1c21013e026804f007a004c248807a809f3944026c07f14f206ac42d824d009a005401e80130166081c02785ff047200e417a80090121013e3e98039051a013a059c2b90fa60a3401c8e7d0386366a03fc3a7009a01fc293874f002a017c72f808b1cb600f411c8265002501fe0268015007a004c1d383e10f2600e4045804f051a04140c7808b1cfd013e7438d9b00120d72026c04d10b6093401e80130b5e08cc3a981791c41013600a805f05d5005603f804d009e146c059801503020084315810c816700540c08e1b0aba043203fc0fd0029013e00a80fd002a060401e80130b3a07b200ac0151c8a013c00a8e1514f206ac42d824d009a00e451f8d8f04e2399a027c0151ca6013c00a8e650732157402685df00723c646c783b51cc5013e00a8e45002a394c00a8e691cca0e642ae804d00fe158c18486530072363c004812b1cce08e420b865b099600d436287ef0d921d4c3e0837d032a072c2c88f2f0ce616f45cc804f192a168c31c826680ff0054729859d007239947318d8f07320ed2023c3990c4500560268015008e01fc06280b301aa390a059ca7910b607fc2b185df0ba620e42da80b30b8e18640a9868b0762199c2508511090a09aa06ac0c510b609340ff803d00263934727848d08460fb43ce81d5100214d472340c581f2013203fc0151c860054023804d0a3618ac01e8013091a0b4c0658e9a808f00540238e491c2215647248a79035600e40e18d8a80f700d47254047802a390c00a8e4b1c920e6439e87930c4600e46c54015809a031403f803d008e07fc42d8a79049a06ac00a8e131cb608e417a800905cd00562ed869d0d0e01ec2da860d0b920052023c03d002612340628e590aba0b7c02340b383fe13e453c885b0ac6177c2e980b30b6901fe062803d009a01fc709885b049a00e451f84e31b1a294472d407f8026167424680391cae01fc6c640c5809a031408b803d0a36013400980db10b629e406a81ff10b6093453c81ab091a04d421183ed0f3a1e7c0a98eaf0e660e4c19689db06e9036e009848d01b604ac01a8e811cde39fc21180cb0c6e047411c81210c7a17a46b283fd007203ea095ced70099036e2468031006a3a041078d648167172c30c815f016503562b185db0d3a1a1c06d807b0b1a171c06a40fb864a0e2c16e405b8846016c5c780fa822f0314026811710ee15940ff803d002604ac4e186e2826b07341388e848257123409587130ab2001c0d88e7a8257123406583791ad1045e2ce803d0026123401a8e770d960e0c01c8d94818b013413d80c5022e177c39d4117822e013413d8e1710b6093470f8423007a004c246881711c61e7414488010d3a14d470e411784f607fc0ea40c59c32156413d885b049a013406280f790ee387a062c0c5147e3872062c423059e06cc2f6831a812b09a46c940859c9e0ab47264081871e2d8a026c04d01fa021401e804d0026025401c885b049a39ac7228d8f051a002404040958c0200e47358e531b1e3994004839906d9021670a804d807a01340c08013074e07b2026c251007a08a404e806d053a00e4042859503fe216c53c8013049a06ac0268e4306ce362c00482cd1bca02641988e4e809b123c14682330476045c56f87510e92137c16b81f50e2e1e8c3948745022a02543938135096e11640b08405084a23046c6804d0749021601e822900720a741288013010a392c18b8e42810b0e9c04e812b010a363400483a50ab63962042c615051a02146ca80f7031e17646cb4085851a123c0368009074a0b343988751103608c411986630cc208dc12682d5034e09540d587610eba184c3938fab018a02142bf412b851a123c1d3812b1cb2397434b8ba2825704ac00483311b3104ae14683a50ea208c411a812b0662)) (q (ReplayFast.packedGroup 6 0x1dc6ce8da11afe14546d140778abe0712019c5e30116104477b80a7006630e424b846508a9019603280030012007403b8d8f0c02020203bc01900ca000c00e808500ee0254038c39b00e1025615c82b302e210943124077873601dc1cd81c500f60b647444085873601dc0048d9a81030e6c37b803b02aa004a038c03b0479019600c801d006201940388a3f01020e3c286851b064a0cfc1fe86ff0ef21dfc3e08edd0076004c3848e691cc2071c7334081803a01c403288770736071403dc1250ab200ec73d87ed002501c6032801d00e20e3c28d81c50aba185c2438e8080e316740e24065803200c40018009003a01c428d81c500f228fc03240798aba3652038c003003a01c443b8009012a0712038c00300120064018801d00e2363c03c8d9880e328fc004806580e235f41a580091b1e36646c88d9700ca08e405140719b1e36646c8811d1b2d00be2e2829f00e900861cd8622800700840018db08043000c00e8021005e10a41b381c4805f18ac0e240218006008417d85610d860074007805b1c890086001831c801f0d9c7918e4e8007000c007802f011610a41398020805f003c17486c2801f007400182db02ed000e0018db5001e007400c800300e1003e00e80190006003c03d802f0d1a09cc6d28a3f0a3636f46df823905e61e940bf867880f7116c038c71d06ba0ccc11a8dbd1b4a03fc7ba402f80260b341d287310ea20bc46d282af1b79003e00e8003001e0ba41d98eaf082e1ccc6dd839905f237040eb851b06fa36fc0ba8320801f0cac1bd84170e66003c1be8325083a0dec010c35d1b79000e00e8003004207143008a3f0652399a010c01d0006185c361400380420e9439880030ea20bc41cd87831a1605dc19f81d3018a038a010c2ed00060e6c3c18d0b025e1b0c1d3851b1d01006600c8021007608aa00cc0191b62007400c8021005e01c403d815100c6081c05e841f08fe19942b6407b873601ec51f80811d2a157c05d40818ad628fc1b3839b01020e6c0ab408181023a7a03dced700f501c600e802f003201c451f81f901d901c600c81310d8500be00c801d005e0e6c0388ebf06fa0d9c362407b8cca1b0a038c02f0042007438d8cac805f006403d802f05ee3a52017c07b003a0e6c00c8021005e0bec39d85e51ab601c46f28099007607bc1b38e511b16122c04b876c805f0e6c6ad803b1c9200bc6c5407b8032391404f851b003a0064010812f01aa356c042851b0ac600741cd87211c9e391c6f2817b0076171c03d86f317f61de46c5837d17c202e4370868b0f0a052a06ac62b0601027e00c8e450032007417d88771c92393c2ac82ee8033006404f82870d8628fc174409f8032007406a809e814b0e6c14080a50ded03561cd85dd0586107c1fd847f0442154c7d4409f803a00640108107074a027c06f86b91d5e05ec36185530abe1c94744409f864e00b435d87330736194c04f8d5f199e03541108377095a036c51f8e6481b71ae47578bd502ee134c1a383430f6903562a98f6e813f1b0c09786b91d5e05ec51f80da8033027c00c86c30abe3704182845a813f0074010801901aa08e408383270d860e9437d81af0746157c3a8802d041a098c16189b7083e0a941658cad013d035600e801901aa0e942ff83e081ab0b1c2148e7e803300641948dbc8033006400e802101aa08e40838327074a1bec0d783a30ea2083413189b705960a9401686c30abe027e678809e81ab194c11c8107064e0e9437d81af07461d443fe820d04c626dc15282cb005a0a3c3b285310ed5006600c801d01aa0e6c071ce671d0e17fc0ab40d581aa0e3c28d8e67090e3a1206ace671cf20e942ac873d05de39fc062c8771d09006600e80191cce3a1c6cb85ff0736122c0f8404f8916157c11040199ace013c28d8e6700323a12040c42306e5013e73c8d970706061a010c04f0292008203dc563044500860278dff009e36c4027801d00f6391400180810f2a392c01084291ca10206062801c809f013c00380d5010234f206ac04f000e3542040c04f003a001c0048d2d01aa020420e83251ac60df41c040d58736359c06a841106ca358c38980e3079a063a071c5e3062503566b38d5f091a00d47728d651ad203546b183650a360ff40728d6a81ab046443b8791079a0822027c04f1b5a013c00e86bf1dba0ca46de80d5011636d206ac6710ad2107c2118da51b7e1764154404f809e022c02780d50039037e30083e081ab004c0ad879501aa008403d8e6a81ab056c3c180d5147e399414b817b01b7154c3928e8081ab079419f81d2809f007400980d502b61e541948d6700423a1c2f18f03009e39fa06ac01d00260e943a8873105e201ec73340c585b6079203dc39b00061e5410a848d07fa0dd4253817680430e6c367401d8042384c03d803b0042004c00e805f02360c5203dc0e300be008400e83151aa601ec04ec0051b050076010801d1c410086010809d1c8502ce01884110116040413c409d804236cc010801d013a19bc062803b04360d7405940c5813a0074010866f047e063c059c08b1cb500be31186e9005d02760108e530042007433780c50166122c06a80091b1a00c401d809d047e004c14e80db1bce040c0c78e5a81b703341dd8147049a044450840d58042007433786c2818b0074010866f0d86001c6ae40b38042) (ReplayFast.packedGroup 6 0x1ae41c7800500e6363202ac3e3002a0094148800700e63952005c801004a146c00380091cba289c721400980e60092003c0db001200140128007008a002c15d8090808b009406980788017009428d8007004a0a4406d8009000a0c9c00d8a3f00160e3c6be8d971b1636440358d98800f036c00480070abe03640478e208013011402a808f00aa011401283050522006c51f8877001237946f480d51be1002604f80090d1a393a04fc0db1c8a3984733806b1cd10156022855d0036154c31e8f231d0200240288616808b027c1d38055004a036c3008207008a17fc1cb8367004201ac0418394813f006c312868d06cd023e214801480e703ac1a9805f002a0f9c0db801901da07f4089815280b703ac19f83a700be005401280db07ce0aec03981ab036e02441c5804101a209cc2e9805280170c84192847301b6002c14880f706d50156312801b804a03cc1c58387013e023c02a838f003602b428d8015014a025c02d40ad81b600142ae802501e60e2c1c3809f011e0e3c00d8015014a025c6ca405b8aba02cc72c805b0c2d023e0f98437011d027e04f802080ab03ac01280f307160e1c02a805f071e0df406d8353024e112400a83e7067a02b427880f5033e072c03c828b05d103d60128513066a03b2079c32501ea0e9c01080f3004903de2a983dd07a216ca07ac02501ea03cc01040f580a20ff400d802501b6005406982e50c2e01e4246800503c503ce06f873b03ba09f2072c6f301be0c1c07240df96221bcc05c825701bd03a6076819a81bf1bcc0c181a68037006c010409f9e2200941d380978de62c4404f401b9e2200941f3801b04b203b200dc3e71e22009400d80e902c603b200dc0f307ce06ac01d803d1e22009407686f301b601e41748005012e006c36c87e8813b09fc78b40959b3201046df402580421674012845b14f207fc2a981bb0dc501ae1a483c8804b01b400080950ab2364c2ce82b901b6002c2a9842910ee049473d80df013a0f9c3728c5101d606dc63c86550dfa0d4c06e8183004a0a5409382bf071a01aa06fc39b1dca123401d82c0812b0ae42ce806d026e156406d8005000210a443b81251cf6035404e83e701d60cfc04a40db8156037c06d855d1aca008478881a9034e07f4076c18301cb014c58d40df81b602ac1298021049a157406f8d6481c734f401e8d5081bf0c146af8f1101f2146c58882911ace35a41f38d610356027c64f86f30b7a352429c8427056d036e38980ab84320082047c5e3011e0fda050c0ab048615840758c5106a62c440938599019e07f402982470171020e0dd819d0e760184050859f0bfa020a06ac4230311032e14c819c8087157c02140c59ba221dc6e740bd8cea155c28084ca817708041d885b88167157474040ab8716106419240a99a92089c6be406380be390a024c0a900c6054402484e7054d02a6031811f0091029e12480e70091029612082830339028e12281db033d01262098048813f014c18f409d8ab2395a04cc0bf005201aa04ac1ab0081021675f819f00d23b22040c46d06d501ee208805f184e3afc7b283891a0101de02f807f184d01ce099859b043901c6187853a80cb39640ae8db2803b107477881d30ae62d8c124814d0156007202bcd77000a350a02acc5101de015a027c3830d79013653986508083001402a403582d2068a019c20b000100c61248f74804301340004015802a000200ec479050900661c5841b0649004e02f8de680131b0c38f83710e41000e0858dd28003000c70880031b5e000c000837f038a0072000c00100620074001827b147e1594004887700261bcc1a5816b0d1600640ec838f0b210066000801d000609ec0188a3f10ee10a4009803f0736385470f842302fe218a009c39b1c3e387470b85151bc5002600e8003002600242f180a48027000c0008031003a09ec51f887700120ecc40083e10f02194c13d8595064e38540168e1f1c3a019470b400f8b920daa000c00f00020074001837f02e5003e000801d000609ec2f1873b014a00262ac8e188003000c70a80090002010400e800306fe00ec00986f10b5e0e6c32e87910e2a1d3c76e8115046608c41f584b704c2388420087fa801300240018e1480130074001827b000221dc004838f03d5002600e8001000609ec43b839b00f601c2000c001000602740018d528003000c004800f1aaa361400e839b000609ec35d82b500021ccc0f78e3100420754719400f803a0e6c001827b001e013c6c48d59056a000471b81ef03a9003e35d873302120a8c0ab4009803a000c70a827b00b603da001c003001236c2001c009001e000c01d8013003209cc6e0828d011602a200cc01d001e006403b8002801f002400e80030076004c00780331bb2157c14686bd031e0df45b18dd6806700ec009848d064e09cc6e08c85005a0a34039400f807636d4009848d001e00cc43b845b019636fa019c38f0a36121c6df400f8026123401a8dba8007002411780028013003c00c8009003a0c9c040841100660d940fc81c4801f00741cd80090102003c72280710039003e2a98e45007637fc3f6800e81030024197800280cb108c1ec82cf0542342c30f834506820ffc1cf8b8a8013007400c8065001201dc20883650572071203bc3270065002600c803100ca000c004801d00a202cc045839b0332))) (q (q (ReplayFast.packedGroup 6 0x14cc0d5853900d50096058832c803339bc00c805b0f2600e40068e6d008e364200cce6f1b6e00340de8e6c801b02ac182800d0042011415d805f08223afc00c80a106460e1c000807f007a1a82006c02100c6000c18280ab05760a44012800d00e600fa012c0e50005004e2858384801b0f9c01e8003036e06d4028829d0822022c191800d10f614a401a82bc802307f436340038042086401080030022237c01d80688023000c75f8389043e017c01d841100f602041914003810e0084009800900ea000c0cc80a70122026401287031b3210ac12780830022026a04cc009010e00840cc8091002600142088323067e026c6b4409183721e240d3814f1a09000e03a8003004101d60cc8074810734c40488d3280eb021c010807500b21044788801906463c34350803d0142000203ac0830026021c03a8c268107021c01080090106001410c829b1ae1020e14d8d9e8007000c0dd819911be067404181bf03d1021e043805f1b1a02640288e5e8133017c01d8ebf06b63802001c08b0332000a044c1f703f602e2001c00311bd021e03b805f1c26004c0cc8f110822397419182191e1a35740638005046a0c6203bc18b004101d619f809a80ab00ec02a40138042004c056805b1b4a00e410c80a880d33afc208812d00d213f2039c05f1d7e104419183d706d601dc204811f0185000e03981bb00ea1a6c0018c9280e701cc2cf869b11c1002e0058dc680e706dc057401b85fe006a016c0df0041008e016805f004501ae0458d66802f065c0d38017034900c610c803103a611ec06b40458522008200fc24d00c1006e2ef8718801f0084028801b00e6011400d82190a36020c0298415003e327c0078320808b0c941c583870646006c10c851b010601140db81b502be01ac1b58087024e03742c1866a80d7006c01e86df097e054c0fe8052808b0c941b2819b03ce327c029401f80a60a4c1c381390936026405f866b0b12067a00dc01b015a02ca00dc2910036086428d8089003e00f40228d5c803f01ac00f40b3807a0002035cd5b00d6357a00fcd4b1a9a353c03c87bf003d01ae6b4806b1ac1022600d8f190432176c6b3401b9e32176c069851b011203ac1f386e5067e06ac01e801b016603160208d968167010404a808f1b210226148851b1e32396410c85db0ac601e401587c10e6600f404482d106fa0c9419083fd08e60dac1ee858b0ce6396c72a863f1cb902462158090815f167c2a440879ed6021a04ec09d1e15001e0038360815b001c0e2409b800e026a052c0070621028600381728123001c1a7408f800e1b42037c00703d901ae003858480c3001c0d94057800e1be201bc0070dcd00be00386c48057001c20b402787fa0c8c19f82350bda032a012c0070cb5000e28c864d11c100060018dbd0002007676b801c80370244001c001043234f4003801b004a00040018037007e00ac013841f00de015c1b94027800200dc013803e8057001c047801b00020094193802b00de107c013c02704b2014a013c0f102c6014a001c0250036000c0478db1004e36dc03581991b7d009e6d4810b1b55006e00185e7004a023c00081bb00360664030819d067e08d46d88da50a5e36fa00dc0010376006c0174003804a0c9c0478089014200041488037004e37540018d40804f001c1f0816f004d028610c8000813f089c02d402f834a2fec0178a4a804b00946d9409982ce04a2022c001006e011401f4025804a000401b821900be36d4003852707c23b741b180279a8e089c6bd40258012001c04785e70ac600047918025004e086429383b30faa1f1c04c81df00ae007c6df40998b1a067c33982350be600dc02b86371a8a00146bc4025800206ec5258c8d015e0b840124097800e0c3c29c40539e22014c0744071800e01c2047c097011e000410c801d0e763c441f3829101da07f40d48d1d04b617242f28153082212fc1b58322812f158400080eb07ce31441a981b7003203b4089812703fa033c19e408f80a2023c6da401f81d6007c1f3408f80e60144003808f00020864148851b012e37246e2824b1a7d025e0448001011e08647888a3f1b7a000428d82911b7e36dc0038423000201bc2c280971a71023e003800101120a442ca8dcb1b86373451f80c51b7a16140728da6811336cc28d8db51b7e023c04440919dae36f2047c00708460ac410940899baa377c003820480f3001c265405b800e0f8202acebf08220c0c044400b801634f401d800707c2089c6ba404b848a037a005cdad1b62002c248828d000201241e08dbc809301440244037861a00dc286838f03be02641b2404581d60d4c1f381b706a203b400c816304b2049c22480f0804b080c2e6854880370704025400b80a23702004c6c3000f001c2ae800900be19bc2148e588013002c0038e530012185a005c00b000e157400d80251bce01cc6f6400b87c60054003855f0aba009400580451d0619bc05085fe808b001c2ae80451cb228fc72d4045804a157c2ae85530a5601cc2eb400b8bce036c1f18015000e157c2ae802500163a0c33782bb01d6016c1d68091067e0e5c1ca8005084e056435c400b81b60f8c00a80070aba009428d800b1cb202cc02280eb084e0014372833f0d720564737400b804a146c003800b084e01cc72e400b81b6001c012805500161e741f483fd064a) (ReplayFast.packedGroup 5 0xf47054011883e0f9c0db81ab01d60d441a9833f011e00dc6f88d6907fa11241928127071a133c0648095048a0222006c3e7036e14b402680eb06a20864008800d00360cf420f80b5006e0ff40c9401b81d60d440c28630801b086400883e7036e093412d8061046a002c006401181d60d441a9825d00fa147c22680f1007a13c4008401987ce06dc0d580eb067e14b46f28013009a39340478e4f04ba113431840138016004a00bc017043201bc00d8019013e038a00dc039007636b200ccd81007a35d200bc3e7036e06d40d580eb067e086403680cd0a5a00c400580250082359c047805b1ad21e4c3d1803f002e006400d8d6a804b14b400580cd00620f9c0db81b5035603ac19f82191a5a365c047805b012a1e4c3d1803f002e006400d8d9a803b01140558d61003a00ec0038e04803b027c6c8400f8006005400780031ca6001c00e400f80063634729826f00b6001c72f8e01001e00f472b838300ca01641138d5c803b00ec7004019909a2ed402140178172091409d84768027107400e818c8023000c00a83b7024e04e409e84fd00960322006c05301ce11da005c0a307ce019c0c181651eae002c2248334801700e41f380eb005203bc78882190016005c79f8f2109f9002e0cf805d08ed000e0cc80210522014401082190032000c0168021048a01cc04240038022008400c800d00be000c0ff86f506de1bf429483fb07f2004c2358f6d01761152001c02100920034001801100be002c7498e911d1e3a3474586370cea01e43e085f30be208d41fe83f5018e11c404e400b8006002a008c011003200845888035004a13cc07f8032804b00d4008804f004201540398019035206940168245001a00fc07380c1019203841f88ea90616142c01240558042006401a802d0022013c0ff803f024603c40d08a94806b00d4008802100320034048836f03fe015401f40358022013c01080490032003417e82ff0dfa1bcc4bb85290006024423b83f7046a0ff401a401180320084588800d0092078401d829d00c608640a084a50a1613a47b680110b71018e0108019005a076c122813f0591013e1f781ce806b00347248e51017a3932012c093007202da00cc045001a017c00c808b1c8612a472b8e591caa396c00180790f7e0aac0108e5d0c6e025c29b81ab067e066c0e4832080170034056800a80330664006805b0f2602b400c8e811b7e39ec01c80471b31006600680ad003239dc6dc803d1c0e0b8c0288e7c8033006403b827b015a00946dd8039007a3654704804f00a23a0a012c02b0fde01e43df805b0f0200d41cc8024806b16fc19f834906420df42e881cb0336)) (q (ReplayFast.packedGroup 3 0x36d4056800b001d000600e8011004200340078007015a00ac02d80011b7235d43998227008e34f402c8dba800f00ec05680071b5900460038021007200f40368d8100b6089c10c80e2801b000c00a80170032004c1f381ab01d60cfc10c800d1ace00440038e0a802300f401d80c51b79003600b8219001a004419e839307ce06ac075833f064e008c047807900e233ac3df853d0c76006c00f805709a600bc24083c50119007e1f280a480370e4c01b83fd064a0df40174011883e006c0088079006e06a43df8027003d006e20f80eb06a20d4c6f78d670892049c1f381ab01d60cfc01b83fd15e2365c020806f1b7a) (ReplayFast.packedGroup 0 0x90006000403b8e150156357c0028d8f0072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29238 : (runProg 6 (evenMask 217) (s29238,get4 s29238 0) p29238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h57 h66 h67 h73 h74 h83 h85 h89 h98 h101 h114 h115 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have good : Claims4 f s29238 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3852,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1194,Z5253,Z1194,Z1194⟩,⟨(R (R Z2158 u10 10) u34 34),Z5841,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨Z2982,(R (R Z7425 u21 21) u85 85),Z2982,Z2982⟩⟩,⟨⟨(R u69 Z328 69),Z4701,(R u69 Z328 69),(R u69 Z328 69)⟩,⟨(R u96 Z1452 96),Z5434,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u37 Z2300 37),(R (R Z6121 u21 21) u85 85),(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨Z3181,(R (R Z7683 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R u74 Z594 74),Z4924,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1645 96),(R Z5571 u127 127),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2467 48),Z6584,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3427⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5083,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u37 Z1932 37),Z5720,(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨Z2770,(R (R Z6934 u21 21) u85 85),Z2770,Z2770⟩,Z3649⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3875,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u96 Z1238 96),Z5283,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2191,(R Z5867 u127 127),Z2191,Z2191⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7511 u21 21) u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z365,Z4757,Z365,Z365⟩,⟨Z1519,Z5464,Z1519,Z1519⟩,⟨(R Z2343 u101 101),Z6284,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3234,Z7780,Z3234,Z3234⟩⟩,⟨⟨(R u69 Z658 69),Z4995,(R u69 Z658 69),(R u69 Z658 69)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5600,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2485 112),Z6688,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3456⟩,⟨⟨(R u83 Z967 83),Z5132,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1996,Z5745,Z1996,Z1996⟩,⟨Z2807,Z7035,Z2807,Z2807⟩,Z3703⟩⟩,⟨⟨⟨Z247,Z3993,Z247,Z247⟩,⟨(R u74 Z1347 74),(R Z5312 u127 127),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2229,(R (R Z5981 u21 21) u85 85),Z2229,Z2229⟩,⟨Z3077,Z7566,Z3077,Z3077⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R Z4812 u127 127),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1558 96),Z5499,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2376 112),(R (R (R Z6451 u21 21) u85 85) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3324⟩,⟨⟨(R u74 Z715 74),Z5036,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1824,Z5632,Z1824,Z1824⟩,⟨Z2672,Z6741,Z2672,Z2672⟩,Z3536⟩,⟨⟨(R u83 Z1023 83),Z5161,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R u48 Z2039 48),Z5777,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2864,(R (R Z7117 u21 21) u85 85),Z2864,Z2864⟩,Z3761⟩⟩,⟨⟨⟨(R u69 Z283 69),Z4405,(R u69 Z283 69),(R u69 Z283 69)⟩,⟨(R u32 Z1414 32),Z5374,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2254 48),Z6040,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3130 u57 57),(R (R Z7667 u21 21) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z544,(R Z4902 u127 127),Z544,Z544⟩,⟨(R u96 Z1603 96),Z5540,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2409 48),(R (R Z6480 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3372⟩,⟨⟨Z749,Z5061,Z749,Z749⟩,⟨(R u98 Z1856 98),(R Z5671 u127 127),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2708 113),(R (R Z6823 u21 21) u85 85),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3578⟩,⟨⟨Z1141,Z5203,Z1141,Z1141⟩,⟨(R u112 Z2076 112),(R Z5816 u127 127),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2933 113),(R (R Z7295 u21 21) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3859,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1206 32),Z5259,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u74 Z2166 74),(R Z5849 u127 127),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2991,(R (R Z7430 u21 21) u85 85),Z2991,Z2991⟩⟩,⟨⟨Z336,Z4721,Z336,Z336⟩,⟨Z1466,Z5438,Z1466,Z1466⟩,⟨Z2311,Z6136,Z2311,Z2311⟩,⟨Z3190,(R (R Z7687 u21 21) u85 85),Z3190,Z3190⟩⟩,⟨⟨Z621,Z4931,Z621,Z621⟩,⟨(R u96 Z1649 96),Z5582,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),Z6636,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3434⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5093,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u98 Z1963 98),Z5727,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2780,Z6958,Z2780,Z2780⟩,Z3656⟩⟩,⟨⟨⟨Z186,Z3879,Z186,Z186⟩,⟨(R u96 Z1245 96),(R Z5291 u127 127),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2208,(R Z5872 u127 127),Z2208,Z2208⟩,⟨Z3035,(R Z7519 u89 89),Z3035,Z3035⟩⟩,⟨⟨Z378,(R Z4767 u127 127),Z378,Z378⟩,⟨(R u32 Z1523 32),Z5479,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2347 u101 101),(R (R Z6302 u21 21) u85 85),(R Z2347 u101 101),(R Z2347 u101 101)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z667 u73 73),Z5006,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1770,Z5608,Z1770,Z1770⟩,⟨(R u113 Z2515 113),Z6710,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3488⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5139,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z2010,Z5750,Z2010,Z2010⟩,⟨(R Z2813 u51 51),Z7062,(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3710⟩⟩,⟨⟨⟨Z262,Z4041,Z262,Z262⟩,⟨(R u74 Z1353 74),Z5330,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2233,Z5994,Z2233,Z2233⟩,⟨Z3099,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3099,Z3099⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4850,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1570,Z5506,Z1570,Z1570⟩,⟨(R u112 Z2386 112),(R (R Z6460 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3328⟩,⟨⟨Z736,Z5042,Z736,Z736⟩,⟨Z1828,Z5638,Z1828,Z1828⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z6767 u21 21) u85 85),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3553⟩,⟨⟨Z1041,(R Z5171 u127 127),Z1041,Z1041⟩,⟨(R u48 Z2047 48),(R Z5788 u127 127),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2869,(R Z7126 u89 89),Z2869,Z2869⟩,Z3765⟩⟩,⟨⟨⟨Z293,Z4497,Z293,Z293⟩,⟨(R u32 Z1424 32),(R Z5389 u127 127),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2261 48),(R (R Z6054 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3153 u127 127),(R (R Z7671 u21 21) u85 85),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4906,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1627 32),Z5548,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2429 112),(R (R Z6486 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3380⟩,⟨⟨Z767,Z5065,Z767,Z767⟩,⟨(R u98 Z1860 98),(R Z5686 u127 127),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2748,(R (R Z6827 u21 21) u85 85),Z2748,Z2748⟩,Z3613⟩,⟨⟨(R Z1145 u85 85),Z5220,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5824,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2958,(R (R Z7336 u21 21) u85 85),Z2958,Z2958⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨Z156,Z3863,Z156,Z156⟩,⟨(R u32 Z1216 32),Z5263,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u98 (R u74 Z2171 74) 98),(R Z5856 u127 127),(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,⟨(R Z2997 u114 114),(R (R (R Z7501 u21 21) u85 85) u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z346,Z4736,Z346,Z346⟩,⟨Z1502,Z5446,Z1502,Z1502⟩,⟨(R u37 Z2315 37),Z6156,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3207,(R Z7703 u89 89),Z3207,Z3207⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4957,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1653 96),(R Z5586 u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2477 112),Z6656,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3443⟩,⟨⟨(R Z906 u50 50),(R Z5101 u127 127),(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R Z1974 u101 101),Z5732,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨(R Z2785 u114 114),(R (R Z6976 u21 21) u85 85),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3666⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3883,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5298,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2214,Z5942,Z2214,Z2214⟩,⟨(R (R Z3050 u115 115) u127 127),Z7546,(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨Z401,Z4775,Z401,Z401⟩,⟨(R u32 Z1533 32),Z5483,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),Z6340,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z692 u10 10),Z5015,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5617,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2646,Z6725,Z2646,Z2646⟩,Z3495⟩,⟨⟨(R Z1014 u19 19),Z5144,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨Z2023,Z5758,Z2023,Z2023⟩,⟨Z2829,(R (R (R Z7107 u21 21) u85 85) u89 89),Z2829,Z2829⟩,Z3716⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4197,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z1381 u19 19),Z5337,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2237,Z6008,Z2237,Z2237⟩,⟨Z3104,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3104,Z3104⟩⟩,⟨⟨Z519,Z4868,Z519,Z519⟩,⟨(R u32 Z1576 32),Z5514,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2390 112),(R (R Z6468 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3337⟩,⟨⟨Z740,(R Z5050 u127 127),Z740,Z740⟩,⟨(R u98 Z1845 98),Z5645,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2680 u114 114),(R (R Z6781 u21 21) u85 85),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3560⟩,⟨⟨(R Z1119 u21 21),Z5183,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u112 Z2061 112),Z5796,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2888,Z7143,Z2888,Z2888⟩,Z3773⟩⟩,⟨⟨⟨Z309,Z4605,Z309,Z309⟩,⟨(R u32 Z1431 32),(R Z5396 u127 127),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2275 112),Z6076,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3157 u127 127),(R (R Z7675 u21 21) u85 85),(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4912,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1632 32),Z5562,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2436 112),(R (R Z6491 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3392⟩,⟨⟨Z774,Z5069,Z774,Z774⟩,⟨(R u37 Z1885 37),(R Z5697 u127 127),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2755 u50 50),Z6879,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3617⟩,⟨⟨(R (R Z1170 u19 19) u21 21),Z5230,(R (R Z1170 u19 19) u21 21),(R (R Z1170 u19 19) u21 21)⟩,⟨Z2115,Z5830,Z2115,Z2115⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7341 u21 21) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨Z161,Z3870,Z161,Z161⟩,⟨(R u96 Z1229 96),(R Z5267 u127 127),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u98 Z2179 98),Z5863,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3006,(R (R Z7507 u21 21) u85 85),Z3006,Z3006⟩⟩,⟨⟨Z356,Z4745,Z356,Z356⟩,⟨(R Z1515 u89 89),Z5457,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2334,(R (R Z6246 u21 21) u85 85),Z2334,Z2334⟩,⟨Z3226,(R Z7726 u89 89),Z3226,Z3226⟩⟩,⟨⟨(R u69 Z646 69),Z4979,(R u69 Z646 69),(R u69 Z646 69)⟩,⟨(R u96 Z1657 96),Z5596,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2481 112),Z6676,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3451⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5118,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u37 Z1989 37),Z5741,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z2791,(R (R Z6980 u21 21) u85 85),Z2791,Z2791⟩,Z3675⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z3973,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨Z1316,Z5305,Z1316,Z1316⟩,⟨Z2223,Z5956,Z2223,Z2223⟩,⟨Z3055,Z7560,Z3055,Z3055⟩⟩,⟨⟨(R u74 Z497 74),Z4802,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1547 96),Z5489,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2362 48),Z6380,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3319⟩,⟨⟨(R u74 Z702 74),Z5029,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5627,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6732,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3514⟩,⟨⟨(R u83 Z1018 83),Z5152,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z2028,Z5765,Z2028,Z2028⟩,⟨(R (R Z2838 u115 115) u127 127),(R (R Z7113 u21 21) u85 85),(R (R Z2838 u115 115) u127 127),(R (R Z2838 u115 115) u127 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4353,(R u69 Z276 69),(R u69 Z276 69)⟩,⟨(R u83 Z1403 83),Z5368,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u48 Z2243 48),Z6020,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3109,(R (R Z7656 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4878,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1581 32),Z5519,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2405 48),(R (R Z6473 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3352⟩,⟨⟨Z744,Z5057,Z744,Z744⟩,⟨Z1850,Z5658,Z1850,Z1850⟩,⟨(R u49 (R u37 Z2687 37) 49),Z6805,(R u49 (R u37 Z2687 37) 49),(R u49 (R u37 Z2687 37) 49)⟩,Z3569⟩,⟨⟨Z1137,(R Z5189 u127 127),Z1137,Z1137⟩,⟨(R u112 Z2070 112),Z5809,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2921 113),Z7157,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3795⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R Z4645 u127 127),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1445 96),(R Z5417 u127 127),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2285 112),Z6092,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3175,(R (R Z7679 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨(R Z588 u10 10),Z4918,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1638 32),Z5566,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2461 48),(R Z6512 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3397⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5073,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u37 (R (R Z1896 u5 5) u33 33) 37),(R Z5706 u127 127),(R u37 (R (R Z1896 u5 5) u33 33) 37),(R u37 (R (R Z1896 u5 5) u33 33) 37)⟩,⟨Z2763,Z6899,Z2763,Z2763⟩,Z3642⟩,⟨⟨(R u83 Z1181 83),Z5241,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z5834 u127 127),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2973,(R (R Z7399 u21 21) u85 85),Z2973,Z2973⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z3854,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,⟨(R Z1198 u85 85),Z5256,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2159 u10 10),(R Z5842 u127 127),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2984,(R (R Z7427 u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨(R u69 Z329 69),Z4709,(R u69 Z329 69),(R u69 Z329 69)⟩,⟨(R u96 Z1456 96),Z5435,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2302,(R (R Z6122 u21 21) u85 85),Z2302,Z2302⟩,⟨Z3182,(R (R Z7684 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨(R u74 Z595 74),Z4926,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1646 96),Z5575,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2468 48),Z6589,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3430⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5087 u127 127),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u37 Z1934 37),Z5721,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z2774,(R (R Z6947 u21 21) u85 85),Z2774,Z2774⟩,Z3651⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3876,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨(R u96 Z1241 96),(R Z5284 u127 127),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2203,(R Z5868 u127 127),Z2203,Z2203⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7515 u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z366,Z4760,Z366,Z366⟩,⟨(R u32 Z1520 32),Z5471,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2344,Z6288,Z2344,Z2344⟩,⟨Z3235,Z7783,Z3235,Z3235⟩⟩,⟨⟨(R u69 Z659 69),Z4997,(R u69 Z659 69),(R u69 Z659 69)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5602,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2487 112),Z6698,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3460⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5133,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1997,(R Z5746 u127 127),Z1997,Z1997⟩,⟨(R Z2808 u51 51),Z7036,(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3704⟩⟩,⟨⟨⟨Z258,Z4009,Z258,Z258⟩,⟨Z1348,Z5318,Z1348,Z1348⟩,⟨Z2230,(R (R Z5982 u21 21) u85 85),Z2230,Z2230⟩,⟨Z3078,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3078,Z3078⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4833,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1559 96),Z5501,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2377 112),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3325⟩,⟨⟨Z721,Z5037,Z721,Z721⟩,⟨Z1825,Z5633,Z1825,Z1825⟩,⟨Z2673,Z6742,Z2673,Z2673⟩,Z3540⟩,⟨⟨(R u83 Z1024 83),Z5163,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R u48 Z2041 48),Z5781,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2865,(R Z7119 u89 89),Z2865,Z2865⟩,Z3762⟩⟩,⟨⟨⟨Z287,Z4409,Z287,Z287⟩,⟨(R u32 Z1418 32),(R Z5381 u127 127),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2255 48),Z6044,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3131 u57 57),(R (R Z7668 u21 21) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z545,(R Z4903 u127 127),Z545,Z545⟩,⟨(R u96 Z1604 96),(R Z5541 u127 127),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2410 48),(R (R Z6481 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3373⟩,⟨⟨Z762,Z5062,Z762,Z762⟩,⟨(R u98 Z1857 98),(R Z5679 u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2712 113),(R (R Z6824 u21 21) u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3579⟩,⟨⟨(R Z1142 u85 85),Z5211,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2083,Z5817,Z2083,Z2083⟩,⟨(R u113 Z2936 113),(R (R Z7308 u21 21) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨(R u32 Z1209 32),Z5260,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u98 Z2167 98),(R Z5852 u127 127),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z2993 u114 114),(R (R Z7431 u21 21) u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u69 Z340 69),(R Z4725 u127 127),(R u69 Z340 69),(R u69 Z340 69)⟩,⟨Z1476,Z5441,Z1476,Z1476⟩,⟨(R u37 Z2312 37),Z6146,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3193,(R Z7699 u89 89),Z3193,Z3193⟩⟩,⟨⟨Z622,Z4932,Z622,Z622⟩,⟨(R u96 Z1650 96),(R Z5583 u127 127),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),Z6644,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3436⟩,⟨⟨Z883,Z5094,Z883,Z883⟩,⟨(R u98 Z1967 98),Z5728,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R Z2781 u114 114),(R (R (R Z6971 u21 21) u85 85) u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3658⟩⟩,⟨⟨⟨Z187,Z3880,Z187,Z187⟩,⟨(R u96 Z1247 96),Z5292,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2209,Z5879,Z2209,Z2209⟩,⟨Z3041,(R Z7520 u89 89),Z3041,Z3041⟩⟩,⟨⟨Z379,Z4769,Z379,Z379⟩,⟨(R u32 Z1530 32),(R Z5480 u127 127),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2349 48),(R (R Z6304 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z671,Z5007,Z671,Z671⟩,⟨(R (R Z1786 u33 33) u51 51),Z5611,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z6713,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,Z3489⟩,⟨⟨Z989,Z5140,Z989,Z989⟩,⟨Z2020,(R Z5751 u127 127),Z2020,Z2020⟩,⟨Z2816,Z7064,Z2816,Z2816⟩,Z3712⟩⟩,⟨⟨⟨Z263,(R Z4045 u127 127),Z263,Z263⟩,⟨(R Z1355 u89 89),Z5332,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2234,Z6002,Z2234,Z2234⟩,⟨Z3100,(R (R (R Z7639 u21 21) u85 85) u89 89),Z3100,Z3100⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4851,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1573 32),(R Z5507 u127 127),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2387 112),(R (R Z6465 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3331⟩,⟨⟨Z737,Z5045,Z737,Z737⟩,⟨(R Z1839 u34 34),Z5641,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R (R Z2677 u114 114) u115 115),Z6770,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3555⟩,⟨⟨Z1095,Z5172,Z1095,Z1095⟩,⟨(R u48 Z2048 48),Z5792,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2870,Z7138,Z2870,Z2870⟩,Z3767⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4557,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1425 32),Z5392,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2269 112),(R (R Z6056 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3154 u127 127),(R (R Z7672 u21 21) u85 85),(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4908,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1628 32),(R Z5558 u127 127),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2431 112),(R (R Z6487 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3382⟩,⟨⟨Z771,Z5066,Z771,Z771⟩,⟨Z1869,Z5687,Z1869,Z1869⟩,⟨Z2749,(R (R Z6828 u21 21) u85 85),Z2749,Z2749⟩,Z3614⟩,⟨⟨(R Z1146 u85 85),Z5224,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5826,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2959,(R (R Z7337 u21 21) u85 85),Z2959,Z2959⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨Z158,Z3864,Z158,Z158⟩,⟨(R u32 Z1218 32),Z5264,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u74 Z2172 74),(R Z5859 u127 127),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z2998 u114 114),(R (R Z7503 u21 21) u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z351 u67 67),Z4738,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1508,(R Z5453 u127 127),Z1508,Z1508⟩,⟨Z2318,Z6160,Z2318,Z2318⟩,⟨Z3208,(R Z7704 u89 89),Z3208,Z3208⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4964,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1654 96),Z5588,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2478 112),Z6664,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3445⟩,⟨⟨(R Z907 u50 50),Z5104,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1977,Z5733,Z1977,Z1977⟩,⟨(R Z2786 u114 114),(R (R Z6977 u21 21) u85 85),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3884,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5301,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2217,Z5943,Z2217,Z2217⟩,⟨(R (R Z3051 u115 115) u127 127),Z7547,(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨Z403,Z4778,Z403,Z403⟩,⟨(R u32 Z1534 32),Z5484,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2359 48),(R (R Z6353 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z694 u10 10),Z5019,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5620,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2647,Z6728,Z2647,Z2647⟩,Z3496⟩,⟨⟨Z1015,Z5145,Z1015,Z1015⟩,⟨(R Z2024 u101 101),Z5759,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R (R Z2834 u115 115) u127 127),(R (R Z7109 u21 21) u85 85),(R (R Z2834 u115 115) u127 127),(R (R Z2834 u115 115) u127 127)⟩,Z3719⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4221,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z1382 u19 19),(R Z5362 u127 127),(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨Z2238,Z6012,Z2238,Z2238⟩,⟨Z3105,(R (R Z7653 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z522,Z4870,Z522,Z522⟩,⟨(R u32 Z1578 32),Z5515,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2402 48),(R (R Z6469 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3339⟩,⟨⟨Z741,(R Z5053 u127 127),Z741,Z741⟩,⟨(R u98 Z1846 98),(R Z5646 u127 127),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2681,(R (R Z6794 u21 21) u85 85),Z2681,Z2681⟩,Z3561⟩,⟨⟨Z1121,Z5184,Z1121,Z1121⟩,⟨(R u112 Z2064 112),Z5797,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2890,Z7152,Z2890,Z2890⟩,Z3774⟩⟩,⟨⟨⟨Z310,Z4633,Z310,Z310⟩,⟨(R u32 Z1432 32),Z5410,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2279 112),Z6078,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3158,(R (R Z7676 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z565,Z4915,Z565,Z565⟩,⟨(R u32 Z1633 32),Z5563,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2456 48),(R (R Z6492 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3393⟩,⟨⟨Z775,Z5070,Z775,Z775⟩,⟨(R u37 (R Z1892 u33 33) 37),Z5700,(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨(R Z2757 u50 50),Z6887,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3618⟩,⟨⟨(R Z1173 u19 19),Z5233,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z2121,(R Z5831 u127 127),Z2121,Z2121⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7342 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),Z3871,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u96 Z1232 96),Z5272,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u98 (R u74 Z2180 74) 98),Z5864,(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,⟨Z3009,(R (R Z7508 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨Z357,Z4746,Z357,Z357⟩,⟨(R Z1516 u85 85),Z5458,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2337,(R (R Z6248 u21 21) u85 85),Z2337,Z2337⟩,⟨Z3228,(R Z7728 u89 89),Z3228,Z3228⟩⟩,⟨⟨Z648,Z4985,Z648,Z648⟩,⟨(R u96 Z1658 96),(R Z5597 u127 127),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2482 112),Z6680,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3452⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5119,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u37 Z1990 37),(R Z5742 u127 127),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2795,(R (R Z6981 u21 21) u85 85),Z2795,Z2795⟩,Z3680⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z3981,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨Z1325,(R Z5306 u127 127),Z1325,Z1325⟩,⟨Z2226,Z5958,Z2226,Z2226⟩,⟨Z3066,Z7562,Z3066,Z3066⟩⟩,⟨⟨(R u74 Z498 74),Z4805,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1548 96),Z5492,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2363 48),Z6390,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3321⟩,⟨⟨(R u74 Z703 74),Z5030,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5628,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6734,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3515⟩,⟨⟨(R u83 Z1019 83),Z5157,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R u48 Z2032 48),(R Z5767 u127 127),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2839 u115 115) u127 127),(R (R Z7114 u21 21) u85 85),(R (R Z2839 u115 115) u127 127),(R (R Z2839 u115 115) u127 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4361,(R u69 Z277 69),(R u69 Z277 69)⟩,⟨(R u83 Z1404 83),Z5371,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u48 Z2248 48),Z6022,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3115,(R (R Z7657 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨(R Z535 u9 9),Z4883,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1582 32),(R Z5520 u127 127),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2406 48),(R (R Z6474 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3353⟩,⟨⟨Z746,Z5058,Z746,Z746⟩,⟨Z1851,Z5661,Z1851,Z1851⟩,⟨(R u49 Z2692 49),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3572⟩,⟨⟨Z1138,(R Z5191 u127 127),Z1138,Z1138⟩,⟨(R u112 Z2071 112),(R Z5810 u127 127),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2924 113),Z7159,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3797⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z4669 u127 127),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1446 96),Z5420,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2286 112),Z6098,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3176,(R (R Z7680 u21 21) u85 85),Z3176,Z3176⟩⟩,⟨⟨Z590,Z4919,Z590,Z590⟩,⟨(R u32 Z1642 32),Z5567,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2462 48),Z6574,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3399⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5077,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u37 (R (R Z1897 u5 5) u33 33) 37),(R Z5707 u127 127),(R u37 (R (R Z1897 u5 5) u33 33) 37),(R u37 (R (R Z1897 u5 5) u33 33) 37)⟩,⟨Z2764,Z6900,Z2764,Z2764⟩,Z3644⟩,⟨⟨(R u83 Z1191 83),Z5242,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z5836 u127 127),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2975,Z7404,Z2975,Z2975⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3855,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1201,(R Z5257 u127 127),Z1201,Z1201⟩,⟨(R (R Z2162 u10 10) u34 34),Z5845,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z2985,(R (R Z7428 u21 21) u85 85),Z2985,Z2985⟩⟩,⟨⟨(R u69 Z330 69),Z4713,(R u69 Z330 69),(R u69 Z330 69)⟩,⟨(R u96 Z1457 96),Z5436,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2305,(R (R Z6123 u21 21) u85 85),Z2305,Z2305⟩,⟨Z3184,(R (R Z7685 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z616,Z4927,Z616,Z616⟩,⟨(R u96 Z1647 96),Z5579,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2471 48),Z6592,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3432⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5089,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1950 u34 34),Z5723,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2775,Z6952,Z2775,Z2775⟩,Z3653⟩⟩,⟨⟨⟨Z184,Z3877,Z184,Z184⟩,⟨(R u96 Z1242 96),Z5287,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2204,(R Z5870 u127 127),Z2204,Z2204⟩,⟨Z3028,(R Z7516 u89 89),Z3028,Z3028⟩⟩,⟨⟨Z372,Z4762,Z372,Z372⟩,⟨(R u32 Z1521 32),Z5473,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2345 u101 101),Z6290,(R Z2345 u101 101),(R Z2345 u101 101)⟩,Z3236⟩,⟨⟨Z660,Z5000,Z660,Z660⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5603,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u49 Z2501 49),Z6704,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3462⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R Z5137 u127 127),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z2002,Z5748,Z2002,Z2002⟩,⟨(R Z2809 u51 51),(R (R Z7056 u21 21) u85 85),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3706⟩⟩,⟨⟨⟨Z259,Z4017,Z259,Z259⟩,⟨(R u74 Z1350 74),Z5319,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2231,(R (R Z5984 u21 21) u85 85),Z2231,Z2231⟩,⟨Z3080,(R (R (R Z7636 u21 21) u85 85) u89 89),Z3080,Z3080⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4843,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1560 96),(R Z5502 u127 127),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2378 112),(R (R Z6457 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3326⟩,⟨⟨Z724,Z5040,Z724,Z724⟩,⟨Z1826,Z5636,Z1826,Z1826⟩,⟨Z2674,Z6746,Z2674,Z2674⟩,Z3542⟩,⟨⟨(R u83 Z1025 83),(R Z5164 u127 127),(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨(R u48 Z2044 48),(R Z5782 u127 127),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2866,(R Z7122 u89 89),Z2866,Z2866⟩,Z3763⟩⟩,⟨⟨⟨Z288,Z4413,Z288,Z288⟩,⟨(R u32 Z1419 32),Z5382,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2259 48),Z6046,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3151,(R (R Z7669 u21 21) u85 85),Z3151,Z3151⟩⟩,⟨⟨Z548,Z4904,Z548,Z548⟩,⟨(R u96 Z1606 96),Z5543,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2411 48),(R (R Z6484 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3375⟩,⟨⟨Z763,Z5063,Z763,Z763⟩,⟨(R u98 Z1858 98),Z5680,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2718 113),(R (R Z6825 u21 21) u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3589⟩,⟨⟨(R Z1143 u85 85),Z5213,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2084,Z5819,Z2084,Z2084⟩,⟨(R Z2942 u89 89),(R (R (R Z7332 u21 21) u85 85) u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨Z152,Z3861,Z152,Z152⟩,⟨(R u32 Z1212 32),Z5261,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u74 Z2169 74),Z5853,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z2994 u114 114),(R (R Z7432 u21 21) u85 85),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u69 Z341 69),Z4733,(R u69 Z341 69),(R u69 Z341 69)⟩,⟨Z1485,(R Z5442 u127 127),Z1485,Z1485⟩,⟨(R u37 Z2313 37),Z6148,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3205,(R Z7700 u89 89),Z3205,Z3205⟩⟩,⟨⟨Z628,Z4935,Z628,Z628⟩,⟨(R u96 Z1651 96),Z5584,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2475 112),Z6648,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3437⟩,⟨⟨Z894,Z5097,Z894,Z894⟩,⟨(R u98 Z1968 98),Z5730,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2782 u114 114),(R (R Z6973 u21 21) u85 85),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3881,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1255,Z5293,Z1255,Z1255⟩,⟨Z2210,(R (R Z5906 u21 21) u85 85),Z2210,Z2210⟩,⟨(R (R Z3046 u115 115) u127 127),(R Z7521 u89 89),(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩⟩,⟨⟨Z380,Z4773,Z380,Z380⟩,⟨(R u32 Z1531 32),Z5481,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2350 48),Z6328,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z679,Z5010,Z679,Z679⟩,⟨(R (R Z1787 u3 3) u33 33),Z5615,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2628,(R (R Z6719 u21 21) u85 85),Z2628,Z2628⟩,Z3491⟩,⟨⟨Z1005,Z5141,Z1005,Z1005⟩,⟨Z2021,(R Z5752 u127 127),Z2021,Z2021⟩,⟨Z2817,(R (R Z7070 u21 21) u85 85),Z2817,Z2817⟩,Z3713⟩⟩,⟨⟨⟨Z264,Z4173,Z264,Z264⟩,⟨Z1360,Z5335,Z1360,Z1360⟩,⟨Z2235,Z6004,Z2235,Z2235⟩,⟨Z3101,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3101,Z3101⟩⟩,⟨⟨Z512,Z4854,Z512,Z512⟩,⟨(R u32 Z1574 32),(R Z5508 u127 127),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2388 112),(R (R Z6466 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3333⟩,⟨⟨Z738,(R Z5046 u127 127),Z738,Z738⟩,⟨Z1843,(R Z5642 u127 127),Z1843,Z1843⟩,⟨(R (R Z2678 u114 114) u115 115),Z6773,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3557⟩,⟨⟨Z1114,Z5173,Z1114,Z1114⟩,⟨(R u48 Z2050 48),Z5794,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2879,Z7139,Z2879,Z2879⟩,Z3769⟩⟩,⟨⟨⟨Z300,Z4573,Z300,Z300⟩,⟨(R u32 Z1426 32),Z5393,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2273 112),Z6066,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3155 u127 127),(R (R Z7673 u21 21) u85 85),(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4909,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1629 32),Z5560,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),(R (R Z6488 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3384⟩,⟨⟨Z772,Z5067,Z772,Z772⟩,⟨(R u37 Z1873 37),(R Z5692 u127 127),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2750,(R Z6835 u89 89),Z2750,Z2750⟩,Z3615⟩,⟨⟨Z1147,Z5227,Z1147,Z1147⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z5827 u127 127),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2962,(R (R Z7339 u21 21) u85 85),Z2962,Z2962⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨Z159,Z3866,Z159,Z159⟩,⟨(R u32 Z1219 32),Z5265,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u98 (R u74 Z2177 74) 98),(R Z5861 u127 127),(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨Z2999,(R (R Z7505 u21 21) u85 85),Z2999,Z2999⟩⟩,⟨⟨Z353,Z4739,Z353,Z353⟩,⟨(R (R Z1513 u85 85) u89 89),Z5455,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2327,Z6164,Z2327,Z2327⟩,⟨Z3210,(R Z7717 u89 89),Z3210,Z3210⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4973,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1655 96),Z5590,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2479 112),Z6670,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3446⟩,⟨⟨(R Z908 u50 50),Z5110,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u37 Z1978 37),Z5736,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨Z2787,(R (R Z6978 u21 21) u85 85),Z2787,Z2787⟩,Z3670⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3885,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1307,Z5303,Z1307,Z1307⟩,⟨Z2218,Z5951,Z2218,Z2218⟩,⟨Z3052,Z7551,Z3052,Z3052⟩⟩,⟨⟨Z404,Z4779,Z404,Z404⟩,⟨(R u32 Z1535 32),(R Z5487 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2360 48),(R (R Z6354 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z695,(R Z5020 u127 127),Z695,Z695⟩,⟨Z1796,(R Z5624 u127 127),Z1796,Z1796⟩,⟨Z2648,Z6729,Z2648,Z2648⟩,Z3510⟩,⟨⟨(R u83 Z1016 83),Z5146,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R Z2025 u101 101),(R Z5760 u127 127),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R (R Z2835 u115 115) u127 127),(R (R Z7111 u21 21) u85 85),(R (R Z2835 u115 115) u127 127),(R (R Z2835 u115 115) u127 127)⟩,Z3733⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4237,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R Z1385 u19 19),Z5364,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2240,Z6014,Z2240,Z2240⟩,⟨Z3107,(R (R Z7654 u21 21) u85 85),Z3107,Z3107⟩⟩,⟨⟨Z531,Z4871,Z531,Z531⟩,⟨(R u32 Z1579 32),Z5516,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2403 48),(R (R Z6470 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3341⟩,⟨⟨Z742,(R Z5055 u127 127),Z742,Z742⟩,⟨(R u98 Z1847 98),(R Z5649 u127 127),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u49 Z2682 49),Z6799,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3564⟩,⟨⟨Z1133,Z5185,Z1133,Z1133⟩,⟨(R u112 Z2065 112),(R Z5801 u127 127),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2891,Z7154,Z2891,Z2891⟩,Z3793⟩⟩,⟨⟨⟨Z320,Z4637,Z320,Z320⟩,⟨(R u96 Z1440 96),(R Z5411 u127 127),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2280 112),Z6080,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3163,(R (R Z7677 u21 21) u85 85),Z3163,Z3163⟩⟩,⟨⟨(R Z586 u10 10),Z4916,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u32 Z1634 32),Z5564,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2457 48),(R Z6498 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3394⟩,⟨⟨Z777,Z5071,Z777,Z777⟩,⟨(R u37 (R (R Z1893 u5 5) u33 33) 37),(R Z5701 u127 127),(R u37 (R (R Z1893 u5 5) u33 33) 37),(R u37 (R (R Z1893 u5 5) u33 33) 37)⟩,⟨(R Z2759 u50 50),(R (R Z6889 u21 21) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3619⟩,⟨⟨(R (R Z1174 u19 19) u21 21),Z5235,(R (R Z1174 u19 19) u21 21),(R (R Z1174 u19 19) u21 21)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5832,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7367,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R Z163 u3 3),Z3873,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u96 Z1235 96),Z5280,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u98 (R u74 Z2182 74) 98),(R Z5865 u127 127),(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,⟨Z3018,(R (R Z7509 u21 21) u85 85),Z3018,Z3018⟩⟩,⟨⟨Z359,Z4751,Z359,Z359⟩,⟨(R (R Z1517 u85 85) u89 89),Z5459,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2340,Z6272,Z2340,Z2340⟩,⟨Z3232,(R Z7729 u89 89),Z3232,Z3232⟩⟩,⟨⟨(R u69 Z652 69),Z4989,(R u69 Z652 69),(R u69 Z652 69)⟩,⟨(R u98 Z1749 98),Z5598,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2483 112),Z6684,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3454⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5122,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u37 Z1993 37),Z5743,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨Z2796,Z7026,Z2796,Z2796⟩,Z3699⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z3985,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨(R Z1330 u10 10),(R Z5309 u127 127),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2227,Z5966,Z2227,Z2227⟩,⟨Z3067,Z7563,Z3067,Z3067⟩⟩,⟨⟨(R u74 Z501 74),Z4807,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1556 96),(R Z5493 u127 127),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2364 48),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3322⟩,⟨⟨(R u74 Z704 74),Z5034,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5630,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6736 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3528⟩,⟨⟨(R u83 Z1021 83),Z5158,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨(R u48 Z2035 48),Z5768,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2840,(R (R Z7115 u21 21) u85 85),Z2840,Z2840⟩,Z3759⟩⟩,⟨⟨⟨(R u69 Z281 69),Z4369,(R u69 Z281 69),(R u69 Z281 69)⟩,⟨(R u83 Z1406 83),(R Z5372 u127 127),(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u48 Z2249 48),Z6026,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3120,(R (R Z7658 u21 21) u85 85),Z3120,Z3120⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4892,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1599 96),Z5534,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2407 48),(R (R Z6476 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3355⟩,⟨⟨Z747,Z5059,Z747,Z747⟩,⟨Z1853,Z5665,Z1853,Z1853⟩,⟨(R u49 (R u37 Z2693 37) 49),(R (R Z6820 u21 21) u85 85),(R u49 (R u37 Z2693 37) 49),(R u49 (R u37 Z2693 37) 49)⟩,Z3574⟩,⟨⟨Z1139,(R Z5192 u127 127),Z1139,Z1139⟩,⟨(R u112 Z2073 112),(R Z5813 u127 127),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2927 113),Z7163,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3799⟩⟩,⟨⟨⟨(R Z325 u3 3),Z4677,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨(R u96 Z1450 96),Z5422,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2287 112),Z6100,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3179,(R (R Z7681 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨(R Z591 u10 10),(R Z4920 u127 127),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1643 96),Z5569,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2465 48),Z6580,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3424⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5079,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1924,Z5712,Z1924,Z1924⟩,⟨Z2768,(R (R Z6920 u21 21) u85 85),Z2768,Z2768⟩,Z3645⟩,⟨⟨(R u83 Z1192 83),Z5247,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2136,(R Z5837 u127 127),Z2136,Z2136⟩,⟨Z2976,Z7410,Z2976,Z2976⟩,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3856,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1203 32),Z5258,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u98 Z2164 98),(R Z5846 u127 127),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2988,(R (R Z7429 u21 21) u85 85),Z2988,Z2988⟩⟩,⟨⟨Z335,(R Z4717 u127 127),Z335,Z335⟩,⟨(R u96 Z1458 96),Z5437,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u37 Z2310 37),(R (R Z6124 u21 21) u85 85),(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3189,(R (R Z7686 u21 21) u85 85),Z3189,Z3189⟩⟩,⟨⟨Z618,Z4930,Z618,Z618⟩,⟨(R u96 Z1648 96),Z5581,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2472 112),Z6632,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3433⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5091,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u98 Z1962 98),(R Z5724 u127 127),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2776,Z6957,Z2776,Z2776⟩,Z3654⟩⟩,⟨⟨⟨Z185,Z3878,Z185,Z185⟩,⟨(R u96 Z1244 96),Z5288,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2205,(R Z5871 u127 127),Z2205,Z2205⟩,⟨Z3029,(R Z7518 u89 89),Z3029,Z3029⟩⟩,⟨⟨Z377,Z4763,Z377,Z377⟩,⟨(R u32 Z1522 32),Z5476,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2346 u101 101),(R (R Z6301 u21 21) u85 85),(R Z2346 u101 101),(R Z2346 u101 101)⟩,Z3264⟩,⟨⟨(R u69 Z664 69),(R Z5001 u127 127),(R u69 Z664 69),(R u69 Z664 69)⟩,⟨Z1765,Z5606,Z1765,Z1765⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6708,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3465⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5138,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z2009,(R Z5749 u127 127),Z2009,Z2009⟩,⟨(R Z2810 u51 51),Z7059,(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3708⟩⟩,⟨⟨⟨Z261,Z4033,Z261,Z261⟩,⟨Z1351,Z5322,Z1351,Z1351⟩,⟨Z2232,(R Z5986 u89 89),Z2232,Z2232⟩,⟨Z3081,(R (R (R Z7637 u21 21) u85 85) u89 89),Z3081,Z3081⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z4848 u127 127),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1561 96),(R Z5505 u127 127),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2385 112),(R (R Z6458 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3327⟩,⟨⟨Z735,(R Z5041 u127 127),Z735,Z735⟩,⟨Z1827,(R Z5637 u127 127),Z1827,Z1827⟩,⟨(R (R Z2675 u114 114) u115 115),Z6747,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3543⟩,⟨⟨Z1031,Z5167,Z1031,Z1031⟩,⟨(R u48 Z2045 48),(R Z5785 u127 127),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2867,(R Z7123 u89 89),Z2867,Z2867⟩,Z3764⟩⟩,⟨⟨⟨Z289,(R Z4417 u127 127),Z289,Z289⟩,⟨(R u32 Z1420 32),Z5385,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2260 48),(R (R Z6053 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3152 u127 127),(R (R Z7670 u21 21) u85 85),(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨Z557,Z4905,Z557,Z557⟩,⟨(R Z1624 u127 127),Z5547,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u112 Z2428 112),(R (R Z6485 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3378⟩,⟨⟨Z766,Z5064,Z766,Z766⟩,⟨(R u98 Z1859 98),Z5685,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2734,(R (R Z6826 u21 21) u85 85),Z2734,Z2734⟩,Z3591⟩,⟨⟨(R Z1144 u85 85),Z5217,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z5822 u127 127),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2946,(R (R Z7334 u21 21) u85 85),Z2946,Z2946⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨Z154,Z3862,Z154,Z154⟩,⟨(R u32 Z1215 32),Z5262,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u98 Z2170 98),Z5855,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z2996 u114 114),(R (R Z7433 u21 21) u85 85),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u69 Z342 69),Z4734,(R u69 Z342 69),(R u69 Z342 69)⟩,⟨(R Z1490 u21 21),Z5443,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2314,Z6152,Z2314,Z2314⟩,⟨Z3206,(R Z7702 u89 89),Z3206,Z3206⟩⟩,⟨⟨Z634,Z4937,Z634,Z634⟩,⟨(R u96 Z1652 96),(R Z5585 u127 127),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2476 112),Z6650,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3439⟩,⟨⟨(R Z905 u50 50),Z5100,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u98 Z1969 98),(R Z5731 u127 127),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R Z2783 u114 114),(R (R Z6975 u21 21) u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3882,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1278 u9 9) u57 57),(R Z5297 u127 127),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2211,Z5930,Z2211,Z2211⟩,⟨(R (R Z3047 u115 115) u127 127),Z7532,(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩⟩,⟨⟨Z400,Z4774,Z400,Z400⟩,⟨(R u32 Z1532 32),Z5482,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),Z6332,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z680,Z5014,Z680,Z680⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z5616 u127 127),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2645,(R Z6720 u89 89),Z2645,Z2645⟩,Z3493⟩,⟨⟨(R Z1010 u19 19),Z5143,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨Z2022,Z5757,Z2022,Z2022⟩,⟨Z2823,(R (R Z7083 u21 21) u85 85),Z2823,Z2823⟩,Z3715⟩⟩,⟨⟨⟨Z267,Z4181,Z267,Z267⟩,⟨Z1376,Z5336,Z1376,Z1376⟩,⟨Z2236,Z6006,Z2236,Z2236⟩,⟨Z3103,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3103,Z3103⟩⟩,⟨⟨Z518,Z4863,Z518,Z518⟩,⟨(R u32 Z1575 32),Z5513,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2389 112),(R (R Z6467 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3335⟩,⟨⟨Z739,Z5049,Z739,Z739⟩,⟨(R Z1844 u34 34),Z5644,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R Z2679 u115 115),Z6777,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3559⟩,⟨⟨(R Z1116 u21 21),Z5181,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u112 Z2058 112),(R Z5795 u127 127),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2887,Z7141,Z2887,Z2887⟩,Z3771⟩⟩,⟨⟨⟨Z308,Z4601,Z308,Z308⟩,⟨(R u32 Z1430 32),Z5394,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2274 112),Z6074,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3156,(R (R Z7674 u21 21) u85 85),Z3156,Z3156⟩⟩,⟨⟨(R Z563 u67 67),Z4910,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1630 32),Z5561,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2434 112),(R (R Z6489 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3385⟩,⟨⟨Z773,Z5068,Z773,Z773⟩,⟨(R u37 Z1879 37),Z5696,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2754,(R Z6838 u89 89),Z2754,Z2754⟩,Z3616⟩,⟨⟨Z1148,Z5228,Z1148,Z1148⟩,⟨Z2110,Z5828,Z2110,Z2110⟩,⟨Z2965,(R (R Z7340 u21 21) u85 85),Z2965,Z2965⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨Z160,Z3868,Z160,Z160⟩,⟨(R u32 Z1221 32),Z5266,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u74 Z2178 74),(R Z5862 u127 127),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3005,(R (R Z7506 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨Z354,Z4742,Z354,Z354⟩,⟨(R (R Z1514 u85 85) u89 89),Z5456,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2333,(R (R Z6245 u21 21) u85 85),Z2333,Z2333⟩,⟨Z3222,(R Z7723 u89 89),Z3222,Z3222⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4974,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1656 96),Z5592,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2480 112),Z6672,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3447⟩,⟨⟨Z920,Z5116,Z920,Z920⟩,⟨(R u37 Z1988 37),Z5738,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z2789,(R (R Z6979 u21 21) u85 85),Z2789,Z2789⟩,Z3672⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3886,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1309,Z5304,Z1309,Z1309⟩,⟨Z2219,Z5954,Z2219,Z2219⟩,⟨Z3054,Z7556,Z3054,Z3054⟩⟩,⟨⟨Z405,Z4794,Z405,Z405⟩,⟨(R u96 Z1546 96),Z5488,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2361 48),(R (R Z6356 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3317⟩,⟨⟨(R Z697 u10 10),(R Z5028 u127 127),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5626,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6730,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3512⟩,⟨⟨(R u83 Z1017 83),(R Z5147 u127 127),(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R Z2027 u101 101),Z5764,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R Z2836 u115 115),(R (R Z7112 u21 21) u85 85),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3735⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4281,(R u69 Z275 69),(R u69 Z275 69)⟩,⟨(R u83 Z1394 83),Z5365,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2242,Z6018,Z2242,Z2242⟩,⟨Z3108,(R (R Z7655 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z4875 u127 127),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1580 32),Z5518,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2404 48),(R (R Z6472 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3351⟩,⟨⟨Z743,(R Z5056 u127 127),Z743,Z743⟩,⟨(R u98 Z1848 98),(R Z5652 u127 127),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 Z2686 49),Z6804,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3566⟩,⟨⟨Z1134,(R Z5186 u127 127),Z1134,Z1134⟩,⟨(R u112 Z2067 112),Z5807,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2892,Z7155,Z2892,Z2892⟩,Z3794⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4641,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1444 96),(R Z5414 u127 127),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2281 112),Z6084,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3164,(R (R Z7678 u21 21) u85 85),Z3164,Z3164⟩⟩,⟨⟨(R Z587 u10 10),Z4917,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u32 Z1636 32),(R Z5565 u127 127),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2458 48),(R Z6508 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3395⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5072 u127 127),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u37 (R (R Z1894 u5 5) u33 33) 37),(R Z5704 u127 127),(R u37 (R (R Z1894 u5 5) u33 33) 37),(R u37 (R (R Z1894 u5 5) u33 33) 37)⟩,⟨Z2762,Z6895,Z2762,Z2762⟩,Z3620⟩,⟨⟨(R u83 Z1180 83),Z5236,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5833,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7369,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z3874,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1236 96),Z5281,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2189,Z5866,Z2189,Z2189⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7510 u21 21) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z360,Z4753,Z360,Z360⟩,⟨(R (R Z1518 u85 85) u89 89),Z5462,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R Z2342 u101 101),Z6276,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3233,(R Z7732 u89 89),Z3233,Z3233⟩⟩,⟨⟨(R u69 Z653 69),(R Z4990 u127 127),(R u69 Z653 69),(R u69 Z653 69)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5599,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2484 112),Z6686,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3455⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5127,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1995,Z5744,Z1995,Z1995⟩,⟨Z2797,Z7032,Z2797,Z2797⟩,Z3701⟩⟩,⟨⟨⟨(R (R (R u69 Z244 69) u85 85) u101 101),Z3989,(R (R (R u69 Z244 69) u85 85) u101 101),(R (R (R u69 Z244 69) u85 85) u101 101)⟩,⟨(R Z1333 u10 10),(R Z5311 u127 127),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2228,Z5974,Z2228,Z2228⟩,⟨Z3075,Z7565,Z3075,Z3075⟩⟩,⟨⟨(R u74 Z504 74),Z4811,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1557 96),Z5497,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2375 112),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3323⟩,⟨⟨(R u74 Z714 74),(R Z5035 u127 127),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1818,(R Z5631 u127 127),Z1818,Z1818⟩,⟨Z2671,(R Z6737 u89 89),Z2671,Z2671⟩,Z3531⟩,⟨⟨(R u83 Z1022 83),Z5160,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨(R u48 Z2038 48),(R Z5773 u127 127),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2841,(R (R Z7116 u21 21) u85 85),Z2841,Z2841⟩,Z3760⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4389,(R u69 Z282 69),(R u69 Z282 69)⟩,⟨(R Z1409 u89 89),Z5373,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2253 48),Z6030,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3121,(R (R Z7659 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z4900 u127 127),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1601 96),Z5537,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2408 48),(R (R Z6478 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3357⟩,⟨⟨Z748,Z5060,Z748,Z748⟩,⟨Z1854,Z5670,Z1854,Z1854⟩,⟨(R u49 (R u37 Z2698 37) 49),(R (R Z6822 u21 21) u85 85),(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,Z3575⟩,⟨⟨Z1140,Z5197,Z1140,Z1140⟩,⟨(R u112 Z2074 112),(R Z5815 u127 127),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2930 113),Z7168,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4693,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1451 96),Z5432,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2295,Z6108,Z2295,Z2295⟩,⟨Z3180,(R (R Z7682 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R u74 Z593 74),Z4922,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1644 96),Z5570,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2466 48),Z6582,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3425⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5080,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u37 Z1927 37),Z5717,(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨Z2769,Z6931,Z2769,Z2769⟩,Z3647⟩,⟨⟨(R u83 Z1193 83),Z5251,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2142,Z5838,Z2142,Z2142⟩,⟨Z2979,(R (R (R Z7423 u21 21) u85 85) u89 89),Z2979,Z2979⟩,Z3849⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29238 ok29238)
