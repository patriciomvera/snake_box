import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s35150 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3539313) (lf 286731) (lf 286731)) (node (lf 101716168319113) (lf 7600878309163263246382) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436416017) (lf 1157533966220705818) (lf 5436416017) (lf 5436416017)) (node (lf 9298276040563618513076) (lf 9224110705267177717774) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 112711552966797) (lf 8043618164838932889616) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987412517) (lf 9298140897932261146678) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973401685) (lf 1126015366369067090) (lf 5973401685) (lf 5973401685)) (node (lf 139105067032763) (lf 14093533234) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10330428900450345598984) (lf 9297933718055750565916) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8389107765) (lf 9372081028500401651824) (lf 8389107765) (lf 8389107765)) (node (lf 14967070935) (lf 9224119709167897591816) (lf 14967070935) (lf 14967070935)) (node (lf 3244303) (lf 891797393312727066) (lf 3244303) (lf 3244303))) (node (node (lf 999903581619609754) (lf 8043618172535514284062) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 47834058006599) (lf 945844441963970574) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108474212521) (lf 7305649320498383061004) (lf 128108474212521) (lf 128108474212521)) (node (lf 3408193) (lf 1126008766681628722) (lf 3408193) (lf 3408193)))) (node (node (node (lf 891803995215036551) (lf 3187075) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 1351112876781576204) (lf 9298086850338686091310) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 120410953392339) (lf 945846092506480676) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775538359) (lf 9002902898769591320590) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 9961448981879765196810) (lf 6198817661073102192664) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 65424633258023) (lf 9298113878533520130106) (lf 65424633258023) (lf 65424633258023)) (node (lf 9150562459341049888920) (lf 7748263089678137262088) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 16980549853) (lf 137454523727976) (lf 16980549853) (lf 16980549853))) (node (node (lf 50031738724379) (lf 8855274910680699322396) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341807) (lf 747686057956655112) (lf 4228341807) (lf 4228341807)) (node (lf 106390194915959185433296928) (lf 9076842994153359736840) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522841) (lf 9076897047244492931098) (lf 3522841) (lf 3522841))) (node (node (lf 29140078370853) (lf 9150566932148176764958) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575462789254) (lf 17248321572) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16980418765) (lf 1107962482066341900) (lf 16980418765) (lf 16980418765)) (node (lf 3293511) (lf 9076843028238220197958) (lf 3293511) (lf 3293511)))) (node (node (node (lf 110511187370117) (lf 900799095143424016) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879702671) (lf 8043618184630142189620) (lf 11879702671) (lf 11879702671)) (node (lf 6241820755) (lf 1044926383820439590) (lf 6241820755) (lf 6241820755)) (node (lf 9372063017957162926262) (lf 409622) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 9346855575561) (lf 9371765728147973521432) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639449) (lf 8855392028460266979400) (lf 3825639449) (lf 3825639449)) (node (lf 16846151899) (lf 84671522357256) (lf 16846151899) (lf 16846151899)) (node (lf 1056895) (lf 1044925280483049494) (lf 1056895) (lf 1056895))) (node (node (lf 837756402579759250) (lf 9372026939125384740892) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114325167) (lf 10805673996) (lf 17114325167) (lf 17114325167)) (node (lf 23757406242) (lf 9224011624975863758860) (lf 23757406242) (lf 23757406242)) (node (lf 3260709) (lf 7748524313849688014884) (lf 3260709) (lf 3260709))) (node (node (lf 10846928735012546469922) (lf 7896026211044618059816) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 972891882211819656) (lf 17248977012) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8523702319) (lf 9529638926) (lf 8523702319) (lf 8523702319)) (lf 3391835))) (node (node (node (lf 42332338626571) (lf 6715326490739862650896) (lf 42332338626571) (lf 42332338626571)) (node (lf 11879702697) (lf 9297996782744185028662) (lf 11879702697) (lf 11879702697)) (node (lf 65426781003799) (lf 141304022384690) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979499) (lf 91270471270436) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 7674566190327676371080) (lf 6862900449926877265948) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 34638576115739) (lf 9372081009808703979598) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832853205) (lf 6051225685288554807304) (lf 14832853205) (lf 14832853205)) (node (lf 3293443) (lf 1126015363751493654) (lf 3293443) (lf 3293443))) (node (node (lf 8117414157133615939724) (lf 8855220868584682405918) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548473) (lf 1157562552583929868) (lf 1548473) (lf 1548473)) (node (lf 15503777959) (lf 891789696731103244) (lf 15503777959) (lf 15503777959)) (node (lf 3457327) (lf 1098969576328544294) (lf 3457327) (lf 3457327))) (node (node (lf 22542605918217) (lf 9298086847040151207976) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832738445) (lf 115459526115350) (lf 14832738445) (lf 14832738445)) (node (lf 16577880275) (lf 1107963581577740302) (lf 16577880275) (lf 16577880275)) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 3342709) (lf 1204359) (lf 1204359)) (node (lf 8560081976655523119240) (lf 9150404811357684154414) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16174948559) (lf 1044919784603189274) (lf 16174948559) (lf 16174948559)) (node (lf 9298276040562678857908) (lf 8560036925811680657422) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 918828892453732493) (lf 7896107262643771342864) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 103366442524836) (lf 9372026953419035902006) (lf 103366442524836) (lf 103366442524836)) (node (lf 5973286937) (lf 1157562558757945448) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663513274) (lf 16778215474) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 119309428007049) (lf 6862999529118679597084) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685107381) (lf 10805583894) (lf 12685107381) (lf 12685107381)) (node (lf 14967038159) (lf 1098953083654127624) (lf 14967038159) (lf 14967038159)) (node (lf 3440913) (lf 1107970178647736346) (lf 3440913) (lf 3440913))) (node (node (lf 270367) (lf 9371783745845017919518) (lf 270367) (lf 270367)) (node (lf 179226167328839) (lf 1098966829294845966) (lf 179226167328839) (lf 179226167328839)) (node (lf 136904835670185) (lf 9224110704167666089996) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522881) (lf 1126015363751493682) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40134926016521) (lf 3375485) (lf 40134926016521) (lf 40134926016521)) (node (lf 12684992677) (lf 9150539919346505515054) (lf 12684992677) (lf 12684992677)) (node (lf 120410819158163) (lf 1098968479837356068) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905775440055) (lf 9002956941965119864846) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 113809185431687) (lf 7379409281792660979736) (lf 113809185431687) (lf 113809185431687)) (node (lf 135802102669479) (lf 8855419042361449857082) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626341195803) (lf 78074452492296) (lf 67626341195803) (lf 67626341195803)) (node (lf 8523833463) (lf 738675003700232214) (lf 8523833463) (lf 8523833463))) (node (node (lf 50031738707979) (lf 7527172387765978988572) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228309023) (lf 1157533965012746248) (lf 4228309023) (lf 4228309023)) (node (lf 2105567) (lf 9224479997138087886856) (lf 2105567) (lf 2105567)) (node (lf 3375389) (lf 7305658340891777351716) (lf 3375389) (lf 3375389))) (node (node (lf 1315079681447600162) (lf 7379472340983537303592) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 7047028807) (lf 1318962) (lf 7047028807) (lf 7047028807)) (node (lf 138554573095116) (lf 9002902897670079692812) (lf 138554573095116) (lf 138554573095116)) (node (lf 3391821) (lf 9003056058540317540434) (lf 3391821) (lf 3391821)))) (node (node (node (lf 6198790635083801870468) (lf 1135024762163740707) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 105015105872015) (lf 8043735278220454035508) (lf 105015105872015) (lf 105015105872015)) (node (lf 134705007206611) (lf 1157560355305472038) (lf 134705007206611) (lf 134705007206611)) (node (lf 113643749955258445950812216) (lf 16375513110) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 26939175837705) (lf 7822320290746845429784) (lf 26939175837705) (lf 26939175837705)) (node (lf 8120639513) (lf 9298239987019668127816) (lf 8120639513) (lf 8120639513)) (node (lf 138003407855771) (lf 115457848393736) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105599) (lf 91262820859926) (lf 2105599) (lf 2105599))) (node (node (lf 981886983952621714) (lf 7379454321087469649950) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 516145) (lf 738678858970333196) (lf 516145) (lf 516145)) (node (lf 16242229476) (lf 91268860657676) (lf 16242229476) (lf 16242229476)) (node (lf 3211559) (lf 9224263839749136498724) (lf 3211559) (lf 3211559))) (node (node (lf 100617059377319) (lf 7379535391378320605224) (lf 100617059377319) (lf 100617059377319)) (node (lf 1044953874766045320) (lf 17248993398) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1648386740366983214) (lf 9529868302) (lf 1648386740366983214) (lf 1648386740366983214)) (lf 3318163))) (node (node (node (lf 42333143965709) (lf 8043492064049366286352) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686289) (lf 9150485880549023481910) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415303) (lf 1157552660871446598) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732002875) (lf 127554355527716) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 14161240211) (lf 7895918118056491204636) (lf 14161240211) (lf 14161240211)) (node (lf 12685107355) (lf 9372081013107238862932) (lf 12685107355) (lf 12685107355)) (node (lf 14832804045) (lf 8559982879317617229832) (lf 14832804045) (lf 14832804045)) (node (lf 3416479) (lf 6125057707475405668378) (lf 3416479) (lf 3416479))) (node (node (lf 34636696870935) (lf 8043591150937750011934) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515697) (lf 88520215674894) (lf 1515697) (lf 1515697)) (node (lf 66528037642281) (lf 1125976880844029964) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309875) (lf 9076689888258703278118) (lf 3309875) (lf 3309875))) (node (node (lf 57727649128485) (lf 9150548923247225389096) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989263) (lf 141303619682326) (lf 6375989263) (lf 6375989263)) (node (lf 68727597867093) (lf 693632411296284686) (lf 68727597867093) (lf 68727597867093)) (lf 3309929)))) (node (node (node (node (lf 11074117765) (lf 3309943) (lf 11074117765) (lf 11074117765)) (node (lf 12550791341) (lf 7822320302841473335342) (lf 12550791341) (lf 12550791341)) (node (lf 14027432081) (lf 1157560354500165658) (lf 14027432081) (lf 14027432081)) (node (lf 66528440148023) (lf 891790796242960398) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 25839664226315) (lf 9372026932528314974224) (lf 25839664226315) (lf 25839664226315)) (node (lf 134153036538020) (lf 8043681238323460374586) (lf 134153036538020) (lf 134153036538020)) (node (lf 16711885015) (lf 1126035157578367094) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 135253218738246) (lf 2072701) (lf 2072701))) (node (node (lf 972878685320454280) (lf 7896026204447548293148) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685058221) (lf 725156514947497992) (lf 12685058221) (lf 12685058221)) (node (lf 17114587295) (lf 8560181037701221892104) (lf 17114587295) (lf 17114587295)) (node (lf 3211543) (lf 9076689881661633511450) (lf 3211543) (lf 3211543))) (node (node (lf 1319071) (lf 8043699237328807100446) (lf 1319071) (lf 1319071)) (node (lf 127008023060679) (lf 1125988427059118094) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150634525732254580904) (lf 8560036924712169029644) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227973) (lf 1108019656671526962) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1188989886728962057) (lf 3473789) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1548461) (lf 9150548926545760272430) (lf 1548461) (lf 1548461)) (node (lf 133605361344659) (lf 1125990077601628196) (lf 133605361344659) (lf 133605361344659)) (node (lf 140204310323415) (lf 9076842997451894620174) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 113811198697607) (lf 7379454317788934766616) (lf 113811198697607) (lf 113811198697607)) (node (lf 135252682408119) (lf 9150666026733141884986) (lf 135252682408119) (lf 135252682408119)) (node (lf 14832853203) (lf 6124958618387998687240) (lf 14832853203) (lf 14832853203)) (node (lf 8523800639) (lf 945840589646282774) (lf 8523800639) (lf 8523800639))) (node (node (lf 87421711769747) (lf 8043708243428550230044) (lf 87421711769747) (lf 87421711769747)) (node (lf 8523341855) (lf 1098953083653988360) (lf 8523341855) (lf 8523341855)) (node (lf 2105565) (lf 6051171644292049518604) (lf 2105565) (lf 2105565)) (node (lf 3490077) (lf 9076545771971115532324) (lf 3490077) (lf 3490077))) (node (node (lf 125905692598437) (lf 8043564134837543878696) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047028745) (lf 17248600134) (lf 7047028745) (lf 7047028745)) (node (lf 138553767592108) (lf 9002956940865608237068) (lf 138553767592108) (lf 138553767592108)) (node (lf 3227987) (lf 9076897090125446414440) (lf 3227987) (lf 3227987)))) (node (node (node (lf 7379454317793767399558) (lf 5756068777307456864272) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3288719377) (lf 9298239976024551850036) (lf 3288719377) (lf 3288719377)) (node (lf 134154915848402) (lf 141300532297778) (lf 134154915848402) (lf 134154915848402)) (node (lf 136905775554777) (lf 91269800181786) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 82209907356971112272592904) (lf 9371909843336049639448) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16711622839) (lf 8855401038958056620110) (lf 16711622839) (lf 16711622839)) (node (lf 6241869901) (lf 137448081276936) (lf 6241869901) (lf 6241869901)) (node (lf 3162371) (lf 134148203626518) (lf 3162371) (lf 3162371))) (node (node (lf 10478020867438799962124) (lf 8855193846986918133790) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 466993) (lf 88520081686540) (lf 466993) (lf 466993)) (node (lf 2007269) (lf 127552744914956) (lf 2007269) (lf 2007269)) (node (lf 3326247) (lf 9003056033251550101540) (lf 3326247) (lf 3326247))) (node (node (lf 819750800968704134) (lf 9150422822457658785832) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1786060) (lf 90170758299670) (lf 1786060) (lf 1786060)) (node (lf 7584161841) (lf 134149948997646) (lf 7584161841) (lf 7584161841)) (lf 3473761))) (node (node (node (lf 9887797121271134789642) (lf 9371702673355143708688) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 32439284441139) (lf 9150512902146787754038) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804653068487) (lf 1157560357452955718) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827243499579) (lf 11140481062) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 47832447000599) (lf 9297870667660967264284) (lf 47832447000599) (lf 47832447000599)) (node (lf 16845856923) (lf 9372026971011221946454) (lf 16845856923) (lf 16845856923)) (node (lf 16980353181) (lf 7305649318299359805448) (lf 16980353181) (lf 16980353181)) (node (lf 3547567) (lf 8560027925209495666714) (lf 3547567) (lf 3547567))) (node (node (lf 52231030431771) (lf 8043600158137004769310) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105521) (lf 1157509776159227918) (lf 2105521) (lf 2105521)) (node (lf 1621361844068098088) (lf 7305604284502109274124) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3359031) (lf 9224317884044176670758) (lf 3359031) (lf 3359031))) (node (node (lf 92919941079177) (lf 9372026945722454507560) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893165199) (lf 141304022384662) (lf 13893165199) (lf 13893165199)) (node (lf 1675407239156768820) (lf 9224065669270903930894) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3285391)))) (node (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (node (lf 1523884) (lf 7822347324439237607470) (lf 1523884) (lf 1523884)) (node (lf 1522266157846528083) (lf 1157516374705487908) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1684412239320891446) (lf 1107963581577969678) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 43433863553039) (lf 6862891440528599253016) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424767508503) (lf 7896134307331279798330) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564368537) (lf 6051162634893771505672) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025499227422780) (lf 135254024044626) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 32437673631771) (lf 7379535384781250838556) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091053) (lf 17248092168) (lf 16980091053) (lf 16980091053)) (node (lf 761945) (lf 8560235080896750436360) (lf 761945) (lf 761945)) (node (lf 3375385) (lf 9076743924857162055706) (lf 3375385) (lf 3375385))) (node (node (lf 303139) (lf 9371873817837565493278) (lf 303139) (lf 303139)) (node (lf 127007486173319) (lf 2105366) (lf 127007486173319) (lf 127007486173319)) (node (lf 16980517093) (lf 891789696731332620) (lf 16980517093) (lf 16980517093)) (node (lf 3162439) (lf 9002956972751445442630) (lf 3162439) (lf 3162439)))) (node (node (node (lf 84122371432581) (lf 3383707) (lf 84122371432581) (lf 84122371432581)) (node (lf 4228243495) (lf 9298276001523035996206) (lf 4228243495) (lf 4228243495)) (node (lf 1089990970819895442) (lf 891803996489564198) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9372063017957968363734) (lf 9224480000436622770190) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 927837190414786694) (lf 7896017195049270280216) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1515577) (lf 8855365006862502707272) (lf 1515577) (lf 1515577)) (node (lf 14832853147) (lf 9002650693891923230728) (lf 14832853147) (lf 14832853147)) (node (lf 9445881521099733975230) (lf 747687700647411734) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 102815008776339) (lf 8855419025868775440412) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325179) (lf 1107974028146950152) (lf 17114325179) (lf 17114325179)) (node (lf 1777825) (lf 7748272099076415275020) (lf 1777825) (lf 1777825)) (node (lf 3490079) (lf 1044925280483164196) (lf 3490079) (lf 3490079))) (node (node (lf 1026919682362613892) (lf 9371729708147047514152) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 119310502125705) (lf 17248878696) (lf 119310502125705) (lf 119310502125705)) (node (lf 8523751503) (lf 9076842996352382992396) (lf 8523751503) (lf 8523751503)) (lf 3391829))) (node (node (node (lf 1812062219) (lf 6715317483540607893520) (lf 1812062219) (lf 1812062219)) (node (lf 3288670225) (lf 7896044233139708969014) (lf 3288670225) (lf 3288670225)) (node (lf 48934106587159) (lf 141302814277682) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445854497302812229816) (lf 127553684439066) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 79724190736521) (lf 6346391615862070296604) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622825) (lf 9150666037728258162766) (lf 16711622825) (lf 16711622825)) (node (lf 6241820701) (lf 74770146312200) (lf 6241820701) (lf 6241820701)) (node (lf 3227907) (lf 1107994367903711254) (lf 3227907) (lf 3227907))) (node (node (lf 10478164998020239958028) (lf 6862972508620426952734) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564857) (lf 1157540562351046668) (lf 1564857) (lf 1564857)) (node (lf 15638257863) (lf 693631310174011404) (lf 15638257863) (lf 15638257863)) (node (lf 3440941) (lf 9224471005331995918372) (lf 3440941) (lf 3440941))) (node (node (lf 1035927981531652230) (lf 8855337967672552390696) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1495245659191222284) (lf 10804936726) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16577896691) (lf 738668406630432782) (lf 16577896691) (lf 16577896691)) (lf 3162467))) (node (node (node (lf 112711552868493) (lf 7896026197850478526480) (lf 112711552868493) (lf 112711552868493)) (node (lf 1378133375436873762) (lf 9371900852629469298742) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1108004270019068102) (lf 1157552661676752978) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 13946297033705294348346) (lf 134151559610406) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1252047979033067543) (lf 7379454319987958022172) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094124061) (lf 9372026973210245202010) (lf 4094124061) (lf 4094124061)) (node (lf 6376087583) (lf 9224110701968642834440) (lf 6376087583) (lf 6376087583)) (node (lf 3358987) (lf 747682203894595610) (lf 3358987) (lf 3358987))) (node (node (lf 86441664369572614550798350) (lf 7527109338470707314718) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 21743894600) (lf 1157516373229092878) (lf 21743894600) (lf 21743894600)) (node (lf 132506789404841) (lf 9076491715581447454732) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506491) (lf 945864778902454322) (lf 3506491) (lf 3506491))) (node (node (lf 101716168335497) (lf 7822230230848925761582) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436465169) (lf 1157516374034399258) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028053) (lf 7748371179367729233934) (lf 139104933028053) (lf 139104933028053)) (lf 3441009))))) (node (node (node (node (node (lf 17314365450) (lf 3178869) (lf 17314365450) (lf 17314365450)) (node (lf 128105521160357) (lf 7822239238048180518958) (lf 128105521160357) (lf 128105521160357)) (node (lf 7583965201) (lf 945844442769276954) (lf 7583965201) (lf 7583965201)) (node (lf 9298276040563618382004) (lf 747675606824828942) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 774704907479523460) (lf 9297996761853464100880) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11363716799950966136868) (lf 9371927874227233570870) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5973401625) (lf 1157562557281550418) (lf 5973401625) (lf 5973401625)) (node (lf 140204578660539) (lf 15570108466) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10330573028833030774806) (lf 6862972507520915324956) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4094009373) (lf 9372081032898448162936) (lf 4094009373) (lf 4094009373)) (node (lf 14967070927) (lf 891787497708077064) (lf 14967070927) (lf 14967070927)) (node (lf 3293455) (lf 945840589646479386) (lf 3293455) (lf 3293455))) (node (node (lf 8191210140627843104910) (lf 8855274911780210950174) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1468220762757857351) (lf 1157540562485264398) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 136905372803273) (lf 7748371178268217606156) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440961) (lf 1044950569250865202) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 1351112876580175884) (lf 9371873826633658515502) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 133605092925651) (lf 1157540563961659428) (lf 133605092925651) (lf 133605092925651)) (node (lf 140204444672231) (lf 9076689875064563744782) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 9961593105863934074890) (lf 6641539518842936737816) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 65424633258007) (lf 8043744288718243676218) (lf 65424633258007) (lf 65424633258007)) (node (lf 1794139) (lf 9002641686692668473352) (lf 1794139) (lf 1794139)) (node (lf 16980549821) (lf 135256305746036) (lf 16980549821) (lf 16980549821))) (node (node (lf 32437673615371) (lf 9150422815860589019164) (lf 32437673615371) (lf 32437673615371)) (node (lf 4228341791) (lf 1157516372826439688) (lf 4228341791) (lf 4228341791)) (node (lf 1827037) (lf 9224416946743304585224) (lf 1827037) (lf 1827037)) (node (lf 3195163) (lf 9224470999834437779482) (lf 3195163) (lf 3195163))) (node (node (lf 10773132750418941878306) (lf 9298140884738121613342) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1035945575865442438) (lf 11141390374) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16980418733) (lf 1125976880844259340) (lf 16980418733) (lf 16980418733)) (node (lf 3342663) (lf 9076897071433748742214) (lf 3342663) (lf 3342663)))) (node (node (node (lf 110512261111941) (lf 963870381587218467) (lf 110512261111941) (lf 110512261111941)) (node (lf 12819226791) (lf 9298059832039456702516) (lf 12819226791) (lf 12819226791)) (node (lf 7852433491) (lf 1157552658723962918) (lf 7852433491) (lf 7852433491)) (node (lf 9372058511608756486326) (lf 13288128534) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 26939175854093) (lf 7379535382582227583000) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639541) (lf 8855401035659521736776) (lf 8120639541) (lf 8120639541)) (node (lf 14967070875) (lf 90169080578056) (lf 14967070875) (lf 14967070875)) (node (lf 1056893) (lf 1098968476816801814) (lf 1056893) (lf 1056893))) (node (node (lf 981871590655615122) (lf 6420223629252828135454) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 17114325151) (lf 17248124940) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 9395421196) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 8560181053094384680996) (lf 3309861) (lf 3309861))) (node (node (lf 1324083581899038754) (lf 8855256902879259574312) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1044949476249747592) (lf 16509747233) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8523472943) (lf 84671925010446) (lf 8523472943) (lf 8523472943)) (lf 3440987))) (node (node (node (lf 24740957888523) (lf 6862900443329807499280) (lf 24740957888523) (lf 24740957888523)) (node (lf 11879702673) (lf 9371783759039157452854) (lf 11879702673) (lf 11879702673)) (node (lf 65426780905495) (lf 945864784204152902) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827377979483) (lf 11006263332) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7674638256168252850316) (lf 7379409283991684235292) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 67624193450011) (lf 9150666041026793046100) (lf 67624193450011) (lf 67624193450011)) (node (lf 14832853197) (lf 693629112761401352) (lf 14832853197) (lf 14832853197)) (node (lf 3318163) (lf 1108019656671526934) (lf 3318163) (lf 3318163))) (node (node (lf 990895282853224588) (lf 6715425577628246376478) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548465) (lf 10805690382) (lf 1548465) (lf 1548465)) (node (lf 1108013067185733798) (lf 945832893064855564) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3162419) (lf 1125991174495420454) (lf 3162419) (lf 3162419))) (node (node (lf 57727112241189) (lf 9371873823335123632168) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679501) (lf 141301337702422) (lf 1679501) (lf 1679501)) (node (lf 16846315731) (lf 1125977980355657742) (lf 16846315731) (lf 16846315731)) (lf 3342691)))) (node (node (node (node (lf 9798992004) (lf 3211639) (lf 9798992004) (lf 9798992004)) (node (lf 8560118005452542083208) (lf 9297978763947629002798) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027448465) (lf 1157552657918656538) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 9002758783581515202574) (lf 2023543) (lf 2023543))) (node (node (lf 918828892453707908) (lf 8043681215233716191248) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1098981675520925860) (lf 9298276005921082507318) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120901657) (lf 1108019659557224564) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663316666) (lf 115462009143366) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 101165808427144) (lf 8043591149838238384156) (lf 101165808427144) (lf 101165808427144)) (node (lf 12685107373) (lf 141300532297761) (lf 12685107373) (lf 12685107373)) (node (lf 17114587351) (lf 1107960283043086344) (lf 17114587351) (lf 17114587351)) (node (lf 3457297) (lf 1125984577425653786) (lf 3457297) (lf 3457297))) (node (node (lf 270365) (lf 7600959365160463040542) (lf 270365) (lf 270365)) (node (lf 118211393167559) (lf 1157559254183215118) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150666052579048063176) (lf 747674507313201164) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3547567) (lf 1099005860212703282) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926082057) (lf 3391869) (lf 40134926082057) (lf 40134926082057)) (node (lf 11611185293) (lf 9298113871936450363438) (lf 11611185293) (lf 11611185293)) (node (lf 133605361377491) (lf 1157559255659610148) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775308983) (lf 9076743918260092289038) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 96217938927759) (lf 7895918115857467949080) (lf 96217938927759) (lf 96217938927759)) (node (lf 135802505322663) (lf 9150566947541339553850) (lf 135802505322663) (lf 135802505322663)) (node (lf 67626072694811) (lf 639585915353808904) (lf 67626072694811) (lf 67626072694811)) (node (lf 8523833439) (lf 747682203089190934) (lf 8523833439) (lf 8523833439))) (node (node (lf 10404224882845128286218) (lf 7896107269240841109532) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8523341879) (lf 945844441561317384) (lf 8523341879) (lf 8523341879)) (node (lf 1826977) (lf 78074720927756) (lf 1826977) (lf 1826977)) (node (lf 3391773) (lf 7748380198661611896868) (lf 3391773) (lf 3391773))) (node (node (lf 1315079681447624741) (lf 7379481348182792060968) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 4899528713) (lf 2105394) (lf 4899528713) (lf 4899528713)) (node (lf 138554573095084) (lf 9076689873965052117004) (lf 138554573095084) (lf 138554573095084)) (node (lf 3457357) (lf 9076843034835289964626) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7379382255801213173892) (lf 1144031961552699427) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 855780697969049742) (lf 9150539922645040398388) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1098999269854716114) (lf 1125991177113255974) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 113643749955258445145505848) (lf 16509747222) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 44531361882121) (lf 7896107267041817853976) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416639157) (lf 9372026963314640552008) (lf 12416639157) (lf 12416639157)) (node (lf 16846119067) (lf 127552476479496) (lf 16846119067) (lf 16846119067)) (node (lf 2105597) (lf 1125991174495322134) (lf 2105597) (lf 2105597))) (node (node (lf 1286173) (lf 7600815249972386922526) (lf 1286173) (lf 1286173)) (node (lf 1056831) (lf 1157515273583230988) (lf 1056831) (lf 1056831)) (node (lf 1908965) (lf 9395650572) (lf 1908965) (lf 1908965)) (node (lf 3227943) (lf 8560235096289913225252) (lf 3227943) (lf 3227943))) (node (node (lf 127005338443943) (lf 7600896320263237877800) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698537165) (lf 16778535034) (lf 14698537165) (lf 14698537165)) (node (lf 1648386739964330030) (lf 108861181181966) (lf 1648386739964330030) (lf 1648386739964330030)) (lf 3375457))) (node (node (node (lf 42334217707533) (lf 9371657637358869921808) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686381) (lf 9371846809433940754486) (lf 16174686381) (lf 16174686381)) (node (lf 122609976631495) (lf 1098987171535028294) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727731871803) (lf 134151425392676) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14094123155) (lf 8043492070646436053020) (lf 14094123155) (lf 14094123155)) (node (lf 16845873339) (lf 9298140915524447191126) (lf 16845873339) (lf 16845873339)) (node (lf 16980353237) (lf 9002704737087451774984) (lf 16980353237) (lf 16980353237)) (node (lf 3449251) (lf 738675004639838234) (lf 3449251) (lf 3449251))) (node (node (lf 52228882915351) (lf 6863008537417445982238) (lf 52228882915351) (lf 52228882915351)) (node (lf 1515681) (lf 141296773808142) (lf 1515681) (lf 1515681)) (node (lf 62129453998121) (lf 6051225687487578062860) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326259) (lf 9224263840848648126502) (lf 3326259) (lf 3326259))) (node (node (lf 57727112224777) (lf 9371909852132142661672) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448519) (lf 135250735710230) (lf 14027448519) (lf 14027448519)) (node (lf 68727597867061) (lf 7305604285601620901902) (lf 68727597867061) (lf 68727597867061)) (lf 3342697)))) (node (node (node (node (lf 90169349832837) (lf 3342711) (lf 90169349832837) (lf 90169349832837)) (node (lf 12483674284) (lf 8855337970971087274030) (lf 12483674284) (lf 12483674284)) (node (lf 16174948553) (lf 1125988427864424474) (lf 16174948553) (lf 16174948553)) (node (lf 69826975031351) (lf 945833992576712718) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 43431850270731) (lf 9372080975723843518480) (lf 43431850270731) (lf 43431850270731)) (node (lf 1098981675520925860) (lf 8855337977568157040698) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564384921) (lf 1157562559697469558) (lf 14564384921) (lf 14564384921)) (node (lf 14020102025499227619420) (lf 137452242026566) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 972878685320454280) (lf 8043600157037493141532) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685058205) (lf 725157614459142152) (lf 12685058205) (lf 12685058205)) (node (lf 778333) (lf 9002902895471056437256) (lf 778333) (lf 778333)) (node (lf 3277079) (lf 9224263834251578359834) (lf 3277079) (lf 3277079))) (node (node (lf 1319069) (lf 7896134291938117009438) (lf 1319069) (lf 1319069)) (node (lf 118210990497927) (lf 1125977980826238990) (lf 118210990497927) (lf 118210990497927)) (node (lf 9150666052579047833768) (lf 9002758782482003574796) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3260741) (lf 1126034055449444402) (lf 3260741) (lf 3260741)))) (node (node (node (lf 92918464454791) (lf 3506557) (lf 92918464454791) (lf 92918464454791)) (node (lf 1417357) (lf 9371909855430677545006) (lf 1417357) (lf 1417357)) (node (lf 1089990970954121427) (lf 1157562554194542628) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204310323383) (lf 9224416950041839468558) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 113811198828687) (lf 7895963151853741735960) (lf 113811198828687) (lf 113811198828687)) (node (lf 135252279746726) (lf 9298239979323086733370) (lf 135252279746726) (lf 135252279746726)) (node (lf 138003542139091) (lf 639585917232857096) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711704186634616894) (lf 1044919782924828694) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 102814874558611) (lf 9371873816738053865500) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325111) (lf 1098966828892192776) (lf 12819325111) (lf 12819325111)) (node (lf 1810593) (lf 6124958620587021942796) (lf 1810593) (lf 1810593)) (node (lf 3522845) (lf 9224119724561060380708) (lf 3522845) (lf 3522845))) (node (node (lf 810742502202318980) (lf 8855220874082240544808) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 99135754527527676485877768) (lf 14094180434) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8523751531) (lf 9076743917160580661260) (lf 8523751531) (lf 8523751531)) (node (lf 3277139) (lf 9224471042715391262824) (lf 3277139) (lf 3277139)))) (node (node (node (lf 7379454317793767399556) (lf 5829855753602429288464) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7583703087) (lf 9372026952319524274228) (lf 7583703087) (lf 7583703087)) (node (lf 134155184283858) (lf 115459526115378) (lf 134155184283858) (lf 134155184283858)) (node (lf 136905775554745) (lf 10335174682) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 82209907429036952849072140) (lf 9372026936926361485336) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622761) (lf 9150548944137946316878) (lf 12416622761) (lf 12416622761)) (node (lf 8389369947) (lf 693629111150755848) (lf 8389369947) (lf 8389369947)) (node (lf 3187075) (lf 135247849472022) (lf 3187075) (lf 3187075))) (node (node (lf 10478164982626875817996) (lf 9371702681051725103134) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1056825) (lf 141296639819788) (lf 1056825) (lf 1056825)) (node (lf 1876133) (lf 134149814779916) (lf 1876133) (lf 1876133)) (node (lf 3424553) (lf 9076843009546522525732) (lf 3424553) (lf 3424553))) (node (node (lf 1035927981531660455) (lf 7600959370658021179432) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1786062) (lf 141298250317846) (lf 1786062) (lf 1786062)) (node (lf 13577380161131920359472) (lf 135249460641806) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3490145))) (node (node (node (lf 9887797121271134814221) (lf 8855220860888101011472) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 11289668611578937106466) (lf 9298086854736732602422) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 9076798002144061571270) (lf 1126008769299300422) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 67627146502203) (lf 108862791794726) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 47832447049751) (lf 9371657643955939688476) (lf 47832447049751) (lf 47832447049751)) (node (lf 1126004373065261210) (lf 9298276023513268551766) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6376087639) (lf 7748371176069194350600) (lf 6376087639) (lf 6376087639)) (node (lf 3383707) (lf 9002749782979330211866) (lf 3383707) (lf 3383707))) (node (node (lf 34636696838159) (lf 8855256897381701435422) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105505) (lf 738678859104550926) (lf 2105505) (lf 2105505)) (node (lf 1621357445551554600) (lf 7748326142271943819276) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3473719) (lf 9076843010646034153510) (lf 3473719) (lf 3473719))) (node (node (lf 128104447402149) (lf 9372062974519473537064) (lf 128104447402149) (lf 128104447402149)) (node (lf 14966972559) (lf 738678859909857306) (lf 14966972559) (lf 14966972559)) (node (lf 1675405039931916340) (lf 6125057700878335901710) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3309935)))) (node (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 1523886) (lf 7896134300734210031662) (lf 1523886) (lf 1523886)) (node (lf 185823237144659) (lf 90170758414372) (lf 185823237144659) (lf 185823237144659)) (node (lf 1684415537855774774) (lf 1125977980355887118) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 25840603750411) (lf 7379400274593406222360) (lf 25840603750411) (lf 25840603750411)) (node (lf 34638307680279) (lf 9150512904345811009594) (lf 34638307680279) (lf 34638307680279)) (node (lf 16711885001) (lf 6124949611188743929864) (lf 16711885001) (lf 16711885001)) (node (lf 14020102025498824769596) (lf 137453047332946) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 50029859676187) (lf 7527109337371195686940) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091037) (lf 88519813021704) (lf 16980091037) (lf 16980091037)) (node (lf 761937) (lf 9002956938666584981512) (lf 761937) (lf 761937)) (node (lf 3408153) (lf 9224317877447106904090) (lf 3408153) (lf 3408153))) (node (node (lf 319523) (lf 8043735266125826129950) (lf 319523) (lf 319523)) (node (lf 1035945575865450695) (lf 10805788698) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16980517069) (lf 945832893065084940) (lf 16980517069) (lf 16980517069)) (node (lf 3211591) (lf 9076743949046417866822) (lf 3211591) (lf 3211591)))) (node (node (node (lf 92918464454789) (lf 3539327) (lf 92918464454789) (lf 92918464454789)) (node (lf 3154436111) (lf 9372062977818008420398) (lf 3154436111) (lf 3154436111)) (node (lf 1089990970954113170) (lf 1157533967026012198) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9372063017957968363702) (lf 10334978070) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 927837191354318991) (lf 7379517368183718068248) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825655861) (lf 9150512912042392404040) (lf 3825655861) (lf 3825655861)) (node (lf 14967070931) (lf 9076437670186895654920) (lf 14967070931) (lf 14967070931)) (node (lf 1153061709118423230) (lf 90163309215766) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 120407194820755) (lf 9150566931048665137180) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819292335) (lf 1125988426656464904) (lf 12819292335) (lf 12819292335)) (node (lf 2105553) (lf 8559928838321111941132) (lf 2105553) (lf 2105553)) (node (lf 3522847) (lf 1098968476816916516) (lf 3522847) (lf 3522847))) (node (node (lf 1026919682631049348) (lf 8855247895680004816936) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128106595147913) (lf 16375513121) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523751471) (lf 9224416948942327840780) (lf 8523751471) (lf 8523751471)) (lf 3490133))) (node (node (node (lf 1197971795471335435) (lf 6862891436130552741904) (lf 1197971795471335435) (lf 1197971795471335435)) (node (lf 7583703081) (lf 8043618185729653817398) (lf 7583703081) (lf 7583703081)) (node (lf 52232641470487) (lf 141303619682354) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854497302006923448) (lf 134150754304026) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 97316511015049) (lf 6420178592157042720796) (lf 97316511015049) (lf 97316511015049)) (node (lf 9150418326558640242840) (lf 9298239990318203011150) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8389369933) (lf 945830694041600008) (lf 8389369933) (lf 8389369933)) (node (lf 3252619) (lf 1044950569250865174) (lf 3252619) (lf 3252619))) (node (node (lf 121506572230797) (lf 7379481342685233922078) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564849) (lf 1044923633632083980) (lf 1564849) (lf 1564849)) (node (lf 15638257831) (lf 738667307118805004) (lf 15638257831) (lf 15638257831)) (node (lf 3457325) (lf 9224480012531250675748) (lf 3457325) (lf 3457325))) (node (node (lf 1384489) (lf 9371846801737359360040) (lf 1384489) (lf 1384489)) (node (lf 1712333) (lf 17247387670) (lf 1712333) (lf 1712333)) (node (lf 16846332147) (lf 747675606019391502) (lf 16846332147) (lf 16846332147)) (lf 3195235))) (node (node (node (lf 95118293049477) (lf 8855256889685120040976) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 8855401025763917086774) (lf 1482805) (lf 1482805)) (node (lf 1108007568621101254) (lf 1157559258746617938) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 13946306040904549089338) (lf 135251071254566) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1252047979033116695) (lf 8043537106642709839900) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8389107771) (lf 9372081016405773746266) (lf 8389107771) (lf 8389107771)) (node (lf 8523604055) (lf 8560036922513145774088) (lf 8523604055) (lf 8523604055)) (node (lf 3244301) (lf 8560036932408750424090) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572614550765582) (lf 7600896314765679738910) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 21743960136) (lf 88520215904270) (lf 21743960136) (lf 21743960136)) (node (lf 136904835915977) (lf 9224065668171392303116) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522875) (lf 1044943972181000242) (lf 3522875) (lf 3522875))) (node (node (lf 128105521160359) (lf 8043591159733843034158) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436448841) (lf 88521021210650) (lf 5436448841) (lf 5436448841)) (node (lf 139104933028021) (lf 8560027918612425900046) (lf 139104933028021) (lf 139104933028021)) (lf 3457393))))) (node (node (node (node (node (lf 1106053) (lf 3277173) (lf 1106053) (lf 1106053)) (node (lf 6789194545579406164104) (lf 7896026214343152943150) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027448525) (lf 1157540563290570778) (lf 14027448525) (lf 14027448525)) (node (lf 9150688575524852891828) (lf 7305658328797149446158) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 918820095555379332) (lf 9371783738148436525072) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 134702591025317) (lf 9150666024534118629430) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901717) (lf 1157559260223012968) (lf 8120901717) (lf 8120901717)) (node (lf 138005018534075) (lf 16375513138) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 84628054252200188107210760) (lf 7379481341585722294300) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107757) (lf 88519813898248) (lf 8389107757) (lf 8389107757)) (node (lf 17114587355) (lf 945830694041829384) (lf 17114587355) (lf 17114587355)) (node (lf 3375377) (lf 1044919782925025306) (lf 3375377) (lf 3375377))) (node (node (lf 999903581619609742) (lf 9150422816960100646942) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 179225630408775) (lf 1044923633766301710) (lf 179225630408775) (lf 179225630408775)) (node (lf 136905372803241) (lf 8560027917512914272268) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473729) (lf 1098993765584617522) (lf 3473729) (lf 3473729)))) (node (node (node (lf 22541666230281) (lf 3244411) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879686309) (lf 8043735274921919152174) (lf 11879686309) (lf 11879686309)) (node (lf 118211795902611) (lf 1044925284308811812) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204444672215) (lf 9224263827654508593166) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 9961593105864873598986) (lf 6715326495137909162008) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 65424633159703) (lf 9298122885732774887482) (lf 65424633159703) (lf 65424633159703)) (node (lf 67626341195859) (lf 9076428662987640897544) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445872513900345000124) (lf 137455329034356) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 50029859659787) (lf 9297996768450533867548) (lf 50029859659787) (lf 50029859659787)) (node (lf 8523341883) (lf 88519813251080) (lf 8523341883) (lf 8523341883)) (node (lf 1827033) (lf 9076897037348888281096) (lf 1827033) (lf 1827033)) (node (lf 3244315) (lf 9224480007033692536858) (lf 3244315) (lf 3244315))) (node (node (lf 1315075283132653602) (lf 9371927861033094037534) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1646665) (lf 11141128230) (lf 1646665) (lf 1646665)) (node (lf 15369609389) (lf 7748524300655548481548) (lf 15369609389) (lf 15369609389)) (node (lf 3490121) (lf 9224471024023693590598) (lf 3490121) (lf 3490121)))) (node (node (node (lf 110512261177481) (lf 1117002666804314147) (lf 110512261177481) (lf 110512261177481)) (node (lf 11745419407) (lf 7822338320538517733428) (lf 11745419407) (lf 11745419407)) (node (lf 12544308438262711230546) (lf 1157559255793827878) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2039929) (lf 14093533206) (lf 2039929) (lf 2039929))) (node (node (lf 44531361898509) (lf 8043618169236979400728) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825541145) (lf 9150548940839411433544) (lf 3825541145) (lf 3825541145)) (node (lf 16846119123) (lf 91268592222216) (lf 16846119123) (lf 16846119123)) (node (lf 1056889) (lf 1107975676205760534) (lf 1056889) (lf 1056889))) (node (node (lf 981886983952629915) (lf 6715371534432717832222) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516157) (lf 88520081457164) (lf 516157) (lf 516157)) (node (lf 1990885) (lf 84671790792716) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 9002902910864219226148) (lf 3326245) (lf 3326245))) (node (node (lf 1324087979945549858) (lf 9150404808059149271080) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1044953874296258696) (lf 16510099574) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1648386740367212622) (lf 90169483231246) (lf 1648386740367212622) (lf 1648386740367212622)) (lf 3490139))) (node (node (node (lf 42333143932939) (lf 7379409277394614468624) (lf 42333143932939) (lf 42333143932939)) (node (lf 16174686383) (lf 7896107283534492270646) (lf 16174686383) (lf 16174686383)) (node (lf 119311441748167) (lf 1157540566243360838) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827377979451) (lf 108862657576996) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7674638256168252850312) (lf 7526983236581629083676) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 67623924949019) (lf 9298239993616737894484) (lf 67623924949019) (lf 67623924949019)) (node (lf 16980353243) (lf 7305604282303086018568) (lf 16980353243) (lf 16980353243)) (node (lf 3326211) (lf 1126034055449444374) (lf 3326211) (lf 3326211))) (node (node (lf 1302559) (lf 6862999530218191224862) (lf 1302559) (lf 1302559)) (node (lf 1548449) (lf 9530515470) (lf 1548449) (lf 1548449)) (node (lf 1908841) (lf 1044912086343401484) (lf 1908841) (lf 1908841)) (node (lf 3195187) (lf 8560181054193896308774) (lf 3195187) (lf 3195187))) (node (node (lf 31338833174537) (lf 8855392010868080934952) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 127554154201110) (lf 1695823) (lf 1695823)) (node (lf 1126035163149394130) (lf 6051225688587089690638) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3178857)))) (node (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 8560118009301034123400) (lf 8043618181331607306286) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027432137) (lf 1098966830100152346) (lf 14027432137) (lf 14027432137)) (node (lf 69827109511255) (lf 9076545759876487626766) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1171471) (lf 7896134284241535614992) (lf 1171471) (lf 1171471)) (node (lf 134153036562613) (lf 9372062982216054931510) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564384981) (lf 1157560360539963508) (lf 14564384981) (lf 14564384981)) (node (lf 1135045111048782010) (lf 127556637229126) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 118757994471560) (lf 6863008536317934354460) (lf 118757994471560) (lf 118757994471560)) (node (lf 12685107357) (lf 134151224172660) (lf 12685107357) (lf 12685107357)) (node (lf 17114587343) (lf 1125974681821003784) (lf 17114587343) (lf 17114587343)) (node (lf 3490065) (lf 8560181047596826542106) (lf 3490065) (lf 3490065))) (node (node (lf 270361) (lf 7896107270340352737310) (lf 270361) (lf 270361)) (node (lf 127007486189767) (lf 1107974028549603342) (lf 127007486189767) (lf 127007486189767)) (node (lf 9150666052579048063144) (lf 7305658327697637818380) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178821) (lf 1108013059601662002) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1188972293469110281) (lf 3416479) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1417381) (lf 9371900848231422787630) (lf 1417381) (lf 1417381)) (node (lf 120410953375891) (lf 1107975679092113444) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204310421719) (lf 9224317870850037137422) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 113811198713999) (lf 8043492068447412797464) (lf 113811198713999) (lf 113811198713999)) (node (lf 104465954168998) (lf 9298140900131284402234) (lf 104465954168998) (lf 104465954168998)) (node (lf 12765696389844770185298) (lf 5682236760618164142088) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 8523833407) (lf 84665750994966) (lf 8523833407) (lf 8523833407))) (node (node (lf 10404368998033204142090) (lf 8043681221830785957916) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4228243487) (lf 1044923633363648520) (lf 4228243487) (lf 4228243487)) (node (lf 1810649) (lf 639588114377064460) (lf 1810649) (lf 1810649)) (node (lf 3440925) (lf 8560036937906308562980) (lf 3440925) (lf 3440925))) (node (node (lf 99517413531813) (lf 7600842277067709333544) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259986953) (lf 13288874054) (lf 57729259986953) (lf 57729259986953)) (node (lf 131956697825452) (lf 9224263826554996965388) (lf 131956697825452) (lf 131956697825452)) (node (lf 3162451) (lf 9076897078030818508882) (lf 3162451) (lf 3162451)))) (node (node (node (lf 7379454313395251101828) (lf 1144046255204073507) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1450033) (lf 9371909858729212428340) (lf 1450033) (lf 1450033)) (node (lf 120960776315090) (lf 1157562554328760358) (lf 120960776315090) (lf 120960776315090)) (node (lf 113643749955257345633878072) (lf 16778215446) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 44533509398537) (lf 9371846792941266337816) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416639145) (lf 9372062992111659581512) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675162) (lf 134149546344456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105593) (lf 108856349179926) (lf 2105593) (lf 2105593))) (node (node (lf 33537051025421) (lf 7895963155152276619294) (lf 33537051025421) (lf 33537051025421)) (node (lf 499769) (lf 747686058225090572) (lf 499769) (lf 499769)) (node (lf 16443580645) (lf 108861046964236) (lf 16443580645) (lf 16443580645)) (node (lf 3260711) (lf 9076743930354720194596) (lf 3260711) (lf 3260711))) (node (node (lf 127005875364007) (lf 8043618178033072422952) (lf 127005875364007) (lf 127005875364007)) (node (lf 14631420108) (lf 17249026170) (lf 14631420108) (lf 14631420108)) (node (lf 1974385) (lf 115458251046926) (lf 1974385) (lf 1974385)) (lf 3408225))) (node (node (node (lf 9887797112474236461066) (lf 7379454313390888255504) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11879653521) (lf 7896134305132256542774) (lf 11879653521) (lf 11879653521)) (node (lf 135804653068499) (lf 1157559257941311558) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827243630683) (lf 135250937036836) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 30238650343447) (lf 8855148809891132719132) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325083) (lf 9371927891819419615318) (lf 12819325083) (lf 12819325083)) (node (lf 16980353229) (lf 6125057697579801018376) (lf 16980353229) (lf 16980353229)) (node (lf 3482023) (lf 7305649328194964455450) (lf 3482023) (lf 3482023))) (node (node (lf 34636696870927) (lf 7379517371482252951582) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105529) (lf 725164211931660302) (lf 2105529) (lf 2105529)) (node (lf 66527500509225) (lf 6125012663782550487052) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375413) (lf 9002956955159259398182) (lf 3375413) (lf 3375413))) (node (node (lf 89464347826477860678582280) (lf 8855419032465845207080) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14027448463) (lf 141303753916438) (lf 14027448463) (lf 14027448463)) (node (lf 66528305913909) (lf 7748326143371455447054) (lf 66528305913909) (lf 66528305913909)) (lf 3211631)))) (node (node (node (node (lf 9597689991) (lf 3375481) (lf 9597689991) (lf 9597689991)) (node (lf 12483674284) (lf 9150485876150976970798) (lf 12483674284) (lf 12483674284)) (node (lf 14027399313) (lf 1157562553523453978) (lf 14027399313) (lf 14027399313)) (node (lf 1684415537923154006) (lf 1044913185855258638) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 25840603766799) (lf 5829873772398985314328) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 9150485882748046737466) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 5239505895649074839560) (lf 14564368585) (lf 14564368585)) (node (lf 14020102025499227619388) (lf 127557442535506) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1269787) (lf 8855256896282189807644) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 1157503178686709768) (lf 16980091061) (lf 16980091061)) (node (lf 778329) (lf 9076689871766028861448) (lf 778329) (lf 778329)) (node (lf 3293463) (lf 8560235090792355086362) (lf 3293463) (lf 3293463))) (node (node (lf 1319065) (lf 8043708244528061857822) (lf 1319065) (lf 1319065)) (node (lf 127008023109831) (lf 1157562552718147598) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150666052578913616040) (lf 9076545758776975998988) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3293509) (lf 1126035154961088562) (lf 3293509) (lf 3293509)))) (node (node (node (lf 110510650499207) (lf 3539325) (lf 110510650499207) (lf 110510650499207)) (node (lf 1433647) (lf 9150666020136072118318) (lf 1433647) (lf 1433647)) (node (lf 981902380739747986) (lf 91270270042150) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140204310192311) (lf 9076897040647423164430) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 783713206245908614) (lf 7379481339386699038744) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1107989974287311014) (lf 9372026955618059157562) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 121510733439131) (lf 7748272096877392019464) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153061709118619870) (lf 1107970178647539734) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 120407060603027) (lf 8043735265026314502172) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325103) (lf 1098953084527083528) (lf 12819325103) (lf 12819325103)) (node (lf 1777873) (lf 639588116256112652) (lf 1777873) (lf 1777873)) (node (lf 3359007) (lf 891802890870865956) (lf 3359007) (lf 3359007))) (node (node (lf 1026919682631073957) (lf 9150368779262130241576) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 128107132035271) (lf 17248698450) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584178255) (lf 9224317869750525509644) (lf 7584178255) (lf 7584178255)) (node (lf 3293523) (lf 9224480049914646020200) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1006739467) (lf 7895891089861657165840) (lf 1006739467) (lf 1006739467)) (node (lf 3288703017) (lf 9372062981116543303732) (lf 3288703017) (lf 3288703017)) (node (lf 134155184308437) (lf 141301337702450) (lf 134155184308437) (lf 134155184308437)) (node (lf 136905641238745) (lf 108861986488346) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 82209907429036952849072136) (lf 9372062965723380514840) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622745) (lf 9298122896727891165262) (lf 12416622745) (lf 12416622745)) (node (lf 6241869853) (lf 738665108095549448) (lf 6241869853) (lf 6241869853)) (node (lf 3195139) (lf 137447141163030) (lf 3195139) (lf 3195139))) (node (node (lf 10478164998020239958042) (lf 6862963501421172195358) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 96718788214909369626001440) (lf 891801246301208588) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16443547813) (lf 135249326424076) (lf 16443547813) (lf 16443547813)) (node (lf 3506473) (lf 9224416962136467374116) (lf 3506473) (lf 3506473))) (node (node (lf 1035923583082487942) (lf 7896107275837910876200) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1679437) (lf 91270269943830) (lf 1679437) (lf 1679437)) (node (lf 16175145137) (lf 137448483930126) (lf 16175145137) (lf 16175145137)) (lf 3514795))) (node (node (node (lf 95117487743109) (lf 7379517363785671557136) (lf 95117487743109) (lf 95117487743109)) (node (lf 1378131176279400482) (lf 9371873831031705026614) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 999917878962176198) (lf 1157562556476244038) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 13946306041455445885018) (lf 115459861659686) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1252030385236410391) (lf 6715371533333206204444) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094124085) (lf 9372062999808240975958) (lf 4094124085) (lf 4094124085)) (node (lf 6376087631) (lf 9002749773083725561864) (lf 6376087631) (lf 6376087631)) (node (lf 3178761) (lf 9076536759274302636058) (lf 3178761) (lf 3178761))) (node (node (lf 52228882882575) (lf 9371765731446508404766) (lf 52228882882575) (lf 52228882882575)) (node (lf 9445588753034933305504) (lf 1157515273717448718) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1621361843598065704) (lf 8559982881516640485388) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3359035) (lf 9224471006431507546150) (lf 3359035) (lf 3359035))) (node (node (lf 97318121824393) (lf 8043618180232095678508) (lf 97318121824393) (lf 97318121824393)) (node (lf 999913480378695822) (lf 1157515274522755098) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1675407238955171892) (lf 738668407570071566) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3375473)))) (node (node (node (node (lf 13355835527) (lf 3506553) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 8855364992568851546158) (lf 1417261) (lf 1417261)) (node (lf 185823505580115) (lf 141298250432548) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204444672243) (lf 7748524301755060109326) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 43432789794827) (lf 7895909108658213191704) (lf 43432789794827) (lf 43432789794827)) (node (lf 65425170161715) (lf 8043735281518988918842) (lf 65425170161715) (lf 65425170161715)) (node (lf 14564270233) (lf 630578717978099720) (lf 14564270233) (lf 14564270233)) (node (lf 16980599029) (lf 134155988795496) (lf 16980599029) (lf 16980599029))) (node (node (lf 32437539397643) (lf 7822257242551085383708) (lf 32437539397643) (lf 32437539397643)) (node (lf 1564735) (lf 141296371154952) (lf 1564735) (lf 1564735)) (node (lf 1056857) (lf 9076743914961557405704) (lf 1056857) (lf 1056857)) (node (lf 3424537) (lf 9003056027753991962650) (lf 3424537) (lf 3424537))) (node (node (lf 417827) (lf 8043744273325080887326) (lf 417827) (lf 417827)) (node (lf 963883583378350214) (lf 17248239642) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16980517037) (lf 1044912086343630860) (lf 16980517037) (lf 16980517037)) (node (lf 3227975) (lf 9224317901636362715206) (lf 3227975) (lf 3227975)))) (node (node (node (lf 110510650499205) (lf 684626310546522128) (lf 110510650499205) (lf 110510650499205)) (node (lf 11142112670088899641358) (lf 7896026217641687826484) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1744981) (lf 945847192018108454) (lf 1744981) (lf 1744981)) (node (lf 9372063017957968232630) (lf 11006148630) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 927837191354310790) (lf 7896026202248525037592) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3825655833) (lf 9298086864632337252424) (lf 3825655833) (lf 3825655833)) (node (lf 138003676356819) (lf 9224011622776840503304) (lf 138003676356819) (lf 138003676356819)) (node (lf 1153061708849987774) (lf 891802890870751254) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 120409073901723) (lf 9298140883638609985564) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325175) (lf 725157614727577612) (lf 17114325175) (lf 17114325175)) (node (lf 1712289) (lf 9002650696090946486284) (lf 1712289) (lf 1712289)) (node (lf 3178789) (lf 1107975676205875236) (lf 3178789) (lf 3178789))) (node (node (lf 1368103) (lf 9297969753449839362088) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 16375881844) (lf 128107668906121) (lf 128107668906121)) (node (lf 7583948847) (lf 9224470992137856385036) (lf 7583948847) (lf 7583948847)) (lf 3539285))) (node (node (node (lf 1155085) (lf 7379400270195359711248) (lf 1155085) (lf 1155085)) (node (lf 7583703057) (lf 8855274924974350483510) (lf 7583703057) (lf 7583703057)) (node (lf 65426781003847) (lf 135250735710258) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854496202495295672) (lf 135250265948186) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 114908697059465) (lf 6641539521041959993372) (lf 114908697059465) (lf 114908697059465)) (node (lf 1531963) (lf 9372026966613175435342) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 1044909887320145928) (lf 6241755165) (lf 6241755165)) (node (lf 3260675) (lf 1098993765584617494) (lf 3260675) (lf 3260675))) (node (node (lf 846764701413228684) (lf 7600842271570151194654) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564833) (lf 1107974028415385612) (lf 1564833) (lf 1564833)) (node (lf 16577781959) (lf 747674506507763724) (lf 16577781959) (lf 16577781959)) (node (lf 3506477) (lf 891803990382493734) (lf 3506477) (lf 3506477))) (node (node (lf 26940786663461) (lf 8855364989270316662824) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027432077) (lf 108862456250390) (lf 14027432077) (lf 14027432077)) (node (lf 16443662547) (lf 78068681195534) (lf 16443662547) (lf 16443662547)) (lf 3228003))) (node (node (node (lf 112710479093893) (lf 9297978747454954586128) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638579237) (lf 9298122883533751631926) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108007568553951430) (lf 1108000967859552338) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204713140467) (lf 137450094542886) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1253401) (lf 6862963500321660567580) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 9298276037806919712880) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 9002758780282980319240) (lf 6376054815) (lf 6376054815)) (node (lf 3293453) (lf 9076545766473557393434) (lf 3293453) (lf 3293453))) (node (node (lf 855771900802187406) (lf 7822257243650597011486) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 21743960140) (lf 141296774037518) (lf 21743960140) (lf 21743960140)) (node (lf 136904835915945) (lf 6125057699778824273932) (lf 136904835915945) (lf 136904835915945)) (node (lf 3350935) (lf 1098987168514752562) (lf 3350935) (lf 3350935))) (node (node (lf 128104447402121) (lf 9297969756748374245422) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436448785) (lf 141297579343898) (lf 5436448785) (lf 5436448785)) (node (lf 136905641074869) (lf 9002749776382260445198) (lf 136905641074869) (lf 136905641074869)) (lf 3482023))))) (node (node (node (node (node (lf 1204357) (lf 3309941) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123428) (lf 8043600166933097791534) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027448521) (lf 1044923634571608090) (lf 14027448521) (lf 14027448521)) (node (lf 9298262528114529304756) (lf 7748380186566983991310) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 918828891648401540) (lf 7527172381168909221904) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702859460773) (lf 9298239977124063477814) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973385241) (lf 1157560359734657128) (lf 5973385241) (lf 5973385241)) (node (lf 1144052860663513306) (lf 16509747250) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 10330573028833030774792) (lf 8043564128240474112028) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107741) (lf 88520082333708) (lf 8389107741) (lf 8389107741)) (node (lf 14967070879) (lf 1044909887320375304) (lf 14967070879) (lf 14967070879)) (node (lf 3408145) (lf 1098962979258777626) (lf 3408145) (lf 3408145))) (node (node (lf 1318945) (lf 9297996769550045495326) (lf 1318945) (lf 1318945)) (node (lf 179226167279687) (lf 1157552657113350158) (lf 179226167279687) (lf 179226167279687)) (node (lf 132506789159081) (lf 9076536751577721241612) (lf 132506789159081) (lf 132506789159081)) (node (lf 3506497) (lf 1108000964973576242) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40133852274697) (lf 3277179) (lf 40133852274697) (lf 40133852274697)) (node (lf 1450157) (lf 8855392014166615818286) (lf 1450157) (lf 1450157)) (node (lf 133605361361107) (lf 1157552658589745188) (lf 133605361361107) (lf 133605361361107)) (node (lf 140204444672183) (lf 8560235084195285319694) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 96216999387271) (lf 6862900447727854010392) (lf 96216999387271) (lf 96216999387271)) (node (lf 93694038668630720082395158) (lf 9371909862027747311674) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 52232909905947) (lf 9224002615577585745928) (lf 52232909905947) (lf 52232909905947)) (node (lf 2089087) (lf 137455463252086) (lf 2089087) (lf 2089087))) (node (node (lf 50031738740763) (lf 9371783744745506291740) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309039) (lf 891801246032773128) (lf 4228309039) (lf 4228309039)) (node (lf 1827025) (lf 9224470989938833129480) (lf 1827025) (lf 1827025)) (node (lf 3277083) (lf 747687701452734500) (lf 3277083) (lf 3277083))) (node (node (lf 1315079681179164706) (lf 9372026940224896368670) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 5436416071) (lf 17248337958) (lf 5436416071) (lf 5436416071)) (node (lf 16980222125) (lf 8560181039900245147660) (lf 16980222125) (lf 16980222125)) (node (lf 3539273) (lf 9224480031222948347974) (lf 3539273) (lf 3539273)))) (node (node (node (lf 110512261243017) (lf 927853678659469347) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819226767) (lf 8855364995867386429492) (lf 12819226767) (lf 12819226767)) (node (lf 134704738771155) (lf 1107976778603741222) (lf 134704738771155) (lf 134704738771155)) (node (lf 66528440393833) (lf 15570108438) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 26939175854089) (lf 7600959361861928157208) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639529) (lf 9371909869724328706120) (lf 8120639529) (lf 8120639529)) (node (lf 14698569883) (lf 9127215112) (lf 14698569883) (lf 14698569883)) (node (lf 1056881) (lf 1125990074983677974) (lf 1056881) (lf 1056881))) (node (node (lf 981886983818403986) (lf 6862945487022662680606) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 516153) (lf 725164211797442572) (lf 516153) (lf 516153)) (node (lf 1990887) (lf 90169349013516) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 9076689887159191650340) (lf 3162407) (lf 3162407))) (node (node (lf 1324087980348203042) (lf 9371765736944066543656) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 8560262142083443769480) (lf 16509837430) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1648379043382935598) (lf 91268994875406) (lf 1648379043382935598) (lf 1648379043382935598)) (lf 3539291))) (node (node (node (lf 24740957921293) (lf 7895918111459421437968) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686313) (lf 8855337975369133785142) (lf 11879686313) (lf 11879686313)) (node (lf 135804250415315) (lf 1044943976006484038) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732002907) (lf 115459727441956) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 7674638256168252833928) (lf 7600770212876601507868) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11585104751533025091610) (lf 9372026969911710318676) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14832853149) (lf 7748326140072920563720) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 1126035154961088534) (lf 3350935) (lf 3350935))) (node (node (lf 17044242358287) (lf 7896017198347805163550) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105533) (lf 17248141326) (lf 2105533) (lf 2105533)) (node (lf 66528037642313) (lf 1107962482066112524) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277107) (lf 9002902911963730853926) (lf 3277107) (lf 3277107))) (node (node (lf 57727112241161) (lf 8855401018067335692328) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302181903) (lf 141302814277654) (lf 5302181903) (lf 5302181903)) (node (lf 2007157) (lf 6125012664882062114830) (lf 2007157) (lf 2007157)) (lf 3211625)))) (node (node (node (node (lf 11074084997) (lf 3277175) (lf 11074084997) (lf 11074084997)) (node (lf 8560118009301034107016) (lf 7600959373956556062766) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16174948557) (lf 1107974029354909722) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511223) (lf 9224119712466432475150) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 17043571204107) (lf 9371873810140984098832) (lf 17043571204107) (lf 17043571204107)) (node (lf 134152768102564) (lf 9372080996614564446262) (lf 134152768102564) (lf 134152768102564)) (node (lf 14564384969) (lf 1157562559563251828) (lf 14564384969) (lf 14564384969)) (node (lf 1144052310303523002) (lf 134153707094086) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 118759605141657) (lf 7379517370382741323804) (lf 118759605141657) (lf 118759605141657)) (node (lf 16980091067) (lf 137449759055994) (lf 16980091067) (lf 16980091067)) (node (lf 14966972575) (lf 7748524298456525225992) (lf 14966972575) (lf 14966972575)) (node (lf 3522833) (lf 9002902905366661087258) (lf 3522833) (lf 3522833))) (node (node (lf 270353) (lf 8043681222930297585694) (lf 270353) (lf 270353)) (node (lf 113812943986823) (lf 1157560353694859278) (lf 113812943986823) (lf 113812943986823)) (node (lf 8855486620552901755048) (lf 7748380185467472363532) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3195205) (lf 1126027458379579442) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1188989886728896521) (lf 3441021) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12684992653) (lf 8855401021365870575662) (lf 12684992653) (lf 12684992653)) (node (lf 133605092909203) (lf 1157560355171254308) (lf 133605092909203) (lf 133605092909203)) (node (lf 135805995245751) (lf 9003056021156922195982) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 113810124955783) (lf 6715371531134182948888) (lf 113810124955783) (lf 113810124955783)) (node (lf 1107989974287311014) (lf 9371927876426256826426) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12765696389844770185242) (lf 6051171642093026263048) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 8523800671) (lf 891797393312530454) (lf 8523800671) (lf 8523800671))) (node (node (lf 10404369013426501148682) (lf 8043699236229295472668) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8523341871) (lf 1157552656710696968) (lf 8523341871) (lf 8523341871)) (node (lf 1810641) (lf 5682236762817187397644) (lf 1810641) (lf 1810641)) (node (lf 3473693) (lf 9002758795676143108132) (lf 3473693) (lf 3473693))) (node (node (lf 95119098552453) (lf 7822203205952626606120) (lf 95119098552453) (lf 95119098552453)) (node (lf 7047094345) (lf 13288611910) (lf 7047094345) (lf 7047094345)) (node (lf 138554572898476) (lf 8560235083095773691916) (lf 138554572898476) (lf 138554572898476)) (node (lf 3195219) (lf 9224480037820018114642) (lf 3195219) (lf 3195219)))) (node (node (node (lf 7379454317793297612932) (lf 1144050653250650147) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288719405) (lf 9150666023434607001652) (lf 3288719405) (lf 3288719405)) (node (lf 1098999269854716114) (lf 108862456250418) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775554793) (lf 90170288537626) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 82208726765350394861289480) (lf 9371873814539030609944) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416639129) (lf 9150539936938691559502) (lf 12416639129) (lf 12416639129)) (node (lf 6241869909) (lf 135249057988616) (lf 6241869909) (lf 6241869909)) (node (lf 2105585) (lf 115454224252950) (lf 2105585) (lf 2105585))) (node (node (lf 51129237069837) (lf 8043537107742221467678) (lf 51129237069837) (lf 51129237069837)) (node (lf 499761) (lf 1157516373094875148) (lf 499761) (lf 499761)) (node (lf 15638241445) (lf 115458116829196) (lf 15638241445) (lf 15638241445)) (node (lf 3309863) (lf 9224317882944665042980) (lf 3309863) (lf 3309863))) (node (node (lf 127005338427527) (lf 8855274917277769089064) (lf 127005338427527) (lf 127005338427527)) (node (lf 1687756) (lf 88521021014038) (lf 1687756) (lf 1687756)) (node (lf 7584161873) (lf 127552879132686) (lf 7584161873) (lf 7584161873)) (lf 3440993))) (node (node (node (lf 9887797121270329483274) (lf 8855193839290336739344) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16174686377) (lf 8855364996966898057270) (lf 16174686377) (lf 16174686377)) (node (lf 135804116164807) (lf 1107994370789785670) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243630651) (lf 137449960325156) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 47830836387863) (lf 9150296715071022415900) (lf 47830836387863) (lf 47830836387863)) (node (lf 16845889723) (lf 9150666042126304673878) (lf 16845889723) (lf 16845889723)) (node (lf 14832738461) (lf 738665109035188232) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 7748371185964799000602) (lf 3514795) (lf 3514795))) (node (node (lf 52228882915343) (lf 7896026205547059920926) (lf 52228882915343) (lf 52228882915343)) (node (lf 1450145) (lf 693632416597884942) (lf 1450145) (lf 1450145)) (node (lf 1621361844068098120) (lf 693631311784656908) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3391797) (lf 9076743931454231822374) (lf 3391797) (lf 3391797))) (node (node (lf 101716168335525) (lf 9298239969427482083368) (lf 101716168335525) (lf 101716168335525)) (node (lf 14966972615) (lf 137449758998550) (lf 14966972615) (lf 14966972615)) (node (lf 68727329169461) (lf 9002704740385986658318) (lf 68727329169461) (lf 68727329169461)) (lf 3244399)))) (node (node (node (node (lf 11208302727) (lf 3408249) (lf 11208302727) (lf 11208302727)) (node (lf 1425580) (lf 9371846805035894243374) (lf 1425580) (lf 1425580)) (node (lf 1728595) (lf 747687708901818404) (lf 1728595) (lf 1728595)) (node (lf 1684415537923153974) (lf 1098956382189010958) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 43432789811215) (lf 6715317487938654404632) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424767508519) (lf 8043699252721969889338) (lf 65424767508519) (lf 65424767508519)) (node (lf 16711885013) (lf 76974940848136) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672658288700) (lf 134154512400466) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 17044376608779) (lf 9371765730346996776988) (lf 17044376608779) (lf 17044376608779)) (node (lf 12684992669) (lf 10805641224) (lf 12684992669) (lf 12684992669)) (node (lf 1056863) (lf 9224263824355973709832) (lf 1056863) (lf 1056863)) (node (lf 3326231) (lf 9002956948562189631514) (lf 3326231) (lf 3326231))) (node (node (lf 1319057) (lf 8855364983772758523934) (lf 1319057) (lf 1319057)) (node (lf 118211393151111) (lf 1318934) (lf 118211393151111) (lf 118211393151111)) (node (lf 1007723) (lf 9224119711366920847372) (lf 1007723) (lf 1007723)) (node (lf 3342661) (lf 8560235114981610897478) (lf 3342661) (lf 3342661)))) (node (node (node (lf 110512261111943) (lf 3359103) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288719399) (lf 9372026949020989390894) (lf 3288719399) (lf 3288719399)) (node (lf 1089988771796639890) (lf 141298384650278) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 135805189939383) (lf 9224470993237368012814) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 927828394321764486) (lf 6715425574329711493144) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 135252682399910) (lf 9372080998813587701818) (lf 135252682399910) (lf 135252682399910)) (node (lf 16846135515) (lf 8559928836122088685576) (lf 16846135515) (lf 16846135515)) (node (lf 1153061709118619838) (lf 1125984577425457174) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 120409073885339) (lf 8043744272225569259548) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325087) (lf 1157559253780561928) (lf 12819325087) (lf 12819325087)) (node (lf 2105561) (lf 7305550241306580729868) (lf 2105561) (lf 2105561)) (node (lf 3408159) (lf 945846087204618276) (lf 3408159) (lf 3408159))) (node (node (lf 1026915284316102788) (lf 9297942731852075089960) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 128107668906183) (lf 15570575464) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584178223) (lf 9003056020057410568204) (lf 7584178223) (lf 7584178223)) (node (lf 3342675) (lf 9224480056511715786868) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1812045835) (lf 5829873768000938803216) (lf 1812045835) (lf 1812045835)) (node (lf 3288702993) (lf 9372080995515052818484) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 127554154201138) (lf 1761367) (lf 1761367)) (node (lf 136904835801273) (lf 115459056353306) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 82209907429036952849055752) (lf 6198817663272125448220) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622837) (lf 9371909873022863589454) (lf 16711622837) (lf 16711622837)) (node (lf 8389369941) (lf 747672307484508168) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 1098987168514752534) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280076) (lf 8043555122140730982430) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 945844441829752844) (lf 1564861) (lf 1564861)) (node (lf 16577798375) (lf 137448349712396) (lf 16577798375) (lf 16577798375)) (node (lf 3391789) (lf 9076897052742051069988) (lf 3391789) (lf 3391789))) (node (node (lf 1035927981128999046) (lf 8043681228427855724584) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5436448781) (lf 141298384551958) (lf 5436448781) (lf 5436448781)) (node (lf 1153054011328954544) (lf 693632409685639182) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3539297))) (node (node (node (lf 112710479126669) (lf 7527091316375616405520) (lf 112710479126669) (lf 112710479126669)) (node (lf 1378133375302656034) (lf 8855392018564662329398) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 1108007568621101266) (lf 1044950573076250706) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 13946306041455445884986) (lf 127554489745446) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1252047977422454807) (lf 6862945485923151052828) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094124077) (lf 9298239996915272777818) (lf 4094124077) (lf 4094124077)) (node (lf 8523604059) (lf 9076536749378697986056) (lf 8523604059) (lf 8523604059)) (node (lf 3293449) (lf 9224110711864247484442) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572614550798358) (lf 7379535385880762466334) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 178126521466952) (lf 747686058359308302) (lf 178126521466952) (lf 178126521466952)) (node (lf 136905372803303) (lf 9002704739286475030540) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391803) (lf 9224480013630762303526) (lf 3391803) (lf 3391803))) (node (node (lf 128104984289447) (lf 9372026947921477763116) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436465225) (lf 747686059164614682) (lf 5436465225) (lf 5436465225)) (node (lf 139104664576181) (lf 7305649321597894688782) (lf 139104664576181) (lf 139104664576181)) (lf 3408241)))) (node (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (node (lf 11068316686594672459788) (lf 9150512897748741242926) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 185823505596499) (lf 891802896977936420) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905775538391) (lf 8560181040999756775438) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 43433863667727) (lf 8043483061248158040088) (lf 43433863667727) (lf 43433863667727)) (node (lf 30239992635415) (lf 9150539925943575281722) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711884953) (lf 7305541231908302716936) (lf 16711884953) (lf 16711884953)) (node (lf 139105067245789) (lf 135255500439656) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 50029725442059) (lf 8043618171436002656284) (lf 50029725442059) (lf 50029725442059)) (node (lf 4228341815) (lf 725164211529007112) (lf 4228341815) (lf 4228341815)) (node (lf 1056849) (lf 9224317867551502254088) (lf 1056849) (lf 1056849)) (node (lf 3490073) (lf 9224416956638909235226) (lf 3490073) (lf 3490073))) (node (node (lf 1351717) (lf 8855419026968287068190) (lf 1351717) (lf 1351717)) (node (lf 1035941177416278150) (lf 11007172644) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16174915757) (lf 1098955282677383180) (lf 16174915757) (lf 16174915757)) (node (lf 3260743) (lf 9003056051943247773766) (lf 3260743) (lf 3260743)))) (node (node (node (lf 92919001325701) (lf 756683904920084496) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879702695) (lf 9371765743541136310324) (lf 11879702695) (lf 11879702695)) (node (lf 5973385299) (lf 1157540564095877158) (lf 5973385299) (lf 5973385299)) (node (lf 9150697582724241866934) (lf 11140382742) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1187857) (lf 8855256894083166552088) (lf 1187857) (lf 1187857)) (node (lf 3825639465) (lf 9371873840927309676616) (lf 3825639465) (lf 3825639465)) (node (lf 122610245066907) (lf 9126985736) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105473) (lf 945846087204503574) (lf 2105473) (lf 2105473))) (node (node (lf 120409073868947) (lf 9371927859933582409756) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819226783) (lf 9395511308) (lf 12819226783) (lf 12819226783)) (node (lf 9445732885817342951584) (lf 9076437672385918910476) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3195173) (lf 1125990074983792676) (lf 3195173) (lf 3195173))) (node (node (lf 30239724216359) (lf 7379517376979811090472) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044953874766045382) (lf 16375619700) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 8523702351) (lf 9224479999337111142412) (lf 8523702351) (lf 8523702351)) (lf 3359067))) (node (node (node (lf 15944059559947) (lf 8043483056850111528976) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879702701) (lf 9150422830154240180278) (lf 11879702701) (lf 11879702701)) (node (lf 47834326425623) (lf 141303753916466) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 137449289236506) (lf 2056315) (lf 2056315))) (node (node (lf 6493974569610265067656) (lf 6715326497336932417564) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 33539064487963) (lf 9372062995410194464846) (lf 33539064487963) (lf 33539064487963)) (node (lf 8389369885) (lf 1107960283042856968) (lf 8389369885) (lf 8389369885)) (node (lf 3285391) (lf 1108000964973576214) (lf 3285391) (lf 3285391))) (node (node (lf 990895282853224602) (lf 8043564129339985739806) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105535) (lf 1125988426924900364) (lf 2105535) (lf 2105535)) (node (lf 16577781927) (lf 76969169567756) (lf 16577781927) (lf 16577781927)) (node (lf 3522861) (lf 945847186716246054) (lf 3522861) (lf 3522861))) (node (node (lf 31338833174565) (lf 9150512894450206359592) (lf 31338833174565) (lf 31338833174565)) (node (lf 1810637) (lf 141300532297750) (lf 1810637) (lf 1810637)) (node (lf 16846348531) (lf 891790796242731022) (lf 16846348531) (lf 16846348531)) (lf 3260771))) (node (node (node (lf 112711552835717) (lf 9371765723749927010320) (lf 112711552835717) (lf 112711552835717)) (node (lf 33538661834789) (lf 9371909859828724056118) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777753) (lf 1157560358258262098) (lf 1777753) (lf 1777753)) (node (lf 139105067229371) (lf 13288128562) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 31337759301641) (lf 8043555121041219354652) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094074909) (lf 9372063014101892137072) (lf 4094074909) (lf 4094074909)) (node (lf 8523603999) (lf 9076545756577952743432) (lf 8523603999) (lf 8523603999)) (node (lf 3211535) (lf 9224119719063502241818) (lf 3211535) (lf 3211535))) (node (node (lf 999887088878043278) (lf 7896044219945569435678) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1630279) (lf 891801246435426318) (lf 1630279) (lf 1630279)) (node (lf 128108608430249) (lf 738667308058443788) (lf 128108608430249) (lf 128108608430249)) (node (lf 3375425) (lf 1107994367903711282) (lf 3375425) (lf 3375425))) (node (node (lf 97318121808009) (lf 9371756733043346669614) (lf 97318121808009) (lf 97318121808009)) (node (lf 7583965257) (lf 891801247240732698) (lf 7583965257) (lf 7583965257)) (node (lf 9298276040563618513108) (lf 9076536752677232869390) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3506545))))))
set_option maxRecDepth 524288 in
private def p35150 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e763ce9055901a1c023bac8390ee9414e416872aa0a30d543fd87fd0f09413e3d8904d901a2092825c22b010541262aa854895f7406c0e14ae18fb6150255bc74d0e271fc438949d18d9e1b2c3648ae10b762b6a4e7c53b06e60dc403c80e28cc31b2c36486610cd219bc3398afa93931b3c36689d11392159c4e746678bc2402a330c6cb0d9219845578667156d1986336866115591d9e3b38384a08f1f243d046e78ea2107c37387b6a08b005405b50439fee1d1a820c6d90e4940ce36786cd206540fe3738750a07b1d4481dc38920731b9c3d146d78dae1e6c1c4472382ce04bc05287230dff208c37f50078336401c0e3500583360a848028ffc8ecf1e843e4874e8dbf1d9c36f90378dba000a81ac6cf0d9a15ac2b68a84a06715ac2b68aeea063117463dc389083e2ff63cd88230f5d2d4e0cd86cf0d961b2451c868b0d0e15142a385db0bbe178c63d8c5b18aa2ff422185a90b560f541198b5300ae3ffe1be8fe38f1a1b4c368c6d1000531ee16e8c7b05ba066c36786cd0d9616a42d5900907aa08748188fff18561d8c369873d034a076c2c68fe2a063066c8198ff11ff240c2819cc2f203a3ff43c688210ec540c60cd903098f7066c63d8c7f1ffa1d8c369873d0d9e1b2c2d59009043a308c818c28103513ff60cd8ffc9fff066c7ff8c5a889f113c53c47458dce1d12817c3d506f940b67ef87ac947328e45d5502586da0d9c14650098d9e1b2c8124fd380063f4c0d44c8d8a6e14c42264a39898a128c36586c92012151c34482dd147229d45da4a6f8b8616ec5374a758a8e150c0cd86cd0d960db41b3902d083e107422b843d0bfe40bc13c87650ece1b5c36f87490fbe40545c58a750aae32140e281db1fc6079c59b800f051a06e253ac1bd03361b3c364836d06be0abc646845d18da0fc480f860d151229d42da8540a02b066c80a502f8d9a1b2414a82a10c7a3232816c5470a86066c36686cb0d921ebc3da86d70dc61e6c3b4827904ee0a54150827b0c0232342ae85570c7a31b46428fcf88ae404a572c5eb0bd209dc550d017083929463e487b494730b74550854309461b3c36686cb0d9228e43b387690dbe1b8c3ef87b5083a3f3c5288ae515fe16d48118ade95cb29442f386cb0d920db41b385ed0bd2295e1468a5694a3179c36786cb06da0d9c2d985bf15ca17b42f4828d14a12b9636786cd0d96408c56c4a3985ba128c0cd86cf0d9a1b2c364827715ca40b48178afd160616ec8088a38a05f17b48155029a0521502816c5ef2057150420e90298fbe409e3f887b295cb1b3c36686cb0d922b9481385b72052404451d50298bce1b2c36485370a6217b42f5844f15d1409e36786cd0d961b2457f85eb16012b962f386cf0d9614dc29885b30b82409c2f685eb089e2b92813c6cf0d9a1b2c51a9011842216aa550c5470a86066c36786cd0d961b24550855d0aae319463c9011052a18f422b90130f361b5c3b28ff11846409611685aaa0270ea41c3501183361b3c36582790eca1b5c3a485ab045a07140f18c22954306f40cd86cf0d9a0db41af82af18fe0a8413c87650ece1b5c36f87490f36202c3ef901118f2191c30b8aa1150940462a1819b0d9e1b34364855918ca07140e381db0b2a0e941c285bd0b862a22804c4c5037a066c36786cd0d961b241b6835f202615142ed85df0d0a0abc8048c7f18f60a848088c65204a407c3238c790b1616341d281db038a1d243a786d70dc61d943d08275070e17ac3068a8ea04b1b3c3659023879616a2808c1bd06be0dc480883f10496086a808cc7f054206f41af836d055e066c36786cd20220e9480f864718f216340ed81c50e8e1d2441086d70f1a1d941bd85ed04e9407e36786cd0d922a3454285b914e1404629b852908ee0e6a804c1bd06be0db4157854509461b3c3659011201232342d483d50796407c64686cf0d9214dc294847318da117453d8a7f204316e4536501f837a0dc41af901f083e1eb4369821b0f1a092c1bc801d074a0e7a80fc46117d1402680881bd06be0db41579008a03b110c1be50098336128c80486df0e9a086c11a81c6a0131b3436587670f6609d4804841ca03715043a488230fb52a862d98540953f1b343658a9f0bd62a82809c6cb0d921a2416e9012a033107c13c90178f6a1f243b450158476071a809c1bd03361b34364836d06be0ab431d9011202609e43b286d70e92066c36786c9038e17042db8a88a027066c7f7501185424002807c1e3038940360cd82a11fdf15047f78278a0171b34364836d06be0ab431d50098bda17bc54550078e921b5c3b2827884e7066c1399005838e400e7df8764a0030a7c5f64fff991a3ff615082789ff71f7c2a04ff98ec63fde410873c9feb3fc47f785409fe71b34365836d06ce0a243004ff1850209da7f7c7df1fdb1fc43b346d9901a1b627f5c0d9002a02e27f4c61314753f9e3088ade9fcb00740054fe39856078c6424fe18db2000a7efc8210f193f7636686c908de18e27edc1c71f933f243a44fd98a821f847ebc6e30dc2000a7eac0031fa71cf441086d09fa300540054fcf833615027e6c3891f971e6c7e4c6d70dab1b540014fc78a820e247e2c7db1f87208c3cd46db8db61f763ee85409f8320343ee4fbf90461d22527c6cf0d9a15b42b58a4e9f7b066c0e34fbb833a09ca7dcc19d04e9) (ReplayFast.packedGroup 6 0x1c1a1c9d0eb0d921b3c448909b11a60e4c8388acb004e43dc58a8b290d9e1b2429d852907ea0f9c56e50f780121b3c366837106da006c5358b1d040a43bc2a785570b1541c636486cf2136234c44890eb072614dc29d83c08727002400286cf0d921b34294837306e20db41af801d003e06141068205134e15642a783930b162bc483880ef15ba025c5b550eb8d921b3c4488009000a426c469818d00ba27c4012825921ee432487d86eb0e12035c06783f9011a2b7483890eaa1f7096401286c90d9a1b3c57f82c90916063435f853b0a6e1c743a98819020a43ec1e3856503da192c0de860b21dd43ee00480050d9e1b24294837306be41c400e8add162a061404b89a6a1ef1b24367889113e2096484d88d3004a1b3457f82c90916063402e852906e60db41af80150032005c0c289a721ee035c38486eb0e3a041487cc0ed055a011a87bc6c90d9e14ec29483f907ea2b7287ac18d020e035c879c71d10361c22878c53b0a6e0dc41b6820d078e4322877c6cf0d9214dc294836d06be11ec15a90ed95e203c402347bb8dde1eea1c9c6cf0d9214ec1b98371072e00641c98add01ca2b2c4488027012e2c52875c6c90d9e14ec1b8837301ca224429b840107822b2a3b8c8390ee143a61648649020e439e40e90e58faa1c7a867c3ab166d42ee00d800a98b70c1c0ac41138bd6044a5f4cc5b188a0db41af8be9055a42ea46ac6cf0d9223542b390ce91ab1b3c36488d51595438e290870b8e3a206c3e746ed8dda1c2a870c8390e69437e0838a8d02b1437630d90db8eca202e411880aa1b30b947f750d78332067460e50d58546011a869c6cd0d92157431d50cb8aaa1802304c6090762432a868c0e71121433e2b689f091ab15a44ed48d191aa184446850cd88ea18e2865c3ab18d1432636786cd0b261b2457f88d313e22b2c2b6802b165d400662f90011891431e36786cd0a7614dc1b8836d040a0f042ad858aa18b0bcc10d50c386da0d9c14450c186fa42cc0d350bf8d9e1b342ad90bd83fa163285dc29f008d1c3e378870e902b1dd440a50b99f8a150285bc6cd0d9614dc29886010c06177422650b58a760dcc1b8804501cd42a636586c90542324c853c68921330bc45a94c858a9e1b3c366855b03e61632547c2a1008d1f663ec8540951b1cac416871a95131bb43fd45958bce0a4a2c9c5950a86164a304cb2907522cba301c6090a8a180a53cc011001529ae1b8836d040e083451fc00f1fa1245e2ee854891833f7c3cc425b88c629fa023c6c90d9a2a343658a8f0a6e14c485480470a96154464285e908aa29e2023c6c90d9a2a3429b853104b6011c242844d14f1113e12e84030ba5044e180869a808f096c36786cb0b5216ac364853106e60d9c2278047122e02040b14047a1521b243668a8d0d9e2a243658a8f0d7e14dc1b9836d09be0c1c34d887f10560d4416382c90dd2271c46087f70226174c02383ff14d5113e36486cd151a1b2c54785370a62179c2f4844e90ff0c1c26f864d0d36205c3fcc82d1055096e36786cb0b5216ac85486c90d9a2a345448a8f0d7e14c41b98367214e271c163825b147e42d4326881710321ba4375882b0ff2174c28d84030d3621fc1838079213142d636486cd151a122c84d88c0947f1b2c36486cd151a2a3c1b683670bce17ac51f9009052542ae29d837306e201e407344d78bd2121426b864d088a1ee440b50a78d9e1b2c2d586cd06da0d9c85585dd214e1802859c7430f2b1f243ca50ab8d921b3c36585ab06da0d9c85590af147d42ae36486cd151a1b2c8588a8ea1531b243668a8d0d9e2a24365853b0a6e15942b48567138e29ac85490b30aa217742d590ab077d42ce36486cd151a1b2c3678a890ad2271c1b690b50b56417436486cd151a1b2c8598a8ea16b1b243668a8d0d962a3c1b683670aa60a2c859ca3f216317ac5e050af835a0a4a854d0a90d921b3454686cb151e14dc298844b14f217a45e050ad8de21c82854c6cf0d96154485485aaa1571b34365837106da15243008561035a081a854c5370a62113436486cd151a1b3c5448569138e1b2c1b683670c12429e0d68288a14b010c0054bb99792191c5dc5053a0a6205a851c379214315043c6909f90421f6284ec5530b55426e29b837306da043a84cc163122d425e1b3835f16a60bca84ac5e32115424e0f189f0a123107c36ec0030f661fc436e508f8a7614dc00683c88deb208437a508da036071a845c6cb0d9240e626286868ea31d4481c8386a1130a7c803508781d2002a842c6c90a1a14fa841c5850cb9420613381ad0409240684082fb05ee2402840c8fd060a2492541c40d0781298e308860d122e298c0908a82a0ff0d7c2948182a0fb04cc005507b8326057a83cc5db0a9141de2ef82b097432e845cf8374a0eb1e041aa5073840a083c2ad81d8a0e30e3c005463d8c7a151c320506f853e39ea836c6f10fad41ae0e482aca0d31bac40c506786aa087c3c09065905a1d5a0b0c19309de02040b047b9905a1ee23e9c6ef0fa6148241bc839106d1c4641187108f6304bc3d88725901a1c92831c41701d52d2e2c4865c96932d2c5a48374986330c46198374a0c30654088853706e9417e2ef8548a0bb06b4188828aa0b7152c2a450598622099c1ba410b832a042a82bcba3174e0dd2088c195022105f60c8833702f9)) (q (ReplayFast.packedGroup 6 0x2a60cf80350dd21dbc36586c90d9e2c0418386cd15fe033c52980a90bce4092067c5eb05860a0a054c6cf0d9200d4374882b0d962c0418384df0d7e1a6a053c6c90d9e20ac3658b01060e137c3668aff0d7e17a434d40358d921b3c0c586cd15fe1c6c84d88d309160b2408140338d961b243678b010d9a2bfc02e909b11a6063424582c9014e088c05380a90d921b3c06789a70066426c469818d0a620dcc1b3815f022a41f401a800b156a20a409a83230de62be439a84f902ed00d636586c90d9e2c043668aff006a294c2f58301015200cc35f907d00162ad409a8af909a619ac34b40a78d961b243678b010d9a2bfc01a8a530bd602a406789a70066426c46982c90916017435f836d06be03b402382b10c16192440b86e90e5610944a08305001603a40534425831a137c62d43058a620dcc1b3815e849f2ee45e04035806a02a41b68367204a0a242aa822b036d03460c690de806b00d41b6836705120a3464281f1035a179c36586c90d9e2c044fb8305019e269c01a80330d9a2bfc84d88d30592122c0c686bf0a7614dc1b6835f07922b2c3048561073e03440e48a37065a093c1aa87830dd6206432483938c160ac2068c6cb0d921b3c5808305019e269c01a80330d9a2bfc84d88d30592122c0c686bf008e0764076832901a2224412b8027046f0d54082878302af206c38e40d18a760dcc1b880ad01c902a61b8836d06ce004400680a901a2083c2a68131851242da054c6cb0d921b3c58086cd15fe0db41b380a881a3003484d86cf0d9a14ec29b90c9211e0f042ac854d0b19033e1b6835f01a20ac401a80330d921b3c84d86cb16021b3457f853b0a6e0db41b3855f019e002c008800d0512294c2f580a70bc23f741e08acb21921824863854d219e31b2053c6cd0d9614dc29880a7089a180a067c6c90d9e0d7c29483730302045430586cd15fe426c46982c90916063402e86cb16021afc0678941014e137c18385e702ae414c32440d1806a1b2436680d10abe18ec2ec80a78d961b243678b010d9a2bfc1b68367051a029a068c047006a00cc36486cd0d9e2bfc3658b0106da0d9c068800b002200345e482890c22294c57885eb0261088e4a084df18b62a34081421f8f060d52098c5370a520dcc1b8836d06be061423d856103ae076410780b3073e160485b8bc081a31b2436686cf15fe14dc294837306be03443088af108ee03a40c040d18d921b3c84d88d30a6e14a406880e917da11dc10f40d18a520dcc1af8180819f14c41b983670262057a01bc2f3156900d606780330d921b3c84d88d306da0d9c01a800b006e034414686cf0d9a1b2c36485370a520db41af855504460ab42ff804701e22bc4212847521a611da068c6cf0d9a1b2c3648a5301a21554111860081a31b2c36486cf16021b3457f85eb17d100de36486cf0d962c043668aff2186294c2f58be9213600d436486cf11a600dc01980cf0016430c06886cd15fe1b2c29b853106e60dc41b6836706be180c11186010a861534103844d009210a4074842520160364343815f05e62bc41568b7114c62e3a068c6cb0d921b3c58086cd15fe294c2f588d30a7614dc1b8836d040a27c486480d1044618042a683c884471b3c36485370a520db41af85d90bba0ad423b90ec843f03c457840d1988a30ac0f08b36819f1b24367909b0d962c043668aff0a7614dc1b8836d06ce004400682052192423c1e085590b1a1534054c293014f42c45294037806a1b24367909b11a614a41b9836d06be02340c290f9134d00d61b8835f014e092c01980370d921b343678aff2136234c164848b031a01741b8836d011a00d4011800d01b20414448804900961c741dd86eb040e1c2411580cf04ae27da01ac035043e2c745eb86cf0d920dc41b68be7041a02a2053cbd70d921b343678aff2136234c164818d00ba1b2c58086bf146e08ec11c823716d6029c01a819f045627dc18290668153079c4f840378d921b343678aff2136234c164848b031a1b2c58086bf06da0d9c01b8023020a1c7c377881d0152159432685e70bd60a3452940a98d921b343678aff2136234c164848b031a00dc01181050e361ba43ab8bd706e20db45f380a9040e424c5e940a98d921b3c02e86cb1602067c11589f7060a088a01bc35f01520dc4125803681532f5c5ef909b015208d406890f1006a087e2a7900881a3023401986c90d9a1b3c57f909b11a60b24245818d00ba2134011800d01b20414448804900961c740ed83a50dd6070c384874f01a21b8c1fc87a1070902a636486cf146e00dc053c08d0d921b343678aff2136234c164848b031a017401180d9020a224438e82510dd61c240674037806a08ac10b4035963a2f5c36786c906e20db41028bd303c227c2019c6c90d9e426c46980370066029c054821700f20f3a019c6c90d9a1b3c57f853b0a520dcc1b8836d06be039400b80350066061446a8593134e43e45f340378d921b3c1b8835f112243ac1c98023002a006400b80371596100410f85650c96092c51b464b8d921b3c294835f06e606144d386cd15fe426c46982c90916063402e86bf04a2025406b8b6b0e1243bc375860b1032192a10fc6c90d9e22448758393006e2b2c200801700460dc41b68207033e1b24367909b11a6063402e86cb160208ac4fb830504ae087c06b8757105a) (ReplayFast.packedGroup 6 0x31d46388c3b151e314203dc35f06da0abc3678047162a1aa46268c150336071c565874f0f921e843708389000616e402b811d16c201ec48a4b159926312462f8c1105ca401a581c35f0a6e14a41b3821b05e62c060748af988f62be2549c9f3152631c24f9ca5713e52bd636686c90a7614a41b8836706be2e545bc8b7d03362bbc12583f50436165c16e82f315ea2e0c57f8b0108ae2bae575863c9603066c5334aff89460f4a578c6cf15e12bd610d82dd16fa03a457a8afd8c6e2be257dc5bb15b1184636786c90c22286a57ac6cf16d60a7c578d00714de011a577caf117292b4e11a900695a300dc23a863c959b1b34364803315ea159c5634ac394da183c5694ab18d9e1b34577860f14f52a4e632846117bd295e22e846317c5279e36789e6946b2b445eb9001054630da4f7c8d50d9e1b344f6866513922ac42b68a9293db1b3c36686cb14ad06fe36786cb037e16ec4f7866313d927ce63f845f17d91e36294853708f61b3c63a8c8919262fc446a84630f1a279e4f390331585235636686c9006623544f9856b1599285633d904f083d284e4db8a13146926de2b4856b142926c636586c9137226dc33189b0936728d44d98a138ada284a57cc547098e10ea578c35f06da0abc5bc8b8f16fa2a3e3548a8e95db281464349eb8d9a1b240198af50ad227aa572cc9318ea1b3c29b852908f62fc423182a314f529d65728a748f1b150c36786cb0b720e243cc85a910420f543c68a3695d70a547f74ae988ae3f32534c6690cde17b2533d029083d271636786cd138a40d4533856914d12b9e3da841e95bb324c6308c830542117437381c695a3400415082a517b52b2e649900518c12b2662180a9200e31624e2c6cf0d9a270c4e28567137d277e80d81c493bb27744ef856713a527ce36686c911aa27ca55ac6a90b950f1636686c90789283e36786cd143e28742b38a0e940b2f9c62c86a921a9184656b85bb15a10f161e286110c1e183450246118d921b341e280470c2228ca3f6c8230fd92abe81e81c693d3159c4f44a8d85423152531caeb0cca2bb23f1c7e30a812986007800a94af2bf44f7856d1591294e365804714b6198c53049618ce219ac2f648738b7221cc04b8960946f0ea41bc4a318b8616f4019499783362bea4aec6cf0d9226644cb85bb12b91c062a08fc507091b665078abf0b762ae2029c167014a000c36c870080a3014c00280508f4f062c16281068e43041c1d987a70e412826013825700ce43d24fbc26901c5269e28286bc878b28247f48a3087870f0c29a83c4881b1034271853e92831b2c16b85fb0cb1058e0c98162927f0c1c34c4927a1c21c6238fc5df0e3d23ce2478509080e14fa469c18b0606019c0ac48d1850239fa095c003208204aa385c2c909161484385810287270e4c5e048918bbe1a22426c751038920ae122821a902f157440b48198aa640222f6c3930d961b243668b030a6e14c41b683671782115457485ed14ad205e2f08fdc8f4f1e2c3d342c7858e07b23c1c4d901a11c363ea870c8f03097420180d28edf0dcc29d837101ce0054071475797ce117c63c473b8a7614dc1df4735801a002a398c5dd1fe51cae2ec854d0e3f155c2a4457f8afe1522371c4df18b61c7c34d43938dc60e4a38fc8330e3b1f5439846f398be406463f46f187460e742ac83c88ddf1b3c36686ee8dc708b437146ef8ab21632375c6cd0d922342374c5d90a911b8e2a8813186da0d9c09846d38ac2192e2a885488193032449f8927024e23ca064c0c91312046c55746098ac2092a2cac3f107a5121636586c90d151086378873a87271b3c36583058aa216aa0aad0510ba503260908119134902a66218c87006b0a8462c40338d9e1b24298837306ce00cc01a81631281029e0c58154806b1b2c36486cf16020c1c26f86cd15fe14dc1b9836d006a0454053802301522b9c064848503160b240aac107151a0552111c7ad0da61e341bb40a78d9e1b2405380a915cd029e36486cd0d9e2bfc1b8835f06ce0db483088d30592122c29d83730066039c44886cb1602062c35f85370bd2029c374871b102e041c32680270aca0f2456540a98d921b3c01a80a915f2131c6464177883a057e3d680cf8da61e341be40a98d9e1b2405484f315e214dc29484f515ba0d7c1b984f9134e06141f88475006a02cc23d85e1094603a421c8531042e0f442d2822d1fe61152054c035022a00cc36786c90a6e0dcc1b6810f1686033c469403786da0d7c156855f056100d601a86cf0d961b24294837306da0d7c0c089a701522be408d909b11a603b40238037182a41dc34340378d961b243678b0106ce0d7c32f866b006d033e36486cd0d9e2bfc164848b0d962c0418384df031600cc35f853b06e60dc40aa872b0dd21c6c3e681070a42008c06590d0815302a45ce40c9821e234a054c6c90d9e0d7c294803506e606044d3816903161b2c58086cd15fe1afc29b836d01922b9c2f48485021e02a4469802301da43a41c9804681931b24367835f0a520dcc0c089a70a6e14c41b6810f11a603bc5788421089902a636486cd0d9e2bfc1b9836d0a6e043c46982c90a760dc401980e711221b2c580830703161afc05386e916862c643c080c906a900d636586c90d9e2c0418384df0d9a2bfc35f836d06ce00d4374882b0152044c34d859514a5))) (q (q (ReplayFast.packedGroup 6 0x245410d81cb039a14dc294855f08e6156c3c64a2187ce31a23c6c73b0f19279e5618ad6922b18dc2af8a930a861b3c365901112291e363c686eb15d924561b3835f05e614dc29486370abe11cc29d803f011a0fd410b8611079e0f4c4e7813d013f26dc04cc099013e219a31bc637122926ce36689b293c302341af8371049614a429d83f50d9e1b3462189e90db223544ee88258b7620924eec6cf0d9a277248ac03f011a0d7c1b8824b0a5214ec1fa836d055e14dc23986cd0d961b2410d82dd13ce04744f087610ede0f9c0cd823b078a288c50f8a2118be245463f49e7807e02341af83710496086c17889e7212e27a24f0c08d06be0dc412585290a760fd429b8473023a0f9c30849cb93de1b3436589e10cca272c2b48a9a8edf31d43b78c928ec31d846244a1ba15231824f3c5470d961b2434382f10946425c61d89e7189127a61f38c3a936f1b3c3648a1b136b28bc2dc8a32936726cc4db89b50ace26aa3b0cc3b08ba30fa375c6cd0ec21baa4f3d031187d1dce43c809512dd1dbe22e8c828ec31b344f3903313d11cf61b9853706da043c028403f807e2d9a11ec36d06be0ac20d5c19d04f100fe36485470d9600fc34482f10a520dcc1af81810d92151c365803f0d0e1dbc344403f83560d9c1af8761048a1cf410d82f3007e157c2b085370a522be201fc35f0356157c1b682b103561d8412282170e7a006c00585610ab61cec1b3855f0a6e14a423981bd06e20db40e881af041e00fc11e47618a8e150c36786cd0d962e545be8597033a16ac40c821d16ea17b413d82810c022e2a39ec0090356157c2b0855b037a0dcc29b852906da0d9c1af8245042e086c179813f01d204e40878473006e02d40e883d100f242ac85a81f1047b0a245e483c5179a28143548acd008e08f452b82a317bd1bae4f38ac50ad227522f6c1a9064f150484f873c849f0664860423d8d921afc2f68033008e1bac1298327031a0af411e87610ffa1e143b98355054e0c040788a4c8357151c36586c9155e06ac2ae824f14e62bba52ec35f06da0abc51a8a5d138a2bb2539c55914d615741af836d055e1b3c36583f1157a2b446498c4918be28d45788665150e16e45394ad18aba0d7c1b682af0ab21b3c3548c4d1912318415089c5203e0e44306902114f52af62ae835f06da0abc51a8046806b1aa402388d5006a310a127c1ab0aba15642a385430d9a1b2c1b6835f055e2bbc2ca83f1157a10a451a85ff049e407a55ec3cf07aa15741af836d055e00242ac85470a861b3436585370a6214a451a8477073a0e9422685ff1032407c55e8c891926191c6474abda1ae2a062cb90a294a7294c4b086cb008e294c3328a8095671aa406441ab8a8e1b2c36481ab155f1a24553c2f116a62e9a4f0c9e10ad62af23b7c5430d9e1b2c2d485ab04660f2c10880bd0ede02ea0dfc8d5037e2712552c5bb0b722a8e81e8fbc8db31b3c36486d8951f1d9c7de46db8d961b2436d8961154e198c5524a63901a1fba521c1e313ad284e02385b914f527267df878e904b15b456c46db8d961b245318aa284eb19ec36d882483572bd413a81ab0c6d26f60ce8fee9363165c2a0473186da29d2370c3e507a518de36686c90a6e14a456841ab8aae06ac61d8c6918a218dc0748a8f14d61cec4e2829f17bd18de63a8c5118760d9c1af82f31802086c172823521122f7a0d5c5570a861b3c36686cb0d9218dc0748a6b0e762a3c31e845714ba1b840d58c43186e23544d889bd05ba1cc480889b38d9e1b344d94731986e06742a185b907121e6c40c88230e6230643b28ff1188926f6535873b1886235461b85430d960db41b389c904e2199440c87310516290c52789bc936306742cb845714623f1a0d5c45701d21cec53585430d9e1b2c0d58c5911aa2acc4d8901111aa1b3c3668217155e26ca4d8c8d504322abc4f741ab81d21cec53585430d9e1b2c14f8be711aa2acc0d590110d9e1b342638a13136106ae535873b053e2f9c46a8219139227bc10e82710b720e243cc881910422f4c39e81e303552ace26381be8dc3115c4e28c4318b2066c37082dd200e09e45188a95a0761daa52ecc4d191229744e24a8f81d22bf231bc6cd0d9218dc01b863c93e7066c84649ed85ca302a31bc36706be155c1b8836d0c6e27cc82b835f08ae0d9c17982190d9e1b2c52e8a8f18b22a5455789ed15662724331842d155127b636786cb12c2199457b842d14d61cec4f64aaf833608742dc83890f3220644108c1d0e7a078c0d24a9598b20dc41b68819040e1cec46a4a8f853e2e624e4c6cd14d61cec4e489ef0ad615a454a4a759032081a52ecc61053e2fc24f9c36706be0bcc3708c4d186e2fe43d0c597033a4362370c04708ae086c11a86cf0d96066c0e3874f0f921e841c4838707ca16e41d28a5d150e199464489c507a610b453542758d9e1b2c29b852906da0d7c157811d04ea11cc51a89f3008e29f453d86e110861aa42dc85bb155e3132370c35f06da0abc0238c931892317c63f86e1008e066c36786cd0d9608d42dd821b150e2a1416e89158cc629d213ac5370a522c0413a46e18cca401a13acb03046a0d7c1b682af0dc228d42a385430d9a1b2c1b8836d06ce0d7c02386a9189a31840cd81c70e92208c3b2827504f618046478281103230c2370ca35162904761af836d055e) (ReplayFast.packedGroup 6 0x42e213ac5970d5209d2067c3910a8a0f4c1e8843908760f941ea843d08ae0e240678798936f31a40de853b0a6e0dc41b68c71136b1aa440c8207077e2352448ca3121191cde39b89b4872306f401a83910cce1902330cb5305e21b2c3648890872319841c880e9037a14ec2949095104e0fd4535873b14b90e4684b81bd16a60d7c1b682af0cc200d436786cd0a92177410d8235072220942cb8c611926323c1508647008e16cc5424825837a066c2a087db10461d2451a8fbc8e6f08d440746618a6e14a423981bd03361b2c1b8836d06be26dc1578661022a086c11a824b011a28d45498047038e296453e874f064a199417d87c905ce1c543bb882d0e6e203c6388b0b17be1abc0bc80fa901f06f451a835f06da0abc29b852908e62a4c367880e8cc306f41af836d055e14dc2948473033614c41b38b53099a047410d8235072208643308c61182a324c565876f15ba0f44150812102c22442330c5290a622d4c26681bd06be0db415786cf0d9a198436d8a53104a304463f8c5f05ca12ac5558aa90ad2265a4dbc5370a5211cc0de86cf06da0d7c157909705e204744da8235146a2a4c407ca13101d26d60de909705e214dc2948473023a0d7c1b682af05ba26d44db8a31078a317c51a8af0936f06f408e85370a5211cc4da8a930c2126d60de835f06da0abc29b852908e61b3c1f28a351526203c4d8c0470b7629ea4d6ca9504f126667e187648c8300d436686c90a6e14a41b6835f055a11d432045ef9892067461d86cb0d9214dc2948473187e1d841c4879b10461d943d7841f0836128c2f7827705ba25843458c4c8bdf10f436686cb04f6180c62286470bde2bca4c9c2dd200d223636586c905e228e4345482588ba2a32407ca3515262a8a3c6c03520b51c0e7e58384872332241c88c588bdb0d7c1b682af146a011c84b8b530d9a1b2c58a880f0c1a118c545866517e106be3e48702813306642f6403f88c60e2201ac03f06da158401a83710ab229d201fc5290a7600fc046878d07ea00d40e580990436209c0d7480f86be0db415786cd0a6e14a451a847b008e29643068a5e8f1b00fc04685290a760fd404c882706be00fc0468371049606bc10d46eb92de025c43c4613803229822b5c999012a223a029c05900a500de36686c9006e3f9c02340378c1a184c5384035813200fc046853b0a5200d42ad856107ea15ac5108c59006e08d4413819d007e302c02c805317cd00de01a855b0ad6157c643821b035e0bc46448037140915ae01a85610a5214ec01f808d07ea157c3758c7107ce15ac04f46eb806a1584294853b007e02341fa86eb11aa027c3c683e70d5231d2375c0350ad715842ad873a806b00fc046837106be092c01a439193da2b22054c6470c31027e36789dd013e15b42b48ab8813f1b3c3668ad90ad62aea01ac099007e023436786cd0d920dcc10b8035015215642ae8c49190e08ec4d9838d02720f3c41389cf20fe21cc04f40a9806a00fc046853b0a5202a44468c490aae0fd44f48139188502a601a821b007e209461d8c490aae27a44f083a50dd500d604c80a9101e0e4484a80348723182c1b6835f055d00d62ac83c5072226cc01a8c88901f02a4305803f011a14ec294836d06be22341fa89e9055e203a446c21b013200fc046853b0a52425c1fa8827898e0f4a407ca010d9a1b24511860f143d02a610d803f0d9e1b3405485590b260e944128c3b13d21bae61b8385033a1e6c41187db035e0bc44d88c4c835f0d9c1af878d05e502a6305821b007e02341b9880f104a28c405481af05e241fc5fc895d02ce2f5a054c38d01521baa412c23b007d203e30585628f1b02642a3908a8e631fc440741a9833206a236cc7f1104d04e636786cd135a287c2b48a1c813f00cc51d85691371026604c856106e215641b68a75007e023404c856106be0dc4125821b154e02642ae835f0ac20db41578139007e02341b8824b04360b7404f84570ab206bc1e28c4918be28d480341af8d9a1b24518823b1886312462686a900662b7c2b489e2827300fc04680990ac20d7c1b8824b042e15641b9853b06da0e341cc8139040e083411581af01c6426c0254139807e023404c856106be0dc4125809f08ae15742ac836d015208ec4d9878d190d02a61b6835f1886312446a8613055e271204fc03f011a02642b0835f06e2092c2ae855906e614ec29b852906da085c10d86d90152081c106822b035e0064071800b027211dc1f2809e82730dcc294835f0272060a054c6d907ca00fc04680990ac20d7c1b8824b04360b742ae85590e620e4451889b3188631e41e9819b0946316405490188e631b6401f808d013215841af837104961b3c3648a3113691b6604c86d906e215842ac87308db300fc04680990ac20d7c1b8824b043615742ac86c90dd618441c886d91886321c11d8a230d52426464446d98db21b3c366882511a91bae01f808d0ac20d7c1b8824b0aba15641b6838d072a1bac6218c8704761e3615783c48c6f0db41b382890d9e1b343658ad915b642c452340998a5200fc04686370d92151c365878d0d120bc42af853708e60dcc83f8a93013120964ee8825141d0266294853b007e02341fa83cf0a861b3c3659011007e023410b89b7139e02644c9809511191e3631b855f15261e3248ac9ef11aa16e44e5478d8c6e)) (q (ReplayFast.packedGroup 6 0x1976366865c8d7b1b2435e465b8d9a196a32cc6cd0cb105fe0c8817e830706440c146bb8d921aea35cc6c90d711ade36486b68d6b1b2435a46a58d961a920b0c31702c11d4e40d87528ec30d54290906d0f111bce3bf83548cc30d543c587888c2300741d145ed8336403a04fc5411f821fba01bc037013e18442f0878c806f184404f8035006e04762f1905a806f027c330803680f7165c55a4037823a184429d852906e20d9c1af803707ea092c41390c4806f184404f803500f60f4c2f6861100f6209c1b3835f05e6086c11a8a3506be0db41578047203e2c5430680370b722ac203dc35f0c22027c1b386f3098e0bcc10d8219046a02c43b0807b001517b6215905a80f728d403d8b1508c617b45eb4761806a10c482d46f38c220f4404f80350d9e1b3429b836706be1bcc17980e90a96162c2c68a83002a4292379c35f06da0abc51a8a5318c222346264641846a086a308c09f0c2219042ef878c8c831bcc32047579f861cfa320c6110c82209461d46418c220d7c1b682af0a6e14a423986cf152628d4023884314f619042518a39189230fc2dc90308c831b2c364868b05ba0bc45a98c370b663fba308c09f0cc2190404f86610c22047239dc19b1099184630886f38cc2027a308c641013e19843084667880614843e887fd0ff6113a330c0350d9e1b3429d85370a96162c85f83c08c2314dc29484730d9e0db41af82af0c2231346308c930ede0a840238aa514f518461af836d055e14dc29484730d9628d45498047108629f435486650cc61bca2f7c2dd06e7087410c40cf8b7e16d4019409f9762033c1b986c90bc21b2c81c809e8363091400d80bc813f00d41b980cf0bc21b34364863908ae199c0d8809f191231645c38597033a0f9c7e3409f8a5214ec06783730bc200d433381b107ea1b34364863b06ce0d7c41382f30e76086c0e489150cc2027a0d8c0350a9214dc298837106da0d9c1af8245003620ac10b81d505e606c4074820f001600ec05a864b08aa04f421c40cf86e600d436686c90a6e14a406785df21990e460ce9018819f17bc06784570a5214ec1fa839119062e541f387de872314a429d83f50b2e0f4c2518391033a15043ed87e110461f243cd87b507120f9c20f8b82872331544488b7c819f14a429d85ef07ea0dcc01a86cd0d9218e42a280cf19121d5c5c383e707222582067c0cf0a5214ec2f783f507a6128c3088c8317e22e5422f88908c230dcc36686c90a5214ec1fa863d052a14dc2cb8611033a3fbc16e821b03920efc48a46118b2e18441f38b7c819f14a429d85ef07ea0dcc067837106be313461b8c3f04962de42cb83e704360b743b084570fbf2bfc63d4761833a1b343648aea8bdf00d429b852906ce0d7c2f782450036071c10d82dd05e611d43d983e50ec11ece1e9813d01791d8614a8761190631845f8819d08be26b23b0c2950b2e26f4308c6cb0d9231545ed845f18f60e243cd88230fb615044248663109517be32083738d961b242f783730bc640e21b9c5ef06e6033c29d85370a520d9c1af8c9319123134630880f033a3054179821b048a0fd45ca83e700b20efc57486108bdf26c41e984a30bde1d846438c79170e0f9c818476193620f4c25185ef0a6e14a4239876107ce2df45c18b8f033a11743d9476193620f4c25185290a6e11cc3b08c7f152631ea3b0c36d06be0ac401b466187ce2e522f7c66113620f4c25185370a5211cc0678c43186e1d8461f85ef033a1ece20f87b30fe21f7c39d85410b7e2b324d8c5290a760fd41f286610bdf033c62185ef186d184601b86cf0d9a027c4e581c90c22283c3068afa87231b3c36590110c2100de01b86cd0d92279a1b9c53b0a520d9c1af865f072226d440782f3043609141fa85290a6e11ec29d83bf0d9226c41b983e7171e26dc35483a9158d26c66438be70d52118c4d843738a520d7c1b9818313961aa45c78c1117da059c1d4898a93971b34364803315be159c55f49b5819e14ec29b837106da310c4da8c48938b058c4dcc233043126de5c7846316d5258636586c915aa2a643328ad6901f14ec29488270cc20fd236dc20f007602d21c8ca93072214dc29484730a76203c36d821b094609141fa896113631b2429d853715ae0f9c5c383bf1599203e29b852908e614ec16e866107ea0f4c251880f12c31aa463f8b8f11230f9c63d480f8b2e1b2456b83e7142a2e0a330c03506da0d7c15881c6872314dc2948473019e0dc41b68c4318921d843548a7513d509e603f800a838f091400d81d8819f1b2c36483910a8a033c0e390a718e9071e4078035037a066c1c880cf0cc21b342a286c90c760a5431c8457038e208c3b287af0cce151436686c9006a18e422b863b052a31846418279083e0b7425183d10b4a0862407c0cf072215140de836d06be0abc407909518c2286c446c04719262fc45728463154920964468b52901f14dc2948473037a0d7c1b682af0d9e28d454989b1101d1d26178821a819f0e442a281bd033600d436686c9019e26dc2cb863b0c720a5422b8c510cce31942a087e11fde1f244b08ae68e6f092c10b40cf8722151401a86cd0d92224406741c78336071a067c0cf043608d42cb8824819f425c39b80e9098e033a0e3c79b0e920e2451881c6912318ec31c8457052a066c2cb89b911220e224dcc5970336) (q (ReplayFast.packedGroup 6 0x20943428c4918860f4c1e2838b136504fe01a836d06be04fc2ef863703aa0aba09fc2950a8a1b2c36785a90b56086c16e8041026208741ea8037006a18bc1d183a107960fc41d2823d03aa094c09f90150e9e1e541bc423d806a18bc1d083a5052a0db41b3828b0d961b240ed823d0ad6205c1bb8c551906308c14089ff13f6198c4fe40418a8a1b2c36785a9026216ac10e83d5006e00d402081db045a086c57d82dd052a18bc1d083a50ad60ddc11e881718aa206c611462f8c5e08f231bc1310bc6151436586cf0b5216ac0ed83d5045a2f041b8836d06ce0d7c5da844317422bdc5d5456b947230aa1bbc44306ee1e5c3a2876b034a06ac60e4041946204c436786cb0a8a16ac01b80350dde075402085e30bbe15ac41285310a6e112c3668c431892311461f8b790c8e110c1f88ace8ad714c429b844b0d9a0db41b3823b045a30dc60c8c431892311461f828b037f0a0432384431495010601a81d5006e1bbc2a286cb0d9e16a41f181310b5608741ea836706be295440c821b05e601041e583f1139e435c36686c90ad60a5431e838b0e7a06fc11d8b4f164601be02a806e837f2e545bc81bf170d15ae09f823b04a72df45ba881b171504fe61b8c1910363112020c21b146200d4364853b0a6e0e7c3b783d30f660f2409e813f139e008c4ae800b065a010431b85bb04a615ac35f4a55806e179440c86cd0d920db41b3835f0516086c179882707e22bbc11d8c371832310c6268c49188a0a0432386a914a92bee01a8adb0d9e1b341b8836d040e41cc1dd858a93f328a451585eb13f12ace1af852903061b245ca8b8f15662dc2098c545103204c257cc5b30a812bde140824e95bf0694499c73f1f7e0712467c7d10ae9223e0f88af08d7f1b3436486bf0a620d9c0198adf111e233c0c7840301aa0b243868355060e058c4994af589461a1a579c3e3079d2bc600b81d495db0ea45744aeb91820e12574c385143a1e62573c3a921452b965728b2f03c62c8a572c1e103d6310a377c54b0ddd2b76168865a95b3086c1e780b315b12b6e00f81d895b30cfc0c14ad7892a12341cd45718c8e15c256ac3a50b1d2b4605e80b7159b098c0734acb88ba0e22564c1f314e6075c0dc82cb06760ac2563cbe717ca0dd2562c7f920e92b0e14a81d6957f0a840e24abd854a07123d2c7a50ef12aee22b843d08652ae60d98ab586c60da41464ab1854606aa557c18101792a9e188825f06e92a965ac8b5706e92a6e6028c0306e92a663238574952b0a840e04a93888617d2546c6470be12a2e2218e78950f1cc43a64a738ab629ca542c3ab19652a0e1d58ce893d711844f54a7d88ba0e1a53ac409073d29ce0f981d494e3128c20e4a6b88ae106a530c41b14bf0e9452cc4570741295e22b838894a71e541be4a4d8d1a1a2419e87b4948f133c1be4a3b85a2196251cc379056f42cc0d242b3856e0d641594a3385ba3ff2517c2351f79288e0f381c4897b0a941508ddc896712cc25e853e94433fdc4f44a1f8bc610ea50ecfdf06f1286e7f1837894271a9c30d4a0f8cb2164a504c5db140b15342a449f79fda09da4f7c49308ed27b615189b493d70a9407d49e983c206924f3c2a51f79278e38880fa93c31ce41aa4803900620424eec7390ef1274685c83869397128c20f49b7850206a24dac2811f7126c614a81db03ad26b61d88ce4934f07c40d949618c8e17ca49fc8030a8124565fe841a912303e43899036911b3f5c3b48fb890ff0b3415848738cfa1522426c7cf0ec5212e13d860490930eac1c3484388ba118475e483983d60692416c1db0349208e22b83e5074520860ed81d480df03047f086fb00dd206e140880f9f7220367fc81a8900b2b8440586189007294420d47fd9f860e1a3fdc15f08351fc62ed90488e43122439047ef880228223f3c5c310e51f9601a864a8e17063438546e383161b8a3f0c6c310fd1e0e243878289af1b0c26b47a7890e1e9a3efc6c3127d044e36281128fab1b3484147c985a641623e2c2cd20d51e2e3668b4a8c9b1b143264151831605420a9c18b02a505660c581588d671b0435946498d8a192234ac6c30d2906960cc81a4834f06640d341a38332068a06bc18f01ad034e0c780d28ba71b1c2e94107831a041a081c18d020504060c68100820b063408246978d861a5a34dc6c30d351a4e36186928d331b0c34c477b8f161dea3afc78b0ebd1cce3c587328f4b1f543e2477d8faa1e9239cc7d50e71000e3be80028ed71df43b547178efa1c5a38ac7c90e291bf63e486fc8def1f2437b47ab8ffa1eaa3adc7fd0eb51f0641687c08f5320b43d44777905a1dda02dc83900b51efe41c87be8faf1fc440247278fe21c9a37dc80d0df51f4641187e68f9f208440147cd90421f922a0c7e10a8114863eb85208f971f4429047878f9e14823c2c7cd0a411be63e5852086ab1e1c1aa46e58f0a0d5202dc6f900b5000e372800282f306240bc40d5831e03523edc19d1fe109de0ce8276838b066c0e241c1833607020e1c19b038505ee0c4817a8f6b1b244d3479b832e27da3c0c18f0f01113e363844e8f1b0b4c84047898022412a3bfc2d320b91dbe51889d081cf065c07340e1832e038206fc19701bd03960cb80e481c7065c071415d832605720c2c191030906060c881808baf1b3c2eb410d832a0432087c195021d) (ReplayFast.packedGroup 6 0x3ee240cc3a50709205e7ea89e8900b06ac3b28fbf20291f9e556811912791e4637f80a2864f06642f58327034d027e04f807a8edf110c1bd473d803e075a088c11106cd1c8e7fd86ef9fda3ee2367c79506f50ade15b837a8d9b08d410b46cb83361b2680d90148cf71aa450a463b88c2299a30ac015210d16ee02c87228a77131c1e8453792fe25ac07888a68a63198c4c4452993b2276c2dd89aa890b007c1d04423845600440db4393854620121b8c60b0d6506fe00781be86db178c2a443678d5218521afc1e3038506fe0f881b6835f2a8413b416183c60694067d043038500de00c8734806700cc01b404193960f4a01ac6470c2900ce019876f072600d40b08553035e01041cf83a3079e0f4c1d2845707aa1694251837904321e5c3c982dd0ed6409c1e284231845010629885370726179c0d7844b02c2154c019876f006a010410e85a5042212141e884a321ae06fc33d84430a761d0c0678597186506fe01a85410fb214ec7fb86ee819f06a454f8a691799010601983f10a6214dc1c985e7035e112c0b085530a5215142a586cf0d9616bc10c83d507960b7402083e50bce08d401a86cf0d9a1b241b8836d06ce0d7c86b828b037e18e431d838b052a1f14067859718622d846448b9518c2235402a82810b66286c52789ba819f435c7fd85411fda1e541be84431846033c62a41bfa1ae1cf4531836d0bce0d9c14587e70f221b346418c89192606fc630479180f6165c63f85410886294a39ec7910fba0df4221867b8b2e320a0d7c52902c2154c2a28033046a06bc33d45298d9e1b2c11983e30b5d06be1f883e5211614a41af873d0fe6298c3f681af102e061440c4817902e2fd460a859703322b8240bc817000206645e98b7502ce029240bc7dd0b2e209239ec3f107ca422c40b852906be1f9c0cc818510321cf403d882597e230540298b948e7b1cf45c748198a620d9c26380e902c6050a3f3cc2f00f630ca33dc1610a8a422c40b855300661dbc01a839f079e0f4c1d283d50b4a128c1bc82190f221e5416e904d179a165c33d85410d520664617416190320e4c0b086cf0d9616ac10e85a907aa00cc3b780350fce20941bc837d074a110c1cf8c8307960102412c82507261b2c36785a907aa16ac10e81610fce1e5c3c98745204e06a41408bcd18aa110c5388040904b0e4c36586cf0b520f542d5821d02c200d41b383710fce00cc3b7836d06be308c618844300820df41e587930746409c53547e78b2e435c2a087d90f2a3fdc1be84430ddf308c4db8c5482c31b3c36585ab043a16a41ea839300661dbc11a803506e20d7c40c82110a92178c86b87e707ca0fc41e5824b02c20e841d28a811866318414083790c5f42cc0d44161a1ae178c40b821d006a14a41af842f0c5e06140a481d702c2076c55986ef0b2e1f645708ff70fda069403d8c2e8fcf0e8c21583d28fcb0fc45794773843a06923b7c37106be007400f824a8e7b30440298bec8ddf30540298bf08d7f0b74344463787aa0de2242c0330d9e1b2c36485af0b5208442a28688808300cc36786cb0d921a1c2428545202100ce0208037006a1b3436488190a92086c10b87e50a960b742d283d1094600cc6158c270c6e30bc40b90d30c72308c14a84570722307231bc4a304360b7436686c90c8e18dc61986a9109e09d231bc4a304360b7401a8825098a307460c8c23003e2b6c29d82950ed206aa019c0410fca00cc5e0456b8b2e3f62213c23b038500ce02080350a92085c2d283d104360d9c1af8033098a131c179423d80b23f5a019c037008200d42a482170b4a0f4410e854b0fca14dc298844b0066006400f8ae5034a08f42218426847b0dc440c836d040a00dc02080350a92085c2d283cf07e208f44d740338332128c10b821d006a15ac221853b0e8606a413d86370a8217042db80328c6f1b3436589f88ad731e410b821d006a109c0d281db03c6075461f453b94a21e5422183c514be0dea213c7411fda086c16e84238fb631521e2c44308310e3e119821684a742841bd413f8aa6152209cc7f90f0904c63738fbc82231cc47fd40cf85023eea023c19b0fb9010636786cb0a8a16ac2d480370a6e14a41b6835f0082002400e8019003e273c0c28111019e178c40b82b1146a2bbc02387e7026204e450083cb072e10d209cc0470a6e0db400c8111003a14a41af8185003e1b3c11d8a6f0b762f5c1cb813914f504c61af836d056228d402385e30d9e108c21381310ee608ec2dd8bd7027322fc07789728263011c3658a0b140e0f143318c92819f00dc020801f0032007409886cf0d9615142d585a9006a1b3436485370a62112c09f8139047a289c5148a2b019e28b41e5838f144a162c50886630ace322211ec53b0a6e0dc41b6822d040a1bbc1e4823d188608ec5c3423d8d9e1b3446a85bb15c627942b68ac0827304c409c413f8a6214dc098844b006e01041b6801f0d9e0d7c2ef82b1146a011c09c8a770b76280a020c819008104e65e084431769033e36786c9145a289c2dc8a18808301042a286cb0d9e16a409883d5006e00d436686c906ce0d7c86b821b05ba04fc56d8afb0dde08f417982530c7a15ac4d983a5071604e406790a28ad7310c6448c5917ce165c1bbc29f1379094e2f284c701d2209c52e85370a620e2c22a8434847b00d456d821b0bbe))))) (q (q (q (ReplayFast.packedGroup 6 0x37a16ac017134e0b2c5b541b395fa2eac0d981ef05aa005c007804885ab2bf45d581ef05aa108e2a98422907f0eac57442d595fa2d0c54f82d5107b154c5dc42d595fa2eac0d981ef033a2e540da82cb05ae0a140eb85610abe0f0c16a8d071b3a20f470a42d5833a0b544208d031a1634241d4883e9083067441e884485ab067464e8d991b4221046cf41b383de0b5416781b3036a00145b348459c22386470b8841875a20fe3238844907b030441e8841005620fa5a1cbab15fa2a7c2a781f30ab62d0c2c68c1904522f2410b822518292f2611f8211179108a610c821b04520894121829096872bf45d58a9f168608b45e44c198ab607cc2a782d705a22e1e5c381b8982b08a42ad81f30a9e084453981d3000a0ccc0dc82cb05212f260f9854f042e08645c58a0b04860b2c5e44b7184562dc2608ca531799302e11685530b5930162ef813e9803153c38f4bf997ce1aea5fac5550dd12dc610b821914062dc25f8c55713f92fb613180ad01c52fa6116821897cf0d0419c821a95670cec5594be586822c625f1c3cf17bf0f4c1cf83a3162b140458a4bdb8822039a5ebc22d0aa616c25e9cafd179b08b410b4bb59406092a5b8c0110456108c5b88bb503752f261848290977300145d3c219042e06dc0dd8ba706122ee25dac30917692f0610c821717730cd45dac26105212ec62778162975706740cd8e70974f06ec16981b68403003c10081b696f30ec41bc4b718456004421182d30375211e0048a1f0872123423d4313833a066c7388afd04522e545bc8afd172a2e9c5b881c704522e2c4238afd04522e3c189801107ca0d8c0ce8219061e2eac5278bb117722ed442083e71a060ec47bd4bb9833a37225dac0c107ce340a5d8cd9907ce34d25d5c4130b552dc60e58b70974f08a45ba81b4949f007c5274b9d818200ba5ccca35079d104e20985d6971f003c0f88b8e972b154c57e4b8f836e0c440dc4b8b83e6156c0db8b87800a075a5c1c01f0745211e57e819d033608a42a98b7d06120c3c0da85b10b560f545a5884703e639c25bec22904312de60dd8b75861208625b8c229042d2dae0df81f116cf150c0eb431386c6037c0728011082206ec189808a934f003c4d3484794a627f4207884696c30eac1bc4b198a1a1af24e2c01f0ac20e8c4e28b1896b3005c0fc81d095b7158456d4b538ab628225a7c4c5143d2d2e10d830b042d2d0e11f826b042d2cde28686ba965f0ba40a08b29862e0862591c31909e20512578c1fd15e12c6658c83d2963b1aa430d4b19803e0f3c5278b15891e1032585c5dd0c952716280850907a50c66178868b0432051418c89c496070b4456e865d0c42192a580c23115ff0bac10c4afd833206747314137846626e4044830d026e41ea57bc561003e2bda57dc21706660b345714af783aa0b3410d833315cb2b9410d4aef866e0612572c21715c7099c1858290959f07cc2ad859095830744559c33304352a9e11282169543006c5344a9f833a2ea2540c197032a005c00781f1009129ae0cb819114d3091405a485190a22dec02a8a6a94bf0e940284851832e06440c98851016a02ec52f8009003a0f945ec8789189e2d4402b8bfb0286128c2638a7b18a521460cb81910326084442880b7079e00241ea814114d22fec3c4805716a1214610881970322064c1f2885114d21e245a8805717f6051426383f10946314c6278bd914f7117c63d4851848a30d411a85390a560dac0cb819103260d740ca83d507e2313c53d8b5100ae01940308bfb10a2215c29d8c5317b20ab423a845f01da244253dc21d032e064c11580851836003453d4a5f843a065c0c880bb07ca297a534c21d1836065c0c88a6907ca06c405d80b7186a08d400a8a7b964a29de0f081c3144328843a34a69843a306c0cb819514be08d41228c3514d21cfc7e18fbf03860d7c0ed81e118ae2c9402883a507760e146274a69843a065c0c88a69189e29be00e83f1016d29ae1198b5094d330d40cb8195034a076c0f08b2500a20e945744a5f98360dac0cb819106de02d400e801500362f646278b25040a30d40f08a5f0e7e27a252fc191032a3f0c7df8389038a03c407988a094bb16ac2d6831514ab13b43524a53881209942eb4a4f8ac20e7a525c5430b6228d62d58a31881e175a516c0fb07121c5c3d14a2b891a28a62848374944f0cdc283813d030128960738a1984c6085a50ac2d114761974310862920b528463158a3a8f170b643c54581a0ca088224fc49f021d15fe2c0857e818b1ce43e980c502f1282e2a781b4940f13141e84a03842e0cd410c4a0189c613a421c49ff8116021413480e490471bfc38880a5104603ea479c1fb0552075a019c033154d12ce01984b2881b00cc20647c9806623ca29fc0330f910dd6019853e852300cc1ba428f85220d8414749fd8bae09944fdc227042d27e625186e093cb0f544efc3e5079d273e16e821a8fcf1f9c4d14925823624924e5c0551fad201e2fa841d14a2201a4ddc37b2166069a4dbc3e5070926ce22187fa927b24f41be489d91d203b444e495791be03bc44b4955925e264408c8a96899303a4264814291b323644ab812112a926c606c804a935f0bc410c49ab8dda1cba4c4c1db0ae925763e8880b0aea26c430c493d8332428246ac19b13bd22fe0f381c2909f00348434825853e) (ReplayFast.packedGroup 6 0xabe22f829f072105465a8805516f502c620b85390a560dac0cb819103260d740ca8887017602dc35d8235000a00240a08475055a08440a8863d0162117c20f87af1f7e3ef412dc89d00be219a058c3650a661a945f785970b5616140db82b7132d018629581970322064c299825b0162155c44d8aa100c202ec05b82350012416c2ef85e118a630f42668be1053e264c0a04061855e226c4c588c706d60d941b7835d00020f940308aa516aa2c442628b5f0b2e0eac38040618796015c157889b131614e429e83c110ca0182157c89b1316221c1e582ae9137226c02b80551199226e4638b3d00b2226a443c19703224112157c25b0162155c463836b06ca0dbc1ae82af00ae232455242af8162096c2ab8887055e23262f0905a855f231c44d8055119a065c0c88015016a08d455083cf07ca06540008c03187a132c64085970a82265c82381db14be0e12058c8c70a720dac0cb81910a7a0dbc0ca80b111360154466898b1542243c05888c711360154466898b110e065c0c88aa10a7214ac1b5853d06de065410683c7119201841e582af187a2cac63b847517c2079c4ea88b101de2522157c36f06d6083429e85d70a560d7426284c70d76301c5fb8b1f03ce0aba464c95b098e301c1d68b1e910f23246314061832e064c030888700be24a24adcb2b075a31da487c0151033256c103800f077e012a058c8c70a560dac0cb819106ca14f41b7835d032a016402b8b3d154a262c55084c516aa2d3435d85d7121e0f9405880b5046a14a44ad81db040e070c007874f0096411c40c495b8a72065c29e8195077e0142294c057169a2d545ad853906d606440c9853d06de2c4410683c703ce0eb447c8117129102c65a68b5516b614e41b5853d06de00540588b11041a0f1c0f383ad0a51243e5a68b5516b614e41b58197032214f41b780b7002a2c4410683c703ce0eb4157c9db13a616e44ec425b918e14ac1b5819703220d941b7835d055e016402b8b3d154a262c55084c516be1ae45a68b5516ba14e4295836b06ba1aa45a282b508f60a9412d42af918e065c0c8889b00aa23344c58aa1055e131c5fb8bff181e14e4295836b032e064c1ae82b508f62f3c152890e855f318c6298c7d06d60d7461e82af0542256a4c5c197032229ba4adcc7d0a7214ac0cb819306fe11cc5f0890f88c6241643c805f122123365c084c716d91bae3758a6c9193131c5ff48c3875622d60f08a3891370dac1b2836f06ba2a942638b4690cb21942638c6307562caa432cbff07562c7a42ec1970322064c0418089000a0f2c05b42b7963607845e8415185ba065c0c982350422020c0a841538bc215220a8cb45169a42245a84097812e001c0a88197032221940c9885d0286222c08d8b9a82a3231c5a04097968200340088007000a0dac1b2836f06ba2c5c5d08097004a230c0a9851b09aa13644dd82b705fe095c45a889b011e045c06989ab02a122d658b802506ca0dac1b7835d174206444a488b5131d054e002800716820044006809711862c5c012836506d60dbc1ae8ba10322064c46481530286263c5cd811f11352326002800716820044006809711862c5c012836506d60dbc1ae8ba10322064c0a981431136045c5cd48c3962e00941b5819103260dbc47188f9040a230c0e4890f01da2e5a461c1930322238c0cb80b5119224120a9cb41001a2c5c04b802506ca0dac008836f06ba2e8400380050322054c4a488b5840a226c0cb8191116a230c5348b629187065c0c8819300b2024c5cd898b119a050245ac197032202d44ad809116c5054e1b2836b06de0d745d081970322064c44d808f022e2d8c5cd8153016a0504397875b116a28e41818257044122d60cb819307aa0844044489b953e065c0c986d114363fdc1ea8c3b0349025e5a081950326226c0c888a9012e045c08c88c3000a22d454f8197042202241ea8a1a916b06540c888a9032e02d445a88c9812a2d8a463c1970a660f8c09b4097812e2e6c00387298322064c2638142812f001c0c9819116822e6c0a08143032a22a444d8539032e14cc22688c909b2054c3948095012e22d446388cd84220f2c04447298322064c0038b9b0286132c0a0819511520014295819706ba2d8c05b87290d7630ca394c195032222a41ae872921c205e427f88cd0d062cda502c55b140930ee10e80888dbf1b7c0d54c37832e06540ed802500a22c42619c331119930c60c88195129203b44584875832e06544df88bb004a21d2030c19703260184032885c985f0ec41d48b2698570f8c2d7868107a1309e00b81f900a20b3c0eb4bed88162fb2084c1f902120142611c2d30596075a5a1c3b10c8e0dec5a18574983b12ac20f4c198282139c0b14c15877600641cf486790ce03b442a4be987ce0ea41c2447d8592122c08290f301a911e623e852508f12f4e1668261039208325dcc2c90c912eae2888184972b12ac20e4b6b892a12341d04b67883640b41bd4b438f2a1fa257ec3f1079d104e2098a750bad2ba61328a530826293a4d3c55b0b1d21162af905e9083117c20d44f189e241ea211c1f1001e005c2a7855b14e606e40df831383ae0cec165803281bf2bf406f8be885ab08ac10c41b387920e8206fcbab15fa2a7c5e9823f0486091410880df05220c4c18481c90aa606d206fcbab15fa07bc0d982d50846)) (q (ReplayFast.packedGroup 6 0xd7435d821b13722d1c1b5819706ca14cc1b7808d0496157c3258bfb0d4a303433580c1163e2a045f9828104320f4410e83d50b4a06a42a487430bc21e5480e8a9a910b1784237843a91070f8c1e8466b910619ac33188849107220c338889298bf14ac1ae86ba8b1b1534327858c934b1aec298c5310cd619944d245318a62260262dc1930322065444a8483091623a431288ee8f0342b4083417182e2100c12e876106aa053c38690e50f02059c081417184ba05c262cc25d09160b241838c5902e305c40b5835521ca040a62cc30709be100c12e848b05921d840b4870a98ab06444c0819306620ca4064862714b530ee87284891875314629c8191058a0b044a789690bfa1e2a61fc53906d6064441d88350d66182c32c85e70bf230fa312c52b06ba189435e4c4d8322064c18f832512e2312631380c88d2f06440c981190c4e03240cb886908060be429c8187128228ec4f089a30d16179c648869710661abc3e946278a560d7431386bc988b14ac1ae8c438d7a30dc35d4c3f8d2e268a61dc027020d30de2ef868c986717f449a4c03832e0644431825d130526860c88193130a046c49149258322064c49248998322064c0ca88990236229a49dc93b023226824f0c11909be268a456c191032606544568119113d05ee07682bd13c205ea5d0c191032619c433287e6930f06440c98663124b24944c34b6993561e8c1c2449f8012001c0fe855b03ae013c2c882cf093d2d7600484c5140e10cc2748b3d96d60dd2589c78f0f263f0c813838513f21072552c3410496157c35e4a6d80120e7c1d183a508ae2d9a534c4431cd506ce4ad81b2945706340c4845f01ed27461d489d093bb09140ea49db81022ec24eac2d70bfa1972134c26901cd274e02c8002939f1edc20f49ab8336000a4c9c3eb07a5256e1d084070745192e2ec864a92af177c347492b87a210141e9492987b614ea461c5db0d3a1a3244dc3b103d620e42b987d10e7d222620485d690ef177409f46f1848e09041484133800e04cc04545278a4a149c3784865835221762f782768dcf0b7410c46d784361a3c12386bc8a5310142f18a010bc6287c5158438856f00347e841518bb61a74346868906821ed2058c32305ce27740bc40618dae1eba000c4a300c202c400083e518f6117c5cb4065846a01ea000c00100ca1c040cb81911541019600080b10796065c0c98085000a29ac5b1800101620f2c0c981970112214429e852b01620fd402c83cb0326065c042800d0022001c002808900c206442518065042205045cd40658ac20dac1b78adb03aa083c4e7829506d60d740d5876914a20ac420e872b118d00061b5836506de0d745d6905701620f2c57e836f06ba092c030836b032e06440c981950002128c032819703260224042821d002200345b18b9f162e07844f49043084d019610d82dd02a20adc59e8b69055a0a7c80c895700ca017c43b42b780aa08ec803829f1689096e12d805500b22d1a12dcb3d00ae2db2058c6e7032e064405b801b110e262c1e783d500c2064c461886501621e2442e821d185e0de43c78fc3070e117c5ea82b7113502c643288c30a72018420b86e7131614ac0cb8191016e11d41b7888701620dac00d820d0a7a0f1c294892904b62c844448bd492532c7c5e78889875a117c444425b8dce221c0588197032202dc00d898b10ca230c29c8061082e14ac23a836f06d608340048005017608d429e83c703260d7425184cb02821aec15682dd0422096c31e865d0bb2190c2a181b712522fbc15b8597132d24a622f82af11120eb4592486591861b9c0cb8191016e006c00480bb046a221c4c583cf07aa02c40c98c3917ba24a42948bff02822194627492993162c9c0cb81930f12217460f821d185e22d2444c1970326065444488cb1256275402f8c3691871b9c0cb8191016e0dac058836506ba0dbc563801b1882221c596898b18ce00241e783d500c2064c2518929180e14a43c4885d184a087446149298322064c0a08c5705ba0aba487cfbd120b06ac42ac235139d1b9e5798700812f14f429c805d001a0f2458983b1012d02c60588af30dcd1bae23083908dcf01840cb819109461b9c03084170a7214ac1b5819703220d7442a805516ba2d4423b82b1168a118415186ea8cf7165c33d485580c22cf45bd8b8d082e14e4295836b032e064c1ae847716d20ac423082a312091b9e550898b110e02ec11a825b921e23341ae836b056a105c29c852b08e61b9c20f87af1f863efc42a8c4716ba2fac12d8fbc90ab065c0ca838712522c6c014802b10a924a60cb89e7169a2c8412d802910f1243e1ae836b056a105c29c852b08e6065c0c98b5518de2f7461c8461054a2412373c4170a7214ac239890f18de2f7461c84610dce070a487c35d06d60ad40cb88cd083e1ebc7e187111f7e070c5a68bd51642096c1c38879004e03e2466c45d08be2faa058c72b0aae416c25180610a6614ac20b85df099a2bcc05848c788862ef244dca3917a102c6058898b0e0102c60c880b103621c0212dc1970322064c0ca825a8163065c0c8819301622d5461c8c4f00aa2dfc05d80b7046a00240a08bdd10cb0b7484440b1882e14e429581970322064c0ca80b1169a30d402a8b77016e00240a0847517aa0b7422f825b072102c62ef854501621c065b180551681) (q (ReplayFast.packedGroup 6 0x222a0a7c19703220a2c068811910d2061c3e984030d66222c30586b8829b14e41b28533128217ec4ab86a481a7065c0c8828b01a2046443482f9115a14e40c381930a7a1b9483a83550f56439461d898f029a034c0a7876113c213744aa81070b36008c44583c90aca05520a7c28b01a204640c8814f131d05c62c385d6829f144c04681910516034408c819710d214ac0c9853d06ba0fa44ca83f507160e344ce84fb01921aec35e85df0d1a16844c8806907b1034e0c380d105f241d40a68661106a1b94376819703220a2c08c88690a56064c1ae814f01a6144c033806911b225542d387e70d32197c4d2414d832e064414580d1023221a417c819307fa100c4aa888b0b3e2364033858081a30a2c0cb8191030e064c29e836f032a26044628881029a034417f835311261b14245844b1186317c064833102e21094554414f8dca1d84376814f01a5112e0ca88c506a6224c24586c505fe05340cb888103222604145818703260d94299844b1552316412e840302e22ab4198816d02d20cb419486a5019211f450688730cfa008c0128027139a2a442bf8bd2889706444c0828b0a56064c29e836f06ba112c19880c90bae1aec35e851d8aae137e2ef905a8897065446283531126122c17f80d1029a065c44081870a7a0dbc212c4250aca175a212c6c50fc21934556881f0b3a198412b89f486a70bfc068814d032e22040ca88c5051614e41b5818718aa0d4c586865d0aca055455487d50b062734028802516650d4e1458c5505fe03440a681971102065446281911302061c0c988c318be03243608353155209740b886610a32121c41a8a9d0d3617e455643538322064c14588c318be292406442ff81a205340cb8881032a23140c889810516061c0c98353057a0b2416088731126290431380c909fe0bfc2fd85fd0fce2a7426f84870d361b8c419806700d21f4c4fa89550806167c55442ff832a23141648893057a21cc29c8a1481a3065446285390bce034415e82c910e6285444940d1832e220417f89f504ae05340ca88c50516061c068851d0a32122c46988930e3a31541aa40d186ca14cc2f38425155a1a940cb888105fe27d40338257032a231429c853d0fde2a44068851b09b243d454e8023004a27341e4844b0bc615fa068c1971102065446282ff13ea1fbc548806704ae179c0a6819113020a2c29c818711a60344396871d004a055c4e681030f1605a444986c506a910962f48425112517ae29c853308a917a62f3819711020bfc4fa82570bee2aa4361814d032a2314145853906d6061c32e8c550faa160c4e68a91058a30ec1aa44258bce14e429985e908aa2a7217fc5e7032e220429c836b06ca0bfc3f3842504b209744e68aa90faa224c2f590af1481109617f87e709be065c44085f71552167c54b83fd00d2068c0cb888105fe1f9c2fb8aa90b3e2a5c0348195118a1cbc21245f789be1b0c0a6819711020654462819113020a2c29c836b030e064c62c84031126197462a8565089e1ffc4008a890e1a198452d82bd139a21cc3c586271522032424484ff0f950bfe0a68197110216742d38aa9152e01a426e82ff0e5e056217fc1971102100c0d1c7ab07b1053614581911302045c0cb8881032a23141a6834f0606053417f830713ea2904556859d155217dc01281a3139a179c3bf45f7832e22042018195118a14e406b90f50e1a121c24587ff153a224c2e9856513a9068e4fa8a41032e22040ca88c5153e0dac1b78023004a009c4e68a911fae06b43a1820f034615fc2fb8c2882731a6c1fe813882ab097420181549277064c0cb885f123e0a2c12b825d11fe167444547a98b36261a3c2c3fd00d21e143d483d8819706440c9828b118624e43dc811b1276032427b86c1032e218c26a88990bce061c2fc85fb12fa032c4b247b9851624e444c88c30bce065c0c881870326216c470893b09f20324360896b0bf217ec48e8909099e032e24382c1179612ac22288830f7a1ee45a090ad0f0a032c083496b8322064c470833109f2065c42d88990a720dac0ca8925130e134c3498829106220dc54486b30c16196c2b2844f124216142c18a4311ed24e6461828b0322064c49d80c90ce22f2a445c191032624e408c899e8d7306440c9828b0a560d7435c80c90a720dac32d88ad032e06542c2858300a2297c4b580250056222a52fc191032623ec08c894e949325745244a5b804a0b1406b814d0cc1292629c836b0cb6065c4408195118a16142c189cd14870144012896b96761aa459c495d8a7a0dbc32785d6927714ac1ae86b90c46192a449c28b11262aaa3f3c28b0322064c3f3490d864a1aca449c191032624ea439c28b0322064c52d896b02362432370c64712b916862d088728cd7157c2a446418d1a1a2c2ef8b1885170a2c10c83d10b4e3114345428b8c821b840c88193028a0a2c6078c130b2e2a7c04f428b8322064c0a2853906d614f41b7866b043208b45f983d10b4a0a2c2af85570aba2fdc60383bf040e2ffc1d48a42851706440c9814517e614e41b583650a660dbc1ae864b0a9230342f08a9b08962fec145844305022922335c1910326051410d82350cd62db40c88193028a08641168bf310562fdc609859707a60fc41f28bff153e065c0ca8ae1132e3f0c0ed81e1070a297c58f466b8322064c0a28c130a56) (ReplayFast.packedGroup 6 0x6440c9836f06ba023411d824b11b507260c981970322215c2008195112a1224295853d0e1a1df406a83b3011a0dfc1f383f511cd05c60c8819503260a2c04a8127112a065c42b8025089e1fd43ff883702e2316c0648671121905c687282c5020d03461458095029e0dac29c87b90cba1594068878b02e22a7c0cb8191030e064c44c885b11c2248448c812509f21b1c201844f09121ffc3e984d1099e3ffa0b8c36b0a7202543dc865d0aca0a2c54f81970322061c0c981950252049c42b889511da238c3638403089e122454480030f2e05bc3e584d1148d05be04a828b0322064c27b84f301921894474414f8322064c4d0812711dd053604a853906d61ee432c40d1812a14e41b5819301a2248c3dc87d481a30254145853906d606440c9812711de24e43ea4095851614e41b581970326034448f885f012a096412e88fb1116053444987d50b0a257432d414d81a202541458193123e065c42f825d1116053412c88fb04a2241c1a8819111d6065444f835d0916053c08280ed0f8a244a0a7c0d1012a24ec3f38193032e217c12b88ff0516247c12e888b0b3e24bc26d834f0e361fe40a7869882d7059c0b790e3020905360c9819710be096447d8195113e14f41b7802702e224b204ac19301a2247c145809505be2ea204ac19103260a2c06882f9029a0234475819710be0254483835301921b040b5816f02ce247c1918195113e14e41b58187039208dc44982ff0de6087c41b81570d66041430584870cb217e449a423789160b2411b43538a560dbc1ae8aa50d760b8e2d083d0839305ac0c980d1032223ac0cb885f029a0254483828b02de023417c891f02460c8c0ca889f153e14ac1b5818706de008c012802711f624b47eb82e311261b1416486f3043e20dc83483530392032433e8aa50afe04fc10741c983260dbc1ae86b30c1e244c0e4824a82d7064c068819111d60a2c48f8123153e05aa0a6c19301a2247c145819111d6048c54f814d02d7197c62f80c90cde3f620a6c19301a2247c145819111d6048c0ca889f032e217c54f814d0046009447d8fd70e8605ac17b82f511fe0694485878d035a20ac5b9416b832a064c068889f05f2065c42f814d004a23ec013892d05c6224c16486c5123e0a2c0c888eb153e048c7eb8023064614e41b581870a7a0dbc10f906906a605ac33e857f078e08341078561027d05ae0c980d1123e06444758323032a227c145836b030e0d74064895709fe05ec0b54353832a064c068889f11f624b417188930592122c3f4819105162a7c1b285330d4a179c62f864d01920c8657c857285c714e43c588c31795053617c82e30326034448f819111d60c8c0cb885f0a720dac0c380d50e1a053419088930cb20bfc4a088c312162c3c17a83548643064c0cb80d110be0b8c0c888eb032a227c1b5835d08fa03b40b5c2b1122505360c9819701a2217c17180d50e0a20dc386891f032223ac1918195113e0a2c305814d112611f407680ef02d6244c49b86b30c6a03220a6c2f90326034448f819111d60c8c0c382ff06a60d5417b82f511fe242c2d1814d0c3a0c821a9c19301a2247c14581910d8e1b04587888b019219f42cc83218c46152217fc1950326034444f82bd0582244c485862702990be6171819301a2247c145819111d6048c191819710be1f9c17c851309b6053c62280c905fe0d4c06a8705064220dc1b84353832a064c44f819710be2a7c0138a1a8643053c0c980d1123e1f9c17d86c3032223ac1918195113e14e41b581870e0e1c343fc83550d2a0b242f3865911250bfe622868b0322064c145814f01a223ac0b38bee85f31f9c17c814f8cbe14ac1ae819103260a2c3f380d1029e247a17cc19301a2247c17d86c305c606444758323032a227c145853906d6061c34c8829106620d441b8661057a0b2416089131126242c31380c909fe1acc3e9860b090e30cc32c42e38326034448f819111d60c8c0ca889f032e217c145818706de147c28d83fd08060fe44aa888b1262167c2cd87e712020b8c34c88350cc20b1416488fb1126161444442e3851614ac0c8819306ba197c0a7c66501a71aec06440d18516064406888ad0232053c17f80d3068e0b8c626889309160be43f389e10fbe20bc0ab81070516034408c8191032e21a4456814f05fe034c1a382e305f227843f387df106630ec4c7883115120c844af831f12e2008c012894f17a615942c3844f11150be614580d1115a04640a782ff01a606440c9832501920c844af831f12e2065c43482f906a6222c1c688d90b4614ac1ae83d98d761af4319905e871b100c03382210eba419438687f701ae174c01180250aca2f4c4a743538a5614f41b7835d0b32175c35d871f0d790bfe0cb81910516034408c886903261b1c361888b1346166c2ce8991011201a4583414f832e064414580d1023221a4295819306ba095c12e88d911161674621819703220a2c068811910d20974445819304ae23642cf899100d216743f3868b0a6226e45af40d383220a2c068811905f222b40c3819306ca14cc06985150a32120c243848b091226744cd8893131e189462880c90cc230fc32f8ba10bf21a92069c1910516034408c88ad0326034c15e82c9058225c444989690c4e03240a687e713c21a2c5d087df106620a441b814f09f6267431586b90d2e)))) (q (q (ReplayFast.packedGroup 6 0x16743b88833124a044c06b40d38322064c14580cb1186317c064809511c213e40cb885b0bce01a444c82c909161b140c380d301aa2484082834f04ae23f42cf859d123604e449241058326061c44c819710b6064447084f901aa2484198816f07fa05343d4891a81ab0974201816e81a7064c145809509a61344492891b01a3169c10c40cb80d20a2c04a88990592122c3628197030e064c06884f90236216c065892104ba100c06a88fd01a605bc26984d1124a169c48d40d38326025414580d10236035447e819710b6032c49084f900d2226424586c50a72061c29e8023004e246406989250b4e246c26886670aca0f22069c0950516034408d81931132065c42d802511ee008c06a88fd01962484201825d09f201a4164848b0d8a0dac0c3836f09a6199c29080d30aca19841078301035a242206ac28b012a0354068811b0326133c2f5891c81ab065c0c980950516034408d885b01962484201825d09f2049403488990592122c3628a9f030e05c433386f90a421f4c47b85650ee21c3c069835505fa035406b89030b6e3f6206ac16b01a9035e04a828b024a01a444c82c9153e0dac1b78023041a2f4c7eb81bd10e61da40768277054d034e034828b012a226424581970326034408d885b0196248420186c509f2061c290870f0cce1594164817111ee09740b6832d06520354481887300462f4a065c193012a0a2c068811b09f201a444c848b0d8a14ac0c8818706ba072408288f7019614843e9870f106607b447e80d71236166c0b480d3124907b60e4819306d60d942ce8925022642bc48440d7832e064c42d85390a7a095c03580d70046009c48c8587079105a60e481930b3e166c48086991249032e04a828b01a2046c0c9810511ee065c42d84011232161c06541058516025408d81c9032e064c42d84f900d22264164848b0d8a14ac0c8818706ba05c41fe891b0b36249408280d38cbe198c06941058236064c0cb885b030e226427c81c902e20ff448d859b124a167c480802504b2053434c8169105e055c08241c98326134c26889250b36246a0b8c02504b205be0b585210e1e03520a6c1970326216c0c3851b07fa246c2cf859b1202249433088350d310346034828b012a22641648539032e06440c9853310c623840688947004a05bc0e483fd080625e44c1859f11b20c0c0338783029905be0c880d1128e065c4318069012a0a2c295835d02de0ff4201897913061af435d859b186d05be44c8191032e218c012819311c21354164848b0d8a14ac0c383650a660d743c088351002148425487df124a1a9433e814f1306032c82d85570d79053e2b4844e81a306440cb88630516064c29e836f01a2300c12b88d90b3e25e41fe81c9029e175a068c0950322064c47084d5032e218c034828b11320b2424586c5030e034406484f7020225dc0b7817103920ff420183f912f2260c4bd859f0b36294c46c892512b20c0c34c832f1589072614580950322064c064817109ee238426a80691132122c36285390a560dac0c383650a660d740ca87d310661f7c49286a512ae1a3c2f1870b056211dc29b417186ca14cc32f86a5130d05be0c8819710c6061c2b2858702dd040601384010f021482068c0950322064c47084d5032e218c034828b11320b2424586c5030e03440808565029e05be3338982829f14ac1ae85790d7a137c35d41018322065c431853d06de04042eb8982820314ac1b5818706de0d7420185210f021af435d80230bbe0834107855f027d03460c880950a560d74279897f0d7a1aec316863105c61a32065c53d06de175a034c095051614e41b581970322061c0c9819501a2046c26a812110c6229c4c2806901961e2c32e87d512ee1594080898309121b1c22787ff18761f4c15e84f7189221ca065c069012a0a2c068811b032204844c2853d06de032c60185850bad032e2f380d105160254090811b032226140658925060e135434d8831151220a441b81931186317c064898709ee01a40cb88630a720dac0a783470d66182c32d85650b0a04042e98982829f179c068828b012a048408d8191130a032c492830709aa1a6c41a88330326230c62f80c90d8201a40c38661029e0cac439414f83220654453819710c614e41b58c3b12ee162432d8629160501a604a828b01a2046c0c88121130a064c4a380691186317c06580c9130e2f2a034c28b012a034409081950322046c453819710c6009412c89850a720dac0c986590cba155c080814f01ae019c03488d912f2169c82d89250c3a188430f85df0a6214dc5f7414f8322065c4318539032a229c01285330e12055c3d3814d88aa25f2080c4030802260c2c1897681a30254145853906d6065c0c9814f0f721974068814d1132216c080816f080610044908583123105be0cb819310b623dc012825902de0352080c1970326216c47b8025058a0644470836b0a7219742b2816702e2248422787ff21ca04020b8c197032a160c0288b1a82df065c0c9885b11ee009412c819111c213e41b585390cba15940c38533032a1c3438787ff0ba624842c1805112322c142448521099e115448e414d86d614e404a87b90cba15940a6860b0516065c0c88193032a049c42b889502de235c1628259004a05c4476858311c6122420081c90eaa07b411b80d50e12055c0834237837a) (ReplayFast.packedGroup 6 0x17ca0d7c199037a15e45228dc9035e0cbc20e88070cd20bec3d684db0d323fdc7ef87cf105e069c0d4837b0be61d4c12a83ab07520b1a2c2c7690b071e54528858186fa0cb420e4579850237222b4c84d0be9159e3a187690a6f069c0ed8ac31f7114c66fe84431bf114a60cc87e30e8a07844f484ad132d147e1e883cf096212ec1fa840b0a3704dc1e8451988ba24fa28ac743034d0346289854b15e60fac44183e3137208cc1c789fd1406092c2d78c2b06c60342289c3e315e6220c28183f50a5e102c09b43d98a821e5481584a307b1141627084e907a113ee15281c5150e02a2279c4f3064238a2279c4431b9910660af841889bb0e24020c3e5008104861d4812089ab0ea4269caeb06f5134610b82350385133e0f089e9038612b610e86cc89530664197448987ca05b2242c4c5140e14a41e9448389c20dd223ec01907760e82229c28110491146229852d08a111ce178868e889f08d41c7444b93561f8a212c7e3053e108e81f89bd080721547de43fd9fee3fb443243e989461e541ecd02f07a10ece1d5839396260dea1c6c2e509560e421c5c3e3137208cc099437187c20dd21a9c4cd00d10d46140834f85ca12ac0d74349962a0f4a1a2c3cf07a60f54251817686631314441432fa05624f4196c4a307aa0f42195c3a514350c862218dd0860f110c183431f88be0c1e20d87af0f5a3f0c7ef837d13ca0e22062c18f018905ee0c6817a860706743914301833a0e4a088c59702210bfe0ce909085f306647fa42f7803a211a171c18d0e410b160ce89d2854f06647eb428b84862b02134c26914490a1e57b8ada84b308fc5534257801a26c2128c5570b19082e00d89dc8413082c1b48208846f08b441e41ed89162ee20e4c55711e506b62a78b8a830f153c5674095867202520b8c31713b505be2b08b8282db156460a416b86862eaa0b4c561090905565408422829f126c3c5414d8922284209cc443024329f422e8914823f0ec41bd41138816038a082c5610a9104062aa82870369035e1f3823b154503561ad83690559034e231838681a3139435240cd861e19fc35240cb831a0b0483a40c986d20d8c14440958d06141435d406b8aae416a034c52b0322064c1ae828b019a0324621819103260a2c06680c9012a032c093812100d601a427988e901a2317c33e85490b460862068c52b06ba18c435e406b8cbe317a034c19103260a2c06680c900d202540658121032a049c44a848b032e215c362852b030e0d7406a8345063e237c06b806b11e21a6441987d307f2239c32086ba80d701a4362828b012a032c0908127032206540c98895091603541a280cd01920c7c46f80d701a61d7c1a4819710ae14ac1ae80d111ca01ac46c85a307b101ae035822081af06440c984d309a223c4472852b06ba1aec35e86330b4103560c88193051603340648069012a032c0908195024e2254164848b032e215c36285390a56061c29e835d01aa035c46c82f701a6134c26888f111ca166c47681550aca159c47186bb0d7a16842ae83be81a720d40c881870326148434c80d311e1035e0c981970322215c0c380d70a420ff420188e50b3e23b206bc1910326040206ac069051602540658121032206540c98127112a0b240cb88570d8a061c06b88d901aa040626984d111e2169c47240d58516064c0c880950196049c0c380690d8a04840cb8857032a225416480d711b20334064848b0a560dac1b7835d01aa23c406987cb151216742d188ed04ba199c0a787610aca235c17a86bb0d7a237433e81ad0a92157c10340d785ee095c33040d580d20a2c04a80cb024206440ca8193024e2254164848b032e215c362818705f61a64330883304ba095c3e988ed11b20ff42cf88e4819b01a41458095019604840c881950326049c44a82c90916065c42b86c5030e19c427b8325019a23c426982fb0d3220cc41a87d30cc20ff4201825711ca23b42cf88d8819b032c192809509ee19c4034828b024206440ca8193024e2254164819710ae1b1429c81870a7a033426888e50b36169c47688d904ba0bdc0aa86610aca159c41d88e30d6616e430683bf11ce0e2c47440cd851602540658121024e034c19284f70ce201a40c881950326225424581290d8a061c06688e30df220dc3df86b30c16183447480d5082e12b206ac19103262a7c29c852b08e60e2c47385bf1fb1034e0c981970322215c1fe840311ca166c47640cd81960c9404a84f70ce201a41458121032206540c98127112a122c0cb88570d8a0dac0c3835d08021be441b86b30c16183c15888de819701a436280950516065c0c881870326226424582c90196230c066811b09aa218c62f80c909ee040404a819103260a2c06588c3019a046c62f80c909ee065c43184d500d2226424586c5030e1e1404a828b019a047c54f8a1a819b0a2c04a8899153e065c0c8819310b6238409280d3004e03342688a1a819b025414581910326238454f819710b6226406981251fae009c01280cb1186317c064833109f2179c03482c909161b140c380cd01aa207440f87d30cc20ff4201891b1242167c2cd890081ab1fa4164848b153e0c8432640cd8326065c42d828b012a226406980271232009447b819111c2032c4618c5f01920cc427c806909161b140c3825d04ae0944066892111fa240c37c87d30b0e)) (q (ReplayFast.packedGroup 6 0x152c78287a9107a1d723e0c3931d010c6e3e088350fea03a40cc87f71fae015c02a8dc30f4e0c6c72847f5906a1f041c987f70bce06647eb80550fea22de6e687a71ce920d63e083930ffe22dc27387f7106922de3ff88b71183152c6ce48b99ade03a46cd48b78f8206641c987ff050222dc2a58d750f9634ec3d3831b1b2122de074854b1b5d1f060cc83930f82228c27387a90006015c02a88b70eba03a42a88f848ebb1e343ae48b78e9e0e4c3ab8551116e03a472d48b79c521e9c7b648ad9b861e9c72848a78aa2152c7c548a38aa2152c74e48739fae1eaa3e0c7ff0f82228c2a68d528f830e4c3ff84e70f8220d66cd887301d235ba3e0c19909ce1d3c1c987ff0eae15446d8883501d21f046bb48a38ffe15446db489f80aa379244cc4431d0921ce3ff80df0f1a1f0443943938a960e4a449ce170f4e3d823aecef90f4e37a21c9c3930eba3902445c05700051d7633f875c9103154472d475d8aa21d7418f48739b161e9c69a4869909a0c7a33ec19d0cf905760ae830d16510e4e2a5839290cb0ea433348638096013c136811290bf1dfc42dc29f0a431d3c3b4890e8727154c2908e69075215445348392909f34c43d38d7c909b110c6a9432d865a0bfa423cfff000621061ea87b714e20f4241ec055000520ee2a88e78906b364c3d38d3c90670454075482f80ae3f5a290c5510a961482367c7bf095d14862908e491c8e110c3fb83a90d9d14860ce87ff08be1dfc29087f71aa63a7402a878d104b37443d38e7890431da413b44e78752411c3ca84e6903f118c1518a2c900f0f4c400c23507ca014a3e5c7cb00b2059c1f28fe11fa60f4c392821d0946086416e812e8fff022c07484f08ff308ec029413388c603ea045c54b07c62bcc441823313720e3c099850314a6022c61584cc8847108c3f144f1800e152c1f18af3046626e41c78a5309e11fde14087aa810b0a0404247f59d2e391418dc28106351dce3b982168fdf132c1e947cb80b21f2a3f3c5450a86194431c47e1853e07843efc933034d1f561d58cca8f973f4c25680528f8b01647ec47c1875201644e98a1b0f461ee61ea89df07091eae3a1876910c91ea61d487a30f2e139e1c289e5146d0ff6223843287c3281c26283d507f9022e00383e107a2139c04547a780121c723c6c1e30e861d3c3c5c1a5095a0d7a3c2c9d30e591e0e2a180090acd1e0614a8a2c8eaf078c3ab477f88be1df68238a5100821a6a3b8c9e30ec91d7e55b89ea8e371f0438d475d88863a723abc29f038914867e689f905fd0af629080f701f642b415e47558552076205fc0bf00951d4e07b80fb057b0af4083472f80061cb63d187b709b91c8e3c78fc30e430f9c1c2471d94d6150c12281c704162bec415470f8e8a1dac432470d95d62d82385c1d503b20b341074709848a085a383c04b00920e940ed8a388e0b1ebc1c886ef8e2204d609180fa81030f8c03bc00707a20f3c040840b01ca27fc1b1813500ed0ff61e983e515d902167fd83fd0fb1020600386ef010e021418b8080827700241e5813b016d1bbe00383d1026a0212376c1eb0a2b0a9c28a46e38756199e22186668dbb0eac1c246cd8a963a52085c10b00911b0e1d58d188d770eac26946b98956165c815469b88be0e2234bc4431d1d018622f806110811a567f1811e8d0702dc19f81808cff117c1d48625821e18943cc83d5143919f636e88408ccf0dec460810f88be0e1a040d07b0102043a03bd07b00ee043e27383d08217042c087849d00991996246844c8cc7115c0b7437186e20dd41f583ce8cc30f4c1e7850109c6133232ece0b0886381a32dc3ef06e118d600480070776013a319c3b103d626ea041c193032e020a317c6f70e8518b60fb82908c530c445ba431b853e0c6a129c3a904a5147e3ab838486373ee44078765043a3efc5178216812f0a3c04b41afa02e106a068c62f06f9025e06881af16c6147c279801f0a96150c1f18af31106131c25883eb07de025c1ba8007085a05a41dc89ff20f60c6c18b8363082616ba313c7a3070d147e28f84f28c4b0f441e784a307ca107c5fe83828c3f38842218e1c8c3b384c2218e1687bb0ccc148437187ba0dc2306c3330c19183e2a285430c1d183619a8ada8ba71d1411a8821034d161e340860c89e316bc045830f09e106be06885d3035e152c1f18883140e12c42c340978a8a150c005809706ea183e2328b6b086d025e04b8b848b0f08cc4dc838f0b0e183618786a48bfb07ac5a145fb87a624ac51445f98a46149422a45f7802e075a2f5ca3d12c603bc45b417f8a0e05fa2f4c017109d174e0d7851f87c6147a2d1c5a312ce03b445c45a381e603c445145a1867e06122ccc26301c915e62bc8dd0861711941db816881130c2c04441d383b60a540e944d5834e1bbc3a0432f86821aea0d7c0d1035e37346e284d50a962e240cc8883065e165c71b8287046626e434085868b1b1d143b5853689ab007c6e285430af2152c26a87970f261d143eb81a7035217d40ed821d0d2207542c3c3e315d216ba26ac579003e150c1be837b07aa0e940b4839f08ae13543d6841a89ab150c7fb87cf034e06a42fa81db043a1a440ea8a530b5d0b1e1408536835f06bc70e854b15e6389c1f284d4835f374422880d11b8a0f8c44184a3035e372a12acff71fbe1f3c0d3837b0ada) (q (ReplayFast.packedGroup 6 0x22c7318e4f12ce24146e247ff853e2232052c23b01491cce115893905a913661c78937137105d604585530186236c77781751842066c2a180090e6613623e5c2a51d0d1b7e14f86de829f0e840a7863e8f7b0ec450d47a78aa61e9c0458e608f4f154c3de817501161e9c6e280df01d2022c2a18009173e248c72747bd8aa6022c0968e648f7708d414a8ada89b3259c6fc41758116030c0ba85531e5505d60ba808b018613642a988d289b3154c06f808b0186150c0048c2117c60a1c1f2823500a6120646d8eee82eb04b4061808b0aa63d02045c1750902022c4b38dc882eb05d4045819900b23f5c26c854b0f1a3a0a399cbe307ca1fe226cc19902ea1204045854300122ea44918e708903022c0968e7e82eb022c06188f281ef1d143b588fe811703dc0458445090220d402b85e7033e259c4ac408b81ee0a040ba80f70116136407488ac89b3030c45b408b906a015404580e909e23512045c83500aa030c0458d4e890303dc140848102ea11144c04481818604b424080e91ca912060968e8a888b016441a4175853e206c10e8219042e0b7411a827282b3154470b40f781ee220408a8199088a12040ba88a70f1a3f5c02b896702b1120622280f71102066402c8fd70f1a229a222c0f7088a1544449444582ea03dc44081991ce22ea4400417581ee04b44b840f7910203dc4bd844500b205d2222c1991fae1e34451429b8aa2374207bc88101ee25ea0acc55109e234f207bc0f70ffd04ae1ba84b3089210ca07bc8a3033201647f09055206e1c4c3688ff70daa059c06185430f9625ac095815904fa09fc07b818b09b211143de87bb215a1ccc41c81a5020e076c0f480f509020a6c5d283548e6708740338217046a0282240c00903ae075414a894682b3066402c90370e26059c06187cb12d604ac13f80f709b211140ac87330f7903de240848701ed26060968e730f4e372a4bfc5511ecd25f67e4842692f306643e248019002271246bc0090a860e8c4ad854507de2d72440c8d71101258e1ea878291af03a406188d6812f025c69e48ff8a86002416348fd83323f62061c55301851e0e26583d0818725e406187828f17078c3c547f7895a06923c1c78312ce37123c1c7830b06259c6e487f702e91e0e2a8896282eb154447f40c392f2030c20b808b02ea037c4998473800601546a340c597ca03120bac55114d1030e4bc80c3082e022c2a881990b0624cc00180551a961fdc6a940c5899611ca061c979082e15440458441087e110c47e8e85082e24340cc8543001203ac73c8bbb177a2efc6a98115050e2f8c02a823507ca3f847eb90550f060294051827d04fe05d40b980c3018a0d5204fc597013d25e6096897912f704b42a88e8e92f3110c7328e7f12ef160c3fb49718aa23df2428c00716a22144041496b80b2059c81b8fff0e4e0f541e883cf09460f94097885500a525a602a8fd892cf150c4b2c009124923fe2a18009177a23fc6e84963882e150c004844309e62ef447f484180b2274c4208ffe92bf037c7ec495d9262130425b837092b3025c695495780b2286a4aac12f01e606aa4a7c727025d251e11a882292831e543fb493b9ba215346e74939842e24de16e8ad2900711841518803015124d65288810884b067421249338a860024490493187a6196c1e8492f88d20ee41d047b182ce1ec420e492d93160d22492c3f113162f8a491cbe31003200414349218f6e1e5c48e491f8f2a294448eca6106f5246e230893e92330a7c80a49158d22180a489c125083d241614f8543001201640b38fd70daa1da44828822921f3d0c2a68f448adb18641bc821d0ada0692486c1e3053e1d5c3a3874d1fee3fb40d2890b8bde06aa484c63f120f0cf459b490385462c72480c3b708d20e8247fcafd07e22f7a1a4cafd07e2293c1a4816e8fcf11a43f348fd8886228a0c0c337030123ee76780e91d5923de22f89b291e73a040748e5291e30a7c477cfd70a4123b675f80e91d5123ae77880e91e9523a6177821a906b067441a48e78eae239680181aa91c739d40748e5091c30a04387417d822a418a0b5c17f02fa05ac34748df9cb203a474a48dd888624fa46dc0e91ccd213e71d882581d239123ffc55110491a0e2a58eb289cf3f2c087431b936e3faa096c7ff063604b4074868309ce213c02b85531afd213e2a98eea89cf154c2734807853e1b32273c68306361ffc403805700b2356c427854b053e139c6c24807825a03a418d8e4e8f831dac3d444e789ce14823d5ce4f00ae351a366d03f0ed6243a341c55301be1f0418d854b1cd10e4e34180b8825b154c1c9412b82ce40dc095872705ba04b410d84a3100d0e4e366831b07263cda099c16702651b362a987ab11b61b3427387690e9e015418d839311a6243c14f8ebe91b706743e086cc91a73cac3d38df88f83000c3d447ab86360e4c3ff85531b051d7602c8d728637234c3e0831b01d21eac756805703323f5c3ae47ab91b61f0407488d306360a040cc87ab1fae015c71d48db863623662a88e488f831f0436688d905021c3c3d448d98726235e2a88e968d9b0e4c3664873833221ca469c31b0ffe350a462c4e70f1920f62878180906b3f5c3fb47f59e2a153478b431b833220d418d87c101d21d747eb80571ca51d763ae80570332000c2a587a91d051d763e080e90332) (ReplayFast.packedGroup 6 0x2ac41c887650946202c50986868adb202c7fb8fdf0ad9224623082a3033a39dc4ac88031cfa39e43b082dd0722128c51783d28ec3054410d47018116067405f86ad00ee28747308e7b0546118400487011cf241e44ac8e7c8d5b02fc71f46ab8c0e180428289b28c07110c14089610e1e20222e8c43d1125173e00484430502058e3878920817f02fc4ca412788c20a8c0ce903705fe1c4c7f680fb024e2ac205fc19d017e058c23fc2a308c225621ecc23307c616b20b1c0bf0ac2277c52180771d46165c2b08077033a022c0758bc5178e2f0c14389c5046a0f94299847f02c63a7c57087e307b21fb44c084410b8e172c13e827f0717173c2e886ad0d561d820b1c9c507de0fac2b08602817f022c03b856113be290c5248a5b069237540758bcb050e08d44e283e5017e01541c58d56817f1184151819d0012001c36a8891065a058c37f80fd074a334405f80a294b715844ef8a43011615242ed8349028a37420b1c4610546067436a8891065a1bfc01380a2828b2c0423082a3033a002407589af0e920bc411982351aa6015436a82ff1046128c0b2814513ba058a524cea320f23a9a523c2a308c20e324efc077143a15840458e6d054611841a48dc508e61edc409841b163a29a483c8e6e88e706743b58ab105ba26e4239465595d216aa301c6030caa0edc2c84603850e090c11f8561001207ec4ef82910caa2dac31486a30c05265603b8a1d0ac206740458e4b1c7a290c72490791c9a165c3ee8a6313291c06221870113d925662cb8958948b17342e3430188c20a8c0ce8300948700242218471124129062b08a3d811628a250ec08b143a1584514c9f9131628a2517c3ef11ff1a7447f88c2945b1a743034a1d8012249403b808b0012001c4fc8a290a562872512ca2d1449287629c81b9109a2872516c009124a022c0de8a2993f208b41ae836f0e6d28960458a2517aa27e2512c0770116002400381b9109a27e42958539143b11dc0d94a1585424052508cfc9202928360b3882293ff0b945ca90171ff925560948fd8909b00240038ac8810b165c67c407780ee0214045855d0a92177c41987258b2e2672042c833010904be0b3812e810b01dc2ae864b011606745d98e9713f2021424047018ed6248236fc19d0dbd1a560ce8fe1206e0bfc3928fed12a90e7e2cb8df082eb165c7914077811615742a485df001203ac03b8901073e05d2238c28113010e7e1cf8597179505d6004855d00ee2404075896502ea0e7c380800111050e7e2ae80090a660e7c1d183d3079e11c4206407781d601dc34a8597011615742a485d90bbe00246688bcb1d4a24bc221853314d91a5603b855d011615242ec80eb033a00240ba896507b2110c27989dd199a2ef402a892f17c621341f7837080ef022c2ae85490bb2177c0ce80770b2e3a8475283b108860dec34a8793204e1074251896511063754040c0551aad01de011808b0aba15242ec819d12ca3f6403b8dcf00aa02046a8407780460ec42a083d90f2a110c279837900aa0f5403b8d52923b110c48e49058aba24121a8c44306a127d60ce89f493f3001c1168ba693eb39244f1c4430b2e0f624f0c443205514ce1f583ef13ba0dd21a9c35d0a660d94179835293bf0dd414383df047e090c1e8829109ca08c42d849dd87be12e41e849db8b2e39f24b4c59712d1275604589cd8aba417a4dbc0591e0926ce24b844c9363224c0d349ab8d7a1a1a4d2d03f0e8a1e2a456c2a31159268e17884cb164619022f7c5ef0351268614f82a31edd267e48688de933b3a6c0748e5e93373a640748e5c92cf3a6c2ed8e969227244c4f5484b80b2059c4b3903686e70dcc0d243018602246a338c4610542066480687e30a823fec1818fd90e2e40fc528873104fe27ac4f3841f0c3613e404d867101610c061818301087a212a3d2c4af0f4a0b9a196c32d143526565cb8991938a0a1c4c7c3e500c9261e4868e9e930b0edc32a858a930712ac172894f80b2059c4a7903693031dac3a280090a6d2426484863891df0674477497d988e2dc46ca48ef80b223ba4bdc41b14a214824b8c9eb13ce026c001496b888210fc3b0484b8c8a212a4b3c71301f525667fd89478e622c7249bcb7716e234ca401c443100524ce5908b711935243e23081af1561241e1ae836505e601a20dcca81037123ce3278604916f37a445b8f088847066c211488fa0aa028a3fcc6050c021a7c226421385221bc4176821283e3016447941bf83360f941f887f91bf106e65c7888f03e206fc0eb81b904be0cec6118290862729cc0f981b9062606da19ec33d0559241631f8639120e0e8a47fc68706730ce435e48f3924a37e2041cb710456020a1a4c00914d60d22478c2a10a411f160cd87c491b3141421948d3885e152245bc23b13cd22b675a829f1df9229e348889384f6181a446c29f1fb522067a680e91de903de2218976811704b404580f71c85200648785550a9e3e7a07bc0f7011639023d3c21d135d11160cc81e312f903de0458445109e1e9c2a585511c8e3924221828112661d1407b81a703c638fa3d3c08b0aa638f2278c341166d111604589671b8223642a28543027e111471e4175833a3f62045c5530115030e06f88f0811704b4045817501863d0479a80df01d23bb43d384f11b02015c47841758f4e154c0ba80df01d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x110c220843f0d8a19348238715094a20741c38a2b074e1f4a339c4711c82117c06f8597127e27442218e830e563a12138c47101be022c33989f50b2e1f7457087d90fc641347df8ff70e1e09ec4148e4b08ba25643548111127e09c433b8645087a2452414c66b0e5638fc3c58e468ce711c423fc45f01be165c3be854088e313ec7218e7f011620a427d86ad1ce6037c27d847108fe3a42238c4fb0116157c33584711d1d19b6230841f0ce619b486e81aa86270c4c0dc8d22920f3d544838e0092f71174150897a88e3110c23889809013202444140bf817e0e3c4dc86a3048e0bca4c0c7970f6e16024becea11d4e1cac752496796e236b24b2c0df0d9d20262818809017d19ee22e867a92c325f47984939817e26e444184e5019902fe11980be9227156c18946d996e236aa33cc43d1ff63fb436c867904ed21362ad884c914f076c0e84679914e19e2483c55b10f923be76c894f1c4519ae2ec866a90fb09145a5887c9123071c1058ab310fd210e7a3884305460e32375c2a30dd521f641581c706660bca428cbff13f23bb2414cbad13f239923dacbe70f6920962cb8fa689f7105c27d480989ca13323f5c8470d9e016469f47738b2e3cfa392c5971ec5031606287488e0323fc34e90228d0b1a742d444fb80ee1a142b085470aba156427d45cf9f7e3fdc3c54145828a3f5a27dce871ce2390406f82a508c228f473189591d12390423082a51d06078c0e284fb1d0a1a742e746758d5219d2367c057108d1a1636780df0d0a01dc0048e8717522f8c1f287011d1212ac04f885504e91c063678077001224946e480590116037c83c8899108d1b3e342807700123a1c7208461124a37243678e891c8200244928dc901be25642cb87dd054a3f645318e7100aa21444c846cf81be022c83c84871d0a110c20d87fb0f6e0f5400183d100aa132c6b7468580ee1a12355c23105d20862342c08b01be192c82f8e8913c63a1231ac7af1f7e202c34940e584da0392240c3f10fdd11ce10b824114950d2649c821883ef0c3c2d541f18d3a1aaa0dfc1db15a902fe1f185b080ef02fc0fb807703e215844d08559033a0d240df84730a422434477882f1c4e1f946d7447383e2156405f81f70ac206fc1a48077134206740458f6f0902165c7b884871b1e20bc3b48ab113da0b742394487846626e444183e30d0216c2240c9bd06060b7417282811ee211ce3b08f6c837f02fc0fb81f10ac215641a480771342022c2398521011602fc0f8819d03ee1584239882f1452360c0df8af28693022c471899f090107c60fb80bf033a022c0048349053e07c42a4848710b623bc7eb80570b2e249469c8e2d13721a14441460385ba17c611a900483e307c41a48077017e07dc4cd890d0e8e237c0ed81e1199205b423e86350a1227ba243c1f7084a0d220f8c08b017e12041a481f7037a0674004885b1fae28a40f84481976627e4240434990660d22239cc3d13f23caa1a4c077017e07dc004899b11c62ecc1518349050e373412184730e4a2f8c1f78be5030a268c72b4473833a26f47ec82dd00aa26e46a741f780ee392c2398e3d03ee15842ac8e3f1c8e078c3a341f7817e01dc725884f001207dc71f82a111de24946e641f7811602fc2a484731c7a01dc7258009090e165c4b385e70bca2c042f88603052a075c0ec81fb03ee090c5d982908c0711c43cb82810bce022c2a4800910363ee410e876304323fdc34281a707a2076c1ea81d706f20e941d0814d0b2117c6238881310121fac14080091c8e191c2f886910c061d047f68fb9052a075c0ed85710aea16cc1d28a590069180e0d381a903b6087432a81d4890f213c412819d15c21f8c3f6847112ce197c17282751322128c483447394822892201c4031ff9044e70090791bf902fe05f8077033a11cc08985470ab21c04150874703c2077c301846110b6109438a8a511fae27ac07c841f0836051427c8487020e110438c85970d9d1d1e3a38ffd05ba086410d821d046a06948218a948e8f1d943b18fbf1fee1fdc54a46039c8e180c0f18e490e8e165c72687610d3a0b742e78ffd152a1d8c11a8ff70ee51d1e0ce900d0fc60b741b9c74506e51c0603b80bf08e6044c2ac898700ee392a364c28905ae17fa349c70113cd051623081448b9f022c3a787470b063fdc21e89b0822711cc05f88910b9e1184089812710b6051638a8a511225044e44880bf08e6173c23082a10ce2216c528841f022619b4339861b21b63ff2089c891017e11cc2e7846110b6294420d8441033a3f5c20f84a30e2a27ac27c8795121a06f403b82b3035e0a840458009095e1efc4148693124a0f441e983d507de0de41d283a108ee12440a28ea51baa3a844c28883011e1644137859b022621f20a2c0090116224423980bf0b9e06bc42d846114a2249420d9079028a0c822e7c2a1033a022c00485cf1c9241e472689251b82165c364489380b20b9436f4891817e01dc2398e4b0116173c52486ad8b2e1092239c0bf143a01dc23985471c7a0a7c42d8a511cda1184356841a8e03170430d46ad88c20674534839112b239ba239c0bf143a38f43568461053e022c2908a51083629a483c8e6f12ca2c746e2847310251ab603b8a1d1cd902fe05f80770d5a1c042a38559112239ea0d7c461088606bc4f6439188c20a8c34e876105ba) (ReplayFast.packedGroup 6 0x1be636f863900b22e346ff8b711a7d1b660ce84ad03560b7417282191c72087402c8816895b07843b287631f7e3fdc0e084ad13d11ae66948893197519de0ce838d109638e205fc33d035e02fc23082a3071a193c15184610a9a179c7b585db10a21a7421e881c8c9f0a8c0ce81450e9e1da437c8fbc817f06bc19e8f690a9a0cf405f8677017e176c0ce80570d9e193c21e827b145902fe08a819d1f4e12ac17288ef0c7202fc6d546b18a9e020a2c2c4430b0a114a0d7c6b90d62110c19e819d0ea6118415181af121e106c42582dd0f5e1c4436c855909f608641168df28ea7110c07b8559033a1afc27d8dff171a153c5b887ea8db31d4c4f546b98d720cf435880f7082e11e422182b3022a1b6423082a3121e1fec16e83d507a2130456c896f0ea7048c09346d9867a06746378f470a9e1b3c36c46b1867a1ac42ac819d09f63a8c23082a31096382c0a2874f0ed21d1e4f386f990aa2ac2358c33d0aca3e8c7b386f91002049c02b86b08df30a8c230819d021e049c0a2884b00ae1d3c7108da9038a0adc0f08d128d9b153c2a446b98d72156420b833d0bca416a35cc33d0aca1b3422186f90d7220547b582e5121d1ae614f86b9104a27fc74946f9867a1b3407b86f90a9e105c2f285488df3210c7a446cd9f46291c7d2469583e6082a327c19d0ffd0cf628e833c8b1b007c22182810b1a2482308c20b048a09245724223882e0f4c1e7866109460f541cd841d074a088a1a8c2e5172a18443db876b03560a7c6f983511c1518e602b86de8c4708b410c85ad0b560f7c066433d8a960cf2308c2e5095601643d8433d8c46110c19e86110cd63a92308c5570c22155c0ce854909f617647ba8e3700b23f2448c46118dd23e9219ec623067a0b942558557022a06742a4887d0bb2253c190433d85ca165c1bb84ab087a155c36684570c22176432788f30c7e18e4165833c8c23110c20b8f670c22197402c86948d9b165c255819d14cd18461f886108d93383c1f88f6a8d7f067442046b9833a40ac4aa89bc8c470fdc2ab819d1d2613ec4208dd489f7007449243f7833a1ae21a7c38d069e0a5413d8b86837f29140df41218d3a16c2087c121021e3902161c4cb118509c682387b8824305f4138808b024208b44fc89af173504861388b0109f6043c721808b1c7a03dc72485db20f21a743118e3f0586156c7258e4707ee0482311c271021e03dc72485db09f6390c0458623087a1afc72582a108ba207235fc08b0e3e23147234623821e03dc72484fb1c86022c2c1897b0e861d3c4148e4a8b031a745254541845a1a742d541f18bb607c20dfcfc31f7e0e140df81c2825304a420f44f59fee0a5445381a4884329ac122882b0416085c17781fb15c50fde21e86c90c0d0b0e138869d011641e42ed871f108a0b0c73b83a907ee10f4303827b0e1e06a43d1821d17d211cc6e343f7811609c483c85db13020dec387879304f6409c300841d0c462bd21c8c45d05420c96366872c86271edc3cb84430b010b0e045827120be177c3a187410b063fb421e82998c0e17fc13d86230d7e09da087c10f05860e4422f827101161dfc18f867f0e9e20442218e830e3e3a1c1898e710ab62824742410f87220b0c087867f1d05043e13883910586117c0878e710ab6282406f8298821f066c08742c387ee10841c8845f02fa09c432f831f0cfe1dfc221843f0ed2204427a82a31562186c30c8fb9064a0b0c32682f50e8d13d674f8ea316a639ea210c08b04e2211438f839107ee19fc73b43f790be0e42087c39108be05f4138865f127e3fec2a08fd9088210fc3899027208e28ac20f869b021e13d41fb83ab095e1f1c3df90ad08421be43a9834b013a05e248dc0df0a8121467b48f6708c20a8c48785db0d3a106c16e87af0d12202c509439189f639fc1c88850921b176c062485182fa09c427d808b1cca214411689ae8723246c13884fb130a151c48683911d212436045871f108a3a344868e72923709c427d808b12363a3c4b88443207e26024c2c2710116417c83c891a92e31c7c4228e8d0eae39ca48dc4fb1d2206bc747488980ae35fa3b8c0df0e5d049622f82a3024e1c1409481250ee22ac2382c45f0e0a107a377c6ef0f5d213606f888a903b181c2ff827b0c8a3ee486d8618902b3da42ad8fa08fa706747b38fa308c20a8c487884b05ba20ac710477d95e60f8c34e85a90b6209ac44446b19e8a31ac5b88da88cef121c6d54313854a1a4a138c27106263932338c77505cd0c4e1388e8904e219c473786770d6239f433f8271011600240038ea10ab62134189872b0dc63a92358c85f0ced19c6138817d0ce239f433b808b0fa6110c21f8ea50cd619fc753845f0efa0a8c3b4881115623ee430d861905ea09f4358864d0e8f205417346718cee117c138817d053e207475087470aae3a9c33885210d9a411c409869b122b16fc30d481d8752078c39d474784e2022c2a487d308863a942ec8ea70cee0a7c22f808b0a421b343a390471026076c0878619074a19142c847d3863e19da189c1b916760c4a33bc4fb04e23a4a124c2ab04920762339c189031a03d223fcaf31afd11c604589f885332374742427188e2022c138847f1c7a2e5c4fc427188e2037c1388e410ce60a6474344a58e2e40fc4b8429988be165c4ac891b022215044e8863b0532)) (q (ReplayFast.packedGroup 6 0x74e10d821705ba08740d581d303490af605f8e8c8447157c00d824514d61d543084097812e088c15e80bf063e0fdc239805900ae38246f98e0d126e200c2aa8e0a87ef0c7c1f884fb07a6150c251847300ae0fdc4b0431f856602fc087819f063e11cc02c805716ee38247068d3308c20a8c1c68e0f12ba00dc6588209076207ac4df848f138111ce0938e7a863f0fc41e984a3063e39ec1fbc46105461bac377841e863f0fc41e984a315fa0f5405f831f1cf6118415186eb083e0b743d787ad0ada086218fc1271ee50af61118097017e3d947b4880308c20a8c7b3838d1ed6176c2b185490fe211cc15e4223812e02fc087864f0446193c14f83f70a8613ec18f80c30a620d221fbc64f021e0c7c1fb86f905ba0864061853180b2015c6ff822b1a7d0fde14f801d15fa002c061834900ae01fc1168d86863f193c14f80bf021e0c7c061834900b2087414c8e30863f0a7c18f835180ae030a18fc01d15fa002c1a4807f043a36e414cc1e315bd088e14f80c30692016402b8e231b5618941158f46812f0a642ae822309f60d4404b85531be61afc22185511e5d088e1a882990aba045427d854920be176418f844304461afc1fb86c886a30a6404b829f0aba13ec1a880c300b2015c2a984d91a61129e2cb8e0086a3157427d829f20be15242ec80c30692016411684171c0214c41a84299812e0a6425385531e51129e14f8299012e030c02b8553070713646c042999ce60a7c04b82990186015c1a48487045a360214cc29f012e030c02b87a11e9231cc4b3409785320e0c04b80f71075025e2c28543033e13ec061805900ae154404b438387060a64239c0f712fd0e0e05f810f053e0e0c06180591c3e1d5c0f1874d15be3fb448543838186015c31242998706177c2f28383094e177c0ce905f01ee3d9c2398e0500b21afc7eb843d0ed21a7414c447388e6015c2438d8c88e703dc7b380bf033a1a74239821d108e17447e944a7817e043c2c280c300b2015c25386250efa34da312c29f0c5a06ac16e82190436087411a8adf02c20784312462d853e1d942568fbf0eae18966d382b71a21129e2438da887070e0c2ec84a70bcb15742a444a7870617640ce84a71ed612ac17285970cf20fda253c29f0186015c3d084d91b590e0e1c1855d017e045420b80f709f60c7c25380c300b234f44048af2894f067431c882f05ca1e347d94383817e03dc7b38fa51f3e0a7c17288e681070044041434f8776164218fcf750d2a382a15ecf290c9e3d1a05fc2bd017e049418f855b08be04541a78b5310fa19dc14a85f7094e016471c83831975129e17f832d09560eac694434f857a02fc092831f0ea60d3c2538059084232ec3718e34894f117c33e832d08860eac692434f857a0c7c2ad84170bca1b3431242498ab6082c00d8a6b049207ec31642bd863e156c05f845f0e560af42a7815503e6300410586b108861b8c35f834f19790af618f872b017e117c31288450ea61c7415e84a708861b8c38244a799ea37f41d5805906590af622f80f7057a0eac196805900ae025a15ec65d087e110407b845f033a2cd45988cb900b2059c81b82ff065a1c4c25382bc8e3b006c38e4753863e156c05f845f033a043c0fe80170bee082c0058295001a212c19086cf1a55189618f855b017e117c2b2811510fa189414a85f70d62110c37180f70e0b1afc65746b18d62016465c8e3707070eac1c18c1c8d630bfc19684ab0756349a32ec0f708be1afc5b383ab1971189608a819d10960e3448380f71c6d0c7e18f80bf026a049473d431f8e560c7c05f819d026a189422186e30d9e25dc676854f1265189605f8135063e117c67e83ab0c490e0e3d787ad1f863f7c1c183a793ca0de2196c19d065904d622f819d053e1cb438b876b000604d40d5431f8aae02fc087877f1fa20e9c18f865d088623dc33e86bf07aa0f442518705053e37cc2a789368cbb02fc2ab831f08be0674358884b0d7e0a7c32e8c011e5d1ac66fe86b11a790c7e07b819f08be067418f865d20be1e1404b465d833a197434a884b053e3dd232ec4170cba38dc14f838c874f117c3a942bd874e0af23bfc45f001a21a43a9c19d05ab222c39641af8a9e244a05fc2d508c20a8c1c6819d109602fc0d7801f0ab6045420b892d0ea6153483c8b91024e015c6a0880917c51d4e05f81af125a0b542ad86d9833a1184151884b003e043c005812700ae058c221890f1242048c38b80fa82c7105c69e80111bfa13cc2bc8162867b152c2ad816d08fa0eec0fe85090b22124423b42d5867a02fc2ad81af125a0b542a69079003e06746e986951922248a34ac19d13050b560d780bf003e156c19e819d05aa1afc2218c8b12450b562ad84fb033a38d45c684430b1a0a1c3f58dff17920b522fbc55b03fa17da0d7c0bf067a04540ce81af08c20a8c425838d0d2a1b62210c01b0ab6108234ac55b14121a5236cc4610546049c35c8443121e1bbc20d46b9837a1a5c3e9469590fa38920d7c0bf0ab60cf40d78fa30a9a04540ce90791f4e21f425582e511dd06be22180bf0ab60cf44bb86bf1e8e1a5471140bf835e0cf405f85590a9a067483c86b908c20a8c1c6884b0c9e13ec70746b98a9a156483c819d0d723ddc25582e5129e13ec70646b9853e15342ac907909f619dc22b847d0d721b6437c82e51d4d) (ReplayFast.packedGroup 6 0x346a340a79bf637442a6811280b70a7c010832d00b501ce07d841f064613e43d2405b853e025c2118349018608744078adf04fe09f40ee80bf08b611642cb80d5011a032c16e80b1043608d47de874f0dfa1c543ca85830ce603d422080a7020e1c640ab877500b60b9c1a5878707ae0de4200807281970234002829f0356401c3b2823504721c4410d867301960d545d784fb07e215643d98c0881ab0a7c0de80d505ba086c11a825f1f7a092c3a7874b063a1c5453182e70ce61de43ba90e501961bcc08386c70d8203d404e85c881ab0a7c0d590070eca08ec11c87110ce6032c5b283548197439439c810702f203d205fc29f06920874407827d04fe108c04b810f017e110421f859705fe03543db80cb083e128c1e883d307e2169c0b982dd043602cc12381490c823c4a0b9c29f0356401c3b282390e2203e407d810709f2249c0bc40d5853e1c5c3b5847d01f606ac28b80b081970a7c05f843f08820d2410e8adf03ba203c13f8097021e06f43db8797083e128c1e883d506f2035416e821b046a097c7de824b0e9e0c7419f871505ce052407c877716de032a06ac29f200e035411a8b6f0e922e4a06ac29f03561b7c3b287690ec61c447df86fd1fee03e407d867301aa1fdc0e040d5853e06f40ef81dd05c60ffc2008173101e087410b8219066a092c131826501aa21ea0b9c10702ae1c6413f81a1014e087c039817300b511f614f832d0e2e40fc3b5870f01f203ec33981ab04fe09f419182dd020e086c872823506aa07740e04021837a217c010447393461fba095c5e3025505ee194817a871b235c5a742f78bc60bda18fc545127106e600b81b885ab157449742578ab224020f2c01504ad06762ac847c809b003406c8015009903fe1f1851a80430e3418f802301fe0082092c19d08c212944e74113853e37946fd8dfd0ab21cac0898dff08c22c7440888130e2a29443b589eb083e0b540d540ff821e002c00e808f818600b614f8023012e043c1a4842307f608ec48c90070e9e0b7437b821b04be092c1ac8ab3067e160c1028443024a079407f8945011e00b21fdcde5094e089c265874905e20a0e0a4833f0495049614f84230b2e0d2404b823b1232401c3a682dd1fda086c7dc825f04960bd4141831d0ce21db2057c125098624c2010c097021e3bb40058021015e0fe63568f48815f132c3f782f1015e05221c6c31f053e0cb60f084ad03560b7410d8219046a087451081c0863f0c7c1968e7300323312196c31f065a0e3400c801d195e0fde14f823b0186401c02a82dd137232621c6c32d021e33c47e88df706670a7c061805507050cb618f832d0032007466585850ab20ccc2308371853e0e341b88cb8871b1cac5048d290b2e108a1b8c29f0476030c803805505ba26e465143338b0a0a7c04b80bf088210fc14f819d05fe15646e8872b141232ec4ac8cbc865b161414f831f012e0cb4199846106e2387c061805509b2369a1b8c5851d1e1cac7484333812e0a7c2c280bf088210fc14f832d1b960bfe14f891908460d243a78597043a1c54528880f01f603e420f827d05fd0cb60ce801519ca3444689872b1a2a11844ac8d17121a1fba18fc10f00150bfe27c84af0e36041a16ac4a305ba05940a442c189460522092c93109720dc205fc98116ce1fec38b876b07f603e47dc82c105c5025e04b867f05fe0b5400d8017012e049418f80bf065a01647188cb70abe1b8c5fa8e2e865b025c22f819d0e5d0b5618f810f0016003c0088097024a0bfc22f80bf05aa0ccc02c87d506590cce05f8dce85ab067411182d51b710c7e17f8097024a117c05f819d063e1e147188dfb01ee38bc49d866a863f088c74f42ff812e19fc04b80bf026a39da170c1c7041620ac111833310fd0b7e01d870a857b176c36941e9846a02820e9c0590185058e2ae864a824f1a7434340a1833a223204bc0970142058c0e98059024e06742b08bc505bd074e00f856109f607a40e98dd305c20a6e2a8907883d3158427d858d03d20af4170829b20f10b861518461071a375215ec56109f61b620f4c56109f6374a0b1c0a102c601640938e9082c702840b18e2303d2049a0b1c09702c60af42a38543048a20ac10b82dd05c21184151890f0dd610f4251881d0b4e0f42170c0a11d210af60508097017e0af4170810f217620ac16e82ff0d2e243a17fc19d1f463d1c22180110d9e36aa170c097014203dc35c42bd9c46387c4018e2082c7028404b88911b95028604b80a102c60af400f855f058a2484221819d0abe0b7c5de866b0aaa2e7a16fc01f12450af600f8163125a157c32581d3821e002c0e980571b8a004469541d3833a105c279884682c7157c2c6810f125a007c00581d300b2015c325816283a702fc087892d003e002c2af858d033e067436886d5206e3fdc7f681d3046a08fc15e864b1ba10af600f816700a6208c1f28295149e27140eb836b0086083a050c0970446028402c81e980ae144c69b40a1812e02840f486950abe1afc73286970fe23a4a0f4c223033a105c6fb88470c3e155433540a1812e088c2af80f70142016418f40a1812e088c07b855f033a0af44238fe10da240dc82a8ff71fda074c11a831f02ce014c05083e507f2063c1e984a3129e0bfc16e82e105be116c10c821d034a3f4c15f81e9175e25aa18fc64b1c41))) (q (q (ReplayFast.packedGroup 6 0x7a60ed83a506d60dbc1038c17077615fc14f8c1f03d21cea037c22d043a0f540c8819300de0cac03483d3028608440cb81910a62001400680b504b6146c5cf45318a5614f40058fd100320fd2195c06f043a0f54000832b0a37065c0ca834b08b20e947fb882d00a1037e06f89ca82e7037c0b9451981be146228bc0df11b913e606f8958828b037c0a244f781be20ba225c0df089513ce06f87bc89d7037c4f044e781be212a266c0df12ad12be06f8ae6894f037c7e9423d81be08f2252c0df13a5123606f84e68903037c4e8447d81be40aa04fc0df013d044606f811084eb037c13a445b81be1b5222cc0df0da1106e06f8fe08803037c81b43ff81be1f8a1fdc0df1ff50fe606f87d887ef037c3ee43dd81be2b82001c0df0005014e06f805287af037c7e6432b845a2e7a0f4c46308be30b42f08c20817f0a9423180d680df037c116821d07aa065c0c880bf00020f2c11985a50b3e07a419583d715422d440378b7a87af306c10e80df0002205c61a439981be15aa195c21d045a02fc00083cb046616942cf8b2503d32c5c06f83d503d20e641968743107227a40d281db07ae0f7419589a687bb037c5ad806f17090f5e06f8b7700de2d321ccc19703222a841cc8ba283d3037c1b5819703220d941b7835d169201bc5b98aa10176305c0f48bd08733037c40b43478e462d82128c0df129d046e1d5834a817f08cc06f83d307ca06440c981430a7a08b410e83d50a720dac0cb836f0b4a167c05f898b15420f04102811b16222c7c58d8b2707ee015c7e6858f068e09442318b3882370dbc1b582050a7a14e41e080690a560d941ae811b0b1e0d1c12885470e020bca08dc36f06d6081429e8539078206440c9832307320d5451c894911f2275c08d8bf28733309445a8c4086ab07ac0f38c16817f0dc41e983e507aa02fc1cc835507ae0fdc1ee8b8515da2dfa1fbcb2d15da2c9a1eec0df00dd0f5e5ad8aed16a902fe06f80690322064c0a183d307ae096c16e852b0a7a0f741b683f5003e02fc5b18fd700de1da458d8b2515622ce21eec36506ba0bca05fcb4516ae02fc5a643d786ca0d741eb905f05e50f5e295853d07320fd21b8c01300150d56295853d0ab20fd207ac0df01e90d1e29c836b0a7a0d1a1a6c3d50697037c50d43478ab2155c1e08a0e8667262c5d6432d81be3f5a192c0df1ffd0c8e6178b2d0756319a18bc197032a1c1a086c49902190c560eb826103b10c0624684eb06e90bfe18a86a4836f154c0db42258a8616a20ffc2ad04460ac20dcc22503fe06da0c6c5610371062e262868e807306340c5818f0312225401c885685c70b2c1ee42c38ab2152215fc5a30bd5033e0f080cf034d04be02c812e850708fc4fd4253967a0fd20bcc50502f108e65458e74843f133427183ce817302d441e80b883bf0bd40ef4215803607420f8c3170429077e15f86f28383177421c41a18676099414841998332094a0cdc54707a210e421d84e902f312342fd4173875a1c0a0abc4e1091a14041ba4151925642141e9412585960b443004113876a29d42c540f58956253a06ac19b022502fe05f82a508c20084087819b01aa0fc41e984a30c7618d420f40d583360a944ac81bd01ea04940898e1b01aa37a2092c2a50336222c41788130fc61d3c34940f5837a066c69a8da3109635bc06ac749135e0bc4265825f050502fe05f855d00423a1a05fc0bf0042043c0cd80f501aa01547eb80030e9e0c4c21381250c963e2c22281e71e76184c68441259f1a11140f38f3d0c26342a06ac4fb0042105c70a8e190c9618744c083450e8a40fc1f5878b13fa03546fa40f58042368401080bf1b3a192c6cf844313020d143a2903f07d61e2c4fe8d7f01ab154c3118548817f156427d80bf054a066c06a80f50227015450841078e9e405207ac2a508c2182c01084170336256470d8a090c3a26043fd86cf207e0f543c188b681ab0a942308021033634d44ac84a51b46260450484431b3d02fe0cd80210ab213ec05f8e85088626040018d4b00aa372205fc72b141238646d089691f290086010867f017d031606287ee817f02fc01640858aba2fd2016c0c3005a110c4038980805b008414f8097005a0d24211821d05323d1477685971e920bc416140738aa207c2016c021053e025c08781bd0692108c10e829900e63f940058019005901ce14f80210692087414c8423012e043c0de808500e6150c27d802d805a0fdc1fd4085801a1eac6a3859700aa39bc2408dc480e70a7c010852114a21c541a4821d0846025c2cb808505ba086c11a81611f7a1d347f68fb905ea01cc23080d501ea15740a88f5681eb41e482f8f5681ab3d6c0b18f58810b0a7c84481ab046a1d947df8a230eae33843a480848197372c02a8d4c817f0a7c02d407380e6110420d4021853e008402dc22d0691008614f802108be0c92010c05b012e043c0108eed06660fe46fb87ef09960bc43a480b30291029e2ac808f8aba3d4a010c021000a023c22180a70ab239a2053c8071241023e04b80a7017e06f404740bf89f60fc42a185470ab215741e98ef11ea23d4c180859709963d52053c021000a0a7c04b810f033639a42ac84fb100e029c3db88130fc62484220843f017e1184092866d0c36186427b84af0f8e1f0c3bd90690c9a0d1c1a682e7100902fe061837100aa) (ReplayFast.packedGroup 6 0x6545cb80b100061e5c17b83a500a2076c22d8fbf06562af45d1432b804a00ac2688c4685ef18dc01242f58a960bd2128c0b104a10bd62ab905b0bc20d4a128c25107562c5a12dc02507aa000c3cb8a37176d04c61d4834a816304c4000806906ca0d74058825a84a30d34012413187c600960988783172e0f441e78025094613141f2825117022db404b8b7a84a32e5c1288b9a84bb117c1eb425184a2215402941218aa204820f4c43d064906de63180b517fd04c60c88193026207a416e8069036e05020f4c131016a0f4400084a317662ea45cb86eb00420dac1b2836f06ba415c5e2855f03d22e7c5fa8bbd0473000c18941e9972e0d741b2802106de0dac82b855f01ee192c5de41b7800203a40878399190105ee3548a7e82630d741b282f300d2086c11a83cf07ca00045cb8197032206540988bfb00a62dec550898b186a313c5b4861d074a0eac0ed8051164904c61ae836505e601a410d823500020e645cb83cf07ca065c0c88c1300a62e4455080a11895046611a861c81770e941a540b581d21ca2058c02505e502362ef863e80cf08b40db405f86d6065c1b78195041a081c00c800f009500964c581970322009400a853d06de017c550853906d6065440c405f80be019c5d4405f804a005402f85390a56178c08e80490aae001c23d8b4e80cf0dac0cb81911542009400a805f016a08d444383e50a720d940ca80b10a86151c2ab8049001e0a2403380510afa1fe404680ba80cf009400a805f0162151c024836b06ca003c14485570a86065c0c880b5046a221c1f28aa10a720e942bd87f90176019c14f8a8f175901260cb8195009615fc02440b180be28240cb8191004a221c1f28aa1016202ee5ea8c390472018461e40b180be00940cb81911542005405a8235110e0f942a5871f011b019c0108bb280cf2f7425683bb1545017e2ac84df0ab214e4012819d0a56047423b402593160092014cfbf07b9009e14f8348804b02ec0cb819115420dac0c9836506de0d74098802700522f54012820d158e0eb40f3886d11f2017c5e88789045a2d1403389a880bf02ec098836f06ba0dac1b28029004a2b1c1d68197004e0644550820d17aa079c436853d0bae276412e819511622524584808d0f1a411c1568387070a0f1c27e85bd02f6033c17e8160805304c405d83ab004e04c405d819703222a841b5835d004a00a4156851a8053009c29c852b06d606440c9835d08ae11d426482ad06d60dbc106819703260f1c61883550f1200a414f81e718ad00a65fb8b4d00ae14c2012c51d0049009e29c853d0781009605d8131032e064455085390a5611ec013874f0ed220440148025065630d41518c46804b00a432f819703222a841b5835d056a02340c9802505ba086c11a8fbd186a311c231861b1f7225bc48886af05ea0464058402586d60d7415a802503563172012c197032a118c5588879117a30d401281c48053065c0c88aa117d62f540148fbd046a086c5198bd88053065c0c88aa10959009e0cb8191154202ec82382f703d20e241c383e5016e0024256836b032e06440c9836f032a219c44e8027005222ac4598205065a1e24000805f022e17245a341e9895a118c0f48c46895b2fac5ea82a117b10bde823819703222a841b5835d056a0bdc0cb819510f222f4013838685ef411c0cb819115420dac1ae82b50a56064c1dd84c90c4e12b41c283e5016e168c17b43bb919a0eec5f04627979e118c60744ad8322064c0ca84ad112e229408b832c895b065c0c88193004e0cb442c811710c104c605d819703222a84295836b06ba30e45ee82ad189e0a7c256806905ba0bc45ff813118de2ac48038769046a02d417b814518c504c65ee8c39053e04c419183c6895b02ec000861100022f740cb8191154230e4627829f1446319c0988c6f0e8e0cb43b4413197ba0a7c6008131095a307a098cbdd18021cac60f845318d502ee09884c51636065c0c88aa116422c9414f813100d20b740d587651f863efc05d8b27003a2b4c05a40bb832e06447de8235016a02ec00483e514ae287a098cb1b032e06445508b21165604c403482dd164a0a7c0d5876b13162c9c157c45f0e5904c62518b2b032e06445508b211636262c593813105ba0abc59241319636262c593845f032e06445508b210946086c11a813116360a7c59246258dea1162311c4a50f461c8230fc7511f79187630881c28c33043c62943558c320d54620461983c2079c6124611865a1d3a2f5cfc307b916162c2841e878f14e41b5853d06de0f1c10688748ba31ff43b245c98322064c0a145a587ce0f5a2d1c00106590d4e82f83528b170174009456b8a9a15aa083c32d020d161600187b68b071fc41a9456d8ac241e22b5d07906a714ac1a945318006189a28dc191032a146c45d88a901e6232a28dc51b14ca03bc4b6451b81e203b44c643bb88be118c63e433388c60f5a195c29f054a317218bc73107f507a614f8c5c80df0e1400187a280570f54116806f043a07a418b8b9f172e043c1b5836506de0d7458b9057176622d4074802b07560cca18bcb9f172e065c0c88aa1043a043c01580e9176500ae5b18b9b032e06440ca805902ce13341968743034a2c5c015802910a507a60878009000e065c0c881950096012418b83a5184203a460d8bf317a207a455084cd16e5)) (q (ReplayFast.packedGroup 6 0x3ad219cce6505023a3a188c50b06710646202856b0322049a16bc4c107a509ae1c48619071900ce2d1840f0bb6154434e85ff05ae00ca113c26b0bad00ce188822702ae0bbc344821b068200ca2bbc4e30a0205da207c5510bb6152409085db0aa21a742ff85ab0aee103c4fe45038a0612dc1f581768207439c08146418aba11bc1cd42ab901a1f6a154c2ab0552055a2b4c2810ad21f6a31dcd530502351a31cc059141918de2ae85e108de15241488909078212c446c43c188de0fbc1f5855d02ee0f0424b83a1001214f231ac79514a22472317c5e1087509c61d484af04e2246a316c5530105189e00f80770015187600f856103a90c1634e83048c3307840f58e768c1b390c3068e4a8c1f39242218e4486ab07ac1aa460d88ba3912304ce991d0e392c04b8e5c8bf70dd4720438999960e2466145e5956a06d22e4c8991d0116f67338e9705023a022d1c5db0aa228b2093c5db024d01861f38060828315140a043098612007c2b0860d062a308c0ab40c981920b8a2ccc5430a8e18122c4c50f01661682036c6fb00d914ce263843489d313a40bb440b881614ca2c2c55f18090dae1d4836a8b0732d46558cb3012e32b2146c2b106ae0a322bfc007000a15ee2ae846f0ae310ec21b83a312b6140c2708b6b02ed15be2cb891a85c70c24171456b8a0610140bb43d9871e0f645298af28a7f00fc4cc8ab08a7b178421c84370962119c0bb45398a1e209a186c14902860c345d84533815a1662298c647119e0f72295c5610e79147e1d6851f1071149e317802e8a37146c1d48a828a3726b4786451185421f7a27ec14315de051a264c219042e0bb417484c8874f411c3ca83a7070913c67a082811f31134651b83790762343a259c545098e12cc21d44c9847e055a0a0c141087512ce2a284c702f210e2256c4c50871123e01f84630f3e1cc448144858a6a12440b483f489070bcc19a8216877f0dd41df8e3e88eb123c0bb40f3861e055a078c2d902ad03be177815681130c3404440ed81e203b445980f3115d03b607680ef138103c64a688a101e22512238c309066a055a215c7ef09960bc4320440d854a118c07c43c780ae227a1e0c49b080e05da1dfc2a320dd0eee7698ec505023b8a1c6ce6103ce39a21c4c1e319890e1e0f18d0686eb0a7c1508e4a86df3a2c7218e7f012e39521b5c5eb07090d965348e6686bb110c7c443559d3a0a0474143539d120a04752434d8a06149a1a1c56102de256c2818176825b04b42a4432f8a220d0c11186bc8367165c36540438aba05bc0b4801f03b21cf40058043065e06cc2c4808d09e218f2197c52509360234197863c84e70bdc00541f9854209ca0fac1f503f2055a180ccc705023332000c0010601068600081a082f300040bc415180020542195c0010bf5066e000819a85c7000417142538002094a057c001015d06be00081ae8647000429942f7800211c2109c00104250bd600089c482570004095429180020e32143c0010909096e000865a845300041144237800208da128c0010de108160008bc8839b00045e041cb80022f8a0dbc001050d00ce0008032832f00042594195800210320c9c0010f9106460009084830f000429f417780020dd20abc0010521050600085430746140c4ad84370c1e120a098c56110221fa432381310b6615c42b781db074a1cf40b4829508ae02a2098c647003e158440887e9006a185c22b829507421cf41d2898881c7000400e839d02ae0f4a05ac37d01633f7c1fc406981c61e6c50c405f865a1da455840518bc610ca024c5eb0d3500ae2f085e4804b11bc0b7400180d2151c02f80b5022a2e5c29c852b06d614f41ae8025000e002408780b1036e11d4000855700920ac41e08b2b0756146a012c0250056085c028806906de0d744c5860880a30504012802b00be085c03480b5172e14e429581970a7a065423a83bf026207340e5851b00a20c8a098c53d0a7205041df852b00be02d423a8b9706d60d7415681310a35050602f8069016a15640c34131976e0ea45d6406982622ea40c8819300be01a4000814105ba08142518b970dd600941ea8bc50c96231c0bb413180be02d45d94001840a000402f80b5022a00941ea810f016206dc0988c76840b017c05a8115004a0f540c8819302860f4c08780b107ca06dc5768c7680d301a402f80b5021e2eca034c06900be02d40c3cba917662e5c0c8819300be050416e8143094600941ea80210dd6152c5d688f717462f143358bbc80d3017c0128191032602c40a183cb00d20e9401281910326017c0a18001069902c602f80b500ee1862034c05f016a0e6c1e98457094600042c28bb280bf00941b2835d04a2017c2ac825b20b602c42f182f300d20f2c215839a8163094402f85590ad602c40cf825b00be152c12882f50ab214e4295836b06de196423b8591033a05a410240b184b6017c128898b004a00ac29c836b06de0d7417b80b105ea19640c3873681630bdc01280b107aa30a4610844306490bde128805f0ab22e6c5cb85831842025c60d405f976e00941ea80b109e62c5c17b83a5172e2e6c1288197032a014402f8a4f02d20f9422b832b00a61eec273432b84a2262c5b142f7804a02c41a6425184a22eb212dc0b1004a0f5405d42518162065c0ca825b00061e5c12882f505ee0e9402881fd032e) (q (ReplayFast.packedGroup 6 0x10ec21a85dd0bf10f062ae85e10782242226ac01907e20fbc1e583e306020ee41d08547033610cc003849910c5133610d821705de1af42d38686892b022c2a4433381d20cca23fc08b11a510b627784fc86231a34188868681cf0e4c0738acd06b62aba214c5591411100e1e7850307a10cae1ef83db0aee0caa1e2c301075f0f3c1e883eb064d0e362ac811c87072bbc10d435595fa138c2ca413f8ac210dc09f843a8687157c442846f027e10da199c4c703350c9e25d861886030f7c1ed817685f7015402c8d4484ab02c41bc41e586aa0c020afc44302be0f12078c26701e1068e282849502ed036e01e8268802b055c128801501b602e20ccc463090104fe00f8342806b00d46a540f987d603e2054c0a9006a15446cf8199027e00d46cd83a90cce357a0ccc0351b3104fe01a808b0a8a04fc4608d9907520dec3c78fc32026115c21d84c51b46165c0cc414f9a7618cc64a413f887a04fc2a2808b086e115c01a88c11b32368c2cb8480827f022c25640f987b60f3a054c8c1006b00d42a88d52806b04fc2a580f90502079401a81eb03c6053c4da87650ec6202c12a843d088635246a7808b0a8a10dc22b80a9192e35346aa801701f5053e2a580f9027e00d40f181eb03b607942a182951a92075c2958017193d00d601a843d034500d62a580f9027e07940a7828109aa069c3a08fed0fb61f5c39f880b1fee151404582fb082e10dc199808b0a8a10dc1d28d4d08ae0a5456d846f149e2f946aa82dd0a8a0a8c01a8a8d07f219bc34886891ad10bee1c181a38a9603e409f81e5029e0ebc14081a70e823fb43ed87d70e861e541be85f30bea0bec193866909b61a640d188308707110c6a7414f8502069c3a187950e7e1f4426a82950aa2022c2a2854313761dbc21e8383071a115c21b8da50a56007c0a78a991b650e3614084d5034e1cfc3e887430f2a1dbc4dd843d0706353c1c6871d1a6e0cb402c84b31ae10e3621e808b0a8a10dc2a1846f003e1b846aa4383852a022c2a28333086e363c15085750c8a100a199c333053e0a8c6c68d8f08de3652199cd631aba3584150846f0719079609f82810a9603e41d481e50ede0dec21e833307060a5421481e31a910e0e140808b0a8a26d426a876503c63f0c1c18d8e866704fc2a580f9075207941bd843d0ede022c2a28333085a115c21b8d4e885b17444da4333827e152c07c83a903ca0dec21e876f05020a541998429834e1cfc7e187d10aea19143238fcf0807022c2a285430c7e10dc6d943839f9e10da199c54303b607ac0eb8017192d07964a0813f8a86151409f8d4681f7022c07d418b81d20a1a091c45d0e5903e609180f911461dac04580f71b5e0a1c6dd81418b2e0ffa091c0f911460a0413b80f91146022c07b8daf09660a1c6ba82e51b7503ee237814081f315142a1854b027e3612079c08b006d03763a1874f099d035e19a80f281a70ec45ce40c38c8e0c5c30b40bf87ce00fa05ec3a900dd02b649584cd07a1029e1f9817680f30a84201404b8a8e029c087807911da23ac2ab855b1102012c7a08f2b1dde11e423182a51e6e0acc0628f4f091e1aa41f28a7f0f6a0f4a025c5570ab603a47768eeb1dd20e2429080e9021e23b42ab88810ab63ba405f8de508c6002400390470e2a00fc0698849081a0f941d28ce101fa0f4c027804b085a10a425884bb0afa0374250817680f3029c33a85570ab639b408780791e56021c150852109ee13646c14087821e3cda03cc0791e6a3c9c75d80bf1bea0a942318007010e35fc426805709ee204c199874f0c36170c4f3408780ba11fc1c7823307c602b4043407980f23ae4150852109ee13646ad40798546151c03c8f2908c6139c6f980bd0ed220440d58b1d0c360b740618f32817b118c823871509ee034c42480f91afa0e940f28cec80f30a8c004800701f6118c06b80bd10b60d24823871509ee00fc0698849081a34c41f283a5195e03f41e78079009503ee42d84f70705030e353818a817b118c151800910b6030c8238715007e03ec1f28165024617c405e41e581fa079233bc44708ce10ca33ac0a71d823ce433a8f530abe3cb414f885b09ee13646c246759d823d0c30584630546158c2738dfb0ce3193c41583e5085f0b7429f40a78116043c2178f4b01d23ce47788ec1014e1584796885b07b213dc6c240a7814e043c2178f4b1e723b0415180e91de2022c1b687a11ea910be2ac808b0ce200242a48431085e0f4c49583d107420fbc1db84cd87be05da053c10f014e1334338c0771e6d1336045800901d2152427d8431085e17846ff83d107423bd41ea83a5099919b614f82a31e61189631280308cbf0154200465d8eca3ee232dc235036d193e1e981b1144e20aa326c4830431186625881768c0f2afc15081db0c2e19142c944e18c02181c24b8adc868713845b583428b4707cc39e458783d6069a24dc5e70b910e264568388890b126c242428d85960a32071c3f101c5115624a84548aff165c33a4343803e0d0a256c5e309590636007818c8373003c0dc456b8bc215fa259c0e90965142e2728586881f156c57842d580320b52072c5db11fd011620a804501c909ce11b827286733c1414f8efa859312440bb426384c62ed2081c48b020507b619c8f7d11a23cd2081c2c9020607b21c6cd67053e36821c4ceab0542) (ReplayFast.packedGroup 6 0x2a43088d3100b217d2308c0a9022a0f1c2fac0a90923000c2488980811f023c7a1458392361376528904708ba137228ac3ab074d137e02b84f28927156427d4491887a00cc1b24487809604b222ac0a91cc51066426831287fb0a9423185f487973b743958ede844f346c3958d1c8253000c3d441218242332a054c47b01510486667872b199902a6090822702520f2c1fe840306fe02a2201c8f1208e353c26283d307ca00fc6a14129844e04841e5812907fb23146a8412986fe0ff409480a981523552094c12308ba0a84478876b0356294409443fd906a06046aa872b1aa50f2e6a582278242015c11386af0796064474a43cb8242015c11383cb0302015c2a5871f03223a621e5c05703223a02113c1210796015c00186af1d0620d411343cb80ae000c09180030a961c7c74388351d460d5633c8980815302a438f4227930219e474e4191898a178c50383d307aa0f941928abb07ad053e26285df06fe04b4503892b07a6064422783f4824311ec1fe82270242053c087869e844f0ff4090814f044e0d541e580571a6a34ec4d280f7130219e469e43cb8d5e0cb406e8cb686ab0164364832d00060c4c1aa88a320be41e47d881811f150d562ae80dd1a4206046834227882e04542ac8a09044e160c1aa84f701b90d5669a80971a59089e02c800306261b34666412187fa0b5c0a78417037a04541138afd01c70c0400ac4fb0aba0fc400c82d70a6a0ee4071839d160200cc249849107260acc00a80eb051e3f9401d82da81cb2bf416b83010b2a128c57e83d506aa0fc427d8019082e0ee41ce80e508ae048420c80210b91089e1fe82d7044a0b541138dc91a5615a46e9422785aa17ec23642258602100a090c4170c1e1062072c69d006600642ac855d089a199429a8525077203941ce83cb0242089c11243fd829e11541fe829b08f6121c07b8e7e890f36a43678f9e88f7220c1f18af313720e3c11986810b5d11561fe845514120c7c82d445587fa137c1fe8a09029e11ec02b845488f736a407b8d9887fb0ff428a814f090e155c001831308f5121e22a814e88f7000c35789810cf23e7a22ac32d00060c4c4c0843d00663df44788fa286bf01640c0414f86be053c22a85590aba0ff42438afd08f619dc3084487890e1844318867700ee1a7e0098fe48cef1b243678d388c631844364811500320b5c0de807700160f6c1ef8b0106020ee46e683f10b2a038c290803309260b2414782b3072600ec16d8015802a094447442d787de0b5a308cdaf1f5615a602b8180890f3e0c3678d9a88f73e0c3648e1288db01640834455829e3a2a1fec543090d060619688f0829f0d7c0c0814f140d0cae5a781ed88d61194180414f87aa151c0958331098a16542ac83d3072a10cc21e84d5064a07b402b8579029d04ae2a384c5049e0f4c495839507de04aa127c46507f907b602c83248303060426281bd140e0f4c49581ed0ac606462a386770322148c34f812b0c621a1a0f6c3d30aae17420c0c28703da00240038181037a158c26283d3140e151c227824f0866119c195424f87aa10f42828455080a126412781db03c607840278d10889f11b40c9c5f9086506061988557098a151c0de844f07a20acc14783d3125607b41f981970a5a06042198193092211ec28ac0571a9911ee2ab85470622166c28a859283030f4c1f98115087a05e424c86d705ba0bbc0c086bd057e1a1c7668ed70d2215a20cbc40508f6065a227c4c507a624ac1fa85250bf214240cb41c58c2207121afc6bf06be113c745451185420352227c4fb20be3a046e68059065a1d3c50a8e9886bf152c35f835f1f2e078c227854920be176c7cd8f7909e21442227c6bf06be3e5c0458f790d9238743678da5056e343c22780cf053613c21afc4fb0d96373482f85490bb608ec368835f047a1d3a368cfab1f063ea41508a15200626d2365c4fb0d963732367c0570d5d1b2e02c823b0d9603cc367835f054e1d3a367c0591a321b360f08611084d1b2e11d86cb06be1d3c06f8d4e8d9708ec02c8f8301423b6a364c0590d5d1afe1b686b981160a1a35aceed0ac23ba2358cef50abe3ba2357c32d0f1902661fd86af013101ee11d807a8d5f3fb442e469b848607d234cc2a313790b1e1638f208d2b0a04181469385020a9c2b342df9f861b72136c3fb07fe3fb43a2853684172a84122820b04da0b7c00542c787fe1d141fd8fed058d0d3e0fe834e8a2b076c28a44a7843a129a347c32d104117be14085ef05f1173e1ee85cf07f11a3621e844300663bca334cf051e3a3acc3348ce8837f1fb40df468985420a94756467f83c6235233ec1e111a919e621e80328ceb007c0054663928e1e7a30ec61d0a5608d414a809f09f20f94331466f88ba2122334c2810fc1103622b819c81fb03f420646678bba281208fc11f139222fa2e9c597013e174c1ff44e98aaa020a1a1c5e10685101620284e88c8f12b421a84c7090518fe47281c48593140416444758a0211d2319c1e119bd18be60c81488bf70dd43e585fa8c33143435a45f5a07a071221cc5e1087205e431745f3875a1d9c45f45d1824e143407245af8b6217442d745f186c6092a29ec5e10a7a12ec21c45d18a96294a053c3ed014d15de16e821902e2051a0cbc19700a1148600e839c8a0700641ce44e39d2639541728e7e89b7))))) (q (q (q (ReplayFast.packedGroup 6 0xafe14882be832b157423785e1110a18dc21b84bb079e0e6c56b8194857f165c4bc8e5082e3165c47e40a180b20282086c10501da393417c84c70a760ccc259800b110a006415983d30a920e5c1f785dd086a13f40868353051e05c415f8aef04310be617c80591cbd0be622d8fbf123239f2155c33309661522082c0ed0556398c00f85610cea022c17c8e1b05ea04141f285e10bba38642bc85d285f33a2472080e9003e15840db81cb0c6e08d41f28053013e3c22155c2f90556370217cc2f9055638f217cc2ab0ac203b433a832b0b2e105c42782e501160be448b8e48865703a4045801f0ac23adc02c81050bba06fa155c5610cea022c0a980ed055619d46ea80e91ba6165c15189bd05ca370a155c0ed06560aac2b086750116054c0748e4f00b20b9402f8e6c871b165c34c42ab81da0cac2b086750116054c074808b003e15842a481b7039611fc2ee8431046a0f940b483d100a6027c1d283d51e420de43ca82aa865719d4074832b1dee0bd4165c1b707ca0b2a195c08b082e267400f856100b211642008ff71fda15242ee83530a6d0c4615281b285230a7c0d9426b8b2e05ae25283fe81db178c00a84c5071a0004143808b01d20f4c4c98a0706da27340b583ef01a60acc02884050932135471f820904d603b2000c4c50bc6007c08280fb01160a44256846b0622000419583eb07990e5673082811cf10dee0078272816302c41bd4107820e3cf219dc2a509f219f42f684571966067470a42cb846a014a161c5f900a10ac643b8259003e15842a9822d0a92104c2d585ad09da03345be86a483ab007c161855903e6075419d82b1059608b4505434f8bc2113a1a6c10f11d9036e20a80da8687149424243318a020d32190c5510a810c66045849e85ab17842bd424f8bba093a161c55b0b450b060cf801485570a042b3415b8ab20d3a089c0e906860c2c00f85590a8a17741558113069e03a4005815b08d612fc26d415b82ee056c00942ab8cb228ec0fd852a837f1a4c7724197887a24f20adc0e90a46056c25a84fc832301dc745414f8aae2322095c281055503f621e80330641038e0b282c0814b078468340798ebe2af2038d03f0ed601e2035c167103d013e1f3823b037d0056035833100d6131400a82870b2a013c0548e64802b0294035804f002a01c407488ed1dd635ac2608de4814b0294035804f015201c2052c04f00d613142f180a50c2211647ef80710116281c1e9836d07aa0df421e843308ae0e546fb8ebd053e139a069c509072a0fd2054c5e307c2121a052c04f0c22013c03584c51d760f4c22d8df502ce0f9437f80a480e30a1c035c47b002a013c0358f4b05e23bbc6c180570152013c00a80711bf2360c0358f4b05e23bbc02b81bd15fa0b5c1ea84f301c633ca038c015009e360c0358f4b05e23bbc22a805706be11647a686f501a633cc03880a982523d02038c2d705aa0892035c04f002a0bc477784551b06015c0c0851d1e99013e178806b00e213142ca80a9050e178c027801501fa0c6472a40fd8b2a0f4c1f983e501161c7c36b82dd1caa38ec29f899a80e302a400a8e56809f0bc403580a9002a01c42628287140e0f4c4958595000e002404588fb07e63c041f283d5107e2bb46718f050e3e3c240cb803f07fa0ef43cf81db009e1c4c07e407181520054781406b88f60bc4054801500d601c409582870322053c21584031af104ae6b98ded00aa23140c088351e2a3c643fa871e80e301ac05480151ade3c0c0c880551bd101ae054801500d611dc26285e3050e0f4c1e8808b07aa01c4161836d072a04ac219843d06fa13543cb89a50cd111de6b98ded09823ac2083c29f020d01ae05480151ade3c0c75684c507a63c046f4863701be1d3c45b402d86f20df41d2843d0941005623d82f1002a00b423b8eeb07223bd42ef868d068a0f9426983a900d63bc223bc2f1002a00b423b8eed07e21a341a2447785e2005401684171bca35ac02a84908853078456f402d85e200b2072c7450f5100b6016801501ca0c664628e5881cb00b400a851d1ca60e4472e402d805a005472a810f01ca1a7a016c2f1002a0c64697802d1ade0bec214431985e20c640168015085210ae02a8dc288530e4435788351cb2000c28e83551e410c6618c82f189961e0c1788749135e169c21583410d150c6601680151bd2231402a8f0500060c4c783872b02463c22038cd711bd601540c088350d5e3c44787872b1e1900b62148319005a01c43f784cb021e11da038cddf00e23582260c29f01a910a618c8015037a00b46eb8eaf1ab2015406a844507121a0c4e643198852043c3f784cb063211de1f782f10e9216840a443199c223664038c055021e1e0c1ea87ef0996106c37d831909fa052c3d380708633148c286850f063110a600a8f011ade00546f48055002a000c18986af1e0e10a4782425180aa1b3200ac47b002904d61508422811f2c040ab825113f5005600a8455026a02a471e4015882e17d422a80a9037a045426f8679011e1654260867907e22bf433b8521002a11da26fc0971d79023e05486cb09f62bf424983d50d9e361c67b84df011d1b3e57e83d5092602a40c080571b0a3264478879516f11b2e6c085691e8d19e62ae84fa8cef0ee40ca463193ca01ba2fac47b0be9034e0f380d28c23015c02c8d308beb) (ReplayFast.packedGroup 6 0x142b08001004a075415840258ad61784237855d000a007c0d7802502d203ec482895b031a0d0c1e4404580aa257a015c4a304e900a6152846c800b00ac00280070ad6011403e8df51bba0a1c70d8e1900520afc701407d80fa011475d802b000e0a1c03e8045019a03b476a40cd808a03340158007050e01f476a82d51d59033603e8045005603342b08ec8819b03342b580051d92027476940cd800e0a1c76a407d808a00ac0038005050e033479f811f1e4e01f404d8eea819b00ac0038287008a15ac066823b020a131c29d810d01db165c29d83d50666131c0038005039624ac1f784fd127a13bc21e80ec821b0f541438f9513ce1d3c3ca837d087a07b421a4105820a0c441cb8f08820b043478540cd800e0a1c00280cd098e14ec1ea807d0e4a24f421e843508ca11ac495842d02ed01f6199807c819b001c143856b019a0e242b08005013a026c78440cd9ec63c2c04dc561000a0b2c0e5407d898e14ec17a892b07de0412022c02b008a01f46ec8007050e38043568df30ac215ac6ff8007050e38042cb80050d320b741728de5036e072c2638589029101f60228dc1008a00ac003828700fa0a7c21180918b2e375203ec045005601f42b58dd280fb0a8c03e859709f20c0c4de845705020b9404885610666379a048c007000a0e841d1857112b60fbc2ee81a30a6637ba03ec007050e00147078561036e072c1f583ef027e15142ee8e37103608741e282190a5a0c2c0668654808b00ac03e8045012215ac7628007050e0a840d98ec6812302442b58ec4812302442cb83dd0fda3ae40028561036e263c0e54091800e0a1c7634045800e0a1c022829f01aa0a7c14884d91b110116003856b000a0a1c0df80451e6215840db81cb046a16241f283eb07de014c09f81131de901162cb82a302d613e434c895f08ae0b7402a80451dd235f410c82790a75011635482870ac218740b4816f12b601141f283ef0c32027c0d1809b012210d443584c702fd06fe1438f330ac206dc0e582350b120f941f583ef00a604fc77b81138a8a177408984c70a762cbc57482f880fb00ac03e8015037e15ac0ee81b30542165c48d8007000a0cac39a80df1acd07762b58ee7000e00141af8eb7098e0ccc41382c7064506fe03e802b002a24643a68fed08a60a7c3a787150ce61cc411d80d508da15ac14881bf1e4a36fc7db84c7049d06fe0de90051f720d2416e827f043a086c56f825f03ba092c18e82e70eea077c36086c50c2d01f603e8e3f0056001c03e856b000a15840df8597057e072c1f583ef027e17741dd8561000a09b215fc561013b06dc04e81ca837f00ac2b08007050e01f400281b7039616241f583ef027e15142ee82bf000e0a1c002856103960fac1f7813f0bba3adc02c81be813b08d41f2809e80fb00ac2b58007000a01f41598287013a3ddc2cb895f00aa01646ca8efd015e131c19982c788ca2dac21a409d85460b1c3548597137a257c16e8219043608d412f809f0496027419f834112e90b1e00382871cf9041627e84ef04a603b60bb8465086901f60158007000a1584050807d0b2e03b40db81cb0b120fac1f7813f0a8a177408282bf898e14ec5978113029229544fe9010820b001c002856103960fac1f7813f0bba06dc11a83e500a615ac163407d8ac215ac0038005020a06dc0e5823507ca0fac1f78053027e3c942ee84c70a763edc27e883500fa01546df424f849e02ba082c561000e001408281b7039608fc2c483eb07de04fc2a285dd057e044c263853b165e104c17cc14914aa404215fcf23106a015418f8d7a827f04fc23283af140205da082c2a30ac2001402c845b0cb618e2076c5970d3218741ff82dd03b60dca050c007050d00ae050810501da00ac70d8df51c063774014c0291c3206562ae85e1092a0652014c59700520cea015c0a10056398a08fc19506223cf2015c0a1020a03b420b82f90b2e0d34015811f0f8a23ea08fc59705aa0afc756402b8622047c04580e905aa00ac78442d58b2e1f1208fc3110476165c1cb82bf1e12157423785e105aa221421b8019096210f467183c1023e190456b8f05076a0c9a1cbc23b00b21b2402986cd07ca06547c6816d1a150d3617c834d01d20e261358ef8869b165c1358ef9057f0afc00542f99ec63b5411d810d1e1603a429d83d5098e002c4428f9513ce1d3c3ca837d087a10d41cb83d2821b08ec02c80530d9a11141f28d0d02da3e3a050c10501da04340508df31c021ab46ec40a18142165c73082f905221f141a642f984760a4417c8ea9098e221476282a103650be6172900705420654762416b80b20b9402f40a19e6608ec0b580e91dee0284763416b9d8e24643a68fed03a63bdc263853b110a3d6c2bb8ab0821b0414076810d011603a40b58dd505f21ab46e042f98b2e376c6f382e50d3200ac706416b821a03a408280ed05f2165c0b5823b052206cc4cb87c50712078c0a78eb282d7165c20b816b11c50be673e8e4d082e0a7c236899c821b0414076810d1baa165c00580191b8e0fe41ee83ff1fee3efc0ca84cf00e232ea15fc4c70a760f5449e843d086a0e5c413410d820a043415f82f900150cae2cb823b0366265c150863285f314ec1ea84c70b2e0f4c1cb8197832e10d215fc5970016006415f82f912f23aaa17cc23b132e0ffc0f082c519a5)) (q (ReplayFast.packedGroup 6 0x53c79680271d8107b676280271e61077624790051d71066e1d580e3874e15ba015c1dd1e7e01243b9837f005605240a78f3d1e4e038c77581ed029622244af402b90560b842af82dd033600ac79e41dd858e07740f841ff853e097a0f8c0491cc2246c1ff8423074e01c414f83a91d8a053c76041ed8bba2c2c2a8819b066612c425d813f0a6a111c21b853d08ea0b242b185990bfe18a414482d306b2164c179859d04310776024803b848a42ec41582e1071e2d2c00990bb0036066c1998a2705e62a8401d828a83ab118c48141b183ba06c20dfc82b05da091410b836904ce07fc10a41a39e660a7c763417b81d2131c21c406b9eb63bdc763806b1c01057e07484c7104e24ac1fa850909b5038e4138ebb00c30f94174404f885e038a024c049021e3cdc045806103aa3d3c2cb8e3d03e20124087808b03aa3d3c2cb837f044637e4289804e80c3043c79b8f4d00c23d3c75f81a305cd0186087815f1e6d01260bd80491bf20f9c030801505e23cac77780591d7e02f431180531e960eac11a81be82bf0bc400a825280c33cdc6fc83e71e9e165c48d90470dba33cc02787351d7e005c124404f808a360a024c17b00920bc40278df51dd60f9c02c825d1d75013e178804f012e37943468060809f0bc40278dd908f60f9c30580150562057c82f88450d620c0c6be415f80de000c1d483131145013e23d82f10562013c2d2845d1cd9013e1788dff1a620c046f2404982f6013c3b98df507ce012475d404f82f60dfc027815f0b2e3804289816f1b11057e0af82630091057e010815f1e6209e4799415f82be0122027c17b03da0a4402782c78b2e39ba027cdd91d720b1c1ee842307ce08ec22b87ed052a0dac2e58ec10d4e155c02785450c850be648d844307d213aa148c17b05210ac630883c71ad50a4614885971d8d0a466ec891b0616005c39a829084c70f941f383cf07a60f5425184af09d637ec3958dfc8417220c11983e3071e098c09b415f87ca0f9c1e783d31c0237fc1ea84a30b2e1174257815f083e19ec6fd8dfd0f5e0b742ad854d1f86202c10c866f06ce167c6578645217905ee0bd8f37041600541788f2b0446094e1588ebe841705ec7a785971e6e3afc0d1820b1e99068e75f84630ce2240c1298f2a82f70dfc71e845f02f6068c79e82231e4e052400a872b0ee6145c79d41a389ba0c742b78f3e82f738f422f8097004205ec1118ee905e23ccc2cb84810a2e0be20bdce3d012e0dfc23c817b05e2068c3388ef482f705ec338864f1eb60f942cb8048863b0bc4775845d0e5a213423d8d7e8617145466a42c78902145c1634303802a213418983551e5d0c06426812285f33cb43958f2e85d3118c1528663007d030e23180c284f3117c13c4133854604ca173cdf907ce123a0bdc2b30cda117c396903f0ed606ac16e821b046a091c7de86b71e6205ec7994291808a356a124c2911e55082e11181f1884a3caa0e3c55f0036082c0e381650f01051e122824905d207c40a342d586ae0d8c1258b4a859733e47008d891e6608ec0c6c05503190b1e761872b1d810afe5fc863c81c729ec071881e85633d347958eef0ce237e4035c3e700d509e648184dd1021097e2318b1d04a701c440941dd87da0772127c0551b0d08ae6f980551af907b67628ec703bf13742b741dd84d22a820eac015108a3caa0e9c3e50fdd06fe2078cf2823b156c08e406580ca103a0bcc179087506ce4b1837883473aa477580211dd106563f7878307ca0f5441f40a38f3a028a0c6c0c10f22116a0bfc45d07ad05be1f3805504b905ae22e8b1c80f70f9c03d415b87ce2b2a0a4c15b0291052e0a589b882d31294189416795e60e3c1f182330b5d056e79380150ee5052e57983e3071e220c119850b0b5d010648d8a5108be010402441499e6a09c479c413f814e0c041e7411f87ce08ec2f9411387560e9c48d410d8026189a082cf4d054213e207dc19d0bee18ac00240ed8b0241e2073c5610b19030e15284f880fb079c4cb405b91aa19f41c340298e6a003406c80e900b6042a000c00107e2209c014405b86b202e2014c001003a0fc42ca83cf09760e4c208832708ca0e741dc8af301cd00162a5815a80030654002802901da37a46eb80011bce01f43568df0800b00a4000800500b6386470184bd00fa386c2cb80c31c2a153c0418d3500ae257a061c6a90b2e030c2b78e1709ee13a469a405b8052000402d82e50b2e03ec6f0900d1bb503ee172838d0d5a383202dc0290002001403e8e0f1c7212f4478873309ee3502014c02901da01f4000819500b63ad47928f0905223bf202dc02901da01f4000805b1d563adc036c6890365016e01480ed00fa000402d8f0b06223be202dc02901da01f400080050546016c2cb829100d903b6076800480db033411580451ad9016e002805b00fa001477f84c70a7603a42598613104e0f540418d0107de365c27e80550182052c036841a81db0ccc07488271252277411b822d06461aac1f78253043211943234029832a09ac01440cd842e086419a85f1090500a600082b300fa033476a8f9500523d8a066c07d019a3ddc0e98ee6819b01f4066835f1d950336151816700b2045403e80cd046a014c02f83e505ba0f4c1e78219097605fc2cf8bf912e616e44ba40cd84360b7402f407d800a009617b82868003) (q (ReplayFast.packedGroup 6 0x6c122821b042e2d2c16e821d05e60a2c0ed81a50e823fb403a814d0b2e3a9a03ac1491562393201dc03b009324b4024813b00ea029c74082450446085c10e882b05ba04ac7d68f990ce23b72024c049048a01d410b821d10560b7411180a701723dfc7a3812b1f4502e612280a7042e087441582dd0446108401380b91f223e344328ed2817304ac75140a7819203ca024c075048a1d24075824500ea20ac177808f020e0e3c3a48223003642ec0d4804916b21144327847901720b3c1f980db094202b425b80a68093091403a81a90e9204e41c78421021201247bd8d0303323df2084c3c3048a085c10e882b05ba006c0e3812b02123e7c68983b1113616dc2d981b1065e285a0e3ceed1b0210647a241398272091403a874901d5032612282e10a8e20ac1778b4b04461c74210869d019103ce122882b05de023c08382e10a8e2d2c38e84210d3a049430080f3042904e603a81a9038e07741d481391d090776210845d060e3e2a0e3c075035220ac1228027042e087416e8749025606fe72d80971c9106a6210871d1056091485d838f05c2151c1778b4b04461a7400980c9803607d40e880c909c1068e18b861a8333110c2fe404980923cd20c3c1a503ca06a2072c0e5107105de21e80330b9105b61d58631023501d64968074829b091400d882b042e0b740b64075829a04ec03a883305c2156c11181771f123de447d8f871f06165c0cc4177848a085c10e821b05ba006c084859704463e747d786711dc105b610e810880c3018460e414d821e01d20a4c245042e087410d82dd0036165c084414788c213e209dc0491e8104261fc84f51379041e16c82d1042901d64968075020d01fe271827480eb01d47458e811c8a19c41118e9880eb088c08485972176091410d8075169606fc16e82ed0026055c5ac8295137a01fc74341099d263a24726845f0212013c53d8ea70946051c0e3410987ca193a083c245003642ec10d82e11696156c179835906b60a2c19b86da80ff13e422e84611d9901d61228217043601d403f8aa1027a0f42082c5bd04d903fe1b583dd05be346207ac45f1c9503ce169820f030e0a4c1378304817b0a942308c1d126a2c72035c0170e6900f61ea80b4803301ac01e80190002009c6fb818b1dda016414384c507a2022c1e9892b07aa0db4059c0d303d2014201ec02700d6000400c803d00d600642f1882b048a088c1778217098a281c1e985a707e626aa035c01900d600540598f271e560bc477480971d7102ce00a80b3036e0bd411a83e5017a37e417880f31ddd02f617a83e5036e08d400a80b3017a37d41788eeb00a63aea05ec2f11c9e025c71e4005800a06745a9814d0bed02ce4968e60815f0bc4774404388d227541548042810f02cc186406b8032009c79a8f41004e0bc4043403d802a3ca200cc0270032000479a8f49007a3ca40358eed05ca165c1bb8ebc80d7009c2cb800102f604d47a3403d804e00640008f49007a37dc025826b1dd9012e000815e807b009c00c8245037a000479a821b071e0b8411182dd1b020ccc35a8f4700ae017c75e40199cc601ac05e803d1cde165c00c804b020a37e2025c2e50b2e12ac6e28e61047613ac8038e6b0542058c7364019817a39bc01e806b015e00642b081b7039608d41f2804b1bf203ce0298ebe80970b9425580f30b7638f201ec06b015e012c1f883d30cc2087c290850714de00f403b8fd0815f398c057806b009603d47a78df91dde165c07f81058f8a3caa07fceef1bf2189c04d8ebe81eb02bc73780bd05ca03cc07a8e3c81e7025c6ec40bd8096393a057c06b009600741f885950662087a043c4df1dd9012e043806b1cde02bc2cb804b13ba082c48d8dc501be351a025c04b015203cc1ec40af87e22bf449685950cf2128c26186770a06398c22b8061083e041479540a98d5606dc17a828304862fb4191815707720422043c06b1cc6021c07f80a9015e14b410540a9810e03fc0548df91b063cac2608ebe8153021c07f82d502760f941f783eb05962fe42cb80a9017a01dc0a484a3097205dc0b68365083a1ebc3db8fbf000608ac02a810682db15743f386e882930f445d884fc8277021c07f83d3094639bc2cb80a902c60d9423e41079232356a07fc3f115e6165457e80131fca04ec2088268810f007c0db82f508160354009810d010e002a06ac0af0a5a03fa05ecdf3084a3762054c0a91e6237fc762824f020d02a66e280a90cda398406a8d4681533ae42888d5a80d7009c732406194a215ba025c16d000a0d0c191402b86fe057a013c027009202a40248287004f012401580e9004e3cfc3b98eeb00c2012c6fa83e700b2188c05e83a507563ce418c8cee80c33aec1bf81491e4e159424385e10466018479e404b8c9e0b841f2836b0095009e01381ed009200ac01380e90562116c7e1839901d238040358be90bc2121a013c049005607740f881a30b2e08cc1f2836b004d068e02481f10346136479941f181d207c43d5839884670f3c1e983d5086212bc24341f19b123ccc77b83511d8d0776122838f01d2193c1f281f10b2e0dac0ee41f19b123bdc02b80bd03bb012c170402b805607740f6c37f0a2507760158e6f0b2e01241bf891b02860ac419641438d56209c263853b12522ec40a1853907e9009e4dc82dd071e08d411981dd03da) (ReplayFast.packedGroup 6 0x3282054c597194e02e46934043808602a40028de906fe036c02a85131add036e02180a9000a05b467140c980aa35ba054c0a9000a010c06440d58336386a064ccb306fe05b402b85131a6902fe0718f8e815300140218cc7094a02ca046c3ad03d629f41d685750c4a123408140459d2e0abc7244043808601146e1800506fe01bc0548009050e02444af406f9b82025c6e64043800a0f9c022800906fe010c04682870a2601bc3338b0b017e157c02a8d791ab2123c6bd406f85f620d403783ab19d502fe1f3837f0a3601ba046c37f01aa0f9c03780c90756339a021c00900b20b143118401106a1c9c02180bf0072199c58584a3039e086c16e812f011902fe1d580be811b0eac3d48cdc8087016416287a30c460f9c06d85510cd6010c046860881b7036c12e8e4881b70eac68d40c984ba38ea05fc059106a3332022c045000a0dfc05f80c91b86035628982fa819301640cd8ca8817f0e64022c005008a37546688e5f058a02ce3d1808987ce1b72022c045000a02246e6809d0ab60f846e74089800a01146e1837f011202a602b85131a550226002804500061cb422f8dc080bf33240448e94808b0114002805f0152156c72b83e11cb102a602f8045000a395c04ec5e3025a0a1a02fc00500b21004389805f0abe156c04e81330151023605f8e4480bf0014022823d0ed21d0c29b828100be0b7410d8219047e08740d281db03ae023411882a8811b1d0c04685db0d3a2932046ce97023a061a02fc23d0ed21d0c02c81ab00be0a540ec81d7062a090c0ed81a5043a2bfc0ab82d9011a115c2d2405f847a1da43a1805903560a540ec81d7062a090c0ed81a5043a2bfc0ab81fb013a017c054ce47011232fa04ece9f199e02261f3817280a7048c07a872c808b001420b80eb06fe144c1b84043882e0dfc25280430c1a1cb2021c05908be1692002c0050031002e2638038800b002c0028dca807317740bc81c0806f043c0c840138546051a002c00b0a2600140058e930b2e01146a6400b801600140098e1b000200e470940138016000474080370026010c005801f0ac2014c04e8e8680a71cac0a54043806e032400f810f06e100de009800b0072165c0218561003e072c1f281b7046a00046cd80371a0a3b3c02980a91e0500de02a80c1006d00e600f85610b2e027400f856112363a1c32586351d0900de44783f680270014744800b800a00dc06480b3000201dc064801f0ac206dc0e5823f0016090c2058039013a004c06a82570392096c044815681ab000474c40c9800203ec19e40b3806e001400f8561016602742b0801f039606dc205800100ee002c073801301aa032439581be8193000430440b38192158400f81cb036e102c6ab80d50165032600f800100ee162c0054089845e022410c40a78b2e017602a88fc806f00140538037003e158401c8597013a007c2b08001020a192c74c403980023a6a01bc0050072158400f81cb07ca06dc11a800100ee00dc6a88b3f01b6355a01cc00500ba158400f81cb07de0f940db8243046a000407b862701920274054818302ba00e406d8e9f0c963a7206dc597003e158448d83f704da247c531827d04fe110421f85c70b961b1c1c540c9815202ce72f80971c99029e0218001021901d6653804387b215440a5400580ea001404580431c22043c7bc818b06da3c0402c809b898a281c1e9892b07aa02ca021c00500ea00040218069821e384a021c1b7046a158404590790012072c1f283eb01e60004021818d021e000423d8d9a8087043c682400580ea001402184171e6a38441788f0100b201a45a9869d053601cc141827b094e292a034c05904723df2021c2871ef1001603a800105e200147098de900862d4c70b8313109a052c69a40438ac2007c0e583eb008632cc01b80688087010c2f381590ad9010e70a80011c2637d40218e1703323862002c01f00160bc400080a701922d4c0028561003e072c1f281b7046a026c671818d08f635ba04dc059013608e476840a785e2007c0058001014e0326781809b1d9d029e00c82bd0ac2007c0e583eb05e2010c07980a6808706dc11f82d71602010c11240a7814e3e2c0b48f04814f029c7838ce303323c22053c561003e072c1f281b7046a11ec02c80a701920634153895f02623682064c01f0ac2342c31a81311235029e6cf818d1a1101d600c80a70192022c078808b108a032406d800905062c0403a85db16a61d8434e80ed05de08440fa8157024a074203ac10f00ea3e6206dc08b01b603c6262836d07a624ac06983f500a2143409385f881b7036c0878e1c81b703c45a9851305e2043c7cc80db106903c604588450012144c1418b0105e2041c2ed87610d3a03b4177821102ae04940e882d301e21802083c10f1a1e3e5c27880db0dd903ce0a5806980d203ca064c08b108a06dc12182d70d7a0004075818508e5029e053801f0ac2072c0db80c9006e2fb4079c1b7047e090c16b85611602055c61383b90449036e02a875c8193007c005847b002502e602a8834814f0a1c178836e80eb03dc745403b8446006e024801b0bc6131450383d307e60914266401b80320124000801b007603a403a824505c2086c10b864f1696156c10e83e505e60a2c0ed81a50e7e1d147e180a71efe1ea47c640a782823e0401f8ed480eb012401d80e90032)))) (q (q (ReplayFast.packedGroup 6 0x6f404680a9045a085c11a8555014e02440598cc71d1201f474140b3845a085c10c8335046e15542ac849300d2072c06682d50496073419185d5076e163a021c555045a029c10c859515fa010c09e83db04d229ba048c025037a02341168217046a15540538e7f1d02331c1d580911d0e11742fd861e812300940de808d0152155411680a70e56028c04840a9845a086410b832100e60994142847081471cac2ec808d0aaa08b40538217008609044ee86ab04260a143298605036a113433282cd0a4a0afa046c555045a029c10c82f70bba2c2c143808d09060d8c1b086290d460404865857d041901be019869d098a01bc2248151024d024673f8cc71d06047c6e4408d866621da037c5d90ca2111c2ff4043842e1934120804280d3155414282030369010e1b0820d020100960de80930c5a154c0128e7f008600847214043804a39fc0de8e8b045a02440a782170432180c7484025804a3a140218e9710be3922021ce85037a08b4048814f042e08643018ea2804b00941bd804310be110c1a283e50d7632fa021c41709360ecc663402586f6010c034806f18020094051406f837a02446a78cc9032a395c02b808c80d301a4664819b1d3501a611682f7042e08640438235090618a40da81db03861d3c03484f700dd010e7408cc70a2a0bdc1438042814f06e400782170432080423881ba81473a64664851511e1026e34b83248127154c11682170432024c12084fb0b2a124c2858a4a8127085c10c8335049609842f24091845a086410b82f70aa60a1c04380910c9a30440fb40878096131c29d8087104d02461e98553045a085c10c80cd0a1609045cc407d8b2e01f2046c22d011209ec0da81db0232085a044c22d0dce1a3a01ec03d140d01de000861502bd000e001879709a20d2c3618f9680eb0984125406f9cbe33040cd8e5480d7329406f8cba80d3325c0cd8d5680cb36ec3958dbe80bf32d40898e1c80a70a7c31f404f94ba175c518852f05fe2f5a024cde3054a38e2015c3e70055011602b844a802f067c00b403b8076001200dc01b000900d6000807680630124002402f93ee197a015c0550dba03040514005800a009c00bc02f1b9200c402785e10abe0114017802b002e00140bd8549025a1cd432580350af209b42b384f7073d013e002802f008a02441fd87311baa374c0ea8dc0808b001403a8031805e00140188dcd1baa165c0208dc080630bc4017802b000a00c46f48e1300d201ac69a805701123772018c02f00de370a017c005005600bc01885e901d20dfc0a140438ade3a22018c02f008a0014015837f0a26017c018832d00061fcc3d48043029e0192021c03100061ea40b88f8e805f00ac022802f000a0dfc28986ab05e20a0c02980431b36029c7c4404387ce013c02a804303be3682027c171009d00be022800500560dfc289802f1e0635bc0b78eac805f0164252802f160208c410c830f0f5202342af864b012607f42fb854b20b616c431083d501761642049cf8306263e2a046c05907ce05c40278f88805f12943d1828300a6188c1d287a9005e156c0fe85f7081e152c4d3859105a20682029c55f0552005c0eb869b03b10116002837f0a26011403a804b05f6000c41a87a902e23a843338ea4808b011401a80531a9e0bec07b82f11aa6355c33585970b063552029c0030f4621cc31d8d4f0cd6056c6aa404580aa000c41a8873011a0bc43d488a311fa165c0228e9b0cd6014a046c27b0f52228c47e8597008a19ac0398ea71d360c0472f407586fe178c262809d07a624ac2af85d107ea034c0c940659d123a1c74183e700c9017e04e855b013a026c1f089b68087016402a8d6f05e2368a018c059019100ae002802b0062010c6598a8500ea0352018c04300be001401580b3008603a4002837f1252131c01888270a760fd41ea8509032d022622f877080bf00ac021800500be022400283ab011a154404985150e8602a41ea834681530eac1bf83cf07a2130c1fa8407081216b410e80e5034a076c4d380be812700cc0e9843d09a502361d5819507ce165c269835d1f2501d60e986dd0f323f7c0d9405f80860014682803100823362018c2f10061013e0bf8f948063165c686402f9f1a056c7c1402b81c600ac0028091022632a2015c02b005e010c2ee82aa805f038c0158005005e044c2f380311a3e0f9c07f8227091e336a018c0310e56246c26e8cce806309c4665402f80860014015805f00aa00bc1bf80310a26165c6da403186fe0f9c2cb85130e5636fc6b4810f009d00be00280430056017c02a85e700ea01541bf83e70b2e00bc2898dba805f01540f583ad01260e1410e87990f3e132410c86f51fee1f347f682b905ba00bc01885870ae615d40d5818f018e122c13f86c704421d64832906920ea0a7432440758b2e01d202fc32d00be1cac046816d0ade347a046c003024605b42cb8d2880bf017c00185e7024602a404688a30cd6165c7da40a98252165c69140938a3e20e40f583ad0126149a046c45b1f860cb43f4808c811317ac044402b8086001401580a881670eac413853b07ca0f5438640a98086001405482f11ba223841898cb5033638b2054c0050152052c06d88e10165036e07b80da81530014071814b0152039c0cd8dbc81cf01540b640a99946015405488fc81c70bc402140db8172) (ReplayFast.packedGroup 6 0x145404382dd0046002c01581e1058202040298e428047008c0b181bd0112002c046802b058200040f085970092109c81f805d005a35a202ec08705ba00ac00580dd03c2014c02e802b05823e2202ec02b05820a9c02a83131b79012601582c11ba9008e04381bd0112002c011808d01f2038401582c100f2165c02e8049047601cc10e821700ea0ca42cb8189001600ac0f082c1037a08d419a80cf00e61adc12582fd05760934132809110e227c436386e50eb608840608dd481230ca42cb8189001600ac0f082c10d8216cc27f86f30dca21bc41b875b0d66088415280c11bc50176043808d001600ac0f082c1037a017410e8217066a01d435b824b06d2099415a89c30b66271a03cc087011a02440de802b00020b0404b80950c32026403a8217043a01cc005802b03c20b042cb823b1bc638e403c8e2c8133002c01581e1037a254c2d985c112a2250c2ea833504950256043808d012200ac00581e107a6025404c89530b7e252a043c087005502662cb808d00560b040de8075042e0874039823b1ba901d619a8074812f023404881bd0016008c07c802b03c2009410489fd12a2025c2da894a812f002c01581e1004600940de8209011a03e404889fd12a20b0430c85b312a5024604883d307de16241c14091944e141c2d0821a811b00ac0058023003a1f941f8859501f22b4451380878436086411a821d00e502062cb8f8080e729dc0054065845a0062001c00b0046026c001405d8852002a016c251001701cc0058021809e00ea005c085001600b401080730b2e3402005c37b001500b601680730062013e12c822d0aa6085c10c82050066035c0f781b5050a013a019c553045a28d45eb402d804200b403982f704e608b42a9800f042e0864043833505e618a418781b517ae42741ed89fd03e63312010c025001700cc02e8059005a165c005802080bb165c02e400b805a165c019800b003200ec039800100ca38940428d41118a38cc0a78e390ad2386a032c02d047600cc005859700e6045401d8019019a08740b08ea10b2e01cc0a78e8906be3a9a016c019007601cc01687248067165c01d807300661c94025c03b005a0062019c03300e6012c040805d80e6002c6ea404b80760212019c00b003201cc010800100963c4c4628f1f029e3c940c08f0a8043006401080731d1203dc357818112f900860398e9a801701cc2cb8e890b2e019400c8033004203a4005402180e6165c74d80211c99002e0398597000205ec0058e931d4e39341a9805c80cb00ec03980648067165c01d80730066019600b8f328067165c0398e89007602142cb80650b2e02342cb8073006636fc27b885b1dcd00ce2cb80730542060402b8032811b01cc72f406580e619e404680651e26231478f814f0e563c6c07b8174811b009c7a440658cf2182c039808d00ae36b44628dbb00ca053c6de80f71b69023603986af1d4201cc395835310e501ce039803b00e601bc0f7825900ce2f342c28237045a154c050800f043206d405482dd040a09ec611856114961a44046809104ee331a048c7630f9e2a4c666408d9a3a3414687805d19b501be12c806e80e7010c00d8273001e3312037c22905d603ba035c55702a50176151808d0cb900ce26c8d568037006400bc01b0066088c00b40339ce200b601680010036058c2ae84fb010a01ac7038f6d0172363a016c05d00361474739801b00ba00b4019806b1ce900ce0cf8b010c96154434e803300e610f4282844d04f60a2429a836917e203b42d4821d07aa0342016c19f013a1314503854307aa01bc1ca834f015a119c028849709321c3c3cb802c80bb39cc4ed801b033e0244395805c812309c473b408d88c63f0c4058915007d01761ca80988037067c00d805d1ce101f670680551b2901760cf801b00ba02340cf801b1cf6067c00d8e7300fa0ffc1fd8731033e006c02e80910146131438783d30ba20e52048ce7d03aa38fa02ec091033e006c042807d033e006c04b8d4900ba371a04bc3f115fa16541ea84a31236294412a841f074a115c290409180fa067c00d8e730b0639ea047ce730a2a331203ec19f003601f47384085871e059c1f1888315e6139409b820b01b2102a03ec19f0036024403e8085012e029c35f84c50bc6281c2b182b307a60f7c2e883f3027e0a3c1ca86d705ba0bbc13b86bd011e1d8c34386571fee166c0d381db0b26127416d40a780fa028e0cf801b1ce9025e7398e75013a13141e9892b0ba20fd406982c28123067c00d80910e4a11ec6c582f11df200047af817712c902460cf801b00fa02360008e748113052c3f2820b0d42059a03ec19f003601f404280c51ca2025c71f4085833e006c4ed407d833e006c4ed819f0036151c2a2907900d703dc73c404d87ba23547e18fbf03b63ef40268235074a0c6a021c2c100570064012c02509d208b410c82dd00fa00942aa8217005606f419a808d015202cc021824b04c206d413d808504ee1d947df8769046a029c0fc8089038601ac0f3809080570094116802b0e5606f403e83bf069100ae116807d00560dd41a4402b804a06f404680a9045a085c11a8555014e179c30580a3017635446e78e8d0056048205dc22d004a155410b81bd011a02a40518219066a092c13081b504f601f416e808904ee1f0406540919b720154718407d804a)) (q (ReplayFast.packedGroup 6 0x409c60e8457033a183405e80871ba5004600282c100ba3a9c72f81451c9900366ea84931d25001e00080051d0200b47224001800a009400c82c1002e001c0008e88800f003400380171d0a1cac7434007802e00547414001801a005c00080111d09000620b80150946001c00280250032003400a82c10001001e002805d074e01e482680070afe0f941c083cf09f204441ea829709ae022200bc005004a00641608015001a005c7508ea50e5602547534017800a009400c82c1002a0034000805d005a0e9c00b80151c8d005e002802d004a00641608015001a000400b801d0e56392200ec005003700b47254017874a00f47df80810e6201e453186a90542181c27c85cd070201ca000c0011d1a3a4c74780110e56128c263807f1d2100360028001004a00640408fed001a39fc2298e42801b0014012801900de3fdc04b8005004a00641608e89001a006c2f08e8701863902006c017198e0014006800900ee37240438e528037001400a8e831a96416c19980451ca5005e002802500320144002401580560012001c0030c5d00460018038801f000c186400b80062cba004c003056d0016004800b000a003c0008022801f00141bd800f0002023c02e400f8012002e73a80058076013c00282f10145002620b80090062002c178804e8017105c01880a30009002600d800b00123d740208ec88013067c004400b8096003c005819f001239ca007c04b07aa0f3c0078c111815003e1ea83d10096153c11685b11816085c10c85d501ae01a4285400b8016003c008400b809618b4001804b147e371c6a48055001500466e38011002a012404d872b1b22039c67d40158c5a012a008c04b0c5a019c03e811b19fd003e001804b147e01040498cd68013000c004801d00ca006451f8a79042e08641f8859515fa090404e833117b60e4a004c019045a00640048217043201d416e8dc7013215540da8e711a9209ec01740098032004410b821909d2280c03a8ab90495001e04f885504e9000e08780a1037a021400a80a1004a0004045800f003201ac01080031b3223146ce4003802a028401280010032008407480030d5e015c4628f0080070054050808b001e01ac0de80e9000e000c0228338800f028401080150116003c012801900d6001c0f18e82800f007c00a80e9002e057405080250116003c010806b008606f40048007038a00a410e8217019a1934123824106c2081c08582ad015623d44a28063022e22e200fc01501420094045800f003201ac0218021037a03a40138029043a007c06640298142009456f8018803f0284010808b002a003c03580250032009c0de820901d2005c0ae8043042e193411a824706c23ef4156874f065a007c47a80631a95009e0f08386803f2b7c14c80a4802f022c00a800f00d60084050802500020064074808d0016016c7bd8f05009a009a007c0a1008600840018025002a03a400080090032003c7808f811efe15bc18882a5007a014427b8e11003e3efc6818d9903b6005c4f3400f802a028401081bd01d2003c7848045010a3682007c0a100060a94231805d001e024482385c3007d009e01080a1037a016402b80851a690086050802d0005005e11a8028802b3a0401b8e81002e0bdc00180eb022a0a7c00a88db1d36023402f88df1d2e07fc3958e98802f39d417b80308007000c087884e8007000c0878017006a390a00bcecf00023b32001c00306fe022c02e84f70042005c6ae40218012001c01d81af00ba13dc04580490106359200bc01701060082001c1bd000601140428d5e800705f4012801500661dac7268025004e0b947fe808b0fb6392c0018e4700d60f2a015c0030055018622f8060800b08b438480048147154c04182fb0015028600b82f7003102763d983d3048204f45ed80b68133026473c409b9cf2110c04440038006173a04cc00305f10136001804c812f000c2f74095800604d2049c0030225024600181a2811b000c33f405b8006016a044c0030169021e00187c4808f000c023408180060fea03cc00307ed01ce00185c48083000c02040678006160a02fc0030d2900ce00183fe8047005c010c0271e51007e00188d4801f000c4f94005801e0084002400f803e0dfc0078005809e001200fcdcb003e1584002855304b208b410c8217004600cc06b81ef184606d201ec00307b9003e6e58073001e017c03383ab075232ec01e8e3080cf000c07e80b080bf03f40018518801f000c0028e2b00ce003c02f4067800601e471383a9000a154c1fc87cd00ce076c29885731ba2173425783d50d09019e033800480f300142a9802280e71614002406f80060fe202ec0031235014e00184a880a3000c2944049800609c2022c003008900f60aa8004805b000c212402383e609641168219035a0b8c0da4021898a1ae41b68021087a014449580d307a50086001803c8017257c001c02d0046008401d82590b0a11ec037855305ee08b40f782870432085c38481b501520814146830900661a041e983d107ca0f54024800b02da000a024c00b107e032a011c04900a6008c4ed862d00460bc402e80571a9101760118e5080a7008c04285971afa3ccc02b80ae8093014c024801900160cb43b4816d004608b410c82dd156239cc73d81630125014e0118e708093008c71f402d802e008e005802b01ba) (q (ReplayFast.packedGroup 3 0x540128019005a391c002802d0e56183c0294003800e000400280250032004c00282c100de00f47fb8fbf099e000c00b80108007001401e8fbf01021cc4389804714c600cc00480031d120e4450a800c8013001400d8e86800700140018071198d000e002800300120a846e4823b00f6027c2448e7e801305ac80a84f9081a372a001c00509260024001816513d617ec0b58e428007002c00182dd04ea128c00783d08027001401280190582001c00a8ea11d3e3a0c0098e46802f020481380170926007472e8e3b0186395200ecc1d0c1a02f40308e90802f007400b8ca9199e0c4465f401d9cba01b46e140178102) (ReplayFast.packedGroup 1 0xe000400a8005004a006400180091d061cac2e480528013001400180070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35150 : (runProg 6 (evenMask 217) (s35150,get4 s35150 0) p35150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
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
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [63] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [15] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [63] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 60] [63] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h34 h37 h50 h51 h55 h57 h69 h74 h75 h85 h89 h101 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s35150 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3832,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1029,Z5524,Z1029,Z1029⟩,⟨(R u48 Z2048 48),Z6316,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2994,Z7094,Z2994,Z2994⟩⟩,⟨⟨Z293,Z4854,Z293,Z293⟩,⟨Z1316,Z5700,Z1316,Z1316⟩,⟨(R u48 Z2243 48),Z6650,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3141,(R (R (R Z7241 u10 10) u74 74) u89 89),Z3141,Z3141⟩⟩,⟨⟨(R Z586 u10 10),Z5100,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u32 Z1532 32),Z5871,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2428 112),Z6817,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3385,(R Z7435 u89 89),Z3385,Z3385⟩⟩,⟨⟨(R Z773 u75 75),Z5263,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1770,Z6142,Z1770,Z1770⟩,⟨Z2670,Z6950,Z2670,Z2670⟩,⟨Z3615,(R Z7704 u89 89),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3866,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R (R Z1119 u21 21) u54 54),Z5564,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z2110,Z6374,Z2110,Z2110⟩,⟨Z3029,Z7142,Z3029,Z3029⟩⟩,⟨⟨(R Z321 u3 3),Z4921,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1375,Z5736,Z1375,Z1375⟩,⟨Z2292,Z6724,Z2292,Z2292⟩,⟨(R u118 Z3201 118),(R (R Z7282 u10 10) u74 74),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z628,Z5144,Z628,Z628⟩,⟨(R u32 Z1574 32),Z5978,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2471 48),Z6872,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3439,Z7486,Z3439,Z3439⟩⟩,⟨⟨Z894,Z5304,Z894,Z894⟩,⟨(R Z1815 u97 97),(R (R Z6180 u10 10) u74 74),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u118 Z2777 118),(R Z6990 u89 89),(R u118 Z2777 118),(R u118 Z2777 118)⟩,⟨Z3649,Z7785,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z182,Z4009,Z182,Z182⟩,⟨(R u85 Z1177 85),Z5603,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u34 Z2141 34),Z6426,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3050,(R (R (R (R Z7177 u10 10) u74 74) u75 75) u89 89),Z3050,Z3050⟩⟩,⟨⟨Z354,Z5001,Z354,Z354⟩,⟨(R u32 Z1425 32),Z5770,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u101 Z2335 101),(R (R Z6749 u10 10) u74 74),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7314 u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z665 u69 69),Z5189,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1607 96),(R (R Z6034 u10 10) u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6900,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3493,Z7532,Z3493,Z3493⟩⟩,⟨⟨(R Z958 u51 51),Z5357,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R Z1866 u98 98),(R (R Z6224 u10 10) u74 74),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u55 Z2802 55),(R (R (R Z7037 u10 10) u74 74) u75 75),(R u55 Z2802 55),(R u55 Z2802 55)⟩,Z3735⟩⟩,⟨⟨⟨Z251,Z4772,Z251,Z251⟩,⟨(R u96 Z1232 96),Z5661,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2205,(R Z6532 u89 89),Z2205,Z2205⟩,⟨Z3107,(R (R Z7202 u10 10) u74 74),Z3107,Z3107⟩⟩,⟨⟨Z401,Z5062,Z401,Z401⟩,⟨Z1478,Z5837,Z1478,Z1478⟩,⟨(R u112 Z2375 112),Z6779,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3325,(R Z7382 u75 75),Z3325,Z3325⟩⟩,⟨⟨Z721,Z5231,Z721,Z721⟩,⟨(R u96 Z1648 96),Z6100,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2617 113),(R Z6923 u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3540,(R Z7585 u89 89),Z3540,Z3540⟩⟩,⟨⟨Z992,Z5395,Z992,Z992⟩,⟨(R u101 Z1959 101),(R Z6266 u75 75),(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R u113 Z2933 113),(R Z7066 u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3849,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1038,Z5529,Z1038,Z1038⟩,⟨(R u112 Z2064 112),Z6327,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2998,Z7101,Z2998,Z2998⟩⟩,⟨⟨(R Z297 u69 69),Z4862,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5704,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2260 48),Z6672,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3153 u117 117),(R (R (R Z7247 u10 10) u74 74) u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z611,Z5116,Z611,Z611⟩,⟨(R u96 Z1546 96),(R Z5891 u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2432 112),(R Z6836 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3394,(R Z7442 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5267,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6158,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2674,Z6958,Z2674,Z2674⟩,⟨Z3619,(R Z7717 u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z160,Z3873,Z160,Z160⟩,⟨(R u85 Z1126 85),Z5569,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2116,Z6390,Z2116,Z2116⟩,⟨Z3034,Z7155,Z3034,Z3034⟩⟩,⟨⟨Z333,Z4927,Z333,Z333⟩,⟨Z1395,Z5743,Z1395,Z1395⟩,⟨Z2311,(R (R Z6731 u10 10) u74 74),Z2311,Z2311⟩,⟨(R u55 Z3222 55),(R Z7293 u75 75),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z638,Z5148,Z638,Z638⟩,⟨(R u32 Z1578 32),Z5996,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2475 112),Z6883,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3451,Z7492,Z3451,Z3451⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5317,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u34 Z1821 34),(R (R (R Z6190 u10 10) u74 74) u89 89),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z7006,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,⟨Z3672,Z7820,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z188,Z4685,Z188,Z188⟩,⟨Z1191,Z5633,Z1191,Z1191⟩,⟨Z2168,Z6444,Z2168,Z2168⟩,⟨Z3075,(R (R (R Z7185 u10 10) u74 74) u75 75),Z3075,Z3075⟩⟩,⟨⟨Z365,Z5014,Z365,Z365⟩,⟨(R u32 Z1432 32),Z5784,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2340,(R (R Z6757 u10 10) u74 74),Z2340,Z2340⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7321 u75 75) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z670 u69 69),Z5198,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1629 32),Z6046,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R Z6904 u10 10) u74 74),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3500,Z7538,Z3500,Z3500⟩⟩,⟨⟨Z967,Z5363,Z967,Z967⟩,⟨(R Z1870 u98 98),(R (R Z6228 u10 10) u74 74),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u55 (R Z2812 u51 51) 55),(R (R (R Z7042 u10 10) u74 74) u89 89),(R u55 (R Z2812 u51 51) 55),(R u55 (R Z2812 u51 51) 55)⟩,Z3756⟩⟩,⟨⟨⟨Z262,Z4779,Z262,Z262⟩,⟨(R u96 Z1241 96),Z5669,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2223,Z6580,Z2223,Z2223⟩,⟨Z3114,(R (R Z7209 u10 10) u74 74),Z3114,Z3114⟩⟩,⟨⟨(R u65 Z450 65),Z5067,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1500 85),Z5852,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2385 112),Z6787,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3331,Z7398,Z3331,Z3331⟩⟩,⟨⟨Z736,Z5242,Z736,Z736⟩,⟨(R u96 Z1652 96),(R Z6106 u75 75),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2646,(R Z6931 u75 75),Z2646,Z2646⟩,⟨Z3560,Z7603,Z3560,Z3560⟩⟩,⟨⟨Z1002,Z5405,Z1002,Z1002⟩,⟨(R u55 Z1997 55),(R Z6284 u75 75),(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨Z2958,(R Z7071 u89 89),Z2958,Z2958⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3856,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1070 85),Z5544,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u112 Z2071 112),Z6344,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3009,(R Z7119 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z303,Z4900,Z303,Z303⟩,⟨(R (R Z1358 u74 74) u89 89),Z5712,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2274 112),Z6710,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3158,(R (R Z7263 u10 10) u74 74),Z3158,Z3158⟩⟩,⟨⟨(R Z616 u75 75),Z5132,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1556 96),Z5954,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2437 112),Z6850,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3424,Z7459,Z3424,Z3424⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5280,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1799,Z6166,Z1799,Z1799⟩,⟨Z2678,Z6965,Z2678,Z2678⟩,⟨Z3635,(R Z7730 u89 89),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3877,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5574,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z2128,Z6398,Z2128,Z2128⟩,⟨Z3042,Z7161,Z3042,Z3042⟩⟩,⟨⟨Z345,Z4942,Z345,Z345⟩,⟨(R (R Z1409 u75 75) u89 89),Z5747,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u101 Z2326 101),Z6735,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨(R u55 Z3229 55),(R Z7300 u75 75),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z645,Z5167,Z645,Z645⟩,⟨(R u32 Z1582 32),Z6017,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2479 112),Z6887,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3456,Z7499,Z3456,Z3456⟩⟩,⟨⟨Z922,Z5335,Z922,Z922⟩,⟨(R u34 Z1834 34),(R (R Z6200 u10 10) u74 74),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z7019,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,⟨Z3701,Z7840,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z192,Z4733,Z192,Z192⟩,⟨(R u32 Z1209 32),Z5648,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2186 u74 74) u98 98),(R Z6500 u89 89),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3081,(R (R Z7189 u10 10) u74 74),Z3081,Z3081⟩⟩,⟨⟨Z375,Z5046,Z375,Z375⟩,⟨(R u96 Z1446 96),Z5824,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2350 48),(R (R Z6763 u10 10) u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3317,(R (R Z7350 u75 75) u89 89),Z3317,Z3317⟩⟩,⟨⟨(R Z692 u10 10),Z5204,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1636 32),(R Z6058 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z6911 u10 10) u74 74),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3506,Z7554,Z3506,Z3506⟩⟩,⟨⟨(R Z983 u81 81),Z5370,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R Z6238 u75 75),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨(R u55 Z2847 55),(R (R Z7050 u10 10) u74 74),(R u55 Z2847 55),(R u55 Z2847 55)⟩,Z3761⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4798,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1255,Z5684,Z1255,Z1255⟩,⟨Z2232,Z6596,Z2232,Z2232⟩,⟨Z3121,(R (R (R Z7216 u10 10) u74 74) u89 89),Z3121,Z3121⟩⟩,⟨⟨Z522,Z5071,Z522,Z522⟩,⟨(R u85 Z1512 85),Z5859,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2390 112),Z6797,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3339,Z7405,Z3339,Z3339⟩⟩,⟨⟨Z740,Z5253,Z740,Z740⟩,⟨(R u96 Z1656 96),Z6112,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6937,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3572,Z7617,Z3572,Z3572⟩⟩,⟨⟨Z1018,Z5414,Z1018,Z1018⟩,⟨(R u101 Z2016 101),(R Z6292 u75 75),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7081,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5559,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6352,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7126 u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z310,Z4910,Z310,Z310⟩,⟨Z1370,Z5726,Z1370,Z1370⟩,⟨(R u112 Z2281 112),Z6717,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3182 u54 54),(R (R Z7276 u10 10) u74 74),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z621,Z5138,Z621,Z621⟩,⟨(R u96 Z1560 96),(R (R Z5964 u10 10) u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2461 48),Z6863,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3432,Z7472,Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5291,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1810,(R (R (R Z6172 u10 10) u74 74) u75 75),Z1810,Z1810⟩,⟨(R u118 Z2771 118),(R Z6983 u89 89),(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3642,Z7779,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z178,Z3881,Z178,Z178⟩,⟨(R u55 Z1166 55),Z5584,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨(R Z2134 u97 97),Z6414,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3046,Z7172,Z3046,Z3046⟩⟩,⟨⟨(R Z349 u69 69),Z4985,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1413,Z5764,Z1413,Z1413⟩,⟨(R u101 Z2330 101),Z6745,(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨Z3260,(R Z7307 u75 75),Z3260,Z3260⟩⟩,⟨⟨Z656,Z5183,Z656,Z656⟩,⟨(R u96 Z1602 96),Z6022,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2483 112),Z6894,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3465,(R Z7516 u89 89),Z3465,Z3465⟩⟩,⟨⟨(R Z933 u81 81),Z5339,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1853,(R (R Z6212 u10 10) u74 74),Z1853,Z1853⟩,⟨(R u55 Z2795 55),Z7025,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4756,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1218 32),Z5657,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2193,(R Z6512 u89 89),Z2193,Z2193⟩,⟨Z3101,(R (R Z7196 u10 10) u74 74),Z3101,Z3101⟩⟩,⟨⟨Z380,Z5058,Z380,Z380⟩,⟨(R u96 Z1457 96),Z5832,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2361 48),(R (R Z6768 u75 75) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3321,(R Z7368 u75 75),Z3321,Z3321⟩⟩,⟨⟨(R Z697 u10 10),Z5224,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1644 96),Z6076,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2604 113),(R Z6917 u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3530,Z7565,Z3530,Z3530⟩⟩,⟨⟨(R Z988 u81 81),Z5378,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1948 u37 37) u54 54),(R (R Z6250 u75 75) u89 89),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u113 Z2921 113),(R Z7054 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3765⟩⟩,⟨⟨⟨Z289,Z4843,Z289,Z289⟩,⟨(R (R Z1280 u9 9) u57 57),Z5692,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R Z2239 u75 75),Z6632,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R Z3130 u57 57),(R (R Z7224 u10 10) u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5078,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1522 32),Z5865,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2405 48),Z6805,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3361,(R Z7412 u89 89),Z3361,Z3361⟩⟩,⟨⟨Z748,Z5259,Z748,Z748⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z6120,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨Z2661,Z6944,Z2661,Z2661⟩,⟨Z3595,(R Z7698 u89 89),Z3595,Z3595⟩⟩,⟨⟨Z1023,Z5514,Z1023,Z1023⟩,⟨(R u48 Z2039 48),Z6300,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2984,Z7088,Z2984,Z2984⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3842,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z1030,Z5525,Z1030,Z1030⟩,⟨(R u48 Z2050 48),Z6322,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2995,(R Z7096 u89 89),Z2995,Z2995⟩⟩,⟨⟨(R Z294 u69 69),Z4857,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1333 u10 10),Z5701,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2249 48),Z6652,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3147,(R (R (R Z7242 u10 10) u74 74) u89 89),Z3147,Z3147⟩⟩,⟨⟨(R Z588 u10 10),Z5104,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1533 32),Z5872,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2429 112),(R Z6830 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3388,(R Z7437 u89 89),Z3388,Z3388⟩⟩,⟨⟨Z774,Z5264,Z774,Z774⟩,⟨(R (R Z1787 u3 3) u33 33),Z6144,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2671,Z6952,Z2671,Z2671⟩,⟨Z3616,(R Z7712 u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨(R (R Z1120 u21 21) u54 54),Z5565,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨Z2112,Z6376,Z2112,Z2112⟩,⟨Z3030,Z7143,Z3030,Z3030⟩⟩,⟨⟨(R Z323 u3 3),Z4924,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1376,Z5738,Z1376,Z1376⟩,⟨Z2295,Z6728,Z2295,Z2295⟩,⟨(R u118 Z3202 118),(R (R Z7290 u10 10) u74 74),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z632,Z5145,Z632,Z632⟩,⟨(R u32 Z1575 32),Z5980,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2472 112),Z6873,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3443,Z7487,Z3443,Z3443⟩⟩,⟨⟨(R Z905 u50 50),Z5305,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R Z1817 u97 97),(R (R Z6182 u10 10) u74 74),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u118 Z2778 118),(R Z6991 u89 89),(R u118 Z2778 118),(R u118 Z2778 118)⟩,⟨Z3651,Z7794,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z183,Z4489,Z183,Z183⟩,⟨(R u85 Z1185 85),Z5615,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u34 Z2144 34),Z6428,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3051,(R (R (R Z7179 u10 10) u74 74) u75 75),Z3051,Z3051⟩⟩,⟨⟨Z356,Z5002,Z356,Z356⟩,⟨(R u32 Z1426 32),Z5775,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u101 Z2336 101),(R (R Z6750 u10 10) u74 74),(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7317 u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z666 u69 69),Z5194,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1608 96),(R (R Z6036 u10 10) u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2506 113),(R (R (R Z6901 u10 10) u74 74) u75 75),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3495,Z7533,Z3495,Z3495⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5359,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1867 u98 98),(R (R Z6225 u10 10) u74 74),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u55 Z2807 55),(R (R Z7038 u10 10) u74 74),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3737⟩⟩,⟨⟨⟨Z255,Z4773,Z255,Z255⟩,⟨(R u96 Z1235 96),Z5662,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2209,Z6574,Z2209,Z2209⟩,⟨Z3108,(R (R (R Z7204 u10 10) u74 74) u89 89),Z3108,Z3108⟩⟩,⟨⟨Z403,Z5063,Z403,Z403⟩,⟨Z1482,Z5847,Z1482,Z1482⟩,⟨(R u112 Z2376 112),(R Z6782 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3326,(R Z7395 u75 75),Z3326,Z3326⟩⟩,⟨⟨(R Z723 u74 74),Z5235,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1649 96),(R (R Z6102 u10 10) u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2626 u119 119),(R Z6925 u75 75),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3553,(R Z7587 u89 89),Z3553,Z3553⟩⟩,⟨⟨Z993,Z5396,Z993,Z993⟩,⟨(R u118 (R u101 Z1960 101) 118),(R Z6268 u75 75),(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,⟨(R u113 Z2936 113),(R Z7067 u75 75),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3852,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z1039,Z5530,Z1039,Z1039⟩,⟨(R u112 Z2065 112),Z6328,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2999,Z7104,Z2999,Z2999⟩⟩,⟨⟨(R Z298 u69 69),Z4863,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1355 u89 89),Z5705,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2261 48),Z6702,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3155 u117 117),(R (R Z7258 u10 10) u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5122,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1547 96),Z5918,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2433 112),(R Z6837 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3395,(R Z7443 u89 89),Z3395,Z3395⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5269,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1796,Z6160,Z1796,Z1796⟩,⟨Z2675,(R Z6960 u89 89),Z2675,Z2675⟩,⟨Z3620,(R Z7720 u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z161,Z3874,Z161,Z161⟩,⟨(R u85 Z1127 85),Z5570,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2121,Z6392,Z2121,Z2121⟩,⟨Z3035,Z7156,Z3035,Z3035⟩⟩,⟨⟨Z334,Z4931,Z334,Z334⟩,⟨Z1404,Z5744,Z1404,Z1404⟩,⟨Z2314,(R Z6732 u75 75),Z2314,Z2314⟩,⟨(R u55 Z3225 55),(R Z7294 u75 75),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R Z639 u9 9),Z5151,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1579 32),Z6002,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2476 112),(R (R Z6884 u10 10) u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3452,Z7494,Z3452,Z3452⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5330,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R u34 Z1822 34),(R (R (R Z6192 u10 10) u74 74) u89 89),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7007,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,⟨Z3675,Z7821,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z189,Z4689,Z189,Z189⟩,⟨(R Z1199 u119 119),Z5635,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2183 u98 98),Z6446,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3077,(R (R (R Z7186 u10 10) u74 74) u75 75),Z3077,Z3077⟩⟩,⟨⟨Z366,Z5015,Z366,Z366⟩,⟨(R u96 Z1440 96),Z5785,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u101 Z2341 101),(R (R Z6758 u10 10) u74 74),(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7331 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z671,Z5200,Z671,Z671⟩,⟨(R u32 Z1631 32),Z6048,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R (R Z6906 u10 10) u74 74) u89 89),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3501,Z7546,Z3501,Z3501⟩⟩,⟨⟨Z969,Z5365,Z969,Z969⟩,⟨(R u101 Z1899 101),(R (R Z6230 u10 10) u74 74),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u55 (R Z2813 u51 51) 55),(R (R Z7044 u10 10) u74 74),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,Z3758⟩⟩,⟨⟨⟨Z263,Z4783,Z263,Z263⟩,⟨(R u96 Z1242 96),Z5671,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2226,Z6590,Z2226,Z2226⟩,⟨Z3115,(R (R Z7212 u10 10) u74 74),Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z5068,(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨(R u85 Z1501 85),Z5855,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2386 112),Z6790,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3333,(R Z7400 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z737,Z5247,Z737,Z737⟩,⟨(R u96 Z1653 96),(R Z6108 u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2647,Z6932,Z2647,Z2647⟩,⟨Z3561,Z7604,Z3561,Z3561⟩⟩,⟨⟨Z1005,Z5407,Z1005,Z1005⟩,⟨(R u101 Z2004 101),(R Z6286 u75 75),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z2959,Z7073,Z2959,Z2959⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3857,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5547,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u112 Z2073 112),Z6346,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3018,(R Z7121 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z304,Z4903,Z304,Z304⟩,⟨(R Z1359 u74 74),Z5713,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2275 112),Z6712,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3179 u54 54),(R (R Z7264 u10 10) u74 74),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R Z617 u74 74),Z5133,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1557 96),Z5958,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2456 48),Z6853,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3427,Z7460,Z3427,Z3427⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5286,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1800,Z6167,Z1800,Z1800⟩,⟨Z2679,Z6968,Z2679,Z2679⟩,⟨Z3637,(R Z7731 u89 89),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z173,Z3878,Z173,Z173⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5576,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R Z2130 u97 97),Z6400,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3043,Z7162,Z3043,Z3043⟩⟩,⟨⟨Z346,Z4946,Z346,Z346⟩,⟨(R (R Z1410 u75 75) u89 89),Z5748,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2327,(R Z6737 u89 89),Z2327,Z2327⟩,⟨Z3234,(R Z7301 u75 75),Z3234,Z3234⟩⟩,⟨⟨Z650,Z5171,Z650,Z650⟩,⟨(R u96 Z1599 96),Z6018,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2480 112),Z6888,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3458,Z7500,Z3458,Z3458⟩⟩,⟨⟨(R Z930 u81 81),Z5336,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1843,(R (R Z6206 u10 10) u74 74),Z1843,Z1843⟩,⟨(R u55 Z2789 55),Z7020,(R u55 Z2789 55),(R u55 Z2789 55)⟩,⟨Z3703,Z7841,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z193,Z4734,Z193,Z193⟩,⟨(R u32 Z1210 32),Z5649,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z6506 u89 89),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3082,(R (R (R Z7191 u10 10) u74 74) u89 89),Z3082,Z3082⟩⟩,⟨⟨Z377,Z5053,Z377,Z377⟩,⟨(R u96 Z1450 96),Z5825,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2351 48),(R Z6764 u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3318,(R (R Z7351 u75 75) u89 89),Z3318,Z3318⟩⟩,⟨⟨(R Z693 u10 10),Z5207,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1638 32),(R Z6060 u89 89),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z6914 u10 10) u74 74),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3510,Z7555,Z3510,Z3510⟩⟩,⟨⟨(R Z984 u81 81),Z5374,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R Z6240 u75 75),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R Z2866 u54 54),(R (R Z7051 u10 10) u74 74),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3762⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4822,(R Z273 u2 2),(R Z273 u2 2)⟩,⟨(R Z1275 u9 9),Z5685,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2236,Z6598,Z2236,Z2236⟩,⟨Z3125,(R (R Z7218 u10 10) u74 74),Z3125,Z3125⟩⟩,⟨⟨Z531,Z5072,Z531,Z531⟩,⟨(R Z1515 u89 89),Z5860,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2402 48),Z6799,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3341,Z7408,Z3341,Z3341⟩⟩,⟨⟨Z741,Z5254,Z741,Z741⟩,⟨(R u96 Z1657 96),Z6114,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6939,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3577,Z7621,Z3577,Z3577⟩⟩,⟨⟨Z1019,Z5416,Z1019,Z1019⟩,⟨(R u101 Z2018 101),Z6294,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7082,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5560,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6358 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7127 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z314,Z4911,Z314,Z314⟩,⟨Z1372,Z5729,Z1372,Z1372⟩,⟨(R u112 Z2285 112),Z6718,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3184 u54 54),(R (R Z7277 u10 10) u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z622,Z5139,Z622,Z622⟩,⟨(R u96 Z1561 96),(R Z5966 u75 75),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2462 48),Z6866,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3433,Z7473,Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5293,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1812 u97 97),(R (R Z6174 u10 10) u74 74),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u118 Z2774 118),(R Z6985 u89 89),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3644,Z7780,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z179,Z3886,Z179,Z179⟩,⟨(R u55 Z1167 55),Z5585,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z2135 u97 97),Z6416,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3047,(R (R (R Z7173 u10 10) u74 74) u75 75),Z3047,Z3047⟩⟩,⟨⟨(R Z350 u69 69),Z4992,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1414 32),Z5765,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u101 Z2332 101),Z6746,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨(R Z3261 u119 119),(R (R Z7309 u75 75) u89 89),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z657,Z5184,Z657,Z657⟩,⟨(R u96 Z1603 96),Z6026,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2484 112),Z6895,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3467,(R Z7519 u89 89),Z3467,Z3467⟩⟩,⟨⟨(R Z934 u81 81),Z5348,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1854,(R (R Z6221 u10 10) u74 74),Z1854,Z1854⟩,⟨(R u55 Z2796 55),Z7026,(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3713⟩⟩,⟨⟨⟨(R (R Z218 u21 21) u37 37),Z4757,(R (R Z218 u21 21) u37 37),(R (R Z218 u21 21) u37 37)⟩,⟨(R u32 Z1219 32),Z5658,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2202,(R Z6524 u89 89),Z2202,Z2202⟩,⟨Z3103,(R (R Z7199 u10 10) u74 74),Z3103,Z3103⟩⟩,⟨⟨Z385,Z5059,Z385,Z385⟩,⟨Z1463,Z5833,Z1463,Z1463⟩,⟨(R u48 Z2362 48),(R Z6772 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3322,(R Z7377 u75 75),Z3322,Z3322⟩⟩,⟨⟨Z706,Z5225,Z706,Z706⟩,⟨(R u96 Z1645 96),Z6078,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2605 113),(R Z6918 u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3531,Z7566,Z3531,Z3531⟩⟩,⟨⟨Z989,Z5381,Z989,Z989⟩,⟨(R u118 (R u101 Z1953 101) 118),(R (R Z6252 u75 75) u89 89),(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,⟨(R u113 Z2924 113),(R Z7055 u75 75),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3767⟩⟩,⟨⟨⟨Z290,Z4845,Z290,Z290⟩,⟨Z1307,Z5694,Z1307,Z1307⟩,⟨(R Z2240 u75 75),Z6644,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R Z3131 u57 57),(R (R Z7225 u10 10) u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5083,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),Z5868,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2407 48),Z6812,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3375,Z7417,Z3375,Z3375⟩⟩,⟨⟨Z749,Z5260,Z749,Z749⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R Z6126 u89 89),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨Z2662,Z6945,Z2662,Z2662⟩,⟨Z3596,(R Z7699 u89 89),Z3596,Z3596⟩⟩,⟨⟨Z1024,Z5516,Z1024,Z1024⟩,⟨(R u48 Z2041 48),(R Z6306 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2985,Z7089,Z2985,Z2985⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3847,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1036,Z5526,Z1036,Z1036⟩,⟨(R u112 Z2058 112),Z6324,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2996,Z7098,Z2996,Z2996⟩⟩,⟨⟨(R Z295 u69 69),Z4858,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1348,Z5702,Z1348,Z1348⟩,⟨(R u48 Z2254 48),Z6664,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3150,(R (R (R Z7245 u10 10) u74 74) u89 89),Z3150,Z3150⟩⟩,⟨⟨Z590,Z5105,Z590,Z590⟩,⟨(R u32 Z1534 32),Z5875,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2430 112),(R Z6832 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3392,(R Z7438 u89 89),Z3392,Z3392⟩⟩,⟨⟨(R Z775 u75 75),Z5265,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6146,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2672,Z6953,Z2672,Z2672⟩,⟨Z3617,(R Z7715 u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z158,Z3869,Z158,Z158⟩,⟨(R u85 Z1122 85),Z5567,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2113,Z6378,Z2113,Z2113⟩,⟨Z3031,Z7144,Z3031,Z3031⟩⟩,⟨⟨(R Z326 u3 3),Z4925,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1380,Z5741,Z1380,Z1380⟩,⟨Z2307,Z6729,Z2307,Z2307⟩,⟨Z3207,(R (R Z7291 u10 10) u74 74),Z3207,Z3207⟩⟩,⟨⟨Z633,Z5146,Z633,Z633⟩,⟨(R u32 Z1576 32),(R Z5986 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2473 112),Z6881,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3445,Z7488,Z3445,Z3445⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5306,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1818,(R (R Z6183 u10 10) u74 74),Z1818,Z1818⟩,⟨(R u118 Z2779 118),Z7002,(R u118 Z2779 118),(R u118 Z2779 118)⟩,⟨Z3658,Z7795,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z186,Z4577,Z186,Z186⟩,⟨(R u85 Z1186 85),Z5618,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2159 u10 10),Z6440,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3052,(R (R (R Z7181 u10 10) u74 74) u75 75),Z3052,Z3052⟩⟩,⟨⟨Z357,Z5007,Z357,Z357⟩,⟨(R u32 Z1430 32),Z5776,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u101 Z2338 101),(R (R Z6751 u10 10) u74 74),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7318 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z668 u69 69),Z5196,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1627 32),(R Z6038 u75 75),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2508 113),(R (R Z6902 u10 10) u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3496,Z7536,Z3496,Z3496⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5360,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1868 u98 98),(R (R Z6226 u10 10) u74 74),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u55 (R Z2808 u51 51) 55),(R (R Z7039 u10 10) u74 74),(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩,Z3739⟩⟩,⟨⟨⟨Z256,Z4774,Z256,Z256⟩,⟨(R u96 Z1236 96),Z5666,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2217,Z6576,Z2217,Z2217⟩,⟨Z3109,(R (R Z7206 u10 10) u74 74),Z3109,Z3109⟩⟩,⟨⟨Z404,Z5064,Z404,Z404⟩,⟨Z1485,Z5848,Z1485,Z1485⟩,⟨(R u112 Z2377 112),Z6784,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3327,(R Z7396 u75 75),Z3327,Z3327⟩⟩,⟨⟨Z724,Z5236,Z724,Z724⟩,⟨(R u96 Z1650 96),(R (R Z6103 u10 10) u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2628,(R Z6926 u75 75),Z2628,Z2628⟩,⟨Z3555,Z7599,Z3555,Z3555⟩⟩,⟨⟨Z997,Z5399,Z997,Z997⟩,⟨Z1977,(R Z6270 u75 75),Z1977,Z1977⟩,⟨(R Z2942 u89 89),Z7068,(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1040,Z5537,Z1040,Z1040⟩,⟨(R u112 Z2067 112),Z6338,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3005,Z7105,Z3005,Z3005⟩⟩,⟨⟨Z300,Z4877,Z300,Z300⟩,⟨(R (R Z1356 u74 74) u89 89),Z5706,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2269 112),Z6704,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3156 u117 117),(R (R Z7259 u10 10) u74 74),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5127,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1548 96),Z5943,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2435 112),(R Z6838 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3397,Z7455,Z3397,Z3397⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5271,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1797,Z6162,Z1797,Z1797⟩,⟨Z2676,Z6962,Z2676,Z2676⟩,⟨Z3632,(R Z7721 u89 89),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3875,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5571,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z2122,Z6394,Z2122,Z2122⟩,⟨Z3037,Z7157,Z3037,Z3037⟩⟩,⟨⟨Z336,Z4932,Z336,Z336⟩,⟨(R (R Z1407 u75 75) u89 89),Z5745,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R Z2316 u37 37),Z6733,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨(R u55 Z3226 55),(R (R Z7296 u75 75) u89 89),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R Z640 u9 9),Z5152,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1580 32),Z6006,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2477 112),(R Z6885 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3454,Z7495,Z3454,Z3454⟩⟩,⟨⟨Z920,Z5332,Z920,Z920⟩,⟨Z1828,(R (R Z6198 u10 10) u74 74),Z1828,Z1828⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7008,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,⟨Z3697,Z7830,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z190,Z4717,Z190,Z190⟩,⟨Z1201,Z5642,Z1201,Z1201⟩,⟨(R (R Z2184 u74 74) u98 98),Z6448,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3078,(R (R (R Z7187 u10 10) u74 74) u75 75),Z3078,Z3078⟩⟩,⟨⟨Z372,Z5020,Z372,Z372⟩,⟨(R u96 Z1444 96),Z5787,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2344,(R (R Z6761 u10 10) u74 74),Z2344,Z2344⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7344 u75 75) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z679,Z5202,Z679,Z679⟩,⟨(R u32 Z1632 32),Z6050,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2550 113),(R (R Z6908 u10 10) u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3503,Z7550,Z3503,Z3503⟩⟩,⟨⟨Z980,Z5368,Z980,Z980⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),(R (R Z6232 u10 10) u74 74),(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z2840,(R (R Z7046 u10 10) u74 74),Z2840,Z2840⟩,Z3759⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4789,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u96 Z1244 96),Z5681,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2227,Z6592,Z2227,Z2227⟩,⟨Z3119,(R (R Z7213 u10 10) u74 74),Z3119,Z3119⟩⟩,⟨⟨Z518,Z5069,Z518,Z518⟩,⟨(R u85 Z1506 85),Z5856,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2388 112),Z6793,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3335,Z7402,Z3335,Z3335⟩⟩,⟨⟨Z738,Z5248,Z738,Z738⟩,⟨(R u96 Z1654 96),Z6110,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2648,Z6933,Z2648,Z2648⟩,⟨Z3563,Z7615,Z3563,Z3563⟩⟩,⟨⟨Z1014,Z5408,Z1014,Z1014⟩,⟨(R u101 Z2007 101),(R Z6288 u75 75),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2962,Z7075,Z2962,Z2962⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3858,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5548,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u112 Z2074 112),Z6348,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7122 u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z308,Z4904,Z308,Z308⟩,⟨Z1360,Z5714,Z1360,Z1360⟩,⟨(R u112 Z2279 112),Z6713,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3180 u54 54),(R (R Z7272 u10 10) u74 74),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z618,Z5134,Z618,Z618⟩,⟨(R u96 Z1558 96),Z5960,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2457 48),Z6854,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3428,Z7468,Z3428,Z3428⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5287,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1808,Z6168,Z1808,Z1808⟩,⟨Z2680,Z6969,Z2680,Z2680⟩,⟨Z3639,(R Z7732 u89 89),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z174,Z3879,Z174,Z174⟩,⟨Z1148,Z5581,Z1148,Z1148⟩,⟨(R Z2131 u97 97),(R Z6406 u89 89),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3044,Z7170,Z3044,Z3044⟩⟩,⟨⟨(R Z347 u69 69),Z4969,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1411 u75 75),Z5749,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2328,Z6741,Z2328,Z2328⟩,⟨(R Z3258 u119 119),(R Z7305 u75 75),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z651,Z5173,Z651,Z651⟩,⟨(R u96 Z1600 96),Z6019,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2481 112),(R Z6890 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3460,(R Z7513 u89 89),Z3460,Z3460⟩⟩,⟨⟨(R Z931 u81 81),Z5337,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1850,(R (R Z6208 u10 10) u74 74),Z1850,Z1850⟩,⟨(R u55 Z2790 55),Z7021,(R u55 Z2790 55),(R u55 Z2790 55)⟩,⟨Z3704,Z7842,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4745,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1212 32),Z5651,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z6508 u89 89),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3092,(R (R Z7193 u10 10) u74 74),Z3092,Z3092⟩⟩,⟨⟨Z378,Z5055,Z378,Z378⟩,⟨(R u96 Z1451 96),Z5826,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2352 48),(R Z6765 u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3319,(R (R Z7352 u75 75) u89 89),Z3319,Z3319⟩⟩,⟨⟨(R Z694 u10 10),Z5211,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1642 32),Z6066,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2557 113),(R (R Z6915 u10 10) u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3514,Z7556,Z3514,Z3514⟩⟩,⟨⟨(R Z985 u81 81),Z5376,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1924,(R Z6242 u75 75),Z1924,Z1924⟩,⟨(R u118 Z2879 118),(R (R Z7052 u10 10) u74 74),(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3763⟩⟩,⟨⟨⟨Z285,Z4839,Z285,Z285⟩,⟨(R (R Z1278 u9 9) u57 57),Z5686,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R Z2237 u75 75),Z6600,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3126 u57 57),(R (R Z7220 u10 10) u74 74),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5076,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),Z5861,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2403 48),Z6803,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3351,Z7409,Z3351,Z3351⟩⟩,⟨⟨Z742,Z5257,Z742,Z742⟩,⟨(R u96 Z1658 96),Z6116,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6940,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3589,Z7631,Z3589,Z3589⟩⟩,⟨⟨Z1021,Z5459,Z1021,Z1021⟩,⟨(R Z2028 u119 119),Z6296,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7084 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3863,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,Z5562,Z1095,Z1095⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6360 u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3026,Z7138,Z3026,Z3026⟩⟩,⟨⟨Z315,Z4915,Z315,Z315⟩,⟨Z1373,Z5733,Z1373,Z1373⟩,⟨(R u112 Z2286 112),(R Z6720 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u118 Z3189 118),(R (R Z7280 u10 10) u74 74),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z626,Z5141,Z626,Z626⟩,⟨Z1572,(R Z5968 u75 75),Z1572,Z1572⟩,⟨(R u48 Z2466 48),Z6867,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3434,Z7476,Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5298,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1813 u97 97),(R (R Z6176 u10 10) u74 74),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u118 Z2775 118),(R Z6986 u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3645,Z7781,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z180,Z3973,Z180,Z180⟩,⟨(R Z1169 u21 21),Z5592,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2136,Z6422,Z2136,Z2136⟩,⟨Z3048,(R (R (R Z7174 u10 10) u74 74) u75 75),Z3048,Z3048⟩⟩,⟨⟨(R Z352 u69 69),Z4996,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u32 Z1419 32),Z5766,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2333,Z6747,Z2333,Z2333⟩,⟨(R Z3262 u119 119),(R Z7311 u75 75),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z660,Z5185,Z660,Z660⟩,⟨(R u96 Z1605 96),Z6030,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2485 112),Z6898,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3488,(R Z7520 u89 89),Z3488,Z3488⟩⟩,⟨⟨Z936,Z5350,Z936,Z936⟩,⟨Z1864,(R (R Z6222 u10 10) u74 74),Z1864,Z1864⟩,⟨(R u55 Z2797 55),Z7035,(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3715⟩⟩,⟨⟨⟨Z247,Z4758,Z247,Z247⟩,⟨(R u32 Z1221 32),Z5659,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2203,(R Z6526 u89 89),Z2203,Z2203⟩,⟨Z3104,(R (R Z7200 u10 10) u74 74),Z3104,Z3104⟩⟩,⟨⟨Z386,Z5060,Z386,Z386⟩,⟨Z1466,Z5834,Z1466,Z1466⟩,⟨(R u48 Z2363 48),(R Z6773 u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3323,(R Z7380 u75 75),Z3323,Z3323⟩⟩,⟨⟨(R Z718 u74 74),Z5227,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1646 96),Z6094,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2615 113),(R Z6919 u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3533,(R Z7579 u89 89),Z3533,Z3533⟩⟩,⟨⟨Z990,Z5393,Z990,Z990⟩,⟨(R u101 Z1954 101),(R Z6258 u75 75),(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R u113 Z2927 113),(R (R Z7057 u75 75) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3769⟩⟩,⟨⟨⟨Z291,Z4847,Z291,Z291⟩,⟨Z1309,Z5696,Z1309,Z1309⟩,⟨(R Z2241 u75 75),Z6646,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3132,(R (R Z7226 u10 10) u74 74),Z3132,Z3132⟩⟩,⟨⟨Z565,Z5091,Z565,Z565⟩,⟨(R u32 Z1530 32),Z5869,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2408 48),Z6815,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3378,Z7421,Z3378,Z3378⟩⟩,⟨⟨(R Z771 u75 75),Z5261,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R Z6128 u89 89),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨Z2663,Z6946,Z2663,Z2663⟩,⟨Z3613,(R Z7702 u89 89),Z3613,Z3613⟩⟩,⟨⟨Z1025,Z5519,Z1025,Z1025⟩,⟨(R u48 Z2045 48),(R Z6308 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2988,Z7092,Z2988,Z2988⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3848,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1037,Z5527,Z1037,Z1037⟩,⟨(R u112 Z2061 112),Z6326,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2997,Z7100,Z2997,Z2997⟩⟩,⟨⟨(R Z296 u69 69),Z4859,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1351,Z5703,Z1351,Z1351⟩,⟨(R u48 Z2255 48),Z6668,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3152 u117 117),(R (R (R Z7246 u10 10) u74 74) u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z591 u10 10),Z5110,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1535 32),Z5879,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2431 112),(R Z6833 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3393,(R Z7441 u89 89),Z3393,Z3393⟩⟩,⟨⟨Z777,Z5266,Z777,Z777⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6148,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2673,Z6957,Z2673,Z2673⟩,⟨Z3618,(R Z7716 u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z159,Z3870,Z159,Z159⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5568,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z2115,Z6380,Z2115,Z2115⟩,⟨Z3032,Z7152,Z3032,Z3032⟩⟩,⟨⟨Z332,Z4926,Z332,Z332⟩,⟨Z1381,Z5742,Z1381,Z1381⟩,⟨Z2308,Z6730,Z2308,Z2308⟩,⟨Z3211,(R (R Z7292 u10 10) u74 74),Z3211,Z3211⟩⟩,⟨⟨Z634,Z5147,Z634,Z634⟩,⟨(R u32 Z1577 32),Z5994,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2474 112),Z6882,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3446,(R Z7490 u89 89),Z3446,Z3446⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5309,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u34 Z1819 34),(R (R Z6184 u10 10) u74 74),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u118 Z2780 118),Z7003,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3660,Z7796,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z187,Z4589,Z187,Z187⟩,⟨(R u85 Z1188 85),Z5628,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2165,Z6442,Z2165,Z2165⟩,⟨Z3054,(R (R (R Z7182 u10 10) u74 74) u75 75),Z3054,Z3054⟩⟩,⟨⟨Z359,Z5013,Z359,Z359⟩,⟨(R u32 Z1431 32),Z5778,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u101 Z2339 101),(R (R (R Z6753 u10 10) u74 74) u89 89),(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7319 u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z669 u69 69),Z5197,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1628 32),Z6042,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2512 113),(R (R Z6903 u10 10) u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3498,Z7537,Z3498,Z3498⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5362,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1869,(R (R Z6227 u10 10) u74 74),Z1869,Z1869⟩,⟨(R u55 (R Z2810 u51 51) 55),(R (R Z7040 u10 10) u74 74),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩,Z3741⟩⟩,⟨⟨⟨Z261,Z4778,Z261,Z261⟩,⟨(R u96 Z1238 96),Z5668,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2218,Z6578,Z2218,Z2218⟩,⟨Z3113,(R (R Z7208 u10 10) u74 74),Z3113,Z3113⟩⟩,⟨⟨Z405,Z5065,Z405,Z405⟩,⟨(R Z1490 u21 21),Z5849,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2378 112),Z6786,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3328,(R Z7397 u75 75),Z3328,Z3328⟩⟩,⟨⟨Z735,Z5241,Z735,Z735⟩,⟨(R u96 Z1651 96),(R (R Z6104 u10 10) u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2645,(R Z6930 u75 75),Z2645,Z2645⟩,⟨Z3559,Z7602,Z3559,Z3559⟩⟩,⟨⟨Z999,Z5404,Z999,Z999⟩,⟨(R u55 Z1996 55),(R Z6272 u75 75),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2946,Z7069,Z2946,Z2946⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3855,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1041,Z5543,Z1041,Z1041⟩,⟨(R u112 Z2070 112),Z6342,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3006,Z7106,Z3006,Z3006⟩⟩,⟨⟨Z302,Z4882,Z302,Z302⟩,⟨(R (R Z1357 u74 74) u89 89),Z5707,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2273 112),Z6708,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3157 u117 117),(R (R Z7262 u10 10) u74 74),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5128,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1549 96),Z5951,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2436 112),Z6849,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3399,Z7458,Z3399,Z3399⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5272,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1798,Z6164,Z1798,Z1798⟩,⟨Z2677,Z6964,Z2677,Z2677⟩,⟨Z3633,(R Z7722 u89 89),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3876,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1129 85),Z5573,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2125,Z6396,Z2125,Z2125⟩,⟨Z3041,Z7160,Z3041,Z3041⟩⟩,⟨⟨Z344,Z4940,Z344,Z344⟩,⟨(R Z1408 u89 89),Z5746,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2319 u37 37),Z6734,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨(R u55 Z3228 55),(R Z7298 u75 75),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R Z644 u9 9),Z5160,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1581 32),Z6008,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2478 112),Z6886,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3455,Z7498,Z3455,Z3455⟩⟩,⟨⟨Z921,Z5333,Z921,Z921⟩,⟨(R u34 Z1830 34),(R (R Z6199 u10 10) u74 74),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7016,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,⟨Z3699,Z7832,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z191,Z4725,Z191,Z191⟩,⟨(R u32 Z1203 32),Z5647,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2185 u74 74),(R Z6498 u89 89),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3080,(R (R Z7188 u10 10) u74 74),Z3080,Z3080⟩⟩,⟨⟨Z374,Z5035,Z374,Z374⟩,⟨(R u96 Z1445 96),Z5820,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2349 48),(R (R Z6762 u10 10) u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7346 u75 75) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z680,Z5203,Z680,Z680⟩,⟨(R u32 Z1633 32),Z6052,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2552 113),(R (R Z6910 u10 10) u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3505,Z7551,Z3505,Z3505⟩⟩,⟨⟨Z981,Z5369,Z981,Z981⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R Z6234 u75 75),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R u55 Z2846 55),(R (R Z7047 u10 10) u74 74),(R u55 Z2846 55),(R u55 Z2846 55)⟩,Z3760⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4795,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1245 96),Z5683,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2229,Z6594,Z2229,Z2229⟩,⟨Z3120,(R (R Z7214 u10 10) u74 74),Z3120,Z3120⟩⟩,⟨⟨Z519,Z5070,Z519,Z519⟩,⟨(R u85 Z1507 85),Z5857,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2389 112),(R Z6795 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3337,Z7404,Z3337,Z3337⟩⟩,⟨⟨Z739,Z5252,Z739,Z739⟩,⟨(R u96 Z1655 96),Z6111,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6935 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3564,Z7616,Z3564,Z3564⟩⟩,⟨⟨Z1017,Z5413,Z1017,Z1017⟩,⟨(R u101 Z2014 101),(R Z6290 u75 75),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2965,Z7079,Z2965,Z2965⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3859,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5550,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2083,Z6350,Z2083,Z2083⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7125 u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z309,Z4909,Z309,Z309⟩,⟨Z1369,Z5720,Z1369,Z1369⟩,⟨(R u112 Z2280 112),(R (R Z6714 u10 10) u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3181,(R (R Z7275 u10 10) u74 74),Z3181,Z3181⟩⟩,⟨⟨Z620,Z5137,Z620,Z620⟩,⟨(R u96 Z1559 96),(R (R Z5962 u10 10) u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2459 48),Z6855,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3430,Z7471,Z3430,Z3430⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5288,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1809,(R (R (R Z6170 u10 10) u74 74) u75 75),Z1809,Z1809⟩,⟨(R u55 (R u49 Z2692 49) 55),Z6970,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,⟨Z3641,Z7776,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z177,Z3880,Z177,Z177⟩,⟨(R u55 Z1155 55),Z5583,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R Z2133 u97 97),(R Z6408 u89 89),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3045,Z7171,Z3045,Z3045⟩⟩,⟨⟨(R Z348 u69 69),Z4979,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R Z1412 u75 75) u89 89),Z5752,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u101 Z2329 101),Z6742,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨(R Z3259 u119 119),(R Z7306 u75 75),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z654,Z5178,Z654,Z654⟩,⟨(R u96 Z1601 96),Z6020,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2482 112),Z6892,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3462,(R Z7515 u89 89),Z3462,Z3462⟩⟩,⟨⟨(R Z932 u81 81),Z5338,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1852,(R (R Z6210 u10 10) u74 74),Z1852,Z1852⟩,⟨(R u55 Z2791 55),Z7024,(R u55 Z2791 55),(R u55 Z2791 55)⟩,⟨Z3706,Z7852,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4751,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1215 32),Z5652,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2189,(R Z6510 u89 89),Z2189,Z2189⟩,⟨Z3098,(R (R Z7195 u10 10) u74 74),Z3098,Z3098⟩⟩,⟨⟨Z379,Z5057,Z379,Z379⟩,⟨(R u96 Z1452 96),Z5827,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2360 48),(R Z6766 u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3320,(R Z7367 u75 75),Z3320,Z3320⟩⟩,⟨⟨Z695,Z5217,Z695,Z695⟩,⟨(R u96 Z1643 96),Z6074,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2603 113),(R (R Z6916 u10 10) u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3528,Z7564,Z3528,Z3528⟩⟩,⟨⟨(R Z986 u81 81),Z5377,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u34 Z1937 34),(R Z6244 u75 75),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R Z2891 u119 119),(R Z7053 u75 75),(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3764⟩⟩,⟨⟨⟨Z288,Z4840,Z288,Z288⟩,⟨(R (R Z1279 u9 9) u57 57),Z5689,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R Z2238 u75 75),Z6630,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3127 u57 57),(R (R Z7221 u10 10) u74 74),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5077,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1521 32),Z5864,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2404 48),Z6804,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3357,Z7410,Z3357,Z3357⟩⟩,⟨⟨Z747,Z5258,Z747,Z747⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z6118,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨Z2659,Z6943,Z2659,Z2659⟩,⟨Z3591,Z7632,Z3591,Z3591⟩⟩,⟨⟨Z1022,Z5505,Z1022,Z1022⟩,⟨(R u48 Z2035 48),Z6298,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2979,Z7086,Z2979,Z2979⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1116 u21 21),Z5563,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6366,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3028,Z7139,Z3028,Z3028⟩⟩,⟨⟨Z320,Z4916,Z320,Z320⟩,⟨Z1374,Z5735,Z1374,Z1374⟩,⟨(R u112 Z2287 112),Z6722,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3190,(R (R Z7281 u10 10) u74 74),Z3190,Z3190⟩⟩,⟨⟨Z627,Z5143,Z627,Z627⟩,⟨(R u32 Z1573 32),Z5970,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2468 48),Z6868,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3437,Z7478,Z3437,Z3437⟩⟩,⟨⟨Z883,Z5303,Z883,Z883⟩,⟨(R Z1814 u97 97),(R (R Z6178 u10 10) u74 74),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u118 Z2776 118),(R Z6989 u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3647,Z7784,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z181,Z3985,Z181,Z181⟩,⟨(R u85 Z1175 85),Z5597,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u34 Z2138 34),Z6424,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z3049,(R (R (R Z7175 u10 10) u74 74) u75 75),Z3049,Z3049⟩⟩,⟨⟨Z353,Z4998,Z353,Z353⟩,⟨(R u32 Z1424 32),Z5767,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2334,(R (R (R Z6748 u10 10) u74 74) u75 75),Z2334,Z2334⟩,⟨Z3264,(R Z7313 u75 75),Z3264,Z3264⟩⟩,⟨⟨Z663,Z5186,Z663,Z663⟩,⟨(R u96 Z1606 96),(R (R Z6033 u10 10) u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2487 112),Z6899,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3489,(R Z7521 u89 89),Z3489,Z3489⟩⟩,⟨⟨Z941,Z5353,Z941,Z941⟩,⟨(R Z1865 u98 98),(R (R Z6223 u10 10) u74 74),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u55 Z2801 55),Z7036,(R u55 Z2801 55),(R u55 Z2801 55)⟩,Z3733⟩⟩,⟨⟨⟨Z249,Z4763,Z249,Z249⟩,⟨(R u96 Z1229 96),Z5660,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2204,(R Z6528 u89 89),Z2204,Z2204⟩,⟨Z3105,(R (R Z7201 u10 10) u74 74),Z3105,Z3105⟩⟩,⟨⟨Z400,Z5061,Z400,Z400⟩,⟨Z1472,Z5836,Z1472,Z1472⟩,⟨(R u48 Z2364 48),(R Z6777 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3324,(R Z7381 u75 75),Z3324,Z3324⟩⟩,⟨⟨(R Z720 u74 74),Z5230,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1647 96),Z6098,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2616 113),(R (R Z6921 u75 75) u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3534,(R Z7581 u89 89),Z3534,Z3534⟩⟩,⟨⟨Z991,Z5394,Z991,Z991⟩,⟨(R u118 (R u101 Z1958 101) 118),(R Z6260 u75 75),(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,⟨(R u113 Z2930 113),(R Z7059 u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3771⟩⟩,⟨⟨⟨Z292,Z4848,Z292,Z292⟩,⟨Z1312,Z5697,Z1312,Z1312⟩,⟨Z2242,Z6648,Z2242,Z2242⟩,⟨Z3138,(R (R (R Z7239 u10 10) u74 74) u89 89),Z3138,Z3138⟩⟩,⟨⟨Z573,Z5097,Z573,Z573⟩,⟨(R u32 Z1531 32),Z5870,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2411 48),Z6816,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3384,Z7422,Z3384,Z3384⟩⟩,⟨⟨(R Z772 u75 75),Z5262,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1765,Z6134,Z1765,Z1765⟩,⟨Z2664,(R Z6948 u89 89),Z2664,Z2664⟩,⟨Z3614,(R Z7703 u89 89),Z3614,Z3614⟩⟩,⟨⟨Z1027,Z5520,Z1027,Z1027⟩,⟨(R u48 Z2047 48),Z6314,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2993,Z7093,Z2993,Z2993⟩,Z3831⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35150 ok35150)
