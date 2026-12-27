import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s31173 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 108859436351514) (lf 57349)) (node (lf 34636696870935) (lf 7822131141761518780444) (lf 34636696870935) (lf 34636696870935)) (node (lf 5302198343) (lf 1157507577135939598) (lf 5302198343) (lf 5302198343)) (node (lf 14967070927) (lf 675616911664529420) (lf 14967070927) (lf 14967070927))) (node (node (lf 614411) (lf 3211639) (lf 137447141310514) (lf 614411)) (node (lf 12684992653) (lf 7379535385880762466334) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 111055640731674) (lf 1695823) (lf 1695823)) (node (lf 1675407239156768852) (lf 675618012786769934) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1187857) (lf 9150359758868735950864) (lf 1126010965705195594) (lf 1187857)) (node (lf 135802102669479) (lf 9298113870836938735660) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 111061479882826) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827243728959) (lf 747678904554307604) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 10256632915856673923078) (lf 9297915701458217795608) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12685058205) (lf 9150539925943575281722) (lf 12685058205) (lf 12685058205)) (node (lf 14564368537) (lf 1107960283042889736) (lf 14564368537) (lf 14564368537)) (node (lf 3408153) (lf 7453232285785140805654) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000343173) (lf 3342667) (lf 91264028917798) (lf 10000343173)) (node (lf 270361) (lf 6862999529118679597084) (lf 270361) (lf 270361)) (node (lf 48933166964805) (lf 10805690382) (lf 48933166964805) (lf 48933166964805)) (node (lf 729121) (lf 747674507313201164) (lf 729121) (lf 729121))) (node (node (lf 81000833945388945089052676) (lf 3342715) (lf 7785513010) (lf 81000833945388945089052676)) (node (lf 3288703017) (lf 9298059819944828796958) (lf 3288703017) (lf 3288703017)) (node (lf 14966972615) (lf 91270270189606) (lf 14966972615) (lf 14966972615)) (node (lf 140204444672183) (lf 747675608032788494) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 6493974569610265067656) (lf 9150422809263519252496) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825639465) (lf 8043618184630142189620) (lf 3825639465) (lf 3825639465)) (node (lf 52232641470487) (lf 137447141638177) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105593) (lf 747678909252026388) (lf 2105593) (lf 2105593))) (node (node (lf 963870386017198226) (lf 9371729699350954491928) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8523341855) (lf 9298113888429124780108) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608357357961242) (lf 1107960283043086344) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3359007) (lf 82471157268502) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13745036271623) (lf 3490133) (lf 108862791794726) (lf 13745036271623)) (node (lf 30239724199943) (lf 9150566931048665137180) (lf 30239724199943) (lf 30239724199943)) (node (lf 1486230763086635018) (lf 909808493555621908) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1712289) (lf 1125976880844259340) (lf 1712289) (lf 1712289))) (node (node (lf 6346382602072256233604) (lf 6862873421732043227152) (lf 115455969345604) (lf 6346382602072256233604)) (node (lf 1378133375436881971) (lf 9150404808059149271080) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16174948559) (lf 111055640870945) (lf 16174948559) (lf 16174948559)) (node (lf 1153058410315055288) (lf 9530015758) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 46732801187861) (lf 7526974227183351070744) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124059) (lf 9298122882434240004148) (lf 4094124059) (lf 4094124059)) (node (lf 122609976631495) (lf 6124958618387998687240) (lf 122609976631495) (lf 122609976631495)) (node (lf 3482023) (lf 81371645640724) (lf 3482023) (lf 3482023))) (node (node (lf 119309428007061) (lf 7379535382582227583000) (lf 119309428007061) (lf 119309428007061)) (node (lf 499769) (lf 88519813054472) (lf 499769) (lf 499769)) (node (lf 6241869901) (lf 9224263824355973709832) (lf 6241869901) (lf 6241869901)) (node (lf 3440941) (lf 135249997512726) (lf 3440941) (lf 3440941)))) (node (node (node (lf 110512261177481) (lf 3506535) (lf 11140956198) (lf 110512261177481)) (node (lf 97318121824393) (lf 7600833264370896437278) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928551710789) (lf 909815645481811990) (lf 59928551710789) (lf 59928551710789)) (node (lf 16174932143) (lf 135249326424076) (lf 16174932143) (lf 16174932143))) (node (node (lf 81605370723245044522893318) (lf 6420178585559972954128) (lf 9224281872839343685702) (lf 81605370723245044522893318)) (node (lf 1499191) (lf 7600869300864496861228) (lf 1499191) (lf 1499191)) (node (lf 118211795902611) (lf 10805477444) (lf 118211795902611) (lf 118211795902611)) (node (lf 1144052860663316666) (lf 945833994858676238) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 7822122132367603810436) (lf 8043492068447412797464) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548349) (lf 9150666024534118629430) (lf 1548349) (lf 1548349)) (node (lf 5973401685) (lf 7748299118475156291592) (lf 5973401685) (lf 5973401685)) (node (lf 3408145) (lf 135249863294996) (lf 3408145) (lf 3408145))) (node (node (lf 15944730714125) (lf 8043708241229526974488) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515697) (lf 88520081489932) (lf 1515697) (lf 1515697)) (node (lf 16980353229) (lf 639588117464072204) (lf 16980353229) (lf 16980353229)) (node (lf 3506485) (lf 115454224252954) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 111057922768922) (lf 1138821)) (node (lf 86441664234464075638292494) (lf 9371657643955939688476) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 5839118407) (lf 747686058359308302) (lf 5839118407) (lf 5839118407)) (node (lf 17114587351) (lf 675616917704327180) (lf 17114587351) (lf 17114587351))) (node (node (lf 111060205011083) (lf 3342711) (lf 1126008766681628722) (lf 111060205011083)) (node (lf 3154436111) (lf 7896044219945569435678) (lf 3154436111) (lf 3154436111)) (node (lf 12322848423588720623686) (lf 141301337702426) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 2023543) (lf 82472901722126) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898505) (lf 7822230214356251344912) (lf 137453047332946) (lf 44531361898505)) (node (lf 135802505322647) (lf 7379508373079091216430) (lf 135802505322647) (lf 135802505322647)) (node (lf 102762974726246480931749908) (lf 14094180434) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114816735) (lf 945837291111399444) (lf 17114816735) (lf 17114816735))) (node (node (lf 84023517546408279848181766) (lf 7527046284777389129752) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16980091037) (lf 9298122885732774887482) (lf 16980091037) (lf 16980091037)) (node (lf 1794139) (lf 7748380183268449107976) (lf 1794139) (lf 1794139)) (node (lf 3522841) (lf 82467935895574) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1220741) (lf 3359055) (lf 11140481062) (lf 1220741)) (node (lf 1319065) (lf 7822257242551085383708) (lf 1319065) (lf 1319065)) (node (lf 99135164195684672269221896) (lf 1157560353694859278) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1827033) (lf 91268860657676) (lf 1827033) (lf 1827033))) (node (node (lf 95117487743115) (lf 3441021) (lf 1126035154961088562) (lf 95117487743115)) (node (lf 7583703057) (lf 9371927861033094037534) (lf 7583703057) (lf 7583703057)) (node (lf 1712209) (lf 909818394999078950) (lf 1712209) (lf 1712209)) (node (lf 139654621749430) (lf 747675611254013966) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 10134659219) (lf 9150539902853831098384) (lf 10134659219) (lf 10134659219)) (node (lf 12416639157) (lf 7896107282434980642868) (lf 12416639157) (lf 12416639157)) (node (lf 65427317907479) (lf 630578716367486984) (lf 65427317907479) (lf 65427317907479)) (node (lf 3195139) (lf 81368424267796) (lf 3195139) (lf 3195139))) (node (node (lf 13745439023113) (lf 7600869289869380583448) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325179) (lf 9372081008709192351820) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139083) (lf 945830694041976840) (lf 138003542139083) (lf 138003542139083)) (node (lf 3375401) (lf 7748524306153106620438) (lf 3375401) (lf 3375401)))) (node (node (node (lf 22541129293829) (lf 3359067) (lf 9224263840848648126502) (lf 22541129293829)) (node (lf 10846928735012546469894) (lf 6420223629252828135454) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 113813212455051) (lf 81371108483092) (lf 113813212455051) (lf 113813212455051)) (node (lf 581671) (lf 76973062258700) (lf 581671) (lf 581671))) (node (node (lf 7527046286980775231620) (lf 6198808649475800924176) (lf 950340) (lf 7527046286980775231620)) (node (lf 1482805) (lf 7527172394363048755240) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 1318962) (lf 14027432081) (lf 14027432081)) (node (lf 69827377979483) (lf 7453376396575170412558) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10182981059645553156100) (lf 8043483061248158040088) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 67624193450011) (lf 7379535399074901999670) (lf 67624193450011) (lf 67624193450011)) (node (lf 118211661586583) (lf 7453124191697502322696) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211529) (lf 108861583835156) (lf 3211529) (lf 3211529))) (node (node (lf 7969822190145161576584) (lf 7896044216647034552344) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 466977) (lf 909815644542287880) (lf 466977) (lf 466977)) (node (lf 8389369941) (lf 9224281838754483224584) (lf 8389369941) (lf 8389369941)) (node (lf 3457327) (lf 91262820859930) (lf 3457327) (lf 3457327)))) (node (node (node (lf 900812294115631236) (lf 3342701) (lf 91267250618406) (lf 900812294115631236)) (node (lf 3959808045) (lf 7379508364282998194206) (lf 3959808045) (lf 3959808045)) (node (lf 59928820162629) (lf 88520753250326) (lf 59928820162629) (lf 59928820162629)) (node (lf 16107815086) (lf 1107962482066882572) (lf 16107815086) (lf 16107815086))) (node (node (lf 96217938927759) (lf 7379409277394614468624) (lf 13288439878) (lf 96217938927759)) (node (lf 65424767508503) (lf 7600878308063751618604) (lf 65424767508503) (lf 65424767508503)) (node (lf 117661972979858) (lf 909835981346619425) (lf 117661972979858) (lf 117661972979858)) (node (lf 68727732084845) (lf 135249460641806) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7822230220957885309060) (lf 9371657641756916432920) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8389107771) (lf 7896107285733515526202) (lf 8389107771) (lf 8389107771)) (node (lf 5973385289) (lf 675614715459846152) (lf 5973385289) (lf 5973385289)) (node (lf 3522833) (lf 82466727739414) (lf 3522833) (lf 3522833))) (node (node (lf 85837127663781805736280084) (lf 7896161310237346398232) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105521) (lf 88520081833996) (lf 2105521) (lf 2105521)) (node (lf 6376087639) (lf 78074720927756) (lf 6376087639) (lf 6376087639)) (node (lf 3359035) (lf 135247849472026) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1089541) (lf 3457353) (lf 115456506216474) (lf 1089541)) (node (lf 855771900802154638) (lf 6715389547731715719196) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12027664488512367419398) (lf 78069889245198) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 17114587295) (lf 76970377560076) (lf 17114587295) (lf 17114587295))) (node (node (lf 42332338626565) (lf 3473785) (lf 111058459639858) (lf 42332338626565)) (node (lf 105015105872015) (lf 9297996769550045495326) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300615) (lf 7248027674) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121147479) (lf 78068681228302) (lf 8121147479) (lf 8121147479))) (node (node (lf 82209907429036952849072136) (lf 7600878292670588829712) (lf 950380) (lf 82209907429036952849072136)) (node (lf 1107989974287310998) (lf 7822320302841473335342) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 120960776315090) (lf 2105452) (lf 120960776315090) (lf 120960776315090)) (node (lf 9445881521099733975230) (lf 1107966880112656404) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 118207768879251) (lf 7379481339386699038744) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228341807) (lf 9371927876426256826426) (lf 4228341807) (lf 4228341807)) (node (lf 52232909905995) (lf 9224119709167897591816) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277083) (lf 10066739222) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4764803079) (lf 3195219) (lf 909818389160558630) (lf 4764803079)) (node (lf 1482921) (lf 9150422815860589019164) (lf 1482921) (lf 1482921)) (node (lf 118761216090310) (lf 88520618360852) (lf 118761216090310) (lf 118761216090310)) (node (lf 1810649) (lf 9224119711366920847372) (lf 1810649) (lf 1810649))) (node (node (lf 112711552835723) (lf 3359103) (lf 108858899480644) (lf 112711552835723)) (node (lf 16174686383) (lf 6715425583125804515368) (lf 16174686383) (lf 16174686383)) (node (lf 5436465169) (lf 11141128230) (lf 5436465169) (lf 5436465169)) (node (lf 2039929) (lf 891790796242960398) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 9298275985030361579536) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 9298077846437966217268) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038939215151126) (lf 7305541231908302716936) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260675) (lf 81371108622356) (lf 3260675) (lf 3260675))) (node (node (lf 84628054252200188107210772) (lf 7379517368183718068248) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819226783) (lf 9150666041026793046100) (lf 12819226783) (lf 12819226783)) (node (lf 138003407855819) (lf 1107960283043233800) (lf 138003407855819) (lf 138003407855819)) (node (lf 3522857) (lf 111060741341206) (lf 3522857) (lf 3522857)))) (node (node (node (lf 84122371432581) (lf 3342687) (lf 909818391979180070) (lf 84122371432581)) (node (lf 12215238823) (lf 7379454321087469649950) (lf 12215238823) (lf 12215238823)) (node (lf 981897982156300426) (lf 747686058896179222) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 62129722466349) (lf 7453376395475658784780) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 25839664226311) (lf 7379400270195359711248) (lf 135247849947204) (lf 25839664226311)) (node (lf 11363464596172608782356) (lf 8043681228427855724584) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8855378520966094717072) (lf 141304022384690) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1702429936701104186) (lf 891790799330131982) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 99516339626131) (lf 6641539518842936737816) (lf 99516339626131) (lf 99516339626131)) (node (lf 8254873627) (lf 7822320307239519846454) (lf 8254873627) (lf 8254873627)) (node (lf 135804116066455) (lf 639585921662042120) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260685) (lf 909808495837659156) (lf 3260685) (lf 3260685))) (node (node (lf 32437539397643) (lf 8043681219631762702360) (lf 32437539397643) (lf 32437539397643)) (node (lf 1564857) (lf 1107974028146950152) (lf 1564857) (lf 1564857)) (node (lf 8389369885) (lf 9076743914961557405704) (lf 8389369885) (lf 8389369885)) (node (lf 3227955) (lf 945847186716147738) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1812045835) (lf 3457393) (lf 9224480013630762303526) (lf 1812045835)) (node (lf 163831125229578) (lf 9150395795362336374814) (lf 163831125229578) (lf 163831125229578)) (node (lf 100344827939109294114947084) (lf 10804936730) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577380161132188794928) (lf 666610814739972110) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 113810124955787) (lf 7895918111459421437968) (lf 108859436662854) (lf 113810124955787)) (node (lf 65424633258023) (lf 7896044227642150830124) (lf 65424633258023) (lf 65424633258023)) (node (lf 48933972369477) (lf 13288611910) (lf 48933972369477) (lf 48933972369477)) (node (lf 114852675792889672658419772) (lf 675621309711040532) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 47830836387863) (lf 6862945483724127797272) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094009373) (lf 8043699252721969889338) (lf 4094009373) (lf 4094009373)) (node (lf 5973286937) (lf 9076473698983914684424) (lf 5973286937) (lf 5973286937)) (node (lf 3326229) (lf 945838390623027222) (lf 3326229) (lf 3326229))) (node (node (lf 121508719730837) (lf 9372062965723380514840) (lf 121508719730837) (lf 121508719730837)) (node (lf 46734143692805) (lf 9396297740) (lf 46734143692805) (lf 46734143692805)) (node (lf 6376054863) (lf 666609715228344332) (lf 6376054863) (lf 6376054863)) (node (lf 3440961) (lf 7248314394) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1409392645) (lf 3195211) (lf 16778215450) (lf 1409392645)) (node (lf 8191210140627843072142) (lf 9297933718055750565916) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14362935495) (lf 1157533965415399438) (lf 14362935495) (lf 14362935495)) (node (lf 761945) (lf 76973061914636) (lf 761945) (lf 761945))) (node (node (lf 24740957888517) (lf 3219847) (lf 884786) (lf 24740957888517)) (node (lf 1450033) (lf 7822320294045380313118) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 137449758998554) (lf 13893198023) (lf 13893198023)) (node (lf 69826975031351) (lf 945833992576516110) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 97316511015049) (lf 7600896307069098344464) (lf 16778215540) (lf 97316511015049)) (node (lf 3825655861) (lf 7379517383576880857140) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 16778535034) (lf 1761367) (lf 1761367)) (node (lf 1056889) (lf 7305658332095684329492) (lf 1056889) (lf 1056889))) (node (node (lf 100615985488019) (lf 7895990173451506008088) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309023) (lf 9298276008120105762874) (lf 4228309023) (lf 4228309023)) (node (lf 50033349713947) (lf 945830694041829384) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391773) (lf 909809593067536406) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617434119) (lf 3342675) (lf 91267250290726) (lf 2617434119)) (node (lf 98967590600836) (lf 9298077833243826683932) (lf 98967590600836) (lf 98967590600836)) (node (lf 972891882211819656) (lf 88520618557460) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1777873) (lf 9395650572) (lf 1777873) (lf 1777873))) (node (node (lf 112710479126669) (lf 5756068777307456864272) (lf 945866977925742660) (lf 112710479126669)) (node (lf 11879653521) (lf 7379517376979811090472) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 10805084210) (lf 5436416017) (lf 5436416017)) (node (lf 13872528070710259286072) (lf 78073110609934) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 29138736029701) (lf 6346382606463792283672) (lf 29138736029701) (lf 29138736029701)) (node (lf 16711622825) (lf 9150512901047276126260) (lf 16711622825) (lf 16711622825)) (node (lf 119311441748119) (lf 9076428662987640897544) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326211) (lf 909808493555908628) (lf 3326211) (lf 3326211))) (node (node (lf 119307280507029) (lf 8043600154838469885976) (lf 119307280507029) (lf 119307280507029)) (node (lf 516153) (lf 9372081028500401651824) (lf 516153) (lf 516153)) (node (lf 1126020867820241098) (lf 108860778528776) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3260715) (lf 945838392368316438) (lf 3260715) (lf 3260715)))) (node (node (node (lf 110511187370117) (lf 3473761) (lf 945847188461338662) (lf 110511187370117)) (node (lf 1333096279248805896) (lf 6641602572536254922782) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 1679437) (lf 88520752922646) (lf 1679437) (lf 1679437)) (node (lf 1639371844329504812) (lf 115458116829196) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 43433863667727) (lf 8043483056850111528976) (lf 7748542346939895201862) (lf 43433863667727)) (node (lf 11363716799950966136852) (lf 7896161319033439420456) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 185823237144659) (lf 115454224400417) (lf 185823237144659) (lf 185823237144659)) (node (lf 139105067032763) (lf 909805197839646734) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 117110136316053) (lf 7526983234382605828120) (lf 117110136316053) (lf 117110136316053)) (node (lf 137451705696443) (lf 9150512902146787754038) (lf 137451705696443) (lf 137451705696443)) (node (lf 9076770979996205891734) (lf 6124985639985762959368) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244303) (lf 945837292856688660) (lf 3244303) (lf 3244303))) (node (node (lf 10404368998033204142090) (lf 7600977376260437671960) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1548473) (lf 675616912134291468) (lf 1548473) (lf 1548473)) (node (lf 14832853149) (lf 137448081276936) (lf 14832853149) (lf 14832853149)) (node (lf 3375413) (lf 1125991174495322138) (lf 3375413) (lf 3375413)))) (node (node (node (lf 122891) (lf 3178869) (lf 557106) (lf 122891)) (node (lf 7315365933) (lf 7527091324072197799966) (lf 7315365933) (lf 7315365933)) (node (lf 120960239378634) (lf 17247535130) (lf 120960239378634) (lf 120960239378634)) (node (lf 68727597867093) (lf 81373390077966) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 927828394321764490) (lf 9297870661063897497616) (lf 13556875338) (lf 927828394321764490)) (node (lf 65424633159703) (lf 9297996777246626889772) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158341) (lf 13557309514) (lf 64327135158341) (lf 64327135158341)) (node (lf 140754468946140) (lf 7453160227091591118868) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 30238650327047) (lf 7822176175558769311768) (lf 30238650327047) (lf 30238650327047)) (node (lf 12685107373) (lf 8855364999165921312826) (lf 12685107373) (lf 12685107373)) (node (lf 16711885015) (lf 909801896485797896) (lf 16711885015) (lf 16711885015)) (node (lf 3277079) (lf 1125982378402201622) (lf 3277079) (lf 3277079))) (node (node (lf 990895282853224596) (lf 6862900449926877265948) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1459212463588810756) (lf 1125988426924900364) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 6375989279) (lf 666609717912698892) (lf 6375989279) (lf 6375989279)) (node (lf 3547567) (lf 909835981346619418) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 1126008766681628698) (lf 90117)) (node (lf 34636696870927) (lf 7895918118056491204636) (lf 34636696870927) (lf 34636696870927)) (node (lf 43435608825863) (lf 78067540377614) (lf 43435608825863) (lf 43435608825863)) (node (lf 17114587355) (lf 7305586270103599759372) (lf 17114587355) (lf 17114587355))) (node (node (lf 9597722763) (lf 3252619) (lf 909835981346619442) (lf 9597722763)) (node (lf 103365905588364) (lf 7527109338470707314718) (lf 103365905588364) (lf 103365905588364)) (node (lf 44535523139599) (lf 111061479538714) (lf 44535523139599) (lf 44535523139599)) (node (lf 1675407239156768820) (lf 675618013994729486) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 9346855575561) (lf 9297933711458680799248) (lf 14093746258) (lf 9346855575561)) (node (lf 135802102669463) (lf 9372026947921477763116) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632900) (lf 1107996569813041226) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 115457138711704186634616894) (lf 81367216111636) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10256777031044749778950) (lf 9371702677753190219800) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16980091061) (lf 9298113878533520130106) (lf 16980091061) (lf 16980091061)) (node (lf 16711885001) (lf 747672308289945608) (lf 16711885001) (lf 16711885001)) (node (lf 3424537) (lf 7748380190965030502422) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122437) (lf 3391821) (lf 891803990382493734) (lf 1122437)) (node (lf 270353) (lf 7822230220953321111580) (lf 270353) (lf 270353)) (node (lf 40136939708425) (lf 141296774512654) (lf 40136939708425) (lf 40136939708425)) (node (lf 663585) (lf 747674508521160716) (lf 663585) (lf 663585))) (node (node (lf 81000834017446539126980612) (lf 3375485) (lf 135247849947186) (lf 81000834017446539126980612)) (node (lf 3288702993) (lf 8855419026968287068190) (lf 3288702993) (lf 3288702993)) (node (lf 122609439662223) (lf 891803990382395425) (lf 122609439662223) (lf 122609439662223)) (node (lf 136905775308983) (lf 7748380186566983991310) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7674638256168252850316) (lf 9297996761853464100880) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825639449) (lf 8855274923874838855732) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003847) (lf 141304022384748) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105585) (lf 747678909788897300) (lf 2105585) (lf 2105585))) (node (node (lf 963870386419859607) (lf 6715425574329711493144) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819325111) (lf 9298140910026889052236) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357895706) (lf 1125974681821003784) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522847) (lf 1107967979624628246) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40133315338247) (lf 3359063) (lf 891803992932794406) (lf 40133315338247)) (node (lf 3691372583) (lf 9298140883638609985564) (lf 3691372583) (lf 3691372583)) (node (lf 1486237360156401674) (lf 909815645347594260) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 9445732885817342951584) (lf 891789696731480076) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 7526974222789667537028) (lf 7526956208386795044880) (lf 1108000964973576260) (lf 7526974222789667537028)) (node (lf 168228903354419) (lf 7379535391378320605224) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448465) (lf 115454224252961) (lf 14027448465) (lf 14027448465)) (node (lf 1153058410315055288) (lf 78072573886478) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 46732801122309) (lf 7600761203478323494936) (lf 46732801122309) (lf 46732801122309)) (node (lf 67624059232283) (lf 9150666023434607001652) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804653068499) (lf 639585917232857096) (lf 135804653068499) (lf 135804653068499)) (node (lf 3514795) (lf 1107966880113000468) (lf 3514795) (lf 3514795))) (node (node (lf 6789122479188201341064) (lf 7527109335172172431384) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 499745) (lf 88519813251080) (lf 499745) (lf 499745)) (node (lf 8389369947) (lf 7748542312855034740744) (lf 8389369947) (lf 8389369947)) (node (lf 3457325) (lf 137449020801046) (lf 3457325) (lf 3457325)))) (node (node (node (lf 110512261243017) (lf 3178861) (lf 11141021734) (lf 110512261243017)) (node (lf 101716168335497) (lf 7895981169550786134046) (lf 101716168335497) (lf 101716168335497)) (node (lf 42336231399437) (lf 945838390623084566) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114456239) (lf 137448349712396) (lf 17114456239) (lf 17114456239))) (node (node (lf 87420906365067) (lf 6641539514444890226704) (lf 115462009143366) (lf 87420906365067)) (node (lf 31339772796951) (lf 7822230229749414133804) (lf 31339772796951) (lf 31339772796951)) (node (lf 120410953375891) (lf 135250735710276) (lf 120410953375891) (lf 120410953375891)) (node (lf 138555311210682) (lf 9076743918260092289038) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 7822230220957885309074) (lf 8855148807692109463576) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094124085) (lf 9298276005921082507318) (lf 4094124085) (lf 4094124085)) (node (lf 5973401673) (lf 81372987424776) (lf 5973401673) (lf 5973401673)) (node (lf 3440913) (lf 137448886583316) (lf 3440913) (lf 3440913))) (node (node (lf 51129237069845) (lf 9150512885654113337368) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515681) (lf 141296639623180) (lf 1515681) (lf 1515681)) (node (lf 14832738461) (lf 7305550241306580729868) (lf 14832738461) (lf 14832738461)) (node (lf 3359031) (lf 409626) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 111058459639834) (lf 1204357)) (node (lf 86441664369572614550798358) (lf 6346436651858344083484) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 47834057990151) (lf 78068681285646) (lf 47834057990151) (lf 47834057990151)) (node (lf 14967038111) (lf 9224047653772882788364) (lf 14967038111) (lf 14967038111))) (node (node (lf 1155085) (lf 3408249) (lf 945866977925742642) (lf 1155085)) (node (lf 4228243471) (lf 8043618172535514284062) (lf 4228243471) (lf 4228243471)) (node (lf 100948774286038799349235726) (lf 270362) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523817079) (lf 675618016679084046) (lf 8523817079) (lf 8523817079))) (node (node (lf 26939175837705) (lf 8855247882485865283600) (lf 115456506429522) (lf 26939175837705)) (node (lf 135801968320663) (lf 8855274920576303972398) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726248130400518164) (lf 17248698450) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114816703) (lf 9932324884) (lf 17114816703) (lf 17114816703))) (node (node (lf 10256777044239291965446) (lf 6641611576436974796824) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9298010295745849426076) (lf 8855419042361449857082) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 51133398278219) (lf 91268592222216) (lf 51133398278219) (lf 51133398278219)) (node (lf 3162395) (lf 891795194289471510) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 91266713272358) (lf 1006706695)) (node (lf 1319057) (lf 7896044218846057807900) (lf 1319057) (lf 1319057)) (node (lf 12101460473106039095304) (lf 1125988427059118094) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1827025) (lf 747674511205515276) (lf 1827025) (lf 1827025))) (node (node (lf 112709673787531) (lf 3473789) (lf 909835981346619460) (lf 112709673787531)) (node (lf 11879702701) (lf 9150666011339979096094) (lf 11879702701) (lf 11879702701)) (node (lf 5436465229) (lf 945847192018108454) (lf 5436465229) (lf 5436465229)) (node (lf 136356019486902) (lf 9076545759876487626766) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 14161191059) (lf 9298113855443775946768) (lf 14161191059) (lf 14161191059)) (node (lf 12416639145) (lf 8855337974269622157364) (lf 12416639145) (lf 12416639145)) (node (lf 65426780905495) (lf 6124949611188743929864) (lf 65426780905495) (lf 65426780905495)) (node (lf 3219847) (lf 909808493555761172) (lf 3219847) (lf 3219847))) (node (node (lf 31337759301653) (lf 7822230218754297856024) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819292335) (lf 9150539936938691559502) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066955) (lf 9127362568) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408169) (lf 108861718052886) (lf 3408169) (lf 3408169)))) (node (node (node (lf 40133315338245) (lf 3490139) (lf 7748542329347709157414) (lf 40133315338245)) (node (lf 100617059377319) (lf 6641584558137745408030) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410282221707) (lf 88520619098132) (lf 120410282221707) (lf 120410282221707)) (node (lf 196820500791334) (lf 76973599129612) (lf 196820500791334) (lf 196820500791334))) (node (node (lf 7527046286980976582788) (lf 6420169578360718196752) (lf 16509747268) (lf 7527046286980976582788)) (node (lf 64325255864371) (lf 7600959370658021179432) (lf 64325255864371) (lf 64325255864371)) (node (lf 16174948553) (lf 1056818) (lf 16174948553) (lf 16174948553)) (node (lf 69827377979451) (lf 7748524301755060109326) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 86321931657363) (lf 6198817661073102192664) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959840795) (lf 8043618185729653817398) (lf 3959840795) (lf 3959840795)) (node (lf 135804116164759) (lf 7748272096877392019464) (lf 135804116164759) (lf 135804116164759)) (node (lf 3178765) (lf 891794097865015316) (lf 3178765) (lf 3178765))) (node (node (lf 7969822190145161560200) (lf 8043618169236979400728) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 401441) (lf 10805641224) (lf 401441) (lf 401441)) (node (lf 6241820701) (lf 115457848393736) (lf 6241820701) (lf 6241820701)) (node (lf 3522863) (lf 91264028819482) (lf 3522863) (lf 3522863)))) (node (node (node (lf 900812294652502148) (lf 3285391) (lf 1107976775717978150) (lf 900812294652502148)) (node (lf 1342104577880981514) (lf 7527082316872943042590) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 59928551661581) (lf 141297311383574) (lf 59928551661581) (lf 59928551661581)) (node (lf 139654084542638) (lf 5534689832924518449166) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 113810124972175) (lf 7526983229984559317008) (lf 13288505414) (lf 113810124972175)) (node (lf 34638307680279) (lf 9150404810258172526636) (lf 34638307680279) (lf 34638307680279)) (node (lf 119860996235410) (lf 945864778902454305) (lf 119860996235410) (lf 119860996235410)) (node (lf 68727732084797) (lf 137448483930126) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1237015) (lf 6420223625954293252120) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 8855337977568157040698) (lf 4094074925) (lf 4094074925)) (node (lf 8120901717) (lf 7305586267904576503816) (lf 8120901717) (lf 8120901717)) (node (lf 3178773) (lf 82467935698966) (lf 3178773) (lf 3178773))) (node (node (lf 85837127663781805736230924) (lf 8043744270026546003992) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9445588753034933305504) (lf 891789696731193356) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087631) (lf 666609712409772044) (lf 6376087631) (lf 6376087631)) (node (lf 3350935) (lf 108856349327386) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 872488965) (lf 3490121) (lf 884762) (lf 872488965)) (node (lf 999887088878010510) (lf 6862963500321660567580) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 118211393167559) (lf 88520216051726) (lf 118211393167559) (lf 118211393167559)) (node (lf 778333) (lf 891789696731136012) (lf 778333) (lf 778333))) (node (node (lf 24740957921293) (lf 3506553) (lf 14093533234) (lf 24740957921293)) (node (lf 12819226791) (lf 9371783745845017919518) (lf 12819226791) (lf 12819226791)) (node (lf 14027448523) (lf 17247862810) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 78069889187854) (lf 8121147447) (lf 8121147447))) (node (node (lf 82209907429036952849055752) (lf 9150404794865009737744) (lf 16509747308) (lf 82209907429036952849055752)) (node (lf 1107986675685179542) (lf 7896107279136445759534) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 990910679573217428) (lf 2105460) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2105473) (lf 1125981278890573844) (lf 2105473) (lf 2105473))) (node (node (lf 100615985504407) (lf 7527055291976643887128) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341791) (lf 9150666026733141884986) (lf 4228341791) (lf 4228341791)) (node (lf 67626341195859) (lf 74771354501128) (lf 67626341195859) (lf 67626341195859)) (node (lf 3293467) (lf 82470620250134) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1543626759) (lf 3227987) (lf 945847186716393510) (lf 1543626759)) (node (lf 1384581) (lf 9297996768450533867548) (lf 1384581) (lf 1384581)) (node (lf 972891882211819656) (lf 141297176494100) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1810641) (lf 76970377756684) (lf 1810641) (lf 1810641))) (node (node (lf 95117487743109) (lf 3383707) (lf 108859436351556) (lf 95117487743109)) (node (lf 11879686313) (lf 7379508369780556333096) (lf 11879686313) (lf 11879686313)) (node (lf 5436448841) (lf 17248337958) (lf 5436448841) (lf 5436448841)) (node (lf 66528440393817) (lf 909805195020877838) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 15944596496389) (lf 9372062961325334003728) (lf 15944596496389) (lf 15944596496389)) (node (lf 12416622745) (lf 9371864822732938641460) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038939215052822) (lf 7748263089678137262088) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3285391) (lf 81371645493268) (lf 3285391) (lf 3285391))) (node (node (lf 84628054252200188107210760) (lf 7600878297068635340824) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325167) (lf 9298239993616737894484) (lf 17114325167) (lf 17114325167)) (node (lf 999920078253867210) (lf 1125974681821151240) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162411) (lf 909809595349286934) (lf 3162411) (lf 3162411)))) (node (node (node (lf 92918464454789) (lf 3375457) (lf 9076707902657212792870) (lf 92918464454789)) (node (lf 1384489) (lf 7527028273677414498334) (lf 1384489) (lf 1384489)) (node (lf 113263389532298) (lf 88520752775190) (lf 113263389532298) (lf 113263389532298)) (node (lf 68726792233005) (lf 108861046964236) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603766799) (lf 7600761199080276983824) (lf 137447141638212) (lf 25840603766799)) (node (lf 11363716799950966136882) (lf 9150485872852442087464) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1728595) (lf 108862456250436) (lf 1728595) (lf 1728595)) (node (lf 1702428837122097210) (lf 9224263827654508593166) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 117108525670547) (lf 6715326495137909162008) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124558541550665754) (lf 9150485880549023481910) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002144061571270) (lf 9076437670186895654920) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293453) (lf 909808496374530068) (lf 3293453) (lf 3293453))) (node (node (lf 50031738724379) (lf 9150485864056349065240) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564849) (lf 725157614727577612) (lf 1564849) (lf 1564849)) (node (lf 14832853205) (lf 9127690248) (lf 14832853205) (lf 14832853205)) (node (lf 3277107) (lf 11140382746) (lf 3277107) (lf 3277107)))) (node (node (node (lf 106507) (lf 3482023) (lf 108856349327410) (lf 106507)) (node (lf 1417261) (lf 9297969747952281223198) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 17247387674) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1657395039200477232) (lf 7305577264003856629774) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 113811198697611) (lf 8043492064049366286352) (lf 1126008766681940038) (lf 113811198697611)) (node (lf 65424633258007) (lf 8043618180232095678508) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327403610195) (lf 17248600134) (lf 64327403610195) (lf 64327403610195)) (node (lf 114852675792889672658288700) (lf 6124994653782087483412) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 30238247673863) (lf 7379454317788934766616) (lf 30238247673863) (lf 30238247673863)) (node (lf 8389107757) (lf 8855355991966666555450) (lf 8389107757) (lf 8389107757)) (node (lf 8120901657) (lf 747672307484540936) (lf 8120901657) (lf 8120901657)) (node (lf 3162391) (lf 10066542614) (lf 3162391) (lf 3162391))) (node (node (lf 121508719730829) (lf 6198817663272125448220) (lf 121508719730829) (lf 121508719730829)) (node (lf 46734412128261) (lf 88520082161676) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523604055) (lf 7305577262904345001996) (lf 8523604055) (lf 8523604055)) (node (lf 3473729) (lf 7785185306) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 4630618117) (lf 3244363) (lf 7785512986) (lf 4630618117)) (node (lf 1318945) (lf 9371720694350722990108) (lf 1318945) (lf 1318945)) (node (lf 14362984647) (lf 909805195020738574) (lf 14362984647) (lf 14362984647)) (node (lf 1056861) (lf 76973598785548) (lf 1056861) (lf 1056861))) (node (node (lf 42333143932933) (lf 3244411) (lf 950322) (lf 42333143932933)) (node (lf 3288719405) (lf 7896107270340352737310) (lf 3288719405) (lf 3288719405)) (node (lf 113813078204559) (lf 141304022384666) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986667575) (lf 9529671694) (lf 7986667575) (lf 7986667575))) (node (node (lf 114908697059465) (lf 7822257235954015617040) (lf 137455463252086) (lf 114908697059465)) (node (lf 3825655849) (lf 9297978767246163886132) (lf 3825655849) (lf 3825655849)) (node (lf 65426915254355) (lf 17249026170) (lf 65426915254355) (lf 65426915254355)) (node (lf 1056881) (lf 7453232284685629177876) (lf 1056881) (lf 1056881))) (node (node (lf 118209782210711) (lf 8043564126041450856472) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341879) (lf 9372080998813587701818) (lf 8523341879) (lf 8523341879)) (node (lf 67626072694811) (lf 9127215112) (lf 67626072694811) (lf 67626072694811)) (node (lf 3440925) (lf 945838390623371286) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764917767) (lf 3391829) (lf 1107976775717650470) (lf 4764917767)) (node (lf 1368103) (lf 8043735265026314502172) (lf 1368103) (lf 1368103)) (node (lf 118761216090248) (lf 141297176690708) (lf 118761216090248) (lf 118761216090248)) (node (lf 2105561) (lf 76973062111244) (lf 2105561) (lf 2105561))) (node (node (lf 112710479093893) (lf 5829855753602429288464) (lf 13556596804) (lf 112710479093893)) (node (lf 16174686377) (lf 7600878305864728363048) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 8657600562) (lf 7583965201) (lf 7583965201)) (node (lf 13872528070710125068344) (lf 1125977980355887118) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 46730922074117) (lf 6420169582758764707864) (lf 46730922074117) (lf 46730922074117)) (node (lf 16711622809) (lf 9298086853637220974644) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415303) (lf 9224002615577585745928) (lf 135804250415303) (lf 135804250415303)) (node (lf 3350935) (lf 945837291111743508) (lf 3350935) (lf 3350935))) (node (node (lf 119307280507017) (lf 9150404799263056248856) (lf 119307280507017) (lf 119307280507017)) (node (lf 516145) (lf 725157614459142152) (lf 516145) (lf 516145)) (node (lf 1126021967331868874) (lf 891787500258377736) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3309867) (lf 945838392905187350) (lf 3309867) (lf 3309867)))) (node (node (node (lf 110512261111941) (lf 3490145) (lf 945847188998209574) (lf 110512261111941)) (node (lf 11879653543) (lf 6862963501421172195358) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921925) (lf 891795194289332246) (lf 44535388921925) (lf 44535388921925)) (node (lf 1639378441399271468) (lf 9224317869750525509644) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 81604190059559036492267526) (lf 9150287701274697891856) (lf 111063962566726) (lf 81604190059559036492267526)) (node (lf 12416622741) (lf 8043744278822639026216) (lf 12416622741) (lf 12416622741)) (node (lf 185823505580115) (lf 1318980) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204578660539) (lf 9224281842053018107918) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 117108525670533) (lf 7600770210677578252312) (lf 117108525670533) (lf 117108525670533)) (node (lf 137451705696443) (lf 9298086854736732602422) (lf 137451705696443) (lf 137451705696443)) (node (lf 9076798002144061472918) (lf 666607514997129224) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260687) (lf 945837293393559572) (lf 3260687) (lf 3260687))) (node (node (lf 10404369013426366930954) (lf 7822338305145354944536) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1548465) (lf 725162012774154252) (lf 1548465) (lf 1548465)) (node (lf 14832804045) (lf 74774576201736) (lf 14832804045) (lf 14832804045)) (node (lf 3391797) (lf 4563812378) (lf 3391797) (lf 3391797)))) (node (node (node (lf 5033287691) (lf 3277173) (lf 7248314418) (lf 5033287691)) (node (lf 7315234829) (lf 7822239229252087496734) (lf 7315234829) (lf 7315234829)) (node (lf 990906280989769868) (lf 108856349040666) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68727597867061) (lf 666610817961197582) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 927837190414786698) (lf 6715389541134645952528) (lf 13556940874) (lf 927837190414786698)) (node (lf 93694038668630720082395158) (lf 9298077842039919706156) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 46734814781461) (lf 17248632906) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153060609606779068) (lf 82473304375316) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 47830836371463) (lf 7895963151853741735960) (lf 47830836371463) (lf 47830836371463)) (node (lf 12685107357) (lf 9150512904345811009594) (lf 12685107357) (lf 12685107357)) (node (lf 14564384921) (lf 945830694041632776) (lf 14564384921) (lf 14564384921)) (node (lf 3293463) (lf 747680004871340054) (lf 3293463) (lf 3293463))) (node (node (lf 990895282853224588) (lf 7379409283991684235292) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1459212463857246212) (lf 725160913396727822) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 8523603999) (lf 666609718449569804) (lf 8523603999) (lf 8523603999)) (node (lf 3178821) (lf 945864778902454298) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 945866977925742618) (lf 90119)) (node (lf 34636696838159) (lf 8855148809891132719132) (lf 34636696838159) (lf 34636696838159)) (node (lf 5839069255) (lf 88520215707662) (lf 5839069255) (lf 5839069255)) (node (lf 14967070879) (lf 7748308127873434304524) (lf 14967070879) (lf 14967070879))) (node (node (lf 13624254603) (lf 3277175) (lf 13288128562) (lf 13624254603)) (node (lf 1433647) (lf 7600896314765679738910) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 115454224113690) (lf 43435743043599) (lf 43435743043599)) (node (lf 1675405039931916340) (lf 7305586271203111387150) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 44531361898509) (lf 9371720687753653223440) (lf 14093811794) (lf 44531361898509)) (node (lf 105015642742935) (lf 9298276000423524368428) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762089264516544363790356) (lf 1157562556744679498) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 14093889002893308837950) (lf 81368424071188) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 10256777044239291973655) (lf 6420241640352802766872) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12684992669) (lf 8043744288718243676218) (lf 12684992669) (lf 12684992669)) (node (lf 14564270233) (lf 747672309497905160) (lf 14564270233) (lf 14564270233)) (node (lf 3473689) (lf 91269531746326) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10000375941) (lf 3457357) (lf 909818389160411174) (lf 10000375941)) (node (lf 1319071) (lf 6863008536317934354460) (lf 1319071) (lf 1319071)) (node (lf 44535120437257) (lf 88520216444942) (lf 44535120437257) (lf 44535120437257)) (node (lf 106390194915959185433296928) (lf 7305658327697637818380) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 81000834017453136196747268) (lf 3391869) (lf 137447141638194) (lf 81000834017453136196747268)) (node (lf 7583703085) (lf 9150566932148176764958) (lf 7583703085) (lf 7583703085)) (node (lf 13893165199) (lf 891803996489564198) (lf 13893165199) (lf 13893165199)) (node (lf 140204310192311) (lf 91268994875406) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7674638256168252850312) (lf 9371783738148436525072) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639541) (lf 9297996781644673400884) (lf 8120639541) (lf 8120639541)) (node (lf 47834326425623) (lf 5239505895649074839560) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162371) (lf 9076545763175022510100) (lf 3162371) (lf 3162371))) (node (node (lf 963870386419851410) (lf 6862999526919656341528) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819325103) (lf 9372026965513663807564) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439179) (lf 891787497708224520) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211559) (lf 1125982378402545686) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40133852209159) (lf 3424599) (lf 891803993469665318) (lf 40133852209159)) (node (lf 3154436103) (lf 9371927859933582409756) (lf 3154436103) (lf 3154436103)) (node (lf 1486237360290619402) (lf 945844442366623764) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 974919) (lf 945832893065232396) (lf 974919) (lf 974919))) (node (node (lf 7527046280383705464964) (lf 7822104113566684741648) (lf 1126015363751493700) (lf 7527046280383705464964)) (node (lf 168229171789875) (lf 7600896320263237877800) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027432137) (lf 115459526115378) (lf 14027432137) (lf 14027432137)) (node (lf 140754200232120) (lf 1107963581578117134) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 10182981046451145187332) (lf 7822122132363240767512) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 4228341811) (lf 9298239976024551850036) (lf 4228341811) (lf 4228341811)) (node (lf 122609976631447) (lf 639585918440816648) (lf 122609976631447) (lf 122609976631447)) (node (lf 3547567) (lf 1125981278890917908) (lf 3547567) (lf 3547567))) (node (node (lf 7969714099905612644488) (lf 7600896311467144855576) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1056829) (lf 88519813398536) (lf 1056829) (lf 1056829)) (node (lf 6241869853) (lf 111059801817096) (lf 6241869853) (lf 6241869853)) (node (lf 3506477) (lf 82471157596182) (lf 3506477) (lf 3506477)))) (node (node (node (lf 756688309946753156) (lf 3244397) (lf 135251071254566) (lf 756688309946753156)) (node (lf 12416524425) (lf 7379481342685233922078) (lf 12416524425) (lf 12416524425)) (node (lf 59929625469003) (lf 10805755926) (lf 59929625469003) (lf 59929625469003)) (node (lf 17047617742) (lf 1107962482066817036) (lf 17047617742) (lf 17047617742))) (node (node (lf 96216999387275) (lf 6715326490739862650896) (lf 945864781184254022) (lf 96216999387275)) (node (lf 65424767508531) (lf 9150395803058917769260) (lf 65424767508531) (lf 65424767508531)) (node (lf 119861130461395) (lf 137449758998596) (lf 119861130461395) (lf 119861130461395)) (node (lf 139654822838458) (lf 9530343438) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 7822230218758660702340) (lf 9150296712871999160344) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094124077) (lf 7527172404258653405242) (lf 4094124077) (lf 4094124077)) (node (lf 8120901719) (lf 9076464691784659927048) (lf 8120901719) (lf 8120901719)) (node (lf 3457297) (lf 81371645968404) (lf 3457297) (lf 3457297))) (node (node (lf 85835946946058649289785356) (lf 9298086838244058185752) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2105529) (lf 747686058225090572) (lf 2105529) (lf 2105529)) (node (lf 16980353181) (lf 7453124193896525578252) (lf 16980353181) (lf 16980353181)) (node (lf 3424567) (lf 7248166938) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 14093533210) (lf 1204363)) (node (lf 86441664369572614550765582) (lf 6420223628153316507676) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5302181895) (lf 88520215904270) (lf 5302181895) (lf 5302181895)) (node (lf 17114587343) (lf 747674506507796492) (lf 17114587343) (lf 17114587343))) (node (node (lf 24740152582155) (lf 3424633) (lf 13556596786) (lf 24740152582155)) (node (lf 11142112670088899641358) (lf 8855274911780210950174) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12322848423588720623630) (lf 1318938) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 69827109511255) (lf 9224047654872394416142) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 44533509398537) (lf 9150395787665754980368) (lf 1108000964973789266) (lf 44533509398537)) (node (lf 855785096552431766) (lf 7527172397661583638574) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311307530389) (lf 115455969345569) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114783967) (lf 81371108425748) (lf 17114783967) (lf 17114783967))) (node (node (lf 87421443301523) (lf 6715398552731947221016) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564735) (lf 9150566947541339553850) (lf 1564735) (lf 1564735)) (node (lf 51133398278171) (lf 747672312182259720) (lf 51133398278171) (lf 51133398278171)) (node (lf 3195163) (lf 909809593067388950) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1543577607) (lf 3539279) (lf 1107976775717503014) (lf 1543577607)) (node (lf 12148121769) (lf 8043618171436002656284) (lf 12148121769) (lf 12148121769)) (node (lf 114912455614601) (lf 1157562552718147598) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105567) (lf 747674511742386188) (lf 2105567) (lf 2105567))) (node (node (lf 95118293049483) (lf 3506557) (lf 945864778902454340) (lf 95118293049483)) (node (lf 11879702697) (lf 6641611585233067819048) (lf 11879702697) (lf 11879702697)) (node (lf 5436465225) (lf 11140382753) (lf 5436465225) (lf 5436465225)) (node (lf 1144050661371592886) (lf 9224119712466432475150) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 14161207443) (lf 9150566924451595370512) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 7822338320538517733428) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038939215151174) (lf 630578717978099720) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227907) (lf 945837291111596052) (lf 3227907) (lf 3227907))) (node (node (lf 48929945346069) (lf 7896017195049270280216) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819292319) (lf 9298113889528636407886) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356819) (lf 74774039003144) (lf 138003676356819) (lf 138003676356819)) (node (lf 3424553) (lf 9224263832052555104278) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40133852274697) (lf 3539291) (lf 111061815083046) (lf 40133852274697)) (node (lf 11678318759) (lf 6715371534432717832222) (lf 11678318759) (lf 11678318759)) (node (lf 120410416439435) (lf 1125988427461771284) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930637) (lf 1107962482066489356) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171471) (lf 6715317483540607893520) (lf 16778215492) (lf 1171471)) (node (lf 64325524299827) (lf 7822320299542938452008) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027399313) (lf 8657928242) (lf 14027399313) (lf 14027399313)) (node (lf 68727731871803) (lf 108861181181966) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 99516071190675) (lf 6346391613663047041048) (lf 99516071190675) (lf 99516071190675)) (node (lf 8254873651) (lf 8855274924974350483510) (lf 8254873651) (lf 8254873651)) (node (lf 135804653068487) (lf 78074452492296) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195149) (lf 7748542319452104507412) (lf 3195149) (lf 3195149))) (node (node (lf 32437673631771) (lf 8855274908481676066840) (lf 32437673631771) (lf 32437673631771)) (node (lf 96718788214909369626001440) (lf 17248092168) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369933) (lf 945830695786921992) (lf 8389369933) (lf 8389369933)) (node (lf 3162419) (lf 891803990382395418) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1138699) (lf 3375473) (lf 1107976775718043686) (lf 1138699)) (node (lf 163830319906826) (lf 7822230222052832739358) (lf 163830319906826) (lf 163830319906826)) (node (lf 100344827939109294114947140) (lf 88520753315862) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17047339182) (lf 6124985643284297842702) (lf 17047339182) (lf 17047339182))) (node (node (lf 113811198713999) (lf 7600770206279531741200) (lf 135253218738246) (lf 113811198713999)) (node (lf 65425170161715) (lf 7527109346167288709164) (lf 65425170161715) (lf 65425170161715)) (node (lf 119861130453138) (lf 13288128545) (lf 119861130453138) (lf 119861130453138)) (node (lf 68727732019261) (lf 78073111085070) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 17044108140551) (lf 6641584554839210524696) (lf 17044108140551) (lf 17044108140551)) (node (lf 4094074909) (lf 9298059835337991585850) (lf 4094074909) (lf 4094074909)) (node (lf 5973385241) (lf 7453160220494521352200) (lf 5973385241) (lf 5973385241)) (node (lf 3277077) (lf 891795194289274902) (lf 3277077) (lf 3277077))) (node (node (lf 103914386137229) (lf 9150548914451132366872) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734412161093) (lf 909815644810723340) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604059) (lf 6124985642184786214924) (lf 8523604059) (lf 8523604059)) (node (lf 3375425) (lf 115454224400410) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1409359877) (lf 3539273) (lf 950298) (lf 1409359877)) (node (lf 999903581619609750) (lf 7527046286976412385308) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 117661570236615) (lf 891790796242821134) (lf 117661570236615) (lf 117661570236615)) (node (lf 778321) (lf 945832893064888332) (lf 778321) (lf 778321))) (node (node (lf 42333143965709) (lf 3539321) (lf 115455969345586) (lf 42333143965709)) (node (lf 11745419407) (lf 7527172388865490616350) (lf 11745419407) (lf 11745419407)) (node (lf 14027448519) (lf 10805477402) (lf 14027448519) (lf 14027448519)) (node (lf 66528440148023) (lf 891790796242763790) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 79724190736521) (lf 7379535378184181071888) (lf 16778215532) (lf 79724190736521)) (node (lf 1107989974220062870) (lf 8043681231726390607918) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 990910679573217428) (lf 16510099574) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1056895) (lf 747678905359712276) (lf 1056895) (lf 1056895))) (node (node (lf 118208171548823) (lf 7600842268271616311320) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341883) (lf 9298239979323086733370) (lf 8523341883) (lf 8523341883)) (node (lf 67626341195803) (lf 891787497708077064) (lf 67626341195803) (lf 67626341195803)) (node (lf 3326235) (lf 82471157121046) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2617368583) (lf 3277139) (lf 11140628518) (lf 2617368583)) (node (lf 1482925) (lf 9371783744745506291740) (lf 1482925) (lf 1482925)) (node (lf 114362699792520) (lf 747686058761961492) (lf 114362699792520) (lf 114362699792520)) (node (lf 2105565) (lf 891789696731332620) (lf 2105565) (lf 2105565))) (node (node (lf 112709673787525) (lf 3506559) (lf 1107994367903711300) (lf 112709673787525)) (node (lf 11879686289) (lf 7600869298665473605672) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 91270270517286) (lf 5436448785) (lf 5436448785)) (node (lf 66528440393785) (lf 945833992576712718) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 29139004497941) (lf 5829873772398985314328) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622837) (lf 7822347327737772490804) (lf 16711622837) (lf 16711622837)) (node (lf 119311441748167) (lf 76974940848136) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293443) (lf 1125981278890770452) (lf 3293443) (lf 3293443))) (node (node (lf 84628054252200188107194376) (lf 7822239225953552613400) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114325151) (lf 9298276037806919712880) (lf 17114325151) (lf 17114325151)) (node (lf 1126021967399051474) (lf 7453376393276635529224) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3195179) (lf 909809595886157846) (lf 3195179) (lf 3195179)))) (node (node (node (lf 110510650499205) (lf 3408225) (lf 9224281855247157641254) (lf 110510650499205)) (node (lf 10920724719606218145800) (lf 7822176178857304195102) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 119860459298954) (lf 141297310908438) (lf 119860459298954) (lf 119860459298954)) (node (lf 1639378441600868428) (lf 9076689873965052117004) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 43432789811215) (lf 7822122127965194256400) (lf 137447141703748) (lf 43432789811215)) (node (lf 93091568025198314593337364) (lf 9298059825442386935848) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 50033618231379) (lf 111055641018401) (lf 50033618231379) (lf 50033618231379)) (node (lf 1702429936633724986) (lf 7748542316153569624078) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 99516339658901) (lf 6862900447727854010392) (lf 99516339658901) (lf 99516339658901)) (node (lf 12752224443) (lf 9150503894947532996662) (lf 12752224443) (lf 12752224443)) (node (lf 8191327264458147414166) (lf 5534689829625983565832) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326221) (lf 9224281845351552991252) (lf 3326221) (lf 3326221))) (node (node (lf 50031738740763) (lf 9298059816646293913624) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564833) (lf 1157503178955145228) (lf 1564833) (lf 1564833)) (node (lf 14832853197) (lf 9127755784) (lf 14832853197) (lf 14832853197)) (node (lf 3309875) (lf 91266713174042) (lf 3309875) (lf 3309875)))) (node (node (node (lf 5033271307) (lf 3506545) (lf 111055641018418) (lf 5033271307)) (node (lf 3288702989) (lf 6863008537417445982238) (lf 3288702989) (lf 3288702989)) (node (lf 114912724082829) (lf 4563673114) (lf 114912724082829) (lf 114912724082829)) (node (lf 16174948529) (lf 7453151216593801478158) (lf 16174948529) (lf 16174948529))) (node (node (lf 113811198828687) (lf 8855148803294062952464) (lf 115462277578826) (lf 113811198828687)) (node (lf 34638307581975) (lf 8855274919476792344620) (lf 34638307581975) (lf 34638307581975)) (node (lf 51132995625029) (lf 108862456627270) (lf 51132995625029) (lf 51132995625029)) (node (lf 114852675792889672121417788) (lf 675621311321653268) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 47830433718279) (lf 7527028270378879615000) (lf 47830433718279) (lf 47830433718279)) (node (lf 8389107741) (lf 9150503897146556252218) (lf 8389107741) (lf 8389107741)) (node (lf 14564384981) (lf 74771354304520) (lf 14564384981) (lf 14564384981)) (node (lf 3211543) (lf 82470620053526) (lf 3211543) (lf 3211543))) (node (node (lf 846764701413179532) (lf 6346391615862070296604) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1459212463857270853) (lf 141296640294924) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376054815) (lf 7748299120674179547148) (lf 6376054815) (lf 6376054815)) (node (lf 3506497) (lf 135247849619482) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 4630683653) (lf 3260747) (lf 137447141638170) (lf 4630683653)) (node (lf 270367) (lf 6862972507520915324956) (lf 270367) (lf 270367)) (node (lf 1646665) (lf 909815644944941070) (lf 1646665) (lf 1646665)) (node (lf 761889) (lf 1107962482066145292) (lf 761889) (lf 761889))) (node (node (lf 42334217805837) (lf 3277179) (lf 16509747250) (lf 42334217805837)) (node (lf 3288719377) (lf 8043681222930297585694) (lf 3288719377) (lf 3288719377)) (node (lf 14966972619) (lf 91270270042150) (lf 14966972619) (lf 14966972619)) (node (lf 13798732086666477617206) (lf 78072573542414) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 97316510998665) (lf 8043618164838932889616) (lf 135247850012780) (lf 97316510998665)) (node (lf 3825655833) (lf 7822257255745224917044) (lf 3825655833) (lf 3825655833)) (node (lf 48934106587159) (lf 7785512993) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105599) (lf 7748380189865518874644) (lf 2105599) (lf 2105599))) (node (node (lf 819742003801809042) (lf 9150368770466037219352) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228243487) (lf 9150539933640156676168) (lf 4228243487) (lf 4228243487)) (node (lf 67626072629275) (lf 74774038855688) (lf 67626072629275) (lf 67626072629275)) (node (lf 3473693) (lf 10066886678) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3424597) (lf 1125991174495567910) (lf 4765048839)) (node (lf 30239724216359) (lf 9298113862040845713436) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 88520618704916) (lf 1663051) (lf 1663051)) (node (lf 1777825) (lf 76973598982156) (lf 1777825) (lf 1777825))) (node (node (lf 112711552835717) (lf 6346364587667236257808) (lf 1126010965704917060) (lf 112711552835717)) (node (lf 16174686353) (lf 7822239234749645635624) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 108856349179937) (lf 14027448525) (lf 14027448525)) (node (lf 140754200477912) (lf 891790796243107854) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 46732801155093) (lf 6862891440528599253016) (lf 46732801155093) (lf 46732801155093)) (node (lf 9150418326558640242840) (lf 8855392017465150701620) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 119311441649815) (lf 5534662808028219293704) (lf 119311441649815) (lf 119311441649815)) (node (lf 3416479) (lf 9932668948) (lf 3416479) (lf 3416479))) (node (node (lf 101715094446217) (lf 9297978751853001097240) (lf 101715094446217) (lf 101715094446217)) (node (lf 516129) (lf 725160912994074632) (lf 516129) (lf 516129)) (node (lf 1810525) (lf 891787500795248648) (lf 1810525) (lf 1810525)) (node (lf 3326251) (lf 10067214358) (lf 3326251) (lf 3326251)))) (node (node (node (lf 92919001391241) (lf 3514795) (lf 9076743931454231822374) (lf 92919001391241)) (node (lf 12416524455) (lf 7379472335485979164702) (lf 12416524455) (lf 12416524455)) (node (lf 59928820162635) (lf 891801246972297238) (lf 59928820162635) (lf 59928820162635)) (node (lf 17114734799) (lf 9396125708) (lf 17114734799) (lf 17114734799))) (node (node (lf 81605370651179753903570950) (lf 9371648630159615164432) (lf 909835983628353606) (lf 81605370651179753903570950)) (node (lf 12685058197) (lf 9150548923247225389096) (lf 12685058197) (lf 12685058197)) (node (lf 185823505596499) (lf 2105412) (lf 185823505596499) (lf 185823505596499)) (node (lf 139654890217690) (lf 115458251046926) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 117110136348821) (lf 7822131139562495524888) (lf 117110136348821) (lf 117110136348821)) (node (lf 16778756283) (lf 9150539923744552026166) (lf 16778756283) (lf 16778756283)) (node (lf 9076798001593970114710) (lf 666607516205088776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326223) (lf 9932996628) (lf 3326223) (lf 3326223))) (node (node (lf 10404369013426501148682) (lf 7822347312344609701912) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1548449) (lf 1157507577001721868) (lf 1548449) (lf 1548449)) (node (lf 16980353237) (lf 1107960283043561480) (lf 16980353237) (lf 16980353237)) (node (lf 3424565) (lf 108856349179930) (lf 3424565) (lf 3424565)))) (node (node (node (lf 221195) (lf 3309941) (lf 7785185330) (lf 221195)) (node (lf 11068532865974057410572) (lf 9150404802561591132190) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 990906280989769868) (lf 108862456250394) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 66528305913909) (lf 9076464695083194810382) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 927837191354318991) (lf 6862963493724590800912) (lf 135253487173706) (lf 927837191354318991)) (node (lf 93696104730989123407757334) (lf 9371864818334892130348) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135158293) (lf 111061479817290) (lf 64327135158293) (lf 64327135158293)) (node (lf 140754468700348) (lf 675621315750838292) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 47832447049751) (lf 8043537104443686584344) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091067) (lf 9298086856935755857978) (lf 16980091067) (lf 16980091067)) (node (lf 14564368585) (lf 9127018504) (lf 14564368585) (lf 14564368585)) (node (lf 3326231) (lf 747680006079299606) (lf 3326231) (lf 3326231))) (node (node (lf 1302559) (lf 7526983236581629083676) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 675618011645919246) (lf 1630279) (lf 1630279)) (node (lf 105785658223678075989245982) (lf 9076464693983683182604) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195205) (lf 13288128538) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 141837671120900) (lf 3211591) (lf 13556596762) (lf 141837671120900)) (node (lf 52228882882575) (lf 9297870667660967264284) (lf 52228882882575) (lf 52228882882575)) (node (lf 4899528711) (lf 141296773840910) (lf 4899528711) (lf 4899528711)) (node (lf 14967038159) (lf 82472767504396) (lf 14967038159) (lf 14967038159))) (node (node (lf 13624270987) (lf 3309943) (lf 108858899480626) (lf 13624270987)) (node (lf 3288719375) (lf 7822257243650597011486) (lf 3288719375) (lf 3288719375)) (node (lf 52232104534031) (lf 115459526115354) (lf 52232104534031) (lf 52232104534031)) (node (lf 1675407238955171892) (lf 7453160223793056235534) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 26939175854089) (lf 7379481334988652527632) (lf 135254024044626) (lf 26939175854089)) (node (lf 135802505322663) (lf 9372080991117006307372) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632852) (lf 14093533217) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114816759) (lf 909808493555564564) (lf 17114816759) (lf 17114816759))) (node (node (lf 10256777044238889312262) (lf 7379472332187444281368) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16980091053) (lf 8855401027962940342330) (lf 16980091053) (lf 16980091053)) (node (lf 16711884953) (lf 7305658325498614562824) (lf 16711884953) (lf 16711884953)) (node (lf 3490073) (lf 9224119716864478986262) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1155205) (lf 3490125) (lf 945847186716246054) (lf 1155205)) (node (lf 1319069) (lf 7600896313666168111132) (lf 1319069) (lf 1319069)) (node (lf 48933166948361) (lf 1107974028549603342) (lf 48933166948361) (lf 48933166948361)) (node (lf 1827037) (lf 7748380185467472363532) (lf 1827037) (lf 1827037))) (node (node (lf 86321394720907) (lf 3416479) (lf 137447141703730) (lf 86321394720907)) (node (lf 7583703081) (lf 9298140884738121613342) (lf 7583703081) (lf 7583703081)) (node (lf 8191291231262545068174) (lf 909818389160312865) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139654621749462) (lf 747675610717143054) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 7674638256168252833928) (lf 7600959357463881646096) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639513) (lf 7822320306140008218676) (lf 8120639513) (lf 8120639513)) (node (lf 65426781003799) (lf 5460866824533992112136) (lf 65426781003799) (lf 65426781003799)) (node (lf 3187075) (lf 9224119715764967358484) (lf 3187075) (lf 3187075))) (node (node (lf 1253401) (lf 7379508360984463310872) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 9372062994310682837068) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139091) (lf 909801896486141960) (lf 138003542139091) (lf 138003542139091)) (node (lf 3260711) (lf 7453376400973216923670) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13745036271621) (lf 3539287) (lf 9076689888258703278118) (lf 13745036271621)) (node (lf 3691307015) (lf 6346436652957855711262) (lf 3691307015) (lf 3691307015)) (node (lf 120410416455883) (lf 10805739540) (lf 120410416455883) (lf 120410416455883)) (node (lf 974887) (lf 9395798028) (lf 974887) (lf 974887))) (node (node (lf 7527046286980976582794) (lf 5829873768000938803216) (lf 884804) (lf 7527046286980976582794)) (node (lf 168229171806259) (lf 8855274917277769089064) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948557) (lf 409633) (lf 16174948557) (lf 16174948557)) (node (lf 2056315) (lf 1125977980356034574) (lf 2056315) (lf 2056315))) (node (node (lf 10182981059645284720644) (lf 7895909108658213191704) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4228341787) (lf 9298276004821570879540) (lf 4228341787) (lf 4228341787)) (node (lf 135804116164807) (lf 7305550239107557474312) (lf 135804116164807) (lf 135804116164807)) (node (lf 3383707) (lf 7453376399873705295892) (lf 3383707) (lf 3383707))) (node (node (lf 7969822190145161576596) (lf 7822257240352062128152) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 466993) (lf 891801246032773128) (lf 466993) (lf 466993)) (node (lf 6241820749) (lf 909801899304763400) (lf 6241820749) (lf 6241820749)) (node (lf 3359023) (lf 1125982378402938902) (lf 3359023) (lf 3359023)))) (node (node (node (lf 900803498022609028) (lf 3309933) (lf 137450094542886) (lf 900803498022609028)) (node (lf 828759099802173576) (lf 6862999530218191224862) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 59928551710733) (lf 17248206870) (lf 59928551710733) (lf 59928551710733)) (node (lf 17047617710) (lf 1125976880844734476) (lf 17047617710) (lf 17047617710))) (node (node (lf 113809185431691) (lf 6862900443329807499280) (lf 9224317901636362715206) (lf 113809185431691)) (node (lf 31339772698647) (lf 9297969755648862617644) (lf 31339772698647) (lf 31339772698647)) (node (lf 981902380739747986) (lf 141304022384708) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2072701) (lf 9530408974) (lf 2072701) (lf 2072701))) (node (node (lf 7822230220957683957892) (lf 9297870665461944008728) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094124061) (lf 7600959380553625829434) (lf 4094124061) (lf 4094124061)) (node (lf 5973401625) (lf 675614714251886600) (lf 5973401625) (lf 5973401625)) (node (lf 3490065) (lf 1107966880113393684) (lf 3490065) (lf 3490065))) (node (node (lf 85837127537679366701088780) (lf 9371873814539030609944) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1450145) (lf 88520081686540) (lf 1450145) (lf 1450145)) (node (lf 1826911) (lf 7748272099076415275020) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 7785037850) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 9799024772) (lf 3424585) (lf 115455969345562) (lf 9799024772)) (node (lf 122606218043535) (lf 7379454319987958022172) (lf 122606218043535) (lf 122606218043535)) (node (lf 5839052807) (lf 141296774037518) (lf 5839052807) (lf 5839052807)) (node (lf 14966972575) (lf 76969169600524) (lf 14966972575) (lf 14966972575))) (node (node (lf 24740152582149) (lf 3449251) (lf 111057922768946) (lf 24740152582149)) (node (lf 11879702695) (lf 9150422816960100646942) (lf 11879702695) (lf 11879702695)) (node (lf 12322848423588720590862) (lf 1056794) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 69827109511223) (lf 747675606019424270) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 82209907429036952849072140) (lf 9297969740255699828752) (lf 1126015363751706706) (lf 82209907429036952849072140)) (node (lf 1107989974287311014) (lf 7600959373956556062766) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 121510330785941) (lf 115456506216481) (lf 121510330785941) (lf 121510330785941)) (node (lf 17114783935) (lf 81371645296660) (lf 17114783935) (lf 17114783935))) (node (node (lf 100615582834835) (lf 6862972505321892069400) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228341815) (lf 9298140900131284402234) (lf 4228341815) (lf 4228341815)) (node (lf 67626206978075) (lf 9076545756577952743432) (lf 67626206978075) (lf 67626206978075)) (node (lf 3244315) (lf 945838390623223830) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2617319431) (lf 3162451) (lf 891803990382641190) (lf 2617319431)) (node (lf 1417385) (lf 8855274910680699322396) (lf 1417385) (lf 1417385)) (node (lf 119310502125705) (lf 725162013311025172) (lf 119310502125705) (lf 119310502125705)) (node (lf 1826977) (lf 9076545758776975998988) (lf 1826977) (lf 1826977))) (node (node (lf 112710479093899) (lf 3539325) (lf 13288128580) (lf 112710479093899)) (node (lf 11879702673) (lf 9150368779262130241576) (lf 11879702673) (lf 11879702673)) (node (lf 7583965263) (lf 11141390374) (lf 7583965263) (lf 7583965263)) (node (lf 139654554370230) (lf 78069889384462) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 115458788458643) (lf 9150666003643397701648) (lf 115458788458643) (lf 115458788458643)) (node (lf 16711622839) (lf 9150503893848021368884) (lf 16711622839) (lf 16711622839)) (node (lf 103366625961301253300994070) (lf 630578719186059272) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3252619) (lf 9932521492) (lf 3252619) (lf 3252619))) (node (node (lf 48932092846103) (lf 6863008534118911098904) (lf 48932092846103) (lf 48932092846103)) (node (lf 17114325175) (lf 9298276019115222040654) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356811) (lf 74774575874056) (lf 138003676356811) (lf 138003676356811)) (node (lf 3506473) (lf 7748542320551616135190) (lf 3506473) (lf 3506473)))) (node (node (node (lf 79791760605869319544422404) (lf 3318163) (lf 909818391442309158) (lf 79791760605869319544422404)) (node (lf 12215189671) (lf 6862945487022662680606) (lf 12215189671) (lf 12215189671)) (node (lf 119860593524939) (lf 88520752578582) (lf 119860593524939) (lf 119860593524939)) (node (lf 68727060930605) (lf 1125976880844406796) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 17043571204103) (lf 6862891436130552741904) (lf 7785513028) (lf 17043571204103)) (node (lf 64324987412501) (lf 7896107275837910876200) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948497) (lf 137449758998578) (lf 16174948497) (lf 16174948497)) (node (lf 69827243499579) (lf 891790798793261070) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 117108257235091) (lf 6420178589958019465240) (lf 117108257235091) (lf 117108257235091)) (node (lf 67623924949019) (lf 9150422830154240180278) (lf 67623924949019) (lf 67623924949019)) (node (lf 122609976533143) (lf 639585921125171208) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244301) (lf 111060607123476) (lf 3244301) (lf 3244301))) (node (node (lf 50029859676187) (lf 7600959361861928157208) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564861) (lf 88519813726216) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 945830696323792904) (lf 6241755165) (lf 6241755165)) (node (lf 3195187) (lf 909818389160312858) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1006739467) (lf 3441009) (lf 1125991174495961126) (lf 1006739467)) (node (lf 163831125213194) (lf 8855247890182446678046) (lf 163831125213194) (lf 163831125213194)) (node (lf 100344237589254090412032012) (lf 91270269943834) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1974385) (lf 666610813532012558) (lf 1974385) (lf 1974385))) (node (node (lf 96217938911371) (lf 7822131135164449013776) (lf 137452242026566) (lf 96217938911371)) (node (lf 30239992635415) (lf 7600896322462261133356) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 13288874054) (lf 1744981) (lf 1744981)) (node (lf 68727329366077) (lf 1107963581578510350) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 30238650343447) (lf 6715371531134182948888) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107765) (lf 7600977394952135344186) (lf 8389107765) (lf 8389107765)) (node (lf 8120901705) (lf 82472499068936) (lf 8120901705) (lf 8120901705)) (node (lf 3293461) (lf 909809593067192342) (lf 3293461) (lf 3293461))) (node (node (lf 121506572181645) (lf 9371909843336049639448) (lf 121506572181645) (lf 121506572181645)) (node (lf 42336097181701) (lf 10805673996) (lf 42336097181701) (lf 42336097181701)) (node (lf 6376087583) (lf 666609714020384780) (lf 6376087583) (lf 6376087583)) (node (lf 3408193) (lf 557082) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 4630585349) (lf 3162443) (lf 16509747226) (lf 4630585349)) (node (lf 999903581619609742) (lf 7822194192156302082076) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 13826064583) (lf 891801246435426318) (lf 13826064583) (lf 13826064583)) (node (lf 778273) (lf 9395453964) (lf 778273) (lf 778273))) (node (node (lf 42334217707533) (lf 3187075) (lf 115456506216498) (lf 42334217707533)) (node (lf 855780697969049742) (lf 7600959365160463040542) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439695047) (lf 141303753916442) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523800631) (lf 909805195020681230) (lf 8523800631) (lf 8523800631))) (node (node (lf 114908697059469) (lf 7527109330774125920272) (lf 16509747316) (lf 114908697059469)) (node (lf 1515577) (lf 9150485876150976970798) (lf 1515577) (lf 1515577)) (node (lf 120960776315028) (lf 17248993398) (lf 120960776315028) (lf 120960776315028)) (node (lf 1056893) (lf 747678906567671828) (lf 1056893) (lf 1056893))) (node (node (lf 118209782161559) (lf 7822203197156533583896) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228309039) (lf 9372026955618059157562) (lf 4228309039) (lf 4228309039)) (node (lf 67626072694859) (lf 909801896485994504) (lf 67626072694859) (lf 67626072694859)) (node (lf 3375389) (lf 891795194289618966) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764852231) (lf 3293523) (lf 91266713419814) (lf 4764852231)) (node (lf 1482885) (lf 7822338307344378200092) (lf 1482885) (lf 1482885)) (node (lf 118760746303624) (lf 1157516373631746068) (lf 118760746303624) (lf 118760746303624)) (node (lf 1810593) (lf 945832893065084940) (lf 1810593) (lf 1810593))) (node (node (lf 95118293082253) (lf 3539327) (lf 1126008766681628740) (lf 95118293082253)) (node (lf 16174686381) (lf 7896017203845363302440) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 91270270582822) (lf 7583965257) (lf 7583965257)) (node (lf 113643749955258445950812216) (lf 9529868302) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 46731190542357) (lf 6198808653873847435288) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416524441) (lf 8855364995867386429492) (lf 12416524441) (lf 12416524441)) (node (lf 135804250415315) (lf 630578721870413832) (lf 135804250415315) (lf 135804250415315)) (node (lf 3318163) (lf 891794094777991188) (lf 3318163) (lf 3318163))) (node (node (lf 84122774184073) (lf 7896026202248525037592) (lf 84122774184073) (lf 84122774184073)) (node (lf 9371806279240076607646) (lf 9372063014101892137072) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1126021967399051466) (lf 7748524298456525225992) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3244331) (lf 115458787917846) (lf 3244331) (lf 3244331)))) (node (node (node (lf 92919001325701) (lf 3440993) (lf 115459861659686) (lf 92919001325701)) (node (lf 10920724719606218145800) (lf 9150341752166807830558) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 119860593516682) (lf 82467935756310) (lf 119860593516682) (lf 119860593516682)) (node (lf 1639378441600868396) (lf 111060070252556) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 43433863553039) (lf 7895909104260166680592) (lf 1126035154961088580) (lf 43433863553039)) (node (lf 11363716799950764785684) (lf 9150512894450206359592) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1522266157846528083) (lf 111061479538756) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204713140443) (lf 111060204470286) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 117108525703317) (lf 7379409281792660979736) (lf 117108525703317) (lf 117108525703317)) (node (lf 137451705696443) (lf 8855364996966898057270) (lf 137451705696443) (lf 137451705696443)) (node (lf 9076798002144061571222) (lf 666607513386516488) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211535) (lf 115458653700116) (lf 3211535) (lf 3211535))) (node (node (lf 10404224882845128286218) (lf 9371846792941266337816) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 2105535) (lf 725160913262510092) (lf 2105535) (lf 2105535)) (node (lf 16980353243) (lf 135249057988616) (lf 16980353243) (lf 16980353243)) (node (lf 3326259) (lf 1107976775717404698) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1812062219) (lf 3539313) (lf 115454224400434) (lf 1812062219)) (node (lf 7315267629) (lf 7379517371482252951582) (lf 7315267629) (lf 7315267629)) (node (lf 121509793849485) (lf 10805084186) (lf 121509793849485) (lf 121509793849485)) (node (lf 140753663295664) (lf 7748299121773691174926) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 783713206245908618) (lf 9150296708473952649232) (lf 945866980207509578) (lf 783713206245908618)) (node (lf 65425170161687) (lf 9150422824656682041388) (lf 65425170161687) (lf 65425170161687)) (node (lf 64327672045651) (lf 945866977925742625) (lf 64327672045651) (lf 64327672045651)) (node (lf 114852675792886373586534460) (lf 675621312529612820) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 47832447000599) (lf 7600815246673852039192) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107381) (lf 9298077849736501100602) (lf 12685107381) (lf 12685107381)) (node (lf 14564384969) (lf 891787497707880456) (lf 14564384969) (lf 14564384969)) (node (lf 3227927) (lf 82471156924438) (lf 3227927) (lf 3227927))) (node (node (lf 990879889489035404) (lf 6420178592157042720796) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1459208065542299652) (lf 88520082227212) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8523604047) (lf 81373255860236) (lf 8523604047) (lf 8523604047)) (node (lf 3522881) (lf 137447141310490) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 9463472261) (lf 3293515) (lf 1126035154961088538) (lf 9463472261)) (node (lf 270365) (lf 7822203199355556839452) (lf 270365) (lf 270365)) (node (lf 44535120453701) (lf 945844441963970574) (lf 44535120453701) (lf 44535120453701)) (node (lf 729169) (lf 1125976880844062732) (lf 729169) (lf 729169))) (node (node (lf 80999653353768227677749252) (lf 3309947) (lf 16778215474) (lf 80999653353768227677749252)) (node (lf 7583703087) (lf 9150485867354883948574) (lf 7583703087) (lf 7583703087)) (node (lf 13893197967) (lf 91264028819489) (lf 13893197967) (lf 13893197967)) (node (lf 140204444672215) (lf 78073110413326) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 114908697043081) (lf 8855274904083629555728) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639543) (lf 7896044232040197341236) (lf 8120639543) (lf 8120639543)) (node (lf 65427317907539) (lf 8657993836) (lf 65427317907539) (lf 65427317907539)) (node (lf 2105597) (lf 91269397528596) (lf 2105597) (lf 2105597))) (node (node (lf 963857191877664914) (lf 9297942723055982067736) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8523341871) (lf 9150548940839411433544) (lf 8523341871) (lf 8523341871)) (node (lf 104576584825608357357961290) (lf 74774575726600) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3490077) (lf 82470620397590) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3473749) (lf 7748524314949199642662) (lf 1122313)) (node (lf 3154452519) (lf 8855419025868775440412) (lf 3154452519) (lf 3154452519)) (node (lf 50033081294923) (lf 141297176838164) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105553) (lf 1107962482066341900) (lf 2105553) (lf 2105553))) (node (node (lf 112711552966797) (lf 6420151563962208682000) (lf 14093533252) (lf 112711552966797)) (node (lf 32439284441139) (lf 8043600163634562908200) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448521) (lf 108862456250418) (lf 14027448521) (lf 14027448521)) (node (lf 140754200477880) (lf 945833992576860174) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 29139004465157) (lf 7379400274593406222360) (lf 29139004465157) (lf 29139004465157)) (node (lf 1531963) (lf 9298113875234985246772) (lf 1531963) (lf 1531963)) (node (lf 135804250415255) (lf 639585915622244360) (lf 135804250415255) (lf 135804250415255)) (node (lf 3449251) (lf 81371108769812) (lf 3449251) (lf 3449251))) (node (node (lf 119307280490633) (lf 9371765728147973521432) (lf 119307280490633) (lf 119307280490633)) (node (lf 1056831) (lf 725162012505718792) (lf 1056831) (lf 1056831)) (node (lf 6241869909) (lf 9076689871766028861448) (lf 6241869909) (lf 6241869909)) (node (lf 3391789) (lf 10067279894) (lf 3391789) (lf 3391789)))) (node (node (node (lf 110511187435657) (lf 3539297) (lf 9224317884044176670758) (lf 110511187435657)) (node (lf 11342766217) (lf 7527046288075924013086) (lf 11342766217) (lf 11342766217)) (node (lf 51132458688581) (lf 909809593067249686) (lf 51132458688581) (lf 51132458688581)) (node (lf 17114734767) (lf 9396191244) (lf 17114734767) (lf 17114734767))) (node (node (lf 81605370723237347941498886) (lf 6346391609265000529936) (lf 909835984165224518) (lf 81605370723237347941498886)) (node (lf 103366442524820) (lf 7527082324569524437036) (lf 103366442524820) (lf 103366442524820)) (node (lf 120410953392339) (lf 10805411908) (lf 120410953392339) (lf 120410953392339)) (node (lf 139654890217658) (lf 945833994321805326) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 6641530511650192507012) (lf 7895918115857467949080) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16778772667) (lf 9298113876334496874550) (lf 16778772667) (lf 16778772667)) (node (lf 1777753) (lf 7453151213295266594824) (lf 1777753) (lf 1777753)) (node (lf 3375377) (lf 9933062164) (lf 3375377) (lf 3375377))) (node (node (lf 1286173) (lf 7896134288639582126104) (lf 1286173) (lf 1286173)) (node (lf 2105533) (lf 76968028749836) (lf 2105533) (lf 2105533)) (node (lf 14832803997) (lf 639588114645499916) (lf 14832803997) (lf 14832803997)) (node (lf 3473717) (lf 111055640870938) (lf 3473717) (lf 3473717)))) (node (node (node (lf 5033385995) (lf 3342709) (lf 135247849619506) (lf 5033385995)) (node (lf 11879686285) (lf 9297978755151535980574) (lf 11879686285) (lf 11879686285)) (node (lf 120960239378572) (lf 108860308766746) (lf 120960239378572) (lf 120960239378572)) (node (lf 68727329169461) (lf 675618011176157198) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 927837191354310794) (lf 8855211853688846254096) (lf 137452510462026) (lf 927837191354310794)) (node (lf 101717107859607) (lf 9150539918246993887276) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327672045637) (lf 111058459639841) (lf 64327672045637) (lf 64327672045637)) (node (lf 2089087) (lf 9076473705580984451092) (lf 2089087) (lf 2089087))) (node (node (lf 47832446984199) (lf 9150341748868272947224) (lf 47832446984199) (lf 47832446984199)) (node (lf 12685058221) (lf 8855392020763685584954) (lf 12685058221) (lf 12685058221)) (node (lf 16711885013) (lf 74774038659080) (lf 16711885013) (lf 16711885013)) (node (lf 3375385) (lf 7305658333195195957270) (lf 3375385) (lf 3375385))) (node (node (lf 17044242358287) (lf 7600770212876601507868) (lf 17044242358287) (lf 17044242358287)) (node (lf 47834058006599) (lf 725162012908371982) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070935) (lf 9224038646573628030988) (lf 14967070935) (lf 14967070935)) (node (lf 3227973) (lf 108858899480602) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p31173 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21423c8631087546361418238a2d7134c0975163899619da0a6c013002e05347234a9d92ce19ec4b242e786962f9a0a6c1ff02d6012c0238049020e088c0668015002e004c01f801105ce458c08081df001a030c0608223019a45ac54e83d5029a252c4ab83d7079e466409784d3045a25441b6919712ba172c0f5879b0e7e20f4284867f231a259a8ccc1df234505360e1916f233205342c2836d14d130ee114916f0c760faa54ec1df153a0d9c8cc894b12ae30ec8d1c22d234313140b4919b8afa10ea8ccc229038645bc0a6814f0b0a161c5348a99153e0c942e5867d231307ac16c879b0fbb223c3ee516b819a08948c48210a2c70c5c1e883d9233e0d54527836722d6252c198832b12a2458c4a9518f8162003a8c4d18b03a6466a61dca9d05660a0461d51838afa08b48ca80caa2d70d9c18b8333066e0cb45258a4d22c70afc1c78f15a2c60b4254ed19f22fa0de48c442e785ce077c0ff816b0096011c0248101019a005400b803f002245ac06580c1010a2a741e883d9233e0d54527918f1e2a097411c833312952a760ef81010182021406581ff02d6033454e9191230646840e9919b233146861e9816b232207fc8c5894b12aa0e8c1d2919d84a2099a8c1d191233e460c0e9919992ae258426285d508f1464611481c2a307467c8c883db07ba0f7c0e1894d12aa255c1be84c512ce19dc79f864f12c52a760ef81ff02d603348b9919d03a6460c8cd919902b245bc2bd84e90c5218c42c285b31539466e1ea80cd04260ec431486050c1e45bc4cd80d713c1460e8cf919b2305467e1128210a33b05ac8b982dd03fe03348be918b230605ac8cdc23122e546660b08957232f15f48cac4c50875462e1ea80cd04260e9c1d886290c1e45bc4e280d7131d45f61aa917d042246264aa81c9150145ae17381ff02d6012c0238049019a005401f828122d646241e883e306aa08445278f1504ba252c52885850389293e527833712a946268b5827f050207fc0b580470092033400a8017007e08bc8c4918b03863ca44a5834b074e25c278ac34b1e2930ee1a58c3918760faa8c9c79f079a1d0c3fa519186aa45f410881c312a945f6112822912a930de61a8c3707d545ae14082e703be07fc0b5804b008e01240668017007e00448b5919105b6057c19b832d049e45f28c8c16b03be08d48b9518f87a20f8c16d821102be44fc19b85db14a2131423c518d8bc21bf256ac98103922b528c5d18904220fac4a5863b22dd462611282291295461e3858666a30b07748bc826ea2fb0d2c810516ba2d645f41e883e305b608440af8337149d45ae1aa916b07a245cc116918394a207244a5518187460d528bfc0151e7145f68b9822d12e20724561517382be45cc89f517b94ca07244a75155a2aa1dd28bcc79122ef21ac3dc517584e609b28b9c58122dd44be897826ea2e3176c28b41c9845216140e4516f845207228b6c7750e561ed4138516b844a0e9c10851698022003a8b3c4db22cb110c666c81b1065226e00181dd0da61e4c431c84f113d210e44187588f4f04ac00747578e0e1aba399c7070cc91c1638a85f70e091c9e38a87048c371c6c33983cd10e221cc3f94619800607743c88733103a11121a0c83305f3220c44d42e783fe011c02481070212000c00082890f4e0bbc17c82e7078a0d041ba826b0f661ed43dc87270e561ccc43187570eea1e44070818303ba120420485f10a32186430d46579166210a30cc6190cae10fc3398489197721b4414c8b31051186e20d908685cf0be40ff8049008e0a243d382f505ce0bbc0838223002a004c001861b03d61e6439e87ef079a1c5c38d8ccd04da195c5f8c7b30ee7225c431461b802e173c2e8907b0c33000c13685c58f661c9c431865a85f3012402381ff05121e9c17a82e705de041c111801500260dc417c81eb0f321cf43f783cd002e32ea17cc1ff008e000402482890f4e0be417382f50ee6060c1b880130446041c08486130c32186c2e285cb0b9e17441e687ed0fde1fcc3a3873d0e82210c3df887104fa1924339852d0caa136c4318897105d1dce1b880150026088c08382730512077c08481010022000c00087730eea1ddc393872b0e5e218c3da88190eb20384324827103a645940f587990f3a1cf43a087ef0f860f3413e87170e36195422c80cb17e14596309861b0b9e0f3489987f709121d1441651638fb61f7439e873f0fde1e6c1e6861b03d51e9e000824903021e9c3bcc86b0ef144de89b84448e5b1cb40035161810211148978270a2bf01e414482708f7b44d43c7473b8e761ef239bc7bb0e6b001c39b8734a2bb11148978806a2b707fc0ee80e10f1a456644c8756a2af00a40075155913220c240dc88310351fee3fd88970f99454e893882ea2a301c40f0801901491dae44b876aa29f01c40f081daa29b0b148a284da906f213c41b514b90d620d28a4c129001d451e26e82c7228b20dc42787d4a28722643e7514183c200640a4513f8052059a89ec63b0c6a00a428b513b82a2003a3a5c8970e9544e643587d2a26f001c40d913591061cb2899c081088544c689483f6a25f1eec896c84f103d44ae2308442a253205c893c8970ff54496041811501f5448e0f080a4a243020c007480780fa09c23dbc899100d12de44187b6854f12dc1538672a23f18fc31d84130861) (ReplayFast.packedGroup 6 0x5419889510656254c38c83b7149e0f641aa43b7871e2a821cac3e307b20c5c0b58015002e00fc001800106660cdc196833b13e629445268a4b14ae16140e2815714aa19f42b5836506d60d8c52381d708de1e34529872b0b8e1dd4294818286cb1c6416c87db0e7a1fbc44583cd05ee1ada108c14d03fe012c0238049020e04241118015002e004c01f8a69042224d44a58957044e0e541e783d307ae0edc1b281f90bbe178c2f2895d12b2259c116894d06e60f121b2c3b7072a0f5c1e983cf03fe011c01f8013002e00541118109020e0124025814d14d2084449a822712ae252c0ae895d045a25342848959078a0dcc1b289670bca07ea1e2d1b522c6258a1b2c1010a12004401f8017008e012c00a82230212041c02481ff029a29a4108893512960e541db822d018a02140f7815d12ba25642e3894d02d6000c00083c506ca0dcc4aa81d712ce0ea41d2878d12d245ec39580d70eea256c0c185f30a0a258430086d90b6d14260ff8047007e005c00a82230212041c024804b029a29a41088011126a0e541e783b702a2089c8be446f844e178c05f81fa876f0e541e781ff008e00fc0098017002a088c08481070092012c0a68a69042224d41138951076e07e42de85d90bbe178c2f2896108de25721dbc03f0026005c00a82230212041c0248047009607fc0a68a690422255c0b5839512a246ec8bd80d712b612fc1eb83d3079e24d4113810100220edc4a6836b0cee258c8d991a903f6177c2f1895d236a25621dbc395079e07fc023803f0026005c00a82230212041c024804b029a29a41088935044e46f44ae83b703f616f42ec85e30bca2584237c95912ce208c38b867f23821b3437988a911561cfc3a0883d104a14242cc846e876f07fc0238211007e005c00a82230212041c024804b029a29a48de895d12ae05ac1ca91bb22f6035c4ad84bf07ae24d41138003000207bc05f89590b8e208c8e0833f238625a41db871505c206043ba872b0f1a07642f6850512be15dc30386428a0b158426a86250a0a471642a883b914e20ea8e1c4bf07ae0e341d7860d12a6190c55085830e3225928e0c38d000600044aa81d707460ea43c6895312d21cac18c87150eea0f340c187f50ac217cc42dc74310b618928ddc3a523762552411c5c7072a0e34108803f0026005c00a82230212041c0248047009607fc0a68a6902d6000c00083c506c625540eb83a307520e943c6895312d245ec39580d70eea060c2b085f30d32189442988550e8e1cf445888230e0611bc8dfc59d0c3146f61ca83cf03fe011c01f8017002a088c08481070092012c0a68a69042224d411380110bbe054c0fd80ad001d46ee1c683ab0766254c4b487c38e2a2a821cac1ff008e00fc0098017002a088c08481070092012c0a68a69042224d4113894b072a0e043e181f90bc61794116895912ce25348dbc373236d1f0e0ff8047007e004c00b8015044604240838049009605345348211126a0e541c0822712960334008815102ba2574116894d0f820fac15d89630f8646d44ac917d8bc645f40fd51b58b8e19448da517d815e003a7a0c629094d1f0e01f8047009605ac024894b126a0e04116894d06ca45f23e0c71f0e421c8c4b3896512c617241b986790ad6193c285827d107a223c3e04395807e004c00b8015044604240838049008e012c0ff814d14d208444ab894b126a25441ca87c323760d841c28389129a259c8db91b912b2178c28b895d0cfe3d028ddc22703f20fac2f185e5056625644b3894d06de46da3e1c1ff008e00fc0098017002a088c08481070092012c0a68a69042225444ab89350f860d841c28389129a259c8db8959098a10ec8dcc55f0aee160c2be895f12ca2574192867d0b9214a28dbc5cd0ca646d613e84730f8a209e42e88268f87088c083804703fe053401f8013002e00540848049009629a41088951072a24d41138957129605ac080801107d60acc15d82ad129a258c8bd836b0e36035c4ad91b3235207ec2de85df0bc617944ae895912ce19fc329827d0dee1f0c43988aaa353089c0f791a8a3671c6c1b580030002179c306860712d2257c1cf91b303021dd4395878d04d2075a8d9c3190d3246c61e68727235f1fb48d6c8b3116146a625f89510c86157c2bb85830afa257c4b2816512ba0c94006812b0cfa14a406285bf12c2111c2d94395802a000c00087130e3a1c7c390896912ce25941b7867b064a0b643ed873d0fde0f341ca839b03ae06043c6918b91321dd254dc7130e3a1c7c390896912ce25941cf8a9986de0c9454ac67b2355084601f8017002a088c08481070092011c02581ff029a29a40b580cd044a084410983ad07620ed48c5838d0c1e2a6454d871515422a54118896b01ae25da8d3c68f0d3227b2550c36306320afc1e691a905a12a7e45387da9537268406b89e69533263406b89b2952b262c06b89a894d305ac0668229038645bc2af86290c6218ec2c085850b0e15ec1098a5115362a6454f89fb0e320554534867d064a469c29485c70b922a54550838907d607ec1c680bf14ba0dac8d5c2d9079a46a63ed88a70fdd14a638c850b10761cf442a888b0c4a14a435b51a785660ab452e917b06d60b643ed873d0fde0a2c1e646c38b061b0a8d2c4db23470774419878f91061e3a8d0d1a10185466606580c1098a)) (q (ReplayFast.packedGroup 6 0x27048bd8249072a18c48dc8967071207e21cac951153612fc113888d12be0e5436289650e321fa21cac88d12be25444a986c512ca1c641db8955072a2a5e1bd85bd844e07e2124c9511536089c1248965064a16f42af86290c6215dc2be91b912be25744b3867d071207ec29491a914a7171c23789588b7b089c4a88a9b0492259438c84bf111a257c2de87e98fd20e5432147e9864a1c642f386010c1a25844b4868d073e294c534895506c70d8c36787e894d3089c1bd83a307d5294e1cf83250e320acc4a6893786d646c2446c4bf152d16f64a88227153609244b28719064a12fc4af8565111a257433e8529042216f452a8960911b25944a9895f0d2a12fc11385df0c861834284c6ad1fe90bd6113816b0446070c8b781c902aa055c0a5855f0c5218c42c3857b05ea034c102888d055a29a450789370a120c641928b52941f0eac5294509926e283c2848719173e05f45a94a6986f60e9461d4509954214241b18b530cfa46aa507cb4902fa2da249bcb1902fa2ca2446c22314ca2c445898b09162e19f419287190a5208442e38b15161a1416223835389d216ca17ac1df14d10796109814d0096011c02481070446005400981e5062e0bd41a9897314a2283c199833b040a2acc6f58ad286a70c5c19883370672269c4ab893f1c2a274a17ac1e507c20f4418b8213029a011c02481070446033400a801305ea0d4c4a5893701a6081406a896b12ee2924282836d12da0ca44464a498e2a198c4c14353862e0334199832d06760d4c1f083d1111928361ec83d106a90d4e111835301a608145568a0d1bd62aba1a9c9f31496295c5268a4906da1c641cb850485eb0794109814d008e041c00a801306a60bd270ac2051bd70db438c85049363035c06a894e85eb0cdc195833107c20f4418b8223019a097478082970512263449d898b05de0bd41b68f1486a7079419b832b06620f841e88213029a011c08080cd002600fc008815f02d200348cb80c31c1e26c40f3c25d052d0796109814d02d6012c02380490212088c00a8013007e07941a9897314a2283c8b782070abe16042c38acd15a6172c38c81e686a70794109814d02d6011c0248101002a005c009803f002207244a580d301aa25ac4bb83531e0931e61d283ea86a705ac0e4894b06a63842587c2ab05050d4e0b581c906a612fc1d5896f02fa25ec2bb8a97882610e21a9ca97001a0d4c0604a9782d6072425f8161001e02141a980cb0bb611e21a9c2ab06a529563008642938327044ca49d78bfe190a4e8c72322c519de39186769383035c06a917a92c7111c25344338e4209262c186c483cb2704109814d0096011c08382230202005400b801300220794006824912ae034c4c88b0f001a258c219877587660e941d58a5488670ab41a9424983ca00340a68101002a004c008877504922a5c6f542498eea0b2421983d303ca00344e08213029a011c0248101002600fc008812b152e383c70a8249130e26c64c682ef04a238324cac95b01a626523bac14d002a005c3ba8f048f4b1fbc1e64775829a005c0098e11002227040f28101001a00fc8d044338026005c0a6801102020794006896305660d4e63c8e1118ee27420f2c9c1042605340258047020e088c00a801303ca0e341e783d70866255c069899107660e941d583528867053400a801708663c12395c0010a4a1042219c9b103ca27040a68101002e004c01f801113ae10cc708424980020b8416187cf0e561dd43d281870302149c0698e1d04920c1c7064433897e05842be83d707aa10cc11680cb0bb6128432149d7938200444d881e5029a005c009803f1c2205842be83d707aa040411680cb098a176c32184330a22273e2a0841a936327040a68015002e00448c949878526099a174c17d136507964e08213029a012c02381070446033400a8017002600448c18957127e034c102820701aa26444e79193130e0ab41b881e50f2e1e643a3873d11621fbc14b824b0cc626c44eb87150e4e0ba41e6519382be3c128c1c9c1042605340238101002a005c009803f0022464c782816b020205848c18be117c60b741f58e0f055a096c706830d05de26364a980d31319464e0af8c31186637ac8cc82b313a30a041f549c1829a05ac00b8013007e004411481c322de16044e8800d1381274608089d0a287111c23e4b0f9c222a5e11680c094cb2a5c06b80d514c92a5e54b80d3161d27461178962938308c40b3496381823842109c16b019a258c10947e98e0617ce8d783cc842717cc112816b008e0124066914307621fa44b580d7042625da4c3c22d130d1fa68a183b1075a00fc1e9919c8427183c1094353927e275c4e089b10e2a0d9c0f287970f321d1c39e87e90fde0f3417183530d8e1b3c36589d113aa175c37d4a5594aa275a8bec2250425450e0b580cd233d2e761778f2493e31c5438c89f096a30d341634b278e8a217a52ac715148d294e125830c948f26c44d383b7138117ce0b580cd007e17cc4b1c3d1233d223612782969047450c3ba473f8e7e22320f3c1e70db318943cc88a710a917ce112816b22de18a41094509973a2c9c5a88719154108462df82108a0b464c0f243c5914e1efa1cac5bd0bb2177c4b0895d042317a4282414d844604240838049008e012c0ff814d042203340b583d1233e0e544a5833912ca) (ReplayFast.packedGroup 6 0x2fc11c41e7897e0f9411385df0afa190c2f9860d0c0e25f44c1897b02fa25bc197832912fe25b4346836312e20f648c041c5819a07141f083d103cd071619581c3136226344ca81c501a605f44c889990aee22320e2c1c313622654195898d06720cc41f283d9062e088c4ab895112ca1c640e2895d0ad619f41b2836b129a07e42bb895f14a614a20fcc4bf111a17cc4af821112c107164d88995097e0cac4c6833907ca089c2ef857d0c862234306895f12d21ab434c8ff48387088c1998337065a0cec0e1820701aa07145598ab915a61c641db8a0d1585071619d832d066e0ccc1f28317044e05ac2c281c502ae07e425f85f30492223455b8add15b22b6c38c856b0cfa16fc284424982fa2afc5588abd158216fc2b5867d0a5107e656b8ab515761c641db8a0d1589070e19d832d066e0ccc5258a4d14ae1c641db8a0d149d05760f2821302d6012c0238049020e04241118101002a005c01f80110492070c4a5897301a6081410380d512d625dc17a81f90e261c7c3908ad512fe057439e897882bb057461f41f98702089c524872f12f20dcc31486310aee25ec0be821112de25f41d581f907d60aac113835303f6113422380c485eb05ac4b682f50e261c7c3908ad5153225fa17ac96d12e6089c0b58a4905ea25e41b9855f0aee160c4bd897f02fa0c9433e896f0a520eac2e4898107120fac147830c86e725e425f85f3111a25f4108897a85eb25cc2be8973097e089c2ef86430c0e25ec0be896f07560bd41f582ab04710bd61c282388387089c0b58223038645bc0e4815502ae052c2af86290c62161c2bd8a5115662b345698acf01aa19f438c832504222b2c2948ad10b8e1414564424983ca084c02580470092041c0848223019a005400b803f05ea09244ab80d3040a264411882ad044e269c3ba837307d61c4c38f872113aa2a644e943738eea0ab41bd838913aa1c5c52382e984960a5a124c011007e004c00b80150212041c02480470096084c0f282f5044e05340b5824907020dcc17486290c6218ec2bb85830afa0e3415687e8871b034c0b58223138226644ce89970e3208443ed899a85d30354103820504460e3417487130e3e1c843628705111a278c4f289dd0e7b15ac39e47058e0a1c8438e86ad0e8e26dc4f791a7192d1d1e390871d02fa26fc4dd868d1fe91b160ae8c3285d30ab41c0822707d60ecc1d283ab0d8a27c4174888d13ce27144d989e30d1e1cbc4ee856b0fde27842ec85ff0c8613144c289d885d30e0411382ad07d60ecc1d283ab0d8a27c417484bf0be61cbc3a389b713da27bc4e489e913d615ac8d387ee8e8f05f44da821113710e3610380d302d6088c4e0888d13321cbc4cb8561071a1c4c38f8721133e267439ec6790b92142631291c50a150e3625f85f31336084438c86c513390dce1c0822704461f04156870512a60dcc31d85770b060fac4af896507661a5428443738e0a254c1b9895b111a1cf44af43738e0a254c1c687130e3a1c7c390896912ce25942fb839b063e1a3c39388b10e8e1fb41e683730f850e363828953055a0e0411383eb071a0ecc1d2896912aa17dc4c586c512ca1a3c397895d0ad6261c3f789610bb2275a3f7c7150b7e1b3c31287ef0e05262e1c08227055a0fac1d989690e0a254c4af86990d8a14224c3c5f70e2a13144ac89858b8e24de31287270fdf46b442947c1844627043e086290c6215dc2c1857d12be25944ae8719042225843edc1f9001e11341a941f98702089c0a881f88f8312fc446895f072a259438c872f12ba08444b085f30f821f0e116894c8e5f0e04113872e8e7b0e544b286950e7a1c743568c968e7b22344af839512ca1c6425f8381044e17cc4b0821112ba1cbe2ef815d03f117ce11387da849300fc00b80150212041c02480470096084c0f282f5029a088c1248205040e03542f987c30abe18ec2bb85830afa1cbc38282ad044e1cf44db89ed13d20c6438c867d076e0d944e4836118f11cf6156822702fa26ec39e87e9930e0faa174c9df0e0a0ba23e1c2ad126e1f0c25f8395111a1c1411387e9136e27b438c83b713920dec1d283eb0e3a1ab44f7868f192d1fa60be89bb0e7a1fa438e89bf0d5a1a3464b47e9844e0fac1d983a5137e26bc346836313721f6e2ec8a548e7b0c9438c836107120f344de87ef0cf61cf43ed82d88f870ab4113870513660c643e1839513c61c641db89c506f60fac38f87e913c91f0e1d983a513ce1f0c4e2493793522234397c9ad02fa1c144d145f381a605ac11189c1131612fc2f9855f0c6215dc2c1857d133226744cb8719064a19f410885291336171c4c9844708f117ce25f80d3040e08141118395133a1c64192888d133205f44c6872f0be61c7c4cf87e986de2a522f9c2270be6190a397c5d90bbe266c10889968be70c9438c86010c1a266c4d0868d06c6263c53482b3126e26121b1c3250e320d8a124c011007e005c00a8109020e0124023804b0426079417a814d044625441248285055a46ec38289530be610cc4b245f383ca089c1098047020e088c00a800300021c6419283b70be62554070837b0eb20fac397871f0eee259c0c1836f0cf615941b24705855a092c13345f3864a1c6411383b712aa0dec1f5871d0e3e25a44b3839b0d1e0dbc2f98704872b1c84362424992a2089c0b582230202))) (q (q (ReplayFast.packedGroup 6 0x1a7444287b8916700ac08180130e5a1d3c05148658102219244cc34b0fa5225e142824c911f13e426c47a188ca0e743d047c98dce19bc32a4725851a1f243924883803a0fea43dc27b08ce196a1b8c371205121ae00e882389b211768a983fa86e31914830886b196232b404089811fa6166442f914710660bb4172878f096e206c0ee81db04de09c4222913306e209dc2fc80d908ba25f4416848e828719fc162413b8002050c09d82c31046061a43cc467088121ce334866f0cb121ae32290410a321a6c20d8481205202047e988658b320d2c22282c70fae2082430c5890902111242fc59909b921760128166909f1424429484b8baa16d22d0c21d0b41012e10f804a8d8b0db4362456d8656283a09bc56d026d10de01084368fe30dbc3f847a38b8e1e8a3fcc7171209084e38c82128d771c6435d46b98e321ae20f4c21f03d107ae10f81ea8e071c5438146b78e321ada378c7170de1044e1118112821f088c08741b5844206d20d8c221036106ce11081b28de71c5c37946f58e2e1bd2338c71b0ce11f2e3fc87ca9027217442547eb90ba204a39cc7eb0e711f5e3f587d68f2b1fac3ca477d8fd61df23b8c7eb0ee11d563f587548f27213c3c9477b909e1dea3b7c84f0edd1d4e4278752905721cc415482590e620923e4c8730f9121164478844907b223c41e480f911e203a3f2c88f0fc92126459884890b321ac43d479190d61e423b6c86b0ed9215e44188648e9f220c3a7474991321d2242ac89710f1192e430864a8c4b217c312485390b21892428c8570c491fd642a86248fe7214c31245fd90a217f21e6c7f507991c963f983cc800f1c9400347398e72001a394c729000d082610e820884170874105411184460442106c21d0419254e305895292bf089c4af49638c02258a361c7210d8525961158964929708ac4a548a58452229237bc36f0ded2236111888c8213089c0844107844a041a093c22b024d04861158120824b08ac09241238456048a0fbc22703ed07d611381f483f7089c0fd4219844a086210ac22504290a9e38d82a6839708a40e541c78452071a37ec71f0df91b0639086c08d7f1c8435f46bd8e421af210bc225042d1c4638e87108df71c7c37d46f98e3e1be246ec22911b911be1c2846e8f5b223c3d6498186963f4a3e9c2c70fa609ba4bfc66f090219a23fbc3cd0c4a2c9c3fb47ed8fda0f324bec3cd0ff21fda4bdc2c704e21f4e8bb87d292f3129420d497781060454062475980ee1d624bac86d0f8f22cc3e3486385c20b1a3a3c6a906161d1a40fc863103d14ae614852b18011cc639880068ebb1fac3ae497394fa035448949718e3e1c742d886dc910b21ac442489d90d622724b7c6350c5a16da4b6c4dd00fe07124b5c08122b90d0636a834109b9205636786cd102925a638f836316ee1b245b8492795da23f6509809511f91e2653289268eb307fc01980e1000e44d43ac4529885614a43c44965856a048a21bc1bd02c910d621a8639086d258e25e896292bf007c01081f692af13142ea86428ce71c6c33949538452065410c494b899a048a482c3750de905a63cc877e82c705a4005816291bb065c19688a488fb189c315847c8f470fb425984728f43087425580d90ecb18943b2820c8b43082c2d087a10f4522c61ee83db099202e409346f78e2e172433f86f68f7b001c3de81d6914f021422848a58af6071a40ac71f0e3a0f7c1eb835517361b7c40845298ff2205209bc1370b9614a2448c8750ecf21743b3488d855212ec08748818a92067a3cfc8ad10ba1e7a438c871148a28d40ea8a0890e321c454981cf17212046408835106963342408cc9b069a31ca389c3630e262042438c1d3039a2aa2426c34f228d21061a8826e906b1c8c38e866490231c741f483df17ea0a0c40888dd013a2412408c095012e286a401c021001d1fc633d832505b11f9e42b87e68a53088429447ef8d120c423c1c88f0f051fa63f883cc8f7f1efc45387608fcf17343124745844206d40898783111e1d8a3a1c74310810bf644a82fd0e8a1f9a3f1c8b30fc51f6e449878790ba1e1a3e1c087001d1f060cb916e842719ec109472f8e5e33723d8c625021e1d0442c47658f32214a3a0c7410ec91e863a2884c8f3322cc3d04529836a14a40f54775913222023b4c4d9228a0b0a39ec1b702520682397c72f17991c4e391871f0e3a1c4c39e8bb88e8f1554353473d8ca22c1a389c7230e3a1c4a397c42319e51c4e326865316051b663a2876886c71c7438f8ba90e462e9436c836315f91b6611a86d88e0b1c7439186668db31c8438e8ba70e3e2ea4599867b1a251b1610f91888a531e6445387808a131d04438450591220e9e4398810871b007c00743738046003a1b5c63f0c6a11fa1b2c7450f610d8e3278d10862f005c1fb42f5810a003a124c64d1a21084e1b786f68423222c103c8a711490816427880283f31d143c441e780f611020f2c4dd038b001c41a886b0e61070e2a4841a82bb165c26d414d8e3a183432141098bb207ea083c3a7042d012e36c81ea80931c7433340478096011c02481070212088c00a8017007e00440a6821303ca057418b83e5038607144a5897301a6081410380d512d625dc52484bf03ce25e41b9855f0c6215dc2c1897b12fe05f4108896f12fa0ca44b6867d0a52171c4ba844708f6) (ReplayFast.packedGroup 6 0x13e47914ab188c213e44f0cab10ffe206c220848113c2106a1b8c007224e2a62105c20b06e12b162bd85529587108c6be4ac18982105a243c02f090d2afe40d8442957b129420b841b0cd219b42bb89d109961c2421d82bb057a155c0118065032a03f255dc2bb13a10a1e32282871576082c8714abb850e2ae632389e8956f00743d088828eeb162426d4287850a0a1c554824d04b6082c76e86b5894a1ad2145c02722410a1e1428081050e0a2c554824d04a2096c12e825f05c2082c85f8d091a16341c6e58461220a1a7422084810d6b105c4e886688d3b005c2308819102e1dd48938773062e2a6420e8425082e106424a85190cee199c37f870b0d3a0fac33c86b506c2186c32a4ab5803a2ace2808a9895630fd420e841913c314644f04aaf84f6028a556c4d91557107428c84189553191c1b89056936f26dc410486390c60942550c34b12f5279e4f38fd29537005c016872c953311841fd4a558a1e143452a49058e5a277c40d8904952b1fec1624a7d858e032e89c8730818f032c00480c694af13ac274853513d529564f586430a8213b2529c6e50dba0df437e4a5186960b1a527c3830df9293619786c0949744e4524c2f3058d291e24084950826111421d85890afa1392522cfef13a70d2c83c4315882e274c20c4313862a0f441894861882a21842764a358b1213ac50dc4ef141f1e841fd4a0d803a1ce24f8c12b0a1e13aa4f7c7bb040a44b44f6c3f7120b241422049eb8b4e16b432149e98c8a41024f3c34b20512796323903493c7449c1fb49e189b220cc417881b224e110448283f493bf1e841fb49dd805a005439849d9888a275e66684da93ab136401581c493a712842ab49c580563a0a4e0c4fd09b126862cc89a0937f10741fa49bd87ee028c4ddc755100926e620d8419090210748988440936f1cec13649b5a29613624bac9750519266e8c5818a9057123c41588529267162426e48898d261a12442c4611109221e010806a910b0fdc4c387fe8f43449c00346c380321cd235fc28904d91ace12f81b700d51a6e12f82388d0700ac39c466183520054016858b830e147e3bc87308a3700ac39a44f78e6a1f5416144f38e7220842204487802a1ce2241c32b06211196284867285db0b3c161420b8c8a082c842864519e202047fe85990696260c34d851b0a4e147c163886512f61f543c9912d03ba1e8422142e58992049213cc58702c9082e4cb80810d86221413b8279041626f44da8481082e27443348665050a0a5437f899b106620bc41c82e5096e2154170869304e2093c12f8d9b2136331c6658eb71fc600ac2cc87392266005432983b70d050b96040883110661dd425b869d04e21c6484d8cc71d6e3f8c35986b50906121c2cc8347226611943fb420b910a09e413b86c3132e02042698689130613cc17086930d2e0bcc17682e504a2093c1428293052a097412f86bf09ee20d420d8417137e153c4e88217191a322c6478e9b1afa0fac3f6802b0f32162c4dc8483090e186c1058aaa8b17020440e882122961cec39c84dd04e200542c882bf1e16082c16e8a7089ef12543318661024a2edc49982230976186a279c98304f209dc4cb80811916405464789b71376105c4e886690cca0a1414a86ff12f63a6c1a289b90906121c279869d0d661ad42c544f3910e222441b87d709b20b0c27984f705961fda4dbc81d136e44e48a586ff058e137419f85890dc9162e3fb858b08ca44ca4dbc819103a1dd489c914b136e1a72442c6c3010222141708251050a09b43dd883710be136480a84f91fdd26fe20d84170aee27442ab87090cc922163618997010222144de89b50902105c4e88669050a09b43dd8837133526f640e914b133526d622285991fc5221636189970102260c80a89b5082e27443348885050a09b43dd87b9106e44e44dbc4d90cfa0b0a4dac081090226dc2208987102e1f4441987730586136433f865a932f0a3c12d824c8d871a2428c869b0a4e1a4420d84810d863e444328f72925b21543e646c3932e09ec13985190836129424a8481083202044da89bd1fc61664222896b103a0a143c88251049a077417f825b04be3adc36181250cee034c333892d0db624824dec08110ca0b1c4de9014936b106c2408419010226d47f18599088a20748a589be936b02041a58e171376009c40e89b5227235f4161825f059208e24dec7d50f9a44b442a8445088213543298680932f146420d8481132e020413787bb225a11142cc87d31fc5265e28c841b0902106404089bd13823f8c4198599132d270620d8419137a3f8c2cc89bf89b6426c27c9078937b02041a589bb104226d439d8d7d04da097c44b49bb890226e622089b788c23fba4dac41d102e449c18b8fee9367005439a431788c20c5a4d8c103014526be26082bb0ced220e23084fb110525fe220897f0cb126b61708250935314644d3c4810835268e2cc84170832120428c89a1888a333442f499f88c226762cc885f199a44ca4cdc85f1fc5266614a8088932f206c2224995805a1cd24c9c7530f7526461a58ffc931f0a54126498d883a0fda4c5c4a5082d261e04084b71036215c13684410cb20a144bf498589fa0b3c3b449838102166442f834b1066451c25b82e104e226061428250920b1074240841690d713ec43548858cd2199414286ff04da)) (q (ReplayFast.packedGroup 6 0x301c14285a180fa25ec60744e5966609243168835088e18ec31a855b09da1394095851688932a2453a817712a90dae03b89de849320d4096816b12e2134c391871f0c7e18d431683e907be0f5c1ab8249001e021c0428449089a2044024821702462c3c0fd87130b4220441ef83d706ae1c8c38f836b172a2e2c3648d1a8b432bb457c8a1315e6296c2e685ed0d92073c1d085a086d720441ef83d706ae1c7c3978d1084932edc2a4812d0012092426f8455004e0daa124c97109d6111c124472f8ca2193c5bb4249a23e0924011872e849320441ef83d706ae1c8c38f8b6b16da09245b24bb7825a13b4226800f227a13a25d4c04d0e892e9e14a8b06934701fc4d14ba58046097c0354b9f9a0a11846734b9b8a3213725c8c71f0e3a1b7436f8589067e45825b8c3f7224e1eca4dbc081136e11025b4c7230e3a0fa41eb8297093e19925a9c73704e12d260ff80e096671c8c38e84990cc92ca644e87b8964f13e426b4b199556135a58bc19904292c568968442962714243ce4b118b2e1372586c081088126c603789b0916701bc4594b0980e61f4a583c25f04992c0e039826c95771a9c1884ab383ee07ec1c0816486a718c431485810af60d4a52ac5df06f607ea527c5d30b6d291e10a821702521f0a4f4c3850505279e1d8821693a7018c19b81ca932315f42ba8414930f0a144d6497f84be36aa47fc43b0c56155a442c3ab0621213e40d84409057319c63283ea86d30da437982070f491f2625b8a9a8d6711841fd844309de162427545bf8e6e09ba1a3c24f068b0a14170897a841700b44d9410591fe04140118029004e0044119820b08c202043228647068a1eec4f7820521d62acc7a4434588c20204136827b1bee34d472f8e290a02093414a83fb1bd21a0c402420b8102391c6d5827b08ce09b44bf87bb0ea62abc4f28103052a3b02082c64713a6118447f80810c8a082c13d801b04da22144c389ef0f761ecc4bf87ff13d233b46788753225a1dcc1fd8295155e110422186590ad216fc7668105055217ac42786728417274c2308081041623fc1a287c90f7644b422185890f7244e43d98773040a19141a3882b13d242145248fab025a13ac27783f507f6005c20e801d1b721acc7a4482b8f7644b42218589088212043dc9139040a27bc0e18417003a10741fa84ef09d604ac7978a491df50d1e230833f0dc61b9c1a3865a8f931914040826d04e20d1e1398277068e38e434ec34b1c2d0d1e4f38991132e0cfc2308081087a0d1c006812d02561a7420d841709c6107437186e70f9200744ef83f70ffe206c42b84410886195425785eb0ce621b4414848f00663dcc1a58f908f933c2c1a58f2e8d3b0a5424a866315b21b9411c85a704be11e409280c4868f0cfc2308081068e205c2208443090216240e1841b082e1b8c27585350bba1bf4527851707b20e2411c815f04be07221a3c295132e0cfc230843d224e1dcc1a38ad90dca1b7c11c85a70dce097c37e8655071219bc3328495024a11e4063434788c21c743318417083a0c5c1fa84ef0d3a0d2c66483471b351a766468d7d068f10b452b434593a6118404083450f761ecc4bf912d0ee609cc2208443105612042c4833f0cd21f24371434591fe02041388645068a264447f808104e20cfc136827704161a745234345868e0d147f149d3841640d432290af13a60a5452a49d3841640d447f80811fde2aec14989d304e21ee489c90790c8a42bc16382e105e63e740968549034a070c57ec60f042d2aee7f79035049a08bc4e9882a94ab129433686690386105c384870b042a274415e80fc91ff191c47f4a4b87062aec52748ff850a23fc139827b04d220ac0138233049a38a2415c20b0c8a020452589e9215e33b467890eb049a094412f82e11b72421400b8461058e1f54102912d0e6a0c5c1fd8441088600ac212842709fe17ac4154a4b81022954118824d14952b760198904949732bc6598a4b0cda19a420d84170e12132c33b853507b60f844f58643157727c416f4a5584722aec24a86891496265c128825d04be19dc5698311025a1524274919b0831292e24089e52052118452a8441025a20745258f84957719a455d841694ab11846578cb3090212542208a57102e13bc52a91271532007478f48ff8c8a0a1404088ff215e11844bf826f132326448424abd8a020fea47fc285010223fc13787b9227225fc230903504a20b84163907892ff1ecc3b987bb225a25fa47fc20b050a1a2419f8391148e1c2c4f3824d04a2097412f822f0622070c25284950cba1a7414c829d053e049447f4a478cda199c37286df092a169c430c67707b61bf234ec69d049a279a34ec70b0e3a082c0408689157a279c56e899704a2097412f834b05c20c446cd90791992331c09681c30a921a74523886095bb1c2c38e86891fa63fbc56e825104ba118422083110902070a56ecfd31fde322c646899704a2097412f82e10d3a35f255ed09b06964052554c7310f220762143c37f05560faa105c2870416020434486451552438c85f825f08c2372c00b8abd1dba2b6e0158904957b0a5455e4ad98dca1b7c2eb8a4e850f082c1438aa9049e0b8404090931542403256bcc89190e0faa56ac34b20192b4e149918695a30bc4161420b8c8e082a567c4c70ced2b362a9819e9597119c2308e329593) (ReplayFast.packedGroup 6 0x231c02f89fa813f087c1118073013d47662c081caa3af0cd41ca51d580ee1ce28e9c07d0e71474601e8738a39f0c2c64349a180fe26828e6c419097e106a8e5c00103fe06028d1d1830b36468a8e4c455097a115a8e3c08106e1254e4a9857b032a0f440e344e580e609ec23384e4a38b1cc43b691390292074c1624c65802e31928e1c821088947063e88833058a136c16491bd89de059a020c041028946ee8a591b4a37318443884bdd897a17542768bdd09d546d627d84daa367007c89051b18c8218dc23c91ab8456089c01380c2a35346ac8d44b2789f23c8c5934cb78c9232da668c00319a146be29282ef228d46ae038806f180946a65e9807717c1469e115822501f132ae3248caaa343127c07e519d8456089424d80f8a337464c1158225044e01b403c919b00fa01cc5f080270186111c07c519b80fa301260ecc1d00fe01ec6024c1d983a01dc6415199804a030a8cbc6770cd122061128229025a22028c9c08100fa320a8c6c02717dd0d6e1ee83d506b546261ba86f2a30f04d41604cdd89863372198c3310652093a022c76f040a1cd40a3804507f11e9e2e985ff0f4d460e2cd84dca2f7019403584cd12c930ce01b848518661cb24dec463137945de1f083d9065246328b1c06b00ca15dc26683ea8abb0aa425d86728ab315743148558a2bb116c22f8850a2b70c9c35b515387e2136289ec59b09b544d62be85750831273e2dc85b70c02273a897c6af0d5214ec1ca427f84fe0a041af511f89b23c8e8a983f89e2b020c14880f7075a094270ec0870936114a560c9d1158219da70ac417083615dc21d4deb893e114a691c5790d79346e18282509a2f149426c4d138a020fe40a38771100934460118d051a170cb41274d0580ca252c5d24cfb88761062679c3b50c22085a673c69b065225ba66ec2af01da048a668c4f917e93336095816099970ebc3884cc78cca32ce3368cb1856219da657c4170836255e2ff8956995b118c1fb4c9b865a0c3264bc60b13cd324e2cb89d8991f16644eb85ec99171dc40a44c898f2a2082643c29504a131e6842842320f12bc616e8af098e715440d0469b80461a6a635c05d0395319e35486af0fd315e41ca47e58fca1fa2632c42307ed315619b819c987f165c61f49578aee255a61fc4451877333426e4c339036079a0cdc3ad0336182c10c4c2d8c1e18443364c298b3a1b52611c50107f1104e20984a698332efc607c22b0452008c12f806497eb2fd41fd4c0790721362600c0790e712fd68a984da97c7182c8be4bdd8aea2f5630383ea979b1c1c35349af8cce19b44d7824c977316c422a4b0d88c22c325dbc083022a007c38280c317470e142de4b9f8cca03b43334b9b810e1152599c32f0729193e3278b32972315e43604b77825a152c2744b6986720e525b2c193038d2cf6192867b0d6d2cce1528670814318240504b0f81fa2c0e305819b075a0852050c3af0d4a1c42020c0050082028257cc5870676072a579c587038d2bc60f6802502bd2bb62a8841a932709ec557899316052b7e2c38394957716c422a800d09d517562ea85db09d529d606480c3056a0492287c63103de143c0b38161066645ba534c08508ee114a52bc03322b2462c07089a903150a1e180824e809301241434a158092295a4f5c04913d5255e02489568be701242f94643809229a21f5c0490c850d7e02483ea86bb0d741e7835e83230644452498d8f420fe231fc63f154d25de0e78a3292e320dc43e496f84be093a4b4c27b1605218e27c8822909b17ec1d087f6906b08144c6481585c214644c2481195da28540e68a5e8f4f137c2d94747822a019a326c64d0c9e2b7a38fc71f16791cbe14288628e4711142408b9b08351c8617c84b704de194c369471d86a209c231fcb8f039a290a1b1c34d12f50126024836319f518d62a484ec86c7012431f863508f21c7439186650902199c1428b9100921c841b1872f0e8e1e9c8b0859d19251e9e1a88c928e8f118466e472f973e348a1b1c0810e3a1c8c33284810cce0a145c88b0d10421cec1388d1b067e20541b14721809225ba38fc64f15c50d8e38f836317461b2c4b447138ee6205a382c01f12ed18ee2cc84da8c5b206c2f6c07f0889168639f88508a5713e41fc44e5a25e44ca024cb3300910fa622c8589089d012667987230e3a199c0248b6907d2191468b43e98e421c7431d862d0e8d0f962cd884c87bf0a1407f43d790ae1962124c08701fd01261f4883509ca11340248249004e1c145b483df045e1c8438e83e507ae003c12784e315750f7e31a83df01921e9c2de43e9906a13942c48049090209244b883df07ae14ac1ad8705050a20441f483df050618fc06681230c6a07ec38985a1192617b45f1471387d20f7c1418c6b17ba17b613d89268b4301dc019915a8a5720d412489710c7618b41f483df07ae0d6c14185a1093e12646038c19184630b45ea855b06a214ac13d8af08b431c7439186670e421c7435482e112e2204441a8285093e168460344e5809220d4240824912e21c8438e863b0c5a115400684ed09321c142ad82850d522044170872f0bd9012641a8481049225c439187210e3a139435482e110221c4c02482850e5f01e4397897b18a91cbe03c82710f6a456401980e103fe25ec639471389ca17b6390871d0d520b8441a849f0e0a)))) (q (q (q (ReplayFast.packedGroup 6 0x114a91bc461120948d601791c6856f0adc15e80c4a467005c8e3449788ae114c2ff884a85cb125c5c240c181820b940645231866615ec8b7522f8faa081439a840707f148b6113822b018148ae0ef81da909f0204427521187020dfc90883db07020dfc09280c0a45315d428b522780761cd2912cd17002e108c791484d843a2132911c6e90da5301e6038ecca443451426c521f86961f5c8e9817f058d48762c484e3134f269c2f6521b81960b1290cc42313bd485e41084010881485676884f91d95484e183829304a139f677785011cf9484606484c901810e8e1d1835e970b11d45c2448384a2120c1264ba397460312590caaf1641483e2178418a41b14d489a84e8a3930d2c1624bd588ae47245ea4c5585fe3154127520b858605dc0a35209852609441d7866ca40f18cc31c8516a40b1c1c36e4b1f84c6093a533c80507f1269658f8a6702e22692901c60522f94806740834b1cfd47fe19681c6a3f313a48fc84eca3fb08a4113815ea3f70abc09251f98ba6145a8fbc379018d47d61a58806a3e7101c39a51f18bae1be28f7cecd0c8a3ba28f6cecd23d7108c6a6484f88c22a648e387ff081a213a8f4c1ef0a2124b64968686a3cf16641a5914ca3cb1c1c35451e38b32110a8f0c8012296345a8aad155030d477e2308ab7081e21aa5b4c30b0e0e1d5c12786a90a7e2da28eec65d07f546e63838b12a34f00748cec839100a136420283f8a31310b420b51778ba6176c22a515b9dc220e442f4ee180fe1ce273dc5992369346677486471d4934462c486d89a0b0214249847508a5013e0d3804e987714e42744933890224cc22b4bdd8b622ee45ee84569867174c1f54c078c923a92589c085162611525c6c2850cd92e1623b83ea96cb16d4086497192e21a125a5c34f0b364532590ce770a023b82589c47714a52bce2bd841495bf13e4773485790ae1ffa557c4f909f639ea32ec5890cb92a9e24c8453154b32bc22b4aa38932476a544c03b0a4a474c6034a85838a136a020c0190081213638a884c9487097c68249bd80ea26f2520c07b1865264e03989928b4308842d04a3f84be3442287c0250a1d28c60398aae8b770aa42dd4a2f865645da516c129100526c600989b08e8f007c3a347ed8ae61fb2515c5d12311053e2c0814e944f15cc8ad4635825a18d2512c32d16c91fe62e887f8943b021c8ce4a07876a46e24e9c58316d1272e19d8ade92ef0cec579491d8b0a274a467c45908a522de19b81c68ce3130c09145bb8976043c44886708b7316ec31385b8911b0a3c128487786160942438c2ab052d211e2bf8394908b088419187a4853f0a7c33942e9855a0eac17447ed864e1ae237dc55108311bb61f183dd05bd1b6604284548d9f1c1c37246a1893e115a338c2a90ce1197622c84548c7f021c24f91a68b2b08ac113808b010a4634060458f8b861b342d145319876110a086c10d1919112658981e8877f0a1407b410d821a34641ee86370dfa1b8a1dcc70306931a2436043438d3e1b02101c6a10d8108063ee82d8821b18bc1ea86c70c7e1c4410086a10d3e04341a88225045218dc1ee86c70df608ac10d82270c820f9c545891d171e28b44e58b8516961c5c2e883750ace17d418e83990cee2e2c15484bb0fed0436363862f07aa1c44344863707ba1bec112821b0452163c2cd859504060d0c1df8717021a073c1a484491512159c42888450a61043638b82250452068c115821b044e27e44678a25145605bc18e83990ace14c463488470cae1bb40fc87ed0fe604340d94203844a089c1dc42018c7e18dc1ee86c70df60894113820104060ee60ea81d30d9a281a101c6c70c5e0f5438886890456089c367820307720d240e788cf097612c4517865d144d0ee61a18573064e18dc1ee86c70df60efc38b85950b1e08ac10d82270c820f9c42d88930cee1adc37587f70772073c46782a9145d0ee6115822511ce0aa454642038c6e0f7436386fb077e0d0c31783d50e221a241dc82028d9f08941138a8f039e28c21dfc225044e25da1dcc22b044e0d240e7839d119e287425d865f145d0d26115822511ce12ec2588a8d0cba2a121a1c225044e08a449e81cf12a9080e1dd83b9077e16542c782250436089c32083e70ae6216c44988750cee1adc3748671151a073c51742018d8e18bc1ea863f0e221a2431b83dd0df608ac112821b0c820f9c1148677116e0d0c545891d171e272c5c68b8b0e2e0dd41938573055212ec43886d903f225f41018201111a07840d843438456089410d834306921b3c0e68aa5154e23cc43b8aa2916f08ac10d8227045228b45218a4111b2252451f8343069221de38b83270ae60aa425d897d10e3225443b86b70dd219c2367c225044e08a44b081cd1291168638c83270ae6168435c463f8c6e0f7436386fb04560894113864107ce21c431f91dd123a1b3c15491de8d9f089c516863707ba1b1c37d8b8f0ba20dd41128a8b0bf60e8438a821b0c820f9c367897d116e1c9c3448b2123bf19dc5c54b21843608a44e5822b123a18f41f184bb0fee15cc3608b8c8d9f08a44e5863d064e0c8c5c691d7164118fe11282270d9e1b2c31f51dd844a089c364897792ee2a420a7c14f038d1fa638386a90fd21d5a8edc4170836107428c911e8c5b18b44194cfba39a33ea35fc0790d7d27ee10f8223043a) (ReplayFast.packedGroup 6 0xd2c16282c7059e0b8477d82ef100e260478f42cd8e6a1f54095800d1e16140416783fb058a11641a68bb920310306165812b018200747af40c180f204b401b80cd0016003439a872d0f761e3c80a834b1f7e07fc8af880704de075c831828504e6077c4cb8b0701810b2e03382cb0006005c1668d07869619566e5864920ae0bae583825f068d0b36033900c85973dd401b806700f2300439a872d100a21a43ea878f1f2a3d5c094900d06960b1416382cb08b21b642c481dd03fe3eda165c2cd0596277c50791031a0e3edc20f867f05d6195432d82a50c353e56398876d0016003428082cf24e60fe45078149028e10746e5845903be069c035822f01913dd603391049437116450d426584ca1a6c16e835e9a231cbc1384cb18f7609ba070c7bb0d7d019e070812900ce19147f790791336432c8648f3d059e2da427e8b4b969643325cfcff7069642024dfc1291e79266e324903481c30384098916a92671c444d740e180ce134c00680e11d82341424f845708a62e7c4258cb3101319148654447a28a1372070c0671f3a019c7f780770a4a41e40ff872b219a34143248645219632cc8dc8481088e03823bec99b0f9d1d1608080dc8e570d3c8d140e18db2162401b80670116149426e88310f6e45648c584111fde01dc0ff928b1eea038406e818b030640a402384b9053a0b8c2b8874488eb00dc8ea40678e5611d4033801d249e20243be801d249e13ec3248645093e3a947748e9b1d6e2da41678b4b1dd52026033803709f60074947472b80ce007492790150e56127c773472b89f6007401b807723aa283c41c84591a2246d223ac067003a04c427d816b234e11d49238067003a496223ac03b180106367ca8f3280cf1cac23a8067031a04a4006845725223a2493d9263002e35ba0c6c72b08ea019c006845308b2115c2c492911cf213e493d84db002e20bc6b19127137e0632395c72b025211d4033877d893e3a22395c475093e39e2132c26505b608e223ac06709a600344058077252213e4395927b08ae114c00b858908b211dc23a84db106220bc8ac912707ea1074006845308ae00dc32486450802454c0948cc71f823e143838cb08e57019c94884f9101600dc26986490c8a1cac0948f911f0a3f043be84db227a16248dc8fc28efb0d2c4198839096e47544038017050a2c1c6b7472b825e3c7c7b0830b10ee093c331825d0d521abc29f8394863b192478f41bd8186052c032406780ce14940b584d307fa003432486450eba13e426c88310f6e0c7400b812f037a115c2298475198e180c425870723de494c6eb41bd87fa1204395841d0016003424f849d180e30846a68ba5160e06f40df814b052609fc5c280c8863b19243ae84f915120c723aecee720c60fc614a8997093e34148cb431d9d36493480a413785de418a033c03b0a4a022c006864900ce0fc441887b7026e11641f784530902104209bc64907e220bc89388310f6e24cc3ca877d0eba005c001803b0a4a003440481ff0316060c18e92850902100422b83f50b1204da942c017000600ec39580e101ba108420f92849013005c324880908020fd492bc4f920292026001803b00161cac20e8fd3101235f28a9c00b1ac63c7c404c25f160e01a4142810101bd0fc60018525001a137426c858909f20fc422b9063090220240ff9014926700ec292880d1072454c499406780ce116494486d880cf00ec292882309f2405492b91d313be1004324803b0a4a203441c841109b2107421184f900ce4052949c03718014a467af81291f7d4a3e60091a6a51b0d2c137528b8a4a00dc03b81e4a51314942c4803709ba300441c528789f2283a1a2c24f068a09320c3c2e1034e061a942c29d0e89019e005807703fe1cc439687290ef2210c7ba818301ba362c0d3810100cd3dd68ac918b1ee94a0e0c1818b063a06d209bc1d903ba0d9c09b4933801a24cc208480ba5063dca404c0370822202440588430ef23dd6070898703153c3678681291ee94a0e0948f0a831b00340c65281a5023ef23a3cf9102523cba0c6c115224a1d1c07c83b10c0a063410a528182523d7293fcf3102523e4a93ecfc502523d9293dc4f92495344e0d48d129f2b04a47ca4cb1888e16d43018cb1135d49e60bc9146a4ef0c2c12740bf8016003406280c3070a02fa93ac2cf028d499639c91c51072136a5dbc1150016003436c9265176d49ce00a8423184549c601d852522b5478621184fb23c20fe245bd2530c5618a42188115001622da937c5012215344e2118d12a4db01fc2cc8ee1238549ae29289a0916f1d1c45b8068a4d349140324b9f801a2e7a658ccb10cc9498e006926287af0f5c3ff526786a201f42df52658bb2030a931c11524a6181407c4b9f8c0a180c07f80f919622e7a930c2af06bd494e0069252a4bf0a148924cb38e0e32cc399525d8202031292dc4f909f63d2a926c4f92499496627d924ca4af01f480a525584e61c128eec20523b9494e08a912501f249461d88214a49f13ec925524d893e492e0068bf588ae114c2c4845917e9492601d81c51a2d2afe55f87fea48f39e427d8e8915123a6a05fc5bd017e176436c5245a322071c2c28068a48715d428952418c02293a91fc125018d48f61028837155b2ab41fc523b8c8e3ba291cc54908312b7e56f8edc892302145c283eb0922)) (q (ReplayFast.packedGroup 6 0x266a7ddc2111fdd26fe4df8f9c891b1fcc414848c9eeb084403390ba9dfb3e7409690be9df73fbc8f390ba9de74a24096812b1df53556292885e9a2f3c040958fd0957b1bf436f499f8f0606d2405c66f0e650c760c581d5058d084618e806721f202048888211250214044058fbd025a440a405c01d234d084618e911100ce43e4405801d0a020844809480b863a019c87c90131dc20d2c2928599130646bc83047db9f6a04b487b44019f7604ac77e431d90160d2c200831d003a267c16782c50faa1f343b7820510aa1f6a4cfc31d101601f4200806721f6477c4c0d105025a3efa18ec80b069601f42008067133e4a6c23091651302005c944812b06392606200880b133e019c94d846122ca01f47798abd130200f40188d54933f202c1a5807d00ce43ec94a84610b3226742728443080a102440b881d10ca449c3c8913907ea076c16284f5109f0c64362480b80ce202c00e90150a02213c803480b9016100601d8401003a267c03e834b0e6244e4942899f0696100400e807d244e1eec40382850076001c3a591d3100a208403390fb08c22c347798c65090249ec77391251ba9267e200801d0076019c80a8501238e401a32ac34d04e11006200803b00ce267c03e834b252e118455e80171eea04ac32a499f96961006200852500ce0d2c4cf90fb09f2345c41988390c9212dc3eb8807058e0a14170825120991006033900708c2405427c8d17106620bc40d9127161a10041fa5273a01a04b47b947ed80fa4a323edc50124e60fe434281470c8a108419387ed0fb606ca94cc17d03b9401670c8d7f0e0a3a727b8d29902563dc27d7d005025604a47d750059e9a04b477c4f079e0e04ac802529d9f6a04a47a9529b9e9e04a47d8510b9e0e04a47b74fc580fa0d2c2df4ee19eba04ac88147f9a21604b47e2421180fe0b3c01d8ee1244e001c43f87d50ed61a1c34282c3058a05240a382f3069e1fb410887f883a305240e882c4a5333dc40968ef0a52f3d3c09590f4a52b3d7c0959104a2cb01fc2cc9165242f13e431d4ef3806e4754242882103cd2d2e785812b20192af64ef8739242d0b3627c911e80cf0b34033807300fa385a166c2cd20f20b345a5812b00ce3bcc55e92919e7a00647234ef39de62d2a55ecb4b0e6a1f54166812b1e7a3fbc06090c8859b2d2c0958067059a2af400d801d1bdd2af61668b4b025a2af401d8f90957b0b345a5812b00ce1ce44028e3921323cbc55e909a859b2d2c0958067059a472600d801d1bed0b365a582cd1de700f4018803b23913556095812d1de23bcc89e8d54a39304b47c28f73227a35ba166cb4b00ce1ce40038735100a1d2c3ea929124f60b3c8e482cca4f7405472f927b22214a465a5812b00ce3d746fb846b18ca3dd2942c2cf05892d2e5a58067250a01cc72c5285969642fc5a58067250a006c72c52859696424c942803716962602942d28516961cd43dd929121252af62358abca52340341a59103251f09ec137528b9f1e04a479649bb93760292944cfb702523d5a942cb4b00ce39627b8cf0902523dc292cc60f04292d2e5a5925920f1448e13d9122a4b32d2c92c81291f222d2c0338e391fc6426c00d84f9151149ee0f0827b08d6029292ccb4b00ce4962931c4fb234d49667978e39003213ec03991a7a23e1ce48d3524f88d6283a923c46b00e2283a658c0710e712d2e0338cb1169544f61a582ea969719144cd90cb1c8e431c864807304f62d2c79e81291fde3e741a582eb04de36ac3dd8013244d2d2e00c84fd059e49247ce8b6916963fba658d13d00e6006c92384fb09f24a44888922704f632c480a513d8c92019c72f8e2909f244f46fb81291c2e381c03e834b15120bac00b8d34a27b019c00e924f248e01e489e524d8ed61f32658c34b1961491e3ba911f881e101c88f522f80f21dd28dcc1ff0315465e8cb801b00323cfa8cbce49003a37e26ffcdff003600647a24dff9c9e00746ff516b852a26ba7b2c4fb09f23d928a9c4fb09f23d7a409c813115937ee27d84f91bf51dd60068a0f0e72116441c877508a944f624f8de89f2b13f468b4bb780e21cd205fc06f13bd019e03380bf20f1019e05f8bb700ce04ac689c0031e7a3fbc00a834b1b560bac4cd4d0783ba1e4c3ea4bb7817e019c096812b21923cf47f78f9d059e01f41a5803b24351d7603e82cb8696486a033c0bf00ce42fa060c2cf239102fe06082cb02561d1405f82cb025604b40608f2f1fc63adc84d8f9100fa140401d8739141e201422c9273176e366a05fc2cb0256030405f8745803a3cba05fc2cb018200dc03c872922b204ac096800d21363cbc7f18f910a0207fc5078459017d0fc61428289160e409a165c0670182424a05fc453017e12043a240c18182341c095875d0596000c7ca42cb825604b41f88501059e44f4165807d069648bc16242cb9ee6344c24f82cb1af944f616783fd180e3a2474d8d1300fa0d2c1758d4c87e3192473c83f11e3d1d7606086490eb9341e060913d0006005c6835145893e0b2a683c0671a0e403289ec06713033b74806807d069626040948fb7244e1f5432482c720ae0b846434981825e19243229057239e441a165c00d24c6115a060c2cb0256030403c89811f2b007400b8f759e160d2c18ecd6305d60c724c0c079025604b401b8c010e6a20143dd87d5059a) (ReplayFast.packedGroup 6 0x20482c8abf1b1211840b590271a2e0d2c6628ea320b212944bc84170aee10b4663860924a6155c7138bf109c9331682c81ff037a16745f8905f020a41720dec08103792fc62c4859d1eea417a132c04b04ca2fc435a8ede97e3020455f826500962fc435a8eb497e3020435a8d4b05d60d2c74c4abf802e00b491b43f197e21962064cabf045e0322132c04b220600cc040804b001648dc00e8017200a3f846628f2d1b3207fc12f8b0707e22afc149828f0f6a45d4132500581022d2c89e8dca9e2b16745454e2b9c32012c4e890f48d6b265c14a86b49c3b0d2c7fd4e198096040603390e28193116403b800b001a032206ecb0d22522a62064c0c5019204040ef80dd087e0762683ce9125623f7a647c0812011128e2a38978885f002c08a8f150946092c0348065085e47fa251c115001a449407b84a3042932260ff828914ad2afe127824d05c24a924cec28523e91e6e0068295093e26bc22b920901fe180c10a45ed8932106a2a6c54d0946106a278c00d1c390f7e20e89a285a30a1433441bda26632240ee41af9a0e0b1a09bc3df04e104be55f83fa8097134c0b5812f09e24aec0258017003a006c0018001257a04dc4f0845908be06bc0de8599134e136c39d87d71066206c2f684810836146484c82d105de2942168c2d11df638ac6c692550fd90b464c18ea6837b002c0068e191afe3a748028115045e06f20d7d0130b3207fc26d91a5106220cc417918b0f1e206c42a81d90bda0d9c0f584810f36106c3c187dd0a324a0c0c181af0ae60d2c85082d10d0913c695d804b00064af409b84f907e6406c2cc9133133a207428c87910836120485085992531012e95f92bb23b6120402592bd026e323c27891da82e70b3c0b952bfa57a04dc03384f921e2428480d89a723a6487c01c898320d118b62cc862d242d269e2cc89a69a3f166403f8739134f20e4410885f0a32269a552c5990c5a46d2278c4a51d3905ce0a381730585012e95e8137006601ec95f92c502621ce43968839245e1e3c27c84f109ea347c80d859903fe217c0ee8aa503b214841b3804aa58b01ec7b292c38e7248ba025c46308b6012a960c54d0942106a95fc13700ce4af403d80330e5a1e3c8438fff0b3207fc1a581dca57b04dc87c89d1257704dc03390e8a5730b240ef84d502c6069c0c152b780f62ada959c07125654ad613d92b3803a11ac0f089bb07f5038639a80e0a50b11ac0378a0e8eeb0f5c1fd4387870e1b7a09bc1370eea4a1258cc4610b32478c40b881d224e452c58c83f48eeb27443ba52b1801a0842441c00d188e220a957c46113c14a8e23092aca5432a9c795528b89f211849514775826e1246033908485cb0b942d785a909210dae019836a826f1dd4230806725424abc03f916523c6278c40e8017069644e49458137058d4abe9579014961f25e42528295190e263c5878061082d4a661a5929910c94abe27c92ad81022782955cefb1d3d4aa60ee817d058d4a9e3c881dca54b0a1452b52a380f62782950d0eb22ca3ff24f1d1e31346205c20e89e295bb01ec56e528d80f213da905c01d10d60fec40287710fae482a425c2e115411dd642580170036000c3ba928d00ce436c803904d1cae37141a582ef12f60a141448ed7094a4492946d00724f744f46e2520f85d63712425c775109613e490791db094a48bc80386c51dad483e03390da85cb115c17284548eeb27443ba5145805a35324e8c00d09322a9c944841707aa0f9c50e89d1052e19a23bac775241e000c00d80172289492e1d58296a28b05ac03390411ffa394c6dc82ef069625ec1449145180d483e3ba884b09f2492c24f927b241d1dd63ba8003002e4a3294fd13d1a614a56033913d1a8d4a360338ffd227a36e23bac84b09f2492c24f8774a41f019c9078e948eeb019c76687751ff9197632e83faa4f71dd4603484ba1f6134c0b5927b001a1264553845708a6106c20b83e70c5e18f442589d10e66155a945d015227a3752108ca1d04214a260068499154e19046078e14a4f7019c875522f90722014556521b89f6007491e4177828e05dc26c4775806601dc3ba520f806648ba32ec65d09b516360ff8033069601f439a872d0f7a1eec3ea878f0fda0b1c16281dd04f6163277dc00d12f20a5464384a5160603fa362c03323a91636171858d0d8939ee0198c008a7714ec20c4e1d991a2a9a552c9df15560792441c2111cf11d1e29d920e8423387424d8aa480cf084483c806704223bf403382110e8e49ec77d88831cf63f8a033c21120f208440339098937f30b410a406780ce007477d8461007608444df807f141e140484d406780ce486a895c07f0b3244aa033c21100ce41e49429098a3c701fc8f15285a136423423091651fc53e4e7c9812d212939ee400914b1cf549ee1089098a437084487b51df89fa136a8e1c01d0a02283a8d7c46122c911d603f848508ea470a7c6cf8d02523caa87bd09302563cba7ddcfe1025a3da277ed093025a3e4277ad28b025a04ac77a4efb8422019c8464d13843a216a4dfcfe3042326fc1088efd0422019c01d8efb21763eec03f90f702563cf4689834b234f0b3c90d50f7937e084485f4f758e0e1b9436e837d0dfa0d548c0863107a20e548f24efb842243224dfc21100ce3dd44df90c909fa0b3c77d4f75842214947ba8fbb1306))) (q (q (ReplayFast.packedGroup 6 0x90419380c1009613c48d7928089e30c9c0258ef289370d2c2cc89830a32106c2408865130e25aa120c3270182012c93e846104822c644f191e309ea006c40e87912272452c42f8519083612042cc807f069621940ed884f05890906005800d04810c9e060807f0096019c00e834b0936140416782c50faa1f343b78205008a21540a383fb07f21a1419385710366116c294449b89e2012c24d87f889e3030400e84fb23b6120455241ad859e140400e807f08c206b454c812f100a074c645449b8182012c4c081e389f62c62060c9d103c60304025800b001a3ecc8a48f5087eb0bfc58f41e38182012c00e807d0696078c24d84fb23b6126487c41e3803a140416782c50faa1f343b78205008a21548a0814702920fe41fd868503c615c425983f48937030402587f88803007427d8aa287eb0c9c0d98471104a1e12120c401229204b47ad40c193a20302080c73722bd030602580c1003a4a6a060c04b01823ebc03e834b253a13e491792c30e761f5c13882c7050a0b84120825107e9030624d80df0fae030424d810109f601f482892c306960bac35a8dc700563b6224dc04b0fb61404167834b058a1f543e687d1040a215425b83fb0d0e194c3f6449186963442080c0df0fae13ec87d82cf05da0404123926483a30c2c2a881d10df511a619f82c687eb3c6c0948f8083a3093c48e81a2835700d48ea4101803a486c06f87d50ee2074206fc01d09f648ba064c2ef09ed012e02580df0192019c080812b1e91032606f849102563d74248812b019211a417780df007205ac27881ab00fa0d2c102912d0e6a191c24d801b002e14142308b0d0902105c20d841d0a82151c1fa8d651cfa494c6fe450591063d3a248c0df00963b84278807d092113c606f804b1695124624880170036032423482ef01be012c1a581ab225a126c2788b0d09020bbc4bd8edd1cb2497c6e544f19dba4ac494b449b851207fc8af8a570f691246064846905de037c01c804b02e61cd40d589d11e0d11a602580df21ed10be03e834b04cb0bbc53e40df81be0074064803904ca0bbc033842f0e6a01f47fe442f8faa06ac176900084cb124406fc01d019200e406f826505de10bc39a807900fa323c9588e9c885f1f541768a512035099684c80df803a032401c817301be0bbc132873500fa13c480342658faa0bb480a81ab8faa294206fc0c9007200740b980df00f201f468340df809606ac88280c90072007439688430e6a1eec39c880502e6002c006850107f60fe422c846b083a105c240842f05121afc13280df04e64974707442f883a105c0258edd093643d2132c2890eb106ae0648039003a05cc0d589d1212106ae00e8739100a140470c908c82e7020491b40c980ce099409580c91e920324132812b1eba0324132812b1e3e05cc0d58081157e0324132812b085e30c46ab82eb069a3c4c0828f110a8e1d1c7ba91cd13d510be095834b05d6358a0b9c1ab01022afc23080c904ca04ac0b58f031ab6097c583824f050a0b840b9801b1bde10bc73781ff14ae1ed440c880704da1c7490e833f04e63cd4371869b19ce292a0b9cb0704be093c1d580c903560204132812b02d6002c56e89b91cde151c217879a8193019c0648173208a11a4821417381924184064801d0356020491b906302e640a2064c1ab00ce0324282908721e22a547ff45058192019c8758469803a06ac0408265025605ac0338501238e0374019802d02e612047ee8eb11b2a22dc95a8e348193032423485051df63bb2217c12b04be10bc12745058a0a11a40d59013152b0b3c040834b05d60b143ea820b1ba5141684c8469819211a4282479b945e0c42282cefb1d6d11a60d58081003a2afc91b80c902e64aac040834b1df611a20b9c01d0a022a64402877102e511a61758d50835b007428082cf152a2a62064c01d0356020456e803308c61184398872d0e521e4442181ad1fca38ec0ff80c8835b007423490128357099409581ab0a0a1e6c03381ad1e311e6e095816b00ce2fc4944879b1ce52fc609580671e8e3bec73a45058356019c68b90410a0a05ac0338bf10f363ac25f8c16b00ce2fc43cd8ed097e305ac0338bf10f363a525f8c2cf02d6019c03e8bf1005a1e6c94a450580ce3fe486f85052105345e0d58d1713a2413268bd2891a2d38ae16f82389a2f423468b8efb1db1345e2828efb1d2d1416167807d06960bac16287d5041637120d5c2650256019c2828f490a0a019c7158d17208a06ac8114e2b806601e400e87310f2243c47ff90870a0207fc1a582cf238a077268bc067210a007403381ab08d24002282c265025600342828d17186a2a9c78d4d17a51204ac7a7450580ce14144e88d169c33003450783f908b2107422a84e30831345e812904f03564142282d2890a0906ae03c803303551416803801d211a11a60ff803300f21cc43bc87350faa1eec1a582710f7a0a1412882e1230e06020d6ce6d25623c6a0d5c2cf0a02007450787310e7211a43b6913910b220140a382c30d0a0fe40d581ad03520bcc35c8505085505ce3eb817297e3140400e87310e721db4402814707f2069c0d4841d174a36e2132c04b02d63864715808104ca416c82c8461157e36245f8801d0a02037409784810836105c2bb842d1fa2167482f8cc5998e32cc304855697e3012c70c8e2b04ca) (ReplayFast.packedGroup 6 0x25ec1448ecc81bf05140c5817f0936037c0bc90fd1dae01f477d41798d6a05fa06fc17f01be01f41a58707135e0a144bd82e1049e479419c912e81bf05e436289ed245e037c3de8f5482f30d7426985b902d605ec76d807d02f24b048be417b82fe0d7426985b902d61534148821502f601f40bc417b9aae210c01f84171c2a132c20041798b360d3c0bc8a8b02f605f453e417f82fe09aa3acc707094a3bf4332458d86f20d52135c42f2099062e0bf814521b505fe1a5859900fe05fc8ad872d16321cc20bfc59900fe062c0ee878f0fa220cc163817f10bd062e0bd9278828b16340a2826b0d8a037c91784f900ee00cc0c587bd1ecd09ae108826b09a62b7c3ed426b842201f477784f91d2d05160a280cd00ee00cc1a5826b1dc2496a0a2c00b1d9a1f0c043807d028916364c08759137e1b1406f922f09f20d2c2c68ee11ec93aae0148c4a9d53002c8ab91529d2f0d2c9178e970f2a1f5c39c845909e2162424c844e937f134c108807d069626fc56f922e937f1f5c39c82c7005a0b844b78d4c8f7b0d2c770475980fa26fc75484d3069609ac27d84f9242a3b847a5426b8e6244e41a582c705c21cb425b87391072260450784db09b211642c4817d0db2113c3de848104a20a143ac826b013a378a754c00b09a600cc75480851bc63b3c90a846b1d2d051600591570046009c7a48db91ca613ec4ee81a903c21db40a249bf93020a440b58087052a127c4df80fe9d5300b400780231a8d26064c0842f1e1a0844754852705e6267468c4ea984223aac362834b107239f427d8ee11e492606786842f1e0e084475484f91cfa20cc4178839224e1b141fd8ead1d4e01f41a589809e1b10bc8204f0784223c1a770c03300ee1cc489c877909de07fc7704f0789321c1c399866d05620a5c1e883ab225d3bf633682b1158105e62cd83e502f2079277dc03303153aa683789ed1d513bd6242926a9de70d2c16287d1096e1fb2770c9e30f7a4ae41624ed9850a0b8474e4e69810a2a9a716ce690c8e38b274ec07f1541032601c80c88cbb20e4402865c9d2f0fec411921f100939f624c84d90a32106a737c07109e232c2736c08522ad08460438210936b13e44da4e3b806a3a1270cc6451cc137f641b8d5092d7191480b477d8efa29223edc34b12d51f3610f822102890a46183829104a1060610e822103011686830846b1c51052627d82cf130a1f6c17685210faa1f343b7820510aa05240a383f90d0a173c25985a09963006c658445d893e1172420c07d108137be2cd90e08f7f1efc13e4de5857204926e4c2850e39371e266843a9acb00cc248c07b0e69075628d84908317149c179873103ca1de489c818b03aa29220bcc1790e55355e6e48b0f1db5032e0658a489aa301f424847fb8ff60bb222ec4fb003a114c22b84590b12117252bc1ff14ad117622e91b49a2f118c7144d118c8e405a4d4c599069621944d491469a0f00ac68f4c8f80e63792645c0731cad2fc639c80de976f49340a34995802e26525b2c1ff03b92d2e3eb84f0963f1cd424849d78b32275c8f1426580720992217c039085d12463ea87bb09212c663c7913925512b7627c922e957f118c4f04aad89f22ab2551c081069a29f254cc6570a652a561a6914c949709c412182c687bf0f7c5254a51806a0d3403c8100949713e4791921686b30f5431b83dd06b22d924ecc59920a9220e27d88830b2e12044ec40e18252038238ec07d0e3914a640288210a51267603b803303fe267439840c180f203024f6c59b069e278e03b803303fe4a9c39849b980362eda4cec779031526062cd872092d7149c9108a48916f118427d92ac8fb713ec3ed4883803a13ec8ed484f806a3002421c4a51db51fe600d92468fb70b3c905479b8b3a110a3c2c647220d1a4e23588b28a53118403f89ec8a0b0d347ec44f183ba05e4163404986620122200c4a5052a19a219ac33517210c9e3628f8283a311ac1fd41ad933a0942070c1d110ee0384576860f13cd012e230807f1371002e033800b035a012c0948f48835b019c00581ad1ff9090601a928483c73db40968ffa835b002c03390850016019c02590e9025a0074005806721d60b3c28081ad21c6436c1a5800d058a45348ee87d4831b1184097404b8016012c0338faa81c32bb40e880f510ed03762a88978818300d4070400b8182002c00680dd031a078c8a48f0283c7063402580c11ed10636060804b01ba3bd40c6800b001a078c8a48f31187246bc95041e38096030406e927f0182012c06e8ef5031a46bc060804b01ba00346298aa71f19037606080dd1fca037400e80c100963e4c27d91db09021004552908e81bb0074060804b001a03747dd8c7109f63f9c8ed8aa7094a3f7c9458e9081bb007406080dd09f6078c8ed849921190376060804b1df9030606e800d0016452402580c104823dc47868f0f09f22744951910a81bb030402582411e1a3dc47bb84f901ba000c4e892af2215037602580c104823dc47bb84f9189e3c3400691db090203745538f6e84830304025824109f6037c90d87d710fa0c9c16782ed0d0a0b8435884f11f7a13d4349901689e3090427d801d23b6120406e84f089eb154435544f1848213ec00e91db018212648034327848213ec00e80c120360c9c8ed848101b90c9e4e8900a8483030402592728183)) (q (ReplayFast.packedGroup 6 0xf241e1813102ae031447740e787920f0c111821d03ea07ec098815502ae178c2f288e311de23ac47c8653018b19fc37b82011151027e05680830442088c10e809f1176237c1c2846f0a1e23aa04fc0ad010604644f480ad01ce046c08c80870106088410e894d065a017c321809f0bc611ea04fc21d14b629745308221129a02b4043808300da0b8452f81850696027c062819714c610541ff8cbc813f087452e8a61043e027c00083ef03021ddc3c781d9087e33520c2cbdf1902118c63a40c597b2317c2318c56813f147c01d80c5013e105c5f540c58442087c10e874d0ea2462c3c8818503b2146421f841519d102b65ea80ad018a014402e8bb705612a5e264872907b6048a158c0c50562029c5ea805115120e040628bd500a20174056823895130cb42de863118fd0ac60fa81f707b618cc09140c597aa088c10e80c5056223740fa81f711e20e241c085df0bb223e447188ef14fa23cc33f84d51a1d0ac60628223043a02b446f8bd5065a00840aa815704720ba4470826911ce0dec32181fb0562178c47540c5844608745ea801f018a23ac057858f0446087406288eb015e178c00f80ad11be2f541968a9711ce09a447082e91512003a062c223043a031451f88e68563088c10e88ef00c6098447483ed18220a2464f40c5815a007c22c80c5001a088c10e88df17aa09a447082e905622ede0aa82388563087411188df04d22384174832d11ba0ac447ac38104710ac610e822311e2237c10d82b10b7a23d42ef85d90ca223bc27388f309aa3432056cbd5065a088c10e8273070a11bc5db88eb0a1e007c0568bf50c6207bc63fca9d038d2fd62de858f8296003a287c223043a07d408481fb026205540ab88f30bca238c47788f905aa460447342d58cfe188430e83c90786185c11186cd0de6228c45488490fba20f416a850b06960fb45ef850f0b1d2f561108223043a22ec5ea8bb7870a02dc5db863303f52f56111821d044222ec10d894d147e2554134894f07560abc14b8ce706be0e0434d4bb7816e259252ac1f514aa00840b2472981721ca25b2c3ad0c0a176410a895f13d92c66032832b05652bce1c28adf804207d23e6c24d06191e2e3148214857b133c15e476b8f161dac3e64ac9844608742f185d911d623cc1f684d519b12a760c7800e9513063c9224a7d91ba0cb40fb86310bb2071c0c784e693db066400742b3870a0d7c15989ec947f0dec8c049ed856a019228fc51f030127660428a2c937f088410e8a9d12a126f6110821f0446087449a8051118d1f0619687c087470ca41d149a989fa0b3c5db82ec93030a4c68d43f187e209b2467c021036e45ea421c15f02ca177c0fd47c18af61f02417c07716c91f6e3ed85990b3642f23edd0c50b3a42e23e7c7cf20be3f442ce904a8f9f1f3c2cd85971f9d1f3e4ec8fd88b7345dc2dc40b38166003a3dec779206640e427e8f168ef31de45648f1c8ef3140427d905a8ab315642ab8577082d1cae92c80fa8e53178c0fd46c582aa16f215ec2bd02450ac61d582b106bd1af62c186bc828f06a400a81468b7315d45ea45a38ba615d42a9c5ff07d5147620b855287d301d4231844282ff05240bf8cc91cd105fe0a4817f003638e20d6c1ff01b505fe01c817f00da1ce441c84990bda105c28c841d09ba0fa44ef417f842200e424c845708a6162422c817f0359052600581490022006c0a282f51c2d052632482ef028a00e421e85b90d8a13e432381490e721cc41328a0f107220143bc834d09b613641fc81810b82148428e84b30b46212463f87f28293052427c800b00da01e45fa849f22ae39ca362d0eb0b7300e424c85b9028a40522dcc4f91cfa20bc41c91270e720fec03688ce8a9b00748f0450f803626f2200c3e1147d0c76095850e85d712bc14f4045803a0112148c229044e058461a426b8b0a2bca0d6c1e513be146420e841482ff46a455340df82fe051406f8525035a000c00b898324f506b60a280df24e22a2427c90fa82ff051406f8649209a3554419881b225641820a2c145001605fc00180110036005c0078085069609aa0bfc0df028a00ec292817f00da1ca491381e523161eec3ea831d05c206b20bfc0df1d522a220a2c14501be19241a58085010e38a4752801b15123b8427d8f1e828b037c324800b001e455c00880271e3e38a427d80712491037e06f8003002e05140bf834b0936483c0a280df0022002c0bf800f002e006c001816b09a61f0c042913d1a4a07fc24c85ed082e385428c85770c56132c39585570e6634ea135c2eb1a69062e35a808882ff062c06f8017003a002c1358d8b1e3e46cc4018ea5010a07fc0bf904c84d7062c0a280df0022000c00582ef001e0214041834b058e1f3c4d48c891dad062e0a280df00360044000800b001e38a4177834b058e1f3c8c589a91cae17b40438519237237a20bdc115010625e425280f9224a182c928414581be000c00b817b028a062c135801100160a440bf81ff2242351a148c0df0006005c0bd8145031609ac00591b302fe07fc76791af1da109ae89e8db4831705140bd80df002e006c7288d3102fe07fc5d38de282ff0d2c2cc8003037a0fcc8d2417b81be005c00d8003028a05ec042929e82f7002c8b480de828b002c06f80030036005c8208e531b720bbc1a591b3028905e6144897a828b) (q (ReplayFast.packedGroup 6 0x2dc0c983ad015a036c125872a81b708ec05580b703260eb405680cd065a016431183cb077a185c10f822301de03c407188cb0f9a234c58188d700c623441ff848f051a1f2c4164057807e008402b805112ee232446d81510d7102de05680ab00b2087c111821d118e26f402e80b701ca003c4c7818f0756326a05bc21d043e016401f80ab015a27ec11188c7023601744f980b7140a046433b40b7843e08744fb83cb0792039c11f8256815b02ac02c821f0446087401f80ad016e231c4fd805d057a27cc50280db01cf1eb443782a681b70f2c1e48258815b02ac06d80ad075a064c3078218815b087c02c821d0156088c463805d13e604744fd80ad007e039c10f821d13e6188c31083cb0792095c3d787eb080a10aa056c0db01560164311862107960f2410f821b0446087401f810700ba047c08e80ad13f627cc50181970af6181c1f5811504ae1ebc3f5842b07fa129c2aa85a508ee1b6208ac21f043a039e11d924b047e27da06dc0ab00b2087c111821d01ce041c056805f13f6105c07380db043e087402c80ab0446041c05689ff140615ec0cb805d13e6047408f832d07960f241de8617007e100c08a823b049a095c1d587a90f5a46b443782a7140a197c50487ef0e4d045610e821f14060884170924b13ee04546018bfd00fa06243bb878f03ae0d2c6054115843612141448ca7010a29a42a9845681b702ac05680da820f231c0cd88d681cf146420d80ab00b2087c10e80b713f627fc1ff80db982a02ac1118059043a087c463805d01ce007c17080db0066316c0c7800f18f632f40428e9d19d1036e055822300b2087410f88c700ba039c03c80db0eb61e4463d8cbd0696075a073c2850512093465140b7815602b61d68193233d02ae02c8221043e087449a83ad016e467c02c80b7043e088410e893500460eb411188b90332003c0558939056a02a419540ab8442087c02c821d126a02dc11188b901ce133405582bd02460abc49d8269127a041c30880ac8157087c110822300b222e40738061043a24d40cc80b70046003c03683ad05c202ac0428217128218143078949128610fc60d8c81022a2a846604115850a0a241268ca681cf088410f8059043a24d40cc80b70336251c011800f044622e449f806b05720ba449d8269127a041c31586050c1e048c4a48943082a02ac04283ff128210fc67440b7843e088402c82231172087449a80e3016e06641b940b7843e08841118059117204540c2821f0442016410e8935075a088c45c80e901cd016605b805902960eb40cc82150c4e07ec1c0838507b207620a5c0b700b20eb410d81f506520e041af814b0232085c31381fa829708040a58059070208841118a3f075a086c194835f05760acc1584201816e0e0456f41f584021a6c0a580b703ea0b54100814b00b20884111837b065e0ac40778372865f0164071837285ab08040a580b700b20eb4110822305aa0f6c1bd924b05620cae091862b042d0b560a580b703e90aee156806483eb07d40108842856322fc45e8269118108060a580b700b20eb410d8185056602dc5794185804628ba0a8c25706ca22520a5c059016e0eb41968193042a189c0fb81fb02aa0e140ec40e7861a097c3e640c581d21f3205bc059016e03140c983ad2366467a062c193075a052c3c58a24816f007c02c83ad016e04540418065001e066410a860f0ada449205bc059016e029c00f83ad13da467a05bc01f00b20eb4110821b04462c6403288bd06560ba445f82691182190c6798217057602b6307866a813f0eac930405984460874056809f00b202dc06280e7003e045446f83851511039e04f8059016e03141968223043a07d40fb83850c62237c0e3805115390316010858e816f016404f80ad0442088c10e88bb129a02dc08c838508de07d408481fb12b204c401089610bbe1794517915712ba259c321815112aa0b544a84059813e02b41108223043a09cc02c8381018a22ec08a81f5004244ea062c38102aa1b140fa85e30e09016604f80ad0442088c10e8059003e045445d80f7001e0cb40c7814b0ada491202cc09f018a01644af858f03ed0166062805903e2061407340598bbe18c4062832d013e088c10e88dd14fa071c0c7818511de23c40078059159223a20c2c27300a2017411c40c5813e02b41108223043a22ec4a88119147e2554134894f0756337406282010bbe178c4ae818512b1080604f80ad0446087411088bb023228fc4aa8269129e0eac66e80c507b209cc0fb8a2d03b31a6c1864185843a08841c489670cfe188430e86530dee228c45488ab109220f4412818512be07dc00781310016142a0c2c459043a08841c4896712b6188c30e861703e217642288961087e1b34620859f09f611b2062c21d0442256c11188bb04361ca408481fb06be256422889610bca0cbc21f89bf19fd027e05682210436088c10e800d0106027c06288bb023203944a7826912aa0dec1d18a54818b027c13980ad01060024062805d030a23d40fa4185813e0314004805d04e62eda062c09f04e602b4041800904460874073837b0702239c13488e1018a23ac2f181f7036e15b411c40c5843a088c056809f0106039c1bd88e704d2238407988ed071223e41c080870ca6031446e81f711e2177c2ec88ef14fa23cc26a843f19ed031610e822311c6) (ReplayFast.packedGroup 6 0x33c31e8225044e18dc1f383d5080601045ff813506562f6c19981630a2e0d6404a8103140230640698297143d058e31e82270c6e08a4197816286b3033c31e8637185e145c1ac4333819e18f431b8029004630bc28b8bbf02060d62195c1350656033c1e18c588657033c62c8c6108c231a209ac0cf080618f4320863706b60cac617851708f204d2195c04106b60cac0678bff0806316431e82270c6e08a40b183330a222f6c095801b08150d6e067804117fe100c62c863d044e18dc114835b02c60ccc2888bdb0256006c037840ba3fa0fec01088050d062efa1adc403019e3164617801d07f620141ad8bdb078702141b2435b819e30bc201863d0c6e145c1ac8c59003a01045ff806f02060acc39c40418806033c31e86410c6e0f0c045840b185e145c20a813508f628740208c5c826b089c1148b2d146e04d44ed4041819e316420183c3003610541fd88050ee21ffc3a7840b185e313c03881e123864744020835a882b033c62c83c308d631a2205c0cf18b218f41158225044e18dc11481630a2204ac8fe800901f203dc240840b08c6127c630440b8036033c1fd87ff1036102c62e8a1d18c201d4220440b819e192414a8c508807033c62c8227045213bc2808163185d0f0e0678c5917b6020c1b243bd854e48b21b2c02701610d6e60c8c5086b308ac11382291212235409a88c48567306415943338c7a089c31b822902c60094197c511025647f2195c0cf17fe01ec63042d5819e31dc60989e318b10af603a8878857701c436140c38456089c00f80c2852313ec5074259805e07920c0c0130e7102c61158227245a02c406140cf819e3322099c3dd07aa16c40c040cf8266033c4408cee8267033c09682250452067c2a581328403036406341338c8a3452067c133019e0aec15e8caa8267033c03382d50576033c11282290266067c0ce851905c20c2c35282350402004412c83e307ba18dc1f383d5186e00f41484201819e0b5409982bb044a08a40ce830b04010a46195919b14a508063248291040230d2195c1e50e6a16243ea846902190b5615d80cf196e0af611282290616019c0ce42bb819e0ff4033863d0c5e08941148acc819f033c0948258840347f427782c9044a08a40ce819f05c214643b440cf819e311a0e6c02b03c904ce1128229033a20540cf40cf87ba0f8c16f86370c7a1454684822b044a089c11481cd18fa325416784fd144624244d58a6d02660f741ea82b506aa28740868201180a16240678a84839b18dc31e85151a1208941ee83d504520aec1678cf5057a04d40a0895d039a0d544e342bd859e18dc31e8515044e0f741ea8229057a251409c82d505fb16240c042d5844e0894500822b11aa18bc31b8a3b09b6466c2d98839143a1ce40678c24857b13ec67042bb87ba0f8c16f86370c7a145415d84fb09fa338215dc225044e288c53681cf039a453212cc63d0c6e144411382290052058211ac62f06b1076601a92b68337340462191c319ad03661ee83d506aa03641ee863704ae1c1c55e419990362a6a06cc0d907ba0f9c0cd8235033203620cdc0830505036615d823507c60f540cd80d90622094206cc2b5046a066c31786411102129c60788810c7a190421c81d901b230820cdc19b19f108fe21f81e483370b541428cc9047e003460e8273044a08a4136819b182e2ffc440819d033e307c170851904b20af45fd419b8f7644b410282d507aa08fc0068009183a08d460783e305fa0c4412c819b000200ac5e78bc50d660ad212cc00d001209620cdc235181e0ad444087350336334a17ec225045206741278c19045a00ac8fe89b3185d0b5611f83e307ba0f9c1ea882b050a003460e8235181e09cc1128229033e14643228d0317a2309c242802b04da1ed43db84110846338a11fc3e307aa05ac1888235045e093a0ecc1d919b508d61ee83e70506009c139822b0c820f5411482bb001a020c11a822f10e219dc8fe80650cd2120467c83dd07aa0d54086858923261114410873b047e0b5464e87ed18dd0b5639d84870d7e353215ec98518490aee1ee83e723620a0a15ac62f0c6e16cc0c442578c5e18dc2db8256817b02f48c742b3806a00cc62842b1859247f2153c3dd07ce02c414142798f922102134cbe717b62f841a589e281b308ac11280d884b308d48fe425786b604320fac00b03e908fe1f183dd07ce0f545fd86bf186d080603e8079180907d631e82270c6e08a42888160816302c405e800b001d07665e5842319dd066e00b801d17790366532819b120e0364474419b845608943c441998456089414a80f6831f00c490c418987ba0f540c04185810213ca0c0c3550219054641b912d0e45053e17e86b8829700a40e08164823f15fc13c4119820e071a08ac5810345041e2bd858109d103d62bc91d681df15ec0d240e78572049a06dc5750bba0faa062c0850b6d02de1d681a122f902b61998155038d02ae0ab88a480b301647fc8def21b1016602c90e70b3a3fea02cc5990b2e400a02bc0ab065a02dc1d68193061a02ac05b8193075a02b4196805700ba031202bc0ab016e064c1968223043e0f241e5862100b208ec1d683110d12015c05680db001e053c17088d501ce49143e6812b050a03d4581821511a6106c46b860511b213546758c63190a330c205818100fa0d2c8b640e78156)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c67d85830cc61ab2159c129036e067a158c26104c605ba153c4e9248213b213fc4bf09961cca024c6350a9204d2020c0410091027e020809e81b7010406d4279808216e213ac0410b4509a602083a284cb0104172422b80822f72114c0411709089e0208e68844b0104553421b808232ba100c04104fd07d6020916283cf01044ab419b808228520c4c04113d50536020814c82fb01041f5416f80820d7a0b6ccd109f204ba0a2ccd109f2459a09ac041083618048e684e9241a30ca099c57f13960e5418181a081b30c2c12786ab0672211a067c5970a61030e04386a08163067c04ec32d0395024e24281e681231efc08940418122010466d82a70c8218dc2ca847e812318dc32084790083024c04e82b307ba0f5417e8041012631dc0588c1303fe033c1f1822507aa32e40618013178a303c650830d05de024453c40c3812602c463b834b05a902c611a809d81b2024c0588be9197208ac112822707ba0f5404e8c7706aa0d2c47e8810813b024c13d8cde813702740ed40938126006c04d8bef016308ac11382008137030c0998093003a026c0588c308137024c00881f4812701041ee83e70136022c0498c8d03fe0a0c09a40b1808230e40a28c448127026c061809300820f8c1ee83e707aa05b46028087143a2e6c0398bb918fa162456b8525016105b60618093008205b40438133183e0514606416d8186024c5dc816d046a307a0b6c09308a61264049804102da149411a8c1682db024c22a8589013601c402080b103ca00b40b78c0f178d02c601d81e48137024c04d8265019e06242c482688137024c042918d0161024e11582270136024c1008be08127026c0be804107ba0f5406c81350336024c0b687391042320c17e91328337026c2318c8282fb01d46414135826a05f2049c2270452250411582291312024c461413584560894113813513fa024c475413584560894113809d012e231a04dc0d90436026c13a82790c7a18dc28b80710456089c6218d0103360784280813511a909e6658882107ba0f5417e83e884eb09d411382290052333415a42758136086c03884ef0ff2283c2318cfc8437026c115822704ea03648c980c717da08ac11380c707ba0f5413c8bd305fa086a13cc04107ba0f5417e89e284eb08ac113834b01b2031c5f3409b8456089c06c80c704ea026c173833f044a089c2318811008200b413d8279181e2f3a13cc041007232d213ac041005a00e45e48c0f1951026e115822701b2031c0208039000a09d45f28463013609ec65a427584ea0104016803b181e1ad45e34275808200cc01680391812303c5dd4265846a2f4a12bc59d13c508d60438dea843708ac112873916a620841428445090203f20bec22b044a089c52f89f5012a237a04dc041044a08a4137898914be026c3dd416f808200e401d8ca4821b00cc0ff8aa8813705b439a40918456089c04d80911199030e31e83e307ba18dc1ea8357046a030c0be82df0a2e04340b7822704520b2c10d8c9518960784514893d027a288210dc2cb04360d64618421b844e086c62681e10a0228a20b7c22719c231dc61e82cf05960784510410d84ae0acc12b863d0c6e05f428b83dd07c60b7c061823507aa0d5c0b7810d010e0d941328bf682df08ac1138c3117ae3134063834d04e605ba086c25707ba0f541ab810d0b1200741e180cf04d22f4a132c35b17f105f606183bd07ba0f541ab825704ca09d45fb8bf917c20d34086858902fa201c1428279113e488c5f942758456089c042919884cb010406183bd07ba0f541ab810d233616241328ce118ee3394165832f2446337a132c257026201041ee83d506ae04342c4801b04ca32541a589e3184a3aac3e1426584ae08d41ee83d506ae006c020810d23361624165826504ea278c10d8c2b00521f0a13acc6f04ea303c5e04275808226543ea82c500520ac210dc01b008204348cd82650b1208a4195816f065e278c38b86eb04ea1b5410d87931372076c0ee816d013a270a10dc04104361eec3ea880716a20e7c171872481870f741ea8357021a1624020822b044a32e4667825718e2030c1a8801b13c630340438a1d197e00ec4dc87bb077e201a1dec00b07ba0f8c11a812b05be0f541ab810d09c6010411282291972338461e82cb059e26921adc34d06b314041678b1c8667261c5a842b385662fa213cc589008208ac1128793105e46845e9417d808204348cd85890f761ee43c99139105e13c45e98735010e45a20b7c041021a466c2c4822910821f4c3dd87b90f2644e40ee84f102de05f439a89c313920fcc26f89c68187095c1ee83d506ae04348cd80410456089c65c8ccf17ce31c404280c7018609cc13c8bc2865f227c45087930e761f5c0ed826f09e2026604c873486571b4c44f88a10f262d2c4dc42cb86960d3464c4041819e010463642b3810a46aa0b1c0370e69030e00f83bd01850106067804117b6009c0b180850456089c06c80c70c8218dc23c4163819e02c462c4041819e0acc630816301160104164822b044e0f74320863707aa08a40148c53189e0d5415a834b1de604ac162816118b211ec3ea84ef08c6245c102808f07f50ace06782b30c7e2ffa159c32b00de010416480cf18a60b2c067802b05650cae067832a85970b2c627432b803631620b1c6ed008104d604b8a168083) (ReplayFast.packedGroup 6 0x1344e6810f03da055c1e18b7f01562dca087c37b07022c8c1c48b95077e2e4c192805516d615bc25c838515ea0a8c089804d139a00fc08780cd07b20d841e781cb0c5216045bf85c906862dac25c80d501a621345bc8b0b07ab198c5cb43c38bc60dec1c08b2307122e541df8b930cf60c9402a8b6b0ade12e41c28af50546044c02689cd021e088c38b83cf03da055c5bf85c901860f0c2f3885b11261aea1e1ce1b019a05f410b81b9151a07fc70440c3819a030a1dfc37b00aa2dac25c838515ea0a8c089804d139a00fc08780cd07122e541e78af903da07c40ab8b7f01562dcc23f80c38c5612f410b8b7901aa2a32055c65307da392202ac38506f62bd41c48b9506c20f3c0558b730ca6030c30f80550c5612fc2668b79123e0a8c04b83e70ec2043c1dcc0cd01aa0d0e10b8a8c829b0f641a1405586f6030c1ee8b870156187c02a855f07122e541c28af516e6194c1ed82d30c0e17fc3048b7917162e5c370843f0d92440445381271cce025c48f40c386f60e245ca838515ea02ac5b986530b9a0e045918361018605345bc84bf077205f416985df007e0f8c5bf89cd0dee0c8c09e899f11510ee61b085850b0615f42bb89cd17262dfc5c38323027a19ec1df82d885a70dec1c48b95070a2bd45b9865307022c8c1ec83db02fa07cc0f885df024e072c5bf891f139a025c09e8df8829b030c1bd8389172a0e1457a80ab16e6194c2e6871707022c8c1ec84ab00aa053416986f704262dfc5c9857d07290bf60ab89cc85a712ac45588ad0e82216c2f885f90bee17ac5c38a8d172e2e2c2bb85d902fa33cc26680cd123e0a8c04b810e829b0dec1ec83db0446088448f89cd099a049c2c281ed0395030e1bd8389172a02ac5b985cd070a1c5c2f382d3115a05345c386070c16030a169c62906f60e245ca838515ea02ac5b986530b9a0e0459183d904260e545c941e78d922e2a0a6c5e7172a173438b8207029a2e2c3028601151a2de410e84ab0fe905365ca87170b9a22b40a68b97114646b410386290bce2bd432985890dc21b2469087f509562de43078a8d07421c0c34486990d1a2d345268b92829b18a42f3862b0c4e053430880c396f22a342558d1281570dec1c48b950e2e0e1457a838116460d842f184c507e610542f3862903ce2e2c2e180ab07d62dfc16983d50f02030c5c384d507721b245cb814d0c222de4546821d0fea274c2588ac7123e0c84458803f00be0bf44e643b9898a178c201843d08f1030e055837b07122e5420a81e71716170c1f98717070a2bd41c08b2306c2182c3048a8d172e08741d086c913a61bcc56380c3115d0b4e055837b07122e5420a81e71716170c31485e707e60f641b083dd170e182c3048a8d172e0e8436486f3114646b41dc40c386420a844be40ab882a178c1bd83d91726030c2b585650ae62dfc5c389cd015615140ab924281870dec5c9837b05a62dfc1c48b95082a079c5c585c30c520fcc26285e306c24654218803f0786273421c88a9018510e61bd838116460c9431483d9079e1cfc3c186b7036606d4344816b0262144c2a08311170e1a545a642d386f60e04591832507122e5420a81e7171618a41f984c5070a2bd41ec8361079e0f5444587810f561adc3448439139a110445487dd0fe20b4c098891d03962b1c01f82a104aa08ec178830f169911061bd8389172a170c1b080c381861bca21cc13d036a00fc21d43d58b8618a42f385e30e2e081c37986c9172e05343088b79151a0f5423f441587e613142f1837b07122e541c08b2302fa157c2c285830afa15dc4e68b9316fe2e1c191813d0b920efc3f8440b8b6a2e2a1dfc7e1153e1e1c3a1888b0362141c2938a2683cf0dec0f38b8707ba0fcc1c48b950e2e0e1457a838116460d842f386290c0618143008b97151a2de410e83a1077e2dfc2e4840b1726274c5638321054221343d284b1153e247c16c88b100be04f44e6440b87ba0dec1c48b950e2e0e1457a838116460d84192868d167a224c44a885b12fa12c4150891f158e018445843eb8bc613142be817d07b20efc1f544038b861bcc409859e87d7145c28883eb0d810fce26285e306f60e245ca838116460f6433d867f17262dfc2bf86c1077e05f428b851107d7054c048c54309d901561bd838106c20e1457a8b7307122e5401f8091123e015403082388123194c151809087cf0f1413e43e3807e018c02f8ac7123e0a8425a809087bb0dec1ee4091812e02421eec56116fe159c4e681570bbe157c28b40c386f61b245cb838515ea170c38b858907b21844546821d0c1a2de43048b870c52179c38686c1172615941ea847d087a030c54b891f01aa12c424643d5843a022c05c891f0546035425887b08787055c28b43bf8bc613140be85170a2207b42d5847a877b12f42f943b5a272452c44e82c509b619fc36943a3875601021b2c4c301cd0d7e1798b9c86b71824332435998f2366a1abc82511550ce61a5834d203d0cbe24a817c865b12d42e6810f0dea081c3b040b7816e085a195ca07076a152c10a430d8f3e07a217ec13d03690bb679f8f651eb10b9e17390a506a23f92173c34d06964072172c2e51c820d2c70f42e586a20d3470742e38552044216ac3db07c20b7a165c88905d90ad60548064813b067c0d285810139016e185855108361064128824f001e)) (q (ReplayFast.packedGroup 6 0x2b1c1dd83cb00a20e245ca838116460f6c0538b870aea02ac091812701ca014c007815309c21452055c3d90992030c5b988b5115a1734329821317261b040a686890e4e2e5a053c3cf06f6177c026891f070a2bd4047829b161633745bc811300aa2dac256808d139a0f1c1dd83cb00a20e245ca871707022c8c1ec83db02e20ffc05388ad015618e42648b730b9a194c3f982130cae2e4c1a48532815705c40918127019a00fc10681690175023e2ef837b009a247c1ed83cf011e179c055811316f2130c338817d01d615d408740ab811e1854309837b009a247c1c28af507122e541b0808b01722dcc32980ab104e11c421e80af151a17d42f783bc815f0dec026891f0172179c1c283cf042e1c1408b80eb05a62de42ba85f1170d023e02884ef06f6013448f805516d60e245ca8717070a2bd40ef8361011e022c05c81ed16e6173432984b3015e02ac413885b08e211cc6248c9100fe0fbc3b581d681572dcc32980aa815f194c2e68717043a216c055c7c504f9023e02885df06f6013448f805516d60e245ca8381164602344e6808f151a056c057408f87b60dec026891f07022c8c1c48b9500aa2dac2ef8051011a2734055812702460c8c110871706c203ac07180e916f22c2c256808f0f0e1e0c1e68851072e170c5a68b651715023e1bd805516d6013448f83db07022c8c1c48b950bbe014404689cd0156049c01f8323011e06d2055c32304421c5c1b083db079e12a426480c301562dcc05785cd151a18940fc811b024203a45858397073e2d340ba8b96823718ac01f811b036605ac10c40af843a1c5c1b083db06460f341d08399073a2e5c5a68b0b19ba2de42568175024e00fc057417587b218ac31c84c916e617340ca8203172502be256821d09de1c5c1b083db024602bc0668b87017605c41ff877f0f0620a43cc865710a2122c104852f0b9a275a0adc21d00a2177c1bd804d123e01545b58389172a0e04591836107b61e1c0618127007e02344e68323017602bc5c3408d8bbe0232061c717095213241e1885a815f15d40be82750c0e18245c58b79172e170c256884c81571c5c25484c907861fda053c7870362023e09881f680a3177c1bd804d123e01545b583d90abe158c2b88b87139a055c0c881cb00a2003c05381f6809b0dec02a8b6b070a2bd4055808b012e2dcc2f1804d0ad215c45bf89cd011b055c0fb404d86f60e1457a80ab012e2dcc2f1808b009a18ac23f404d87b20dec02a8b6b01862dfc02683cf07022c8c1c48b950156022c1c28af5012e2dcc0ad85e3054602bc0468b79172619ec1dc808e809b013416b85811399023e19284b902221d8c39f86ba811b0f3c1bd838507120e04591805516d602ac0458af5011a023c04b8b730bc6030c5bf8b9502b602bc5bc82a302ea0ee425c83d90afe0b5c088875f0ec620a440782f7170e0ffc245812f08510bde1e7837b06c20e141c48381164601545b580ab01162bd404b8b730bc6030c5bf8b9502b602bc5bc82a3077212e41ec857f05ae04443b382230e2e05345cb8b910d462d3418c839b07990b5e02682fd07d505d625c82230e2e170c4298625074e07e40ba819517260f641ca41958e2e216c456889306c20f3c192867b167a1fdc37986890e021b1c3888b9682eb2dfc25c85810aea27345c38323009a06cc1ff8175141e10a2057c4b904462e5438b84bd02fa16042bf8575139a2e4c5c3867b015e2e2c2e1885b11261a44513415b8bc6179c0898b79097a05f42ba8b870bd202bc5c541138bce17c42fc85eb170e2a345c581f70f4e056c523410f970e17d454640c386c20dec1c48b95044601545b584b9070a2bd4055809716e6178c1c08b230cfe0654098810f0226023c046808b05460f3c16c82d70632178c25c82c708fe1f54061873500860442087c5c90e2e1f843ee874310b622a40878506832b0dec1c28af50156025c5b985e3011607da057c4bd228502ae1bd805516d612e41c28af50546088c1c48b950e2e0e04591836101561d843b187670e82081c39f83bf032a02bc5bf85c90cfe1bdc42986f30ca6179c3638b730bc60bdc5bc84bd02fa0cac4e6858717260c9435d432b827a0d0a17bc5e70be217e42fb85eb170e2a345cb8b8b065616d20cac3d906c2157c2b18571170e27340e388dd032a2d34546831907320f3205dc171036502be2ef83bf01561d8c3c18761078a1d041bd805516d612e41c28af50546088c1c48b950e2e0e045918361079e07dc17b88530bce09f43298b73015e02ec1ee83e702fa179c11484bd16f217c42f583bd970e1e9c5c542f78bbe0efc0fb80ab0ec61e0c3af86570ece0dec02a8b6b070a2bd4151822307122e5438b838116460d841e786130b8617345c58b73015e02ec1ee83cd07ce0ef45bc83e309a6137c5c383ff05ed0fae01f804d0396273217bc3d9079e14b4297868905ee05ac1888b4c87cf18a42c08575139a2e1c02681b302e205ac10a8a8c87c7177c28943dd86320c8c1928b4d139a2e4c54e8976878717345b9434389720d0a1dfc0ab06f601545b584b9070a2bd41518389172a0e045918361026207c40898b7f02ae27342b8834386462ea2089c7611076081c3a084b904461c5c2b485c90cfe141c429810f8de6134c2f386c70b26102a055c37b00aa2dac25c838515ea0a8c1c48b950226) (ReplayFast.packedGroup 6 0x5f205fc46b017d0eb62a88aed056606dc30780b6865b0eb458b42a38546025c196447381e22bf2209c607082511c618581a4879b0d3437483cc81d70874075410d80ee0432234c01b08d10bee1c782fa85430ca4150418f802e063a1bac02314850c361ba830c88df01fc3cd405b81c2016a0a5c2db0295010e25c804285a70074169420982560822236c12d009102362be808c80c313340308de488d301cc927445185e640ea222c07d01023f3a14dc29b236d11066cf8eb9020638f217dc2bf05f510e61ed85bc8853108c05d441586962d4a208c0d507d5102e23589928807130433643ff8aee13340be43f385de05e21adc60706b50fb606884fd0a0241da1f5c0970ca216ea186ca2b0ba20c321f3c70902f90f8e040826e82f301e40bc43a5874a08641aa43dd95321fca1eac27b13610f3649682c4879717fc2ad86310b6d099e39c880d1042099c8ce43c9860e0c040b743c78b62113a1e2c07714ad05162308144878712040c243bf857a004c2338103102e1d2c51840f981f2494407d43bd8e96449c05283fb03be46f20d1c21703450eee2da844e87730ee41dd85c90b9628e21ddc3b9146e17445d043b98b8e17342e78a3c87631c5449b41118b8e15a442988250f4503467968f3309f23ca2021c043053a034408843af8d4e2ccc357422b810e08aa1a1c6e90685050e373914b22721c1c90286df0b120cfc0a184da874f108c00b80310822111428c858907f213bc27343a1836e0672197c4a1065d0e7e0048224873b176c0be439b8e722b72076c4c301d90d962ef851085fb000c1778aa0826b005c00d81351a6906462a885ec826b0d941b4801700060e740c881351af635dc27c89e108c235fa17bc597152904d60c8801706d20d9409a8d99235e367209ac191073a0bdc1b2836905fa004400682e3002e0e7c6db8393132e09741cd8251052605bc11881ed026a45ca1cdc25d060e0c2c0b7823107350e7e24d91af1b75064600b82fd06ca0e74042808305ee00346e18d971b6a35e406f8d6d061621dc2a892c103210e7617e8085002e37141ce82fd01060da400b8d4d1afa1214316439d86ca0e5e00b8dca85ef005c17b836505fa005c00d8dcb1a6a36e404283959b8a35f424d8d9a86cb0bf4008800d05c6005c000838501060e546be8d4d1b360d2c1cb8dd705ee36e41b285190a9235bc17981ff0ef90e5e12d825d072e08c40b780d9073707b48b943978e1e0c1c633439585fa0e1404280171afa37146cd8393849e3b641264385802e006c69a4369802e37521b2c00d19f61434274435783fe46fa1a4c88d02dd0d0e0ff8a90867744cc40f922286570a4c4d783af04a10c8e16e816e8643352c69e8d4301be34fa17ec2e30016455a17bc6451bad0bae4cb816e85c7005c00e8d6285af0b5c00e801b002e349a16bc2d31aba004c6f842d38032005469742a186220f3c16f427d84fa36a400a8f3a84fb007400b8d6084eb18e47a042698c0a279a133c41109aa1112132c547022d09560428264847b0ddc134405f899a017a110c085045508661e783db052d0856235827b0cb5084e00e8c22841b13ac27485a50a6e05f2104c50d1875080e2358c6481db03b48fd41f9855a0a5c1e8826683ef0c04183820083cf0ae409041b58e0e1ccc6638675159d06ce2f1816083631064159819f037210ea0cac30b10ee06464f381a482eb3fe40428e1281ef03dc1b280fe82e3346c18283b1033905a65618ffc82b700840db815380d601942668430829b19a40718664825f162409741358aa20c2c0d089cb0d5503662a580d916ed046e5598160822f04d427641138b6213aa087c7070ccd03ae38b839306d103a625782eb1976123a071c3b30e21030e1e9871081771574448805081730aa430d405f87b20f6c2c2805f0392049c0e58125015f04a4055c0252241029e3028216811f087425880d50bf21d92046c5db098a05f202ec37b23ed015e2c3833b0d81015634f8b9080a312ec171404d87120e041c2837b16462e5457a805516d6013448f805116fe023402b865316e6178c264847e80af0dec1c08b2307122e541c28af500aa2dac026891f00a22dfc04685c90ad21c5c1b083db079e1bdc45488ad115e081c3d6808f0bc61324458812300ae01745bc84ad10b6179c2fc8a8d03ee038c516821480bb33740758b0b151a0e7414d897d108a0c844e6805d158d015e01f821d04420f241e58057151a27345a680e900ba2c2c563823d04a9023e5ca8b7f0dee22ac41288a9107a22b457a8b6b011a19fc2e485690e2e2dcc25983ed08da142c2818131011e347442d408f8b222e2c2ec81f6811b022c05c8b730ca61e8c1ab86f680a30dec026891f00aa2dac1c28af507122e541c08b230bbe014404783cb05362c2c04680b903da2dcc32984b3014e2a3405585f90bf60f545bc40ab8b9a1c5c42d88ad04262e4c2bf8516814f0dec02a8b6b009a247c04680b916e612cc1c48b95070a2bd432985cd011e0a6c58583cb00a21c5c1b083cf015e03a442d821719e622b43028b9703ce1bd2046c37b070a2bd4047829b16160f1c1e580510bbe013448f805516d60e245ca871707b60f3c0468cdd139a2de42568113014e2a3407481230242132408d8b730f061f9a053c3cf06f6177c026891f070a2bd4047829b161633745bc81130542))) (q (q (ReplayFast.packedGroup 6 0x9ec80d4095817a249c075809510220c3457d40eb9202237c47d8903063e03aa05eca13142227d450c8a0b063603aa059c28f18aa0c8a020c04110e102a61cf82f5017a02a40268499073e17b405992310366046a05ec0a90932105c20d853d232902a624c839f044e105c2f68577098a02cc08980a902fa178c0da8161036e155a054c62708fd01361cf849901520f3c1ed83d9017a05940b3826b06f60e240f8804d082e086c26283e70dc1013624c826b0422113c2d784170bda05f4265842d04fe19a4332916f0f820a5c026824e81530e7c05480bd8932264412a80b3078e113c2e985108173004c0e640b3882e13142ed847e815312640b2816704d609540fd81090bc6113a047c49906b6106a02fc7bb0f661d4c3b980a30176196202bc25b04ba05ba02ac2cd0e724672026c05f01520a5413480b900be015c1d9865f052a1b6c30186d7049604dc363816b055a05bc1b08663047606740d2850300aa0ff420b821b123a018c0988029227e08bc70a84b103da12a421e804d016602f40478b3a817b02f437986f10b921c7a05ec8a3115620a4284814f15c2193c59b40b394e629bc4718a6b14b2193404b8e5c809b12bc1b080b3064a0b643ec87df153e1f7441487e30a1222a405e8115009a062417d8a7f14f229ec2e386f283132a44546864f14b501361b0814f03120bec1cc804d05521e920c4cae916b6193c5ab4115822a053c48882fb1231053e2fc8488822b239c17d88e4817b08741118617091223b2059c0bd11ee087405940bd888202f415f8b5915d62d544b983eb16c102f6547804d16f62dd42088af6816724044898921125e0a941db405f852a04dc125805e80af0a5409b824b00ae017e02f82690ba60454288405f89be13cc0d24057849604dc02b83b30cbe1b6c36b816b055a05bc1b0823b0152017c05980b9849604dc3018663052a018405c40b3895e02f40a7867f17022d745d880b31251053e2578b63176a2e6449880b3863202ca05ec67d0cf60c944958b8316be2ecc059c2fb04460aa41c787e480bf02a4331824b026e0a54301805f0166247405cc4170a1502ce14a824b026e143a02fc295026e092c287824b026e015c33186d709ea023c05483b30cbe0a5430186c7055a05bc1b081b904d20694281851d0436017c11784c3016619e45388b43121a104459740b394da1c7c4848b2d01aa0a8a054c3b30cbe0a5436d86d7026e0ab40b78663049613a429c811308da13cc0c4819d08b606dc21a80a909a2079c0f6885c815302a40449156815307b405e838a811f0ecc14a865f095a1b5c25786db026e0ab40b7836104962cfc5a28b47164a2c6c18f838f0a1e023c08384f314e608740548c6b0172243a054c2ad02de0d840db80b90c36243c15281e715ce02a4059408f84960ab41d9816f026e1b5c14a8b1b0a1e1b6c592838f0ad6180c0b58663029e06e413481a50a0629cc28e821b00be2cc448785c7011d143e134819c829f2c6c0b5823b123a105c2818953029e1a545a0450b84d2140a02bc6c100ae15e40d04503833a2b140d244b182ce07c42d944af8e361c5c38c8bb4895b12bc25684b11656018448541158aea045227ac4f5166a2ce433c8b3a89eb140c27a8baa8a0719f433f8bae89eb19ec5d644f38c220a544f3445b84be072a1b9d03d0b2e40ca1b2c137022d061e126824f030e01aa178c13706e50abe0b2815f226a0d92072c2f1069605e2035c00900d6019407282af12950dbe2f68e171c8e152472c851906de38a471c8dfd111e397a1e2ce290c8e3982132c13704c90dbe3238e6103220dbc72343c18412056a1b7ce07042237a403c82111bd200cc09b836f180220e44028e5f155a396408b8e170a32151c4ce8e6105e638e21b7c3c11c5208446f4813512de385c58382e1050a0f143da836f04e10f061088de905120f041088de9047600cc39a86471cc2116c7838e6288b71eec1088de905121c7470b43c19c2e0bf471c436f869638e20a7c31f029d081e279845b22ba1fd439f820706de1ae41e083250dea1a1a1b7c6850d020dbc37a44f38e2e1c6434044f1803e0bd2271c72d0e72206c270c8050d6502ce059812085630ac4126433380f2032207ac7070eae03d435441518102165c0a887bb0faa0ccc23d44cd80fa01cc709449d893a05f2261c4c3099a2bfc33f8b04899b19f433d8b0089872b9c572867915c5130603b8033169112d65f1917d0c1e106a250d1451d110cde19b8d0a8347154496084f501ba1abc4e5870f0345125603f859902a1123e0198e9e891b0bcc4ce448b89fa1d5c8f285190d6225c44e0406f80de0064398447d869620ba228c417083615dc228855904fe3312228c62b19890d160fb824e858326b45a842bb85de114209bc00b148a04da0bbc03300f2300439884f710721db40bb414793ba1db40a34137801604dc85f812b1e7a41e423e848b1f3a0d1481a82ef05821f5401c8fef00ce42bc03e817912f63b0415d820b050a129472391251b550d160058137217e3fbc03e812b1e7a41e423e848b1f3a0b141a287d5041625fa09bc00b1fde002c03390af001a089485d848b1f3a01fc2cc89a70f2a1cec41781dd1d8207f425281368917002c03390af001a04b409490bf1fde3cf483c847d058a1f5c11289a7217511f616790c888f7020432a44778b4a) (ReplayFast.packedGroup 6 0x400a0acc4c5086104be01382f4818743fc87c86e921f502869158166812b0d4438e9179105d023e6e181031da902365bb854b09de04bc276406390421382020c4990082018c20b81910836153c04784cb0185018e113806280df39c400a8d4480c7023424c8041012a018c22b85ed0a3201bc2278417098a116403684d3042211fc31385e10bb602840c48ff31c223fc413d86e90cb621a439d811504dd02862ac84b521aa3fdc76381ff198e1a7c08a835d151e2a4433c8a8680df3e940c48f6a80c7162404a808d09a6010424c82110bda17fc03785b5082e18cc0b080630a32331c050824f02b23dac7fb8e931f9603ac7ed415982b243320b0c1830bd901be2c48095011a134c02089d1073e126410885190bfe16d42ec85d302c213748a5806f02b2393c7a28dff030d01be7498e111e0a01bc7b580331d25061e0ac81e11d8e04347d24183811a134c02085ff0b6a18cc31884990876105a0bfc6471d8902560bf80410932023426985ed092e01b404a8417083a14641088183164e07942478f76830712642c4844f011a17b428c845902fe218c020849909a6125c0368095082e10741088f7710c6123c4ef417f812a02342f685190002006c00b8e011a5205fc4478e1a82ff1264046804109a617b424b85191062462c0bf8e0d04be061a04ac499008202342f68519012a060c0c4c59b02b1060e00d8e0b01be390204ac08d093201042f68417083a146410881830b12166c227845910c6062404a4183893202342f6851902b2060a04ac0951d1906261b58fc6830702340208499082e10745938fc701be429a0acc35123060d0441986ff096e3724336414f89f211a204ac0df1d7502360c481c3093205642278457082e131420e85ed010a025404680410422053c1688182838712640ac84170bda15dc22784c5008210ec12f824f0142331a0c4c49902b2105c2f6844f098a01040c8854f02110566020808d0bda17fc2da8633093206240ac80c3998e030c5604159831201041128095011a17b42ff85b50c66126404282110322053e33784170aee1074663843b014225bc0a781590367006c13d80e2831301041128095011a17b42ff85b50c66126420b8577083a021410886690cca023c14280a1032210ec4b78183829e01340acce5b1bce38dc70280eb1c4d013600d846b0099038e23580e2829f3ee48878edf20b203ac84a414d80f20d8a071c3d707ed02ce3c29056811f010424c86690cca023c071408d811a12644e8841b082e14d40a680b909d5026613d87ec812b025404c808d093202cc20b814d8c56010424c84cb0cd2199420d854701c502ce059849903863dac0208fa513a20844273844f0a8214d45f1835d022a3e840be8f9f0dd2178c2f08a911466073c5c740b98b5611da059c4990b5616940be85350835026624c8099089e010422985ed0bfe0eec2e985d90b12021403689d1073e43048628e451fda09ec1a8826f0f761e4c8a78f3b02ce0b247799076813317b404a8f9b08b2010424c8417044a06442a78227098a01b486090c51c8a3fb413d83510171023624c84170bda150426f808d089d0256059804109320264229844f010a16ac2d284170bda15dc2a380950996053204cc0990bd904260848cc68133126404c84168263131c0a640998a8214d4114854702d6084424c8be308b20104262822508fe01b42f185e1013204565cf8351069a3f6a04cc0991c9e04c4869409986ba04547618ff121a2392483d803303fe0bcc52489f9161202643ea4115822a04c46f0411586ba0454098c27b0171045670883431c9502e613787b30ee6331c0718872816701044e8839f0932084486080b30172115c0368085082e17b426285191fda3afc862847f1c8a07fc01983510bc6176c13d826f0f6a1eec8c587930306075c0d381e102c23cea084c0e30e2219a41e98ace81d70d341f940b98932086c059d0c1008212641088453089e01b404285891fda3afc8628e4503fe0d4413d9184812b05f423f85ff089d010624c84170bda15dc4e88041012a044c8b883c6812b12642f68519044a01b411389d10082025405991970152431c41191028167105c20e80b301d602e4084801b10d60fdc7af89b5100104267f781e11e7903ae723886b1bed02e620b841d017209ec79e80bd803626ec1fb40b990d6432400c89c104f602943aa883881673964059801900363cea059d0bf07ee1ffc3a780b31eb6448c80840b39eae4034280827b2565025624c84170bda15dc28c822500da107411389d10082084422c844f0b1216bc2d4817d085a09fc16b855706de025423590bf1b5611ac0e68ec0812b025405480b307f220048a584d7220502ce86089d51d8502a617680a9218213f486740a989f649ba04acdad1b9a03ac6ed404d96e225a2020c499015208442298417089e16a42d785ed0aee05f426586650e1619a402683c704fe155c64b86db0dae0104059829707c20a640428219021210b40fc83350a320ffc20e858900da0b2409886c7061e06740ac83b9012a0f1405e80b9206641646c48ea3003600ac05f40b981d63a8405c8d84817b02f40758115002636c40a78d92822b04540a782591b25053e2238ad0822b09646d840eb80362c9a05ed0bf0c8e44347718dd104f61a4a04ace2d012a02f413d9069214244740728eec817b)) (q (ReplayFast.packedGroup 6 0x41e2024c12b0091000621c812b012a0a5c2198441022e146429a800107ce04147cf400180023fd41c9825d22de0cac5788056800300041798fef03fe0d2c3be4441888227941f34441a06a191c18f8ff4886710e4219829688730a5c21c80170877191c6eb4439826a005c6c544339c8e004c6d5409584ca0252218c2e31aea0054782441b85c6364c00a8f28882b0b8c6b480151ded0fce1718d85002a3c5a04ac46d01290cbe1ff80131c21025604a829700220cbc68c8347856a0fca197c095052e05fe20a834702fe005c1974415852e04d476043479a82005c7504095812a0a5c008834708360ad420a441b868e02541f9841586363e121a3c09506360d1a1f3cfa3002e35c21a3c095052e3e1409a8f9c812b0a5c008834707ce105415a9029012a191c85440958c8e3fa42ce8289012910561f38347052e0fcc20a864720fe006c71f44159c42006c81043e7868e0a5c1f38da3002e42021f3c347061a0f9a209c017003634b21f3c34707ce0a5c21e8413026a364c7ed84b5002a07fc2ce8f29063a0d7408a89cf1515104e6c1801720410f9e14b83e70823364c0098e32868f0d1c20882ef052e000c1e98d10878b08ec1e2801b21951046323911a8807100c6d9801b1a75100e00980171c9d0ffe6ba801b1a510fae1f58db1003634e21f5c013002e39321a3c34707d6433414b801100360ffc83382b584be2c1c151824f07560c44673833705690ffe1f98e3087d70a5c8668017026a36421f3c01707d50d1e14b83e707fe0d1c14b8fd703fe0d3c2ce889b20da1ba483543ff852e000c17983d31fa60d1e001834687e7097c2008b07110a093a1f3c29707ce0fcc6d881351b1d0fce14b843d0026005400b8f431c9a0c7425a8ff5139e0d7408a81ff1e290f9e14b800305e60f4c1f38d75052e04d46b943eb803604d469543e7852e005c7f743d383fe0d3c2ce81ae852f099414b923b04ca0f4a18cc13706310f86323911287a70f4c14b43d788c2118c73243d380f600d43239113073e432a158c16f051e0ac21ddc29300ad0a5e132829707763b941dec1051dd10eee1dd807b08da42647c88033073e41e215ec2bd08ce25a406b8a30877711b41b2851907760ef40828fc0877b01ec019839f21960bcc4ce8fee877714647de911305e62674809429784ca0eec1de8eeb1d6e0a5c6a68ec105e23b94036846113de0f8214bc03f052e152409683e724710a5e01f8eeb09420a5a1ddc3d300660eec2368f9087770f4c01983bb08da3e721ddc3d307760ef21a3cb0704be0d341a343bb80660eec2368fc2877700ac019807b07760f5a1f3ccfb0c52161405b43bb88c227bc1f08dd71ade0eec41a923887771f5444f83ba87c32c1c142847a877737541a68b510dd20eea1ebc46d1f790f4e1e9907907a60ef414b90cc87a70ef41e9807b120a118484c43d380f648dc14b9114877b0ef41e985471d4e3a3c0258ea087a70ef468c43d1841a0f1e09b84e8877b0f1c01983bc878f40d403d839f20c10c6613c8318877b11b47c243bb8d2e1b420d8d1cd03610ee60068318826704b409940e38036038a120c01b04810a96000911e841f04a4107406f85c601ba032c6490549007e00f8064874304a41d043b7897e104a1d9c01b077906c609481b0875b01f420a439f8016138a1cecf9d1b56198479e42c1850a44e4160438f938a35a21c6c35104ad0e261c48d430066359a1c4c02b005a3a0209dc5270273000409d876909b204e48aa40f99b8e03e21c3ce392366366a107c20f1005034606883ed09f6425a1bdc7391042118c51a83e886e73e7c0828fa286df148c2928fa286d736b40828db086c3192486d435b805e352a1a0c64921090cd63838387061d081e22f8206865f191c6a943258c6a15242d684e9016e02748ec83d1014d0c8e3838403021d0c7e14482fc820301dc01a81008267152c5bb813317990c6690683188637191c7e04319822e15040be430f8e0e1b3c36f85d70df90c36323909c8607191c86542fb8c8e43f2176c59908e90446259811082030d2c08040e18e72038216cc64921c508ae09b822a844304dc11042d180823f72166c0731bbd028627784d50141049653a843902490afe6828cb2836b08d424f81b48573182452941bb837602da156c647222d0a9632390ec82b3056406342a3826e0e3214cc70722d5038641083e880b70c2c02d800901c10a5e1a68081154609fe4c38b5284f3169c4f8426b869a3f22130c26f04b32ca491142558c060eba129d14b13b9071604081c502b9068e2a886fb03462f34181843280ab13e402a424b805e2ada114c6491ff9089e230809281d319642f580e8844b146439e41958102138a079c19d192e0682070c25101c22bb42a881c3001e03cc3078194809f0684129804e843715446398cfb0b0e1aaa109c7fb0425084630282b2841f154457683ad01e20aca05fc01b017d05f60be832f231108363838bcd0afe0eba08ec4bd0739019608e826100c907ee242916083f3180c35741e786e640c20f2c43100d107861a5850483af46ec39840b7816e067a0e7c4eb04f213b20e6c08104e1070e2a881a4832308342d584ea8313113c0c3c4930939060e1a782c4824f04b42a2820f013902d616783cc816302c40d240538572132405a8053024d05860b0834b06a242220b0cfdd069a) (ReplayFast.packedGroup 6 0xbc6a444538b2e44ca228c041180d113e1a68224888f090c5a844418c9243ba21cc04121fd0bee17d804100c910de02090f4865f165c1a68258852300741484171825205c218ac001062903e607c832e82770bcc09d43d380f20f4a1c3c03b070d10ce21e804a811b04b4046414789fa051a218c4871072477a12cc25922bd10b642b83fa882b1624911411b8a1a046a209c5b107e9104600091ee84d304b413443f58e0e0fd427543ff8e0e26ba133c1631aa108fe018842304ce063c204823e87eb48142ee8a5283df07bc0e743f18f4214aa092c125174629d21f7c265163d0f9e0188d3c84ff09fc5a843d38102323a1e2c51907c90ee603c801302f50ede240880b07e10ea6131832b05610e9e23190b082e306dc1fa8170872701040254387806600b46a3437d8c8a444a124c08721b5014e124805286f742141bbc64521390dce32290a286cb456c1afc40924d90cb6038835e84930a54643849f049230b4196435f88d6063a1a3c34d05590c7e235807313bd098e01083370662098c44384370afa054a138c72d096e09c207dd12d1aa1021e32290fc80a71f0c043849f052a08d407d805304990af609682bc828f0b3c0a3431b89fa49d218cc62903950bf64068821100a0e9a134c54b10ee0af4134847085830074931404f8a320c2c0279276857b152c276425384a63e520c2c46700320612156c073044a004c39b4271869a09c41608730844b01cc947420f80e6006439b896883df02e4286819083873514019838e80f701ec56d419b80561242072c34b0056124407240f58d6a3afa025c04b200e012c0cd80f50102404c230925713c1038600d80e0835700d48e1419b80963fba0bdc0331cf6359400388210f761d2c15e40f580960004806404b81ea012c846414185c2089209fc247048a25ea07ac04b01ea050485d90fb09f205ec91e922f0faa0d2c09f91d282f742ec06f801d1f620bec1078f4e8283012c826807d227903d6025800121e9012e02580f5131610740a090790016166401f8179070d050618f80f5809603d4252898b12f22c3c216851902f605020bec01b195905ee00591b312f2146442f8833103644ac2cc83e91cb9050642f88390fae20cc25b807f13ca05041a58a4a828320cc40d903b069632cc0cd413f848e0b1a07ac04b174e03d4000800b236601fc88184611cb2006c13d89ef0fd903d600084a5206643041a58647218603740bd8e4509ca11443ed404b81ea012c09f9099235e426a09fc04b20f103d618f804b80960c9407a813f01be05040be8ee51d1211841078aaf13ad05f606f807f006a269c506817d235e3efc1078f5e82fb3ef41078f5c8283012c19280f5027e037c00587470b3201fc4d189a7085a1e543eb81ef06360d3c0ee82c703fa0b840e18f84827f3b043a3859900fe0504960817d0c66268c4d381ef0f2a1f5c0d590cd069e0c640c181db1f3a04fc1078f3c82831d1c2cc807f1346269c21687950fae07bc81e834f030620bc0ed8f7d15da083c2408f170282324a0f7c70719660edc1d740f580960c9407a81ef0c8e444c8d782ac83df4184080d1af20c503d6181903480970c9c192834700023b74025800102020a2400e82fd1f6e083c7ab404b8e8e4b040be800100164164230804b003a006c78e8e27041e07bc7c181ff069606f42c487cf240a1b3c2ee837d227e460407a404b8002012a1a3c001064a02ca193c001217d0c9612f8392863f0004849431b9f0e2bb41078481154a3c9a18cc07f05de0f4a025c04b0a521544193417182e2007c0b7400188da000207cc01707fd000600084a301f10a8e2ce835109c90a5e2358a3082f3006c0bc41e1869a0d2c7bc419b81023f2c81e90370b3a1c8423740f981f242740cd80f90c8e40a207cc2a3052e066c189835d1f0a0784020800113161af44bc85410a6a0c647eb907120a6167402090531fae262c252903b02fe38bc041817b01f10c660f0804105e629248268b4f0fa20be40f0868b1fa630a4833429783360a5c151c2a306350aee00d837a854700043238137202e10bc14583c4852f4194020904d020a4182132c08100fa401a0cdc6b5000105fe1f4881d10421e4489c8e6e82f3118c89883e881cb0eb43ea872e81b70cdc8b740018082036c072800104ca0bea08bc4ef13190396072800104ca43f2072c0e5000204dc236868902f2045c28c908d1f6242ec09a848d200d05e6011834681cb000482640db80023b5a065c03301950256044800e80c300546d5405d88261042000c265052e05fc02e874500ba05fc000829700223ca483f80191c660c644f2405d82fe0a5c02e91c9052e05fc948805d82fe000414b8011063205e400e805d08da3bfc7358f8501ca3bc202ec29702f20074008809500020c640bf816b06be12d4189813705460d941dc85410c66169c2ea8f0b0336036c37186dd07520d542c6805d06ee08e403082bb03fe346215dca7907de29da0bcc29700220254000831908da04dc15183650772150431985a70336036c371833f06e60aec4f2903b02f23b1218cc46d056905fe0008319012901265f1920309d9000604a829700020b8c037841b02fe10540248431063e36c400a8f42863f0bcc74e8393050a096c12e825115822b4c188417f825a0c92024c41507e60c7c2184001852e05fc02484390002)))) (q (q (q (ReplayFast.packedGroup 6 0xbc6fd8370818310cc040803d05a606040c280c10152440c55f90c681830204233827b01d2030402f8969048a090c27b82cf04b2373a0c2c433010200f41ad907901a22afa0c0c0811cba10cc69a8e590496391a00cc03d059a19240f183a5068243a400c80810c9209ec07480c100be25a41228243074e13da074c0810c9200bc0c0882110d2020400c80070e96119c13d820f030a0f54074913283c7192472940c9800203c4064836081e3000417740c98c9200041cb8081007a06641c283a7019203c413d90e881e300042698ef303c603c21d3c2cf21d50e9623383a6872f00047294385800242121b4c2cf0a020f321adc03d05ae425c84a8d9920ee0fb491a433b80f203aa18fc2e31b4e0b8c8bf430d9ebe3d748d78f0a84b3376c55b8dae83b308ec68c83e103b209620d5c46103550c26324823b21c6301c86d90e903b20b320e3c639038d0bbe01e82cc85b300744278adc859b19247a442598c8e3d820e2c4fd038909562cb8430848301cc72840c381860242114cde5018d084600a8da483df1404343419982da37cc00e8e4282db006c00c8f368257050c34340eb80fa0b32057c5b105790256112807304f611ac0cc403d807a000432490af015e00f40958001012a01940f791b301d627640b641ef807a00043249085012a110487480af007e394c00d846b04f6113c0398a5100bd07961648ef2823706fc0958631023505b615e8b770a96084452741459a0a04ac0f740af807a000432490af0c9200f400090850c92051401e8001012a43a42208db9069a00bc00b82ad1ca602bc7d5842f0451052615e8b770186293a0a2c03d0002025411d86490882301c6dc908502da42ba091c12303c9030e31485ff04a9016602090ae807b030c01e8058818701640618041056d030e02c80c3008219248428649087a05144ec8148828b1924014800b087a0902061c64900b2043c0058059012a00a4097800b0f86192421e823b08a20e141208a510871016604a805921ea192485f90932212438c09f804b072d016604a82d90186192402c8145213643ac09f804b06d105162cb84f9028a057484c4059a22a016488c40c385b2025409b80c30052432486390cd20f2165c1a6912104b23b0216cc095026e030c01490bb06c2423487f804b224237140b68ed68547118419d416d802e294202cc14509f2020495780588187025416c80c3017e05b472e8e591cc6165c0a28e5e82db02540b6910922060a8c806416d80360bbc2cb845302f205b43248821083a4444875873b131609ec35f8ee685df025488c91652031030e72b90f50036025487d90f9018613e4235842d04290b6685d90bf1c8e025486690c9218e119c37484530e2621ea09fc081069a04fc1a680811546090c5a9415d869a165c0ae83b510721ee43eb844708f5091e01a845700963b2210cc01b063d06661d987b2812b02540958199036316c400083f500c9066604a80010c9204ac11d80f10362086403290e907a20fd41d2854b08c202042c491b31f5644cc0cc8db88433025400090ae81e300040d890af21d203c4729420780ea0aea0d8c00106c103c6040801b01e2018c122873881e3020400d89690e76018a04ac0f1012a424a087c041210903c604a80f1021e06c43ac830c8363426484d8eb7008213e401a804b211a48cc6cd41738096365a078c09520f102ce01a835a812b0254087823b02e602cc85f800b086600a411d80f12242440c6e58707043211840178017078619b2078d0bf001610cc01481b101e21d640d191031dba39640bd8fb682e7025421b810e825313c402540f18036005c69940bf88c2118c72e4095821e02fc078809502520bbc0058029224210cc10382470c8e0b640b9420782520bbc363802f0c8e081c0b9911c85df005c219843a848f191c6ee4129810210cc12381290d121b1c017820702e64442103c0810e7221fc402883909f214ac90b888f238e283c26d84270bd232441034247810210cc00b81299ba62ac46ea409581e2002c01481b1012a02fc087843302520bbc0178309048a091c74e43099afe04146c042ef920a191c1eb41298036005c1f581051a6d02560878759017e03c4014843d00160252078c02901e204a4144c137224104a60948302843704147fa4129817e043c078843301ba3e747238dab1fde004c21740f1817e03c47ce8ec105de0a2474e8fee81e3043c05f8433005204a400780f1060502fe0878041017e42ec7d880df200d06c6036800e817f043c0148129001e02fc042804b05f603c60948aed0aa2086c0d8830908e502fe08783af008204a4014800f017e0bec576855101e206c205fc04b05f6115c37d841d017d0ebe85d8041021d090687590e921b6394c27c87c304823b3205fd0f91cae02fc76b41499f56052486d42bf85d21fa215bc649215d06060178180829f02041db89b6821f0194324810f215e438c0da836121d643a48d78228821f1924014823b075e1c1c0a78219010a341458982bf021e0adc33b414f8476301c01a90e921d6438c857814f1ca50ebe11d83a5843209d215bc963056d086610c83a5061d09d638383230cda09d42538607075d11b600d80730e69117e0828dba88b700d40178d4e85b300d40178d5281d708ec3248441180e42140758faa807b010416c4039807a00e471d4457806a) (ReplayFast.packedGroup 6 0x1b942eb8860826704dc8d98d168127024c230906081273a9424283fd012620648ac82691d4a10f4099823304ea3f4c14284c084d3415c080d06102023f4a097c137025d096609b84f0819303248c841dd800235ea0a3c01d028d07260e4916e825b18a40964077806601da08dc01b08150086010811a824f19240ee4035806a049a12bc019209908fe00b823e82f701d40bd425580020f02125c35704ad002e0058f20848f13f405a424580a63b720e4c1c90af61062116c22d049e0e8c1264243883a069c5d241d38c924132070c1d301c10906374827b0b8a113a119c0191f09083e7c780011f1507f60fe8207808241320fed02120c60d3c2cd9223092a227a0f7c99b008240ba0f5c43d009636146c68081255e078e27c906283a7033401b8387005635aa0c0c0370056369203fd04500fe16740c09223113e44b42218461205d06061a7902282fb412403a84630036410c0be844304f6060443388690ea61cec052822503a63f320c0c07508c6110c2c4887b0dce4814082904682fb410c231801b102e20843a591270ee61cec0be83fb0ad209ec1128969146219641428391053a12e4337867310da21d433487c70fd6120414683bf0855003e12783bb04a1002e0008f1d0016118421e800f120a012c6ac802b1d4a0a2c0c0400f80da01d400780271bd906066f681810b323c020eec64520c9076e00c9022839f04dc00741af80e609ec1304183880e1ce20c0c46302f22aac2984141828207f41d082b305c20f120a0d1a3028206ba09dc13b05e6149401d813da49213dc09e858a828f13ec4c6410b84f6005c3ba83fb0ffe1d3c25b8a31136209b4112810b0aba0e444ba406fa096118482c404f839e013c02d8393039e3b9c09b81c500de00440048029046606041278eaf1d7e35147418e7105c206a44d4406f9dce003c03682af00de060c7578ebf1a8a3a0c0a38e70830701b477383211642060a0e2c33701b6072429d41839dba0e6c0c1802d1d15060e1cd92af005a07120c0c1351dce04dc007802709423b741cd804107a5013e0e781371dba013c011825f0d362c1c0ec9277055627a4200917b030206fc0b381238a2218cc091404f9d823b9c09b84f9026a076c3fe88010e92452c7668d4d030647ac152804f111d076e8f6852a83b3097c1a2869a839f3b9c76e91ef1d8201047728ed7235e3a6a0e2c0411d0d06d667d88ff0629060e6a68ec11dba489474440678362060c1ae81c505e23b9c75b80011a9a3bac1a786e900ce10d40da81cf23e22db20c1c1831dad07160c18ed7010a37a400c8ea51d6e00048f782691aa23a24760803b08d9060e75b807f038a16741a780191dce488c44f88a10f2644b439d87d703ba076c23782c703060e642e7836d08ce0b3c0f587970f8e1c743f68277051907160d88eea836b108c76041b1800a0712070c38707ce3a12002c0e1000a000409b91ef0e0e0f444d789970826152c14281b50362093c04482e105e20e1c1c4920112f5071e7678ebd009a378a070c00103b23af40e281c71d9204dc8f783f5037616246f184cd01c107667608067038a071c76b8ee50002081c6f481bb0779071e00085b1026e0fd48f7413f826e04fa0e2c001180d067618c821681df265c4c0816f05fe0712006c00d01de06720e2c98100ae093a0ddc275051e06c40dac25d057d06c69098287035b1c1c01387e9040208e411e8ad880ef01dc0d6412d825a14e40dd41ab803a469a0c2c539033d0606934917b038e25920b9cb070526097c1278ba705620b7434d820106f2233c19a831082bb0b3c00e84f6828b0d441354143802a071209fc5b1000213b408985750ab6189c15c4127806e00cc7bf410f80ea05e420380e081e3020403c8ec881d301e403e8e9081a302140a240c983962be429f86aa8183020412040b396ee0af40938a4e80b31be48f889f0807b17a41ee402fa0e610cc6c94019803200bc0598059008210f417d8649007a08ec87190eb21d20b341678369003a11040da848b08a20b8401a928c80b3192402c8018816700bc3248019007a0004059813721d643a40d882cd06d21102059c001056d00be00c8649021d006601e8649003200bc12383611e9e43ec01e804b063e02cc167875d200d02ce000909120ea3acc16c908a805f006404080e9018203240178433007a3cf4171818108c23d72017c02f0866020401e80b301a2454c0ec80f1255e116a078c01d156e001c398911110aa050c16781ee81a33b046d590c90606005416781a306663e72059c433007a42fc13e80b3220a14048e39102805f10cc83c803d1e5e424c6cd8eb7005e4adc84c40c9807a192418490ae818303a40688433010200f407880c9010210cc078803d018204fc8668eeb22320b6488440c184fa005406040f1807a3cbc84f90931b36095484d40d18c9200f4068908481d3020400080f10c9243ac76690af035643a2068c649059a42bc877801d027d032673c8f571ebe3d8c1978f5c818337540608dd8803302a400c40c189fa0572054c1370515006601e80c9003202a472b90f91e9e09ec87d80c1059e3bcc80340c1807a05cc83c802f01a211a2054c3610033032401e8081003210cc06082d701d2061479f8f5901522afa0c2c4670866020401e81819ac63cf47ab8f5f005e4a1a074c03d05ae37d46938df11bf2)) (q (ReplayFast.packedGroup 6 0x84033803b027e088413890cc827f032c093807900fe0084033803b2176121489b858905a643341c68fee824f032c01c80a91d81032e01c812f0195049604282591a0a03440c88a1b0249032e01080390152019c01d80cb1dca065476b40cb8042019c03c9227019600d46a8900681970084949807900fe00d4033803b032a121415d91371ba6162412f82d305ce032a03fc035004200e4060807f0152019c01d8645082220246eb9113222e01e4949839f031e22840438459027e021422a8339082a446a060c027056901fe0108645006a04d48654039807200d403f8011018203e612f8b07049e28bc44240c1804200e403f864507d501fe01c80c1003600d403f825f049e0c041788b0700d60464170828500060d8c0b990cc818300d403f825f049e0c041788b0700d6046417082850072000c0b983631cc501fe01c8035026a0084033803b00fe100c04dd0c71b560d1c723407f827e00e401a8135004203e41a58001024e09d41698005050a16240fd90ba8073026c010806700fe489c3dd8039218e02647f7409b81360084033803b00fe489c3dd8039057243e404c9006813700e403f80c10042019c01d92270f76000404d8dd3043202640b4409b8042019c01d8007224e080c211872d0f1e0fe40c784ef08b209a455d858905ce404c04d85be81e3444c1018dd681830084033803b006a097c065834b069a406408984ef08d2404a03fc0730073391c0338021007600e4003912700fe03042118e631cba0fdc1fc819508b213bc55d8e56818300e401a802100ce00ec69a825f0d3a032a03fc039006a008403392270faa0d3401d827e8073020403c80351cae014c6f44021806a0304029800100fe03c4060843d006a019c6f1803300f200e412f8023039e05d41a580cb033200840a981a71aa2093c3bd82e12395032e44b8b52807301fc00080f1006a00e409a8e428073000403f80f11c260d2c03c8067006600d43988b53019644e41428e5507fe00e2078c12f01830004060817b215d030600080c1015203c20bdc17b200e019c000817b006a01fc72880a91d9200cc0be8135163d05f6013800104be073c583824f02ea0a14425417b82f600d400083251ff905ee03f803500ce00040bd8d3102fa02a41c3417d826a00041cf8dba82f700d409a8067005a05b6000839f21d100e60008161007101fe000817d00fe05b409f90aa82db05f400090b100fe022c01a8067024e06c41dc817b1b4a05b4200817282fb0004874801b00fe00d4033813f024e436c0bd81b0824f0a548b5832b0e0e120a03fc00100fe01cc01a8067216e43cc0b0801b04f616fc584803305c2321c769407f800242bc87490eb08d6090201ac01900fe00d4093813f20cd049e831906103de38a42d0824080ff04bc01ac0670002049c00c904d006a3f34000834b1c4a40bc0be817e806b049c0008019209a020403f803520860e7c8174035800202a401a407f824e000400c807f1e320074817407f824e00640008fcd0696410c826806700fe412413c902f002e11846c382871d4a01240ff81bd0b12069406682d3208e0c4c2ad82f30c5611e453c41278c92418c82681d31336049c6c5805f20ce41841a682a30b3a3f4a0e9c06703a6078401d80810e7208cc4cd818f087e0aea119c0190076020489b84851d4a1cb440d9133133602a405f41e1802e266a033c3091f620c0c18881e11d16019c73f41e180f200040f0831101c23e7411981350e6a35447b9431180a608ca0f0c001061207847d38019004604fc7c2828f1f5a097c5838e85049e0a14170814c83c30c2401181e1174e0a3c12b41e1861200641888f7d1f323a0c12f8079049a093c14282e1027e0782188c0191f0a0c24011800104be073c0368b07049e0a1417081e1036200dc09f8fb502ba3be41318172827f0b3409f41e183c225ea115d04d0456419a184c3091f3a0c4409a825f160e093c14282e11d3a3dca188c3091f3a0c0c7de808108c229040c78e89174e35ba184cf850c920c0e0008faa80c3018479e421185c6084479b42ff8e6244e401cc72f16a500d601a80391d4907e60008eb0812302442a181f885fb00c40168fa885f7041c14542f584ba0cc411c42af80020aba177c7ff07ee0b66203872c841b166410689a1081a25b2106c40f06bd06167e6904d235e410a0a4c54b16ee08340a4417d8b3a05f209bc13703090abe09b82ae85a704dc1fa4195826e065204ac1370129030e09b80c2825304dc09442cd826e104a163c13707510afe09b8e6c84c704dc13142bb826e0bf2024c137009102de09b80b6815704dc05542b9826e0aea050c137014103ce09b80f2832304dc0c840b1826e02c2031c13700c50ade09b82f4812304dc0484113826e044a153c137054d027609b809c829704dc0a5411f826e047a08cc13702310aae09b8af0820f04dc08342a5826e45ca147c1370f850a2e09b91f8850f04dc8d94277826e4702137c1370ba909b609b915684d704dc1a941a1826e06820b2c13702c909a609b84ea834b04dc276419f826e067a0b3c1370349057e09b815e829f04dc0b34133826e44fa066c1370c6213ac276850d2451024e7668ee500ce3a6a03acab920c9017e09b8093026646cc714801b026e46cc71480750e0e033401f906104f6017c0a7826f050a0cfc33383230dbe) (ReplayFast.packedGroup 6 0x129c02e80f305c225ec0b0811505ce010c1724089801202bc0e78071006a01fc2a2853913e202240c48187013101fe01a81a480e300d40d28295015e1514008403980420dda01ac08d007200240e7807f00e20cac0448295174e120c01a8a07135d01c603f8997012e01c45d381b706e901c604b807f011a00e400480a704a2093407782dd039e022403881f10b6e180c8b5407182be053c0c98a4f054e18ac03840a780fe00240e780391331025e195807f0012073c01c8999090501fe046803923e20d7403180c100fe0c742db862b0c02180c663407fa3e200e4046835d00c6030401080a900fd018e05480ef13020a04053819f04d6024c031869b0161024e14082dd03da0e2a046c03923e2002400085ff011a073c062835d07961764077828107160b74031407f883601fa046c001011a00240e780390bfe2604388916b011100e600485ab0b4a00e4049825f04b207d4127819701f1024e01c84df1a4616942d5805323e20024000843500ba00844c08539132e073c15b80110e22085c0c380b90896048414284a900a200240e7806d06ba00040b0897b05c2093c118822f012602dc05e809723dd02f6490892311ce246c492856b0d1e172410e85f907320ec204bc22301aa2a4c52d8a91150e2a0c38a85f70ca6025c08840b7800213d45778b6f16fa194c87840938002071c5408b6701aa245202ec001086a0d74029800906b2265c15b812106ee05840fc8d951c6a040c48a40398b5600e4142801080730d742d5805323e2162400483c709de01740778981016e073c15b8711042e0bec036844d0cca059c15982dd02ae19bc170838b04e6024c4bd8115026a00e2049c00100a243bc875909902c2098202ec0530b12002401082b701f201740288092813304c40844093804200042698161041e07e44f182d080230cac49940098046009c0048011131e0a5407b8a0722d5004600880010132421404991ee8133009c028407f8002038404c807e8177067407940af804200041bd4099804200041bb9099032a41ca031c0630462093a046c02106f5018e00082a1060a08c411b8083011a263c0318153042e04da031c237039e01b4118898f06520b7c1c182d5047a0b8416480010132001437185b1014a084405790af00c60922057c00121d1018e0008063073e1f5c01582c31b29029601b86451012021c8898061032902661508231049a0a144c7808d06520b7c1c0837f05c20b546658099015e331c33284cf159e0292057c08d000203b40578269019a481c08e84a70db20142057c00112c60296063805081330004842800121de05348f740519c3220240288376811b18a42a2828a8107065c17d407181fa03fc04180e680a3008406c837d00870144038808d09fe140404c89690086089204cc27b00e611ac00d87bb0f661d4c3b98a31014a085432c855d0dde1122021c07308d6006c057839100a2023428084ff0c9209ec039846b00e2006c51880a5053a0d9c0f487970f3a1f1c3a08509051a15741ea804301c50146235801b00e609ec02880bd014a1d3c16c4051811a01cc235801b00a20854433820523e60fda028c27b00e611ac00d8099145622ac0c7874101760fdc07182190ffe00dc3a78051146102ee51588ab0a121d04039846b031e09ec00d841f0086046c518875310ce0a7c32c404384f601cc02187bb0f66058c3b980510cb1010e13d807312d2010c39a88670aba196204cc27b00e611ac00d80bb146202640718659030621a205dc07308d6006c057c74f05dd0266039846b003602641fb80af01760892057c01b08d602641fb8073015e02ee8f987ba815f1b2c366801b08d602641fb842112d210a425d87170b96087c06b80d30aba21d442d9293080a17f204cc2a900361ffc40284b712d208941c880190aba21b43e392930519023613d807308d6006c1fd87750ffe20143a78a310032042c94980ba80e3191404c8071011a0364889409980e2023406c827b08d602bc12f825501961eec04c909c81971d4c8a88f60815f0cb4038808d01b202bc3dd820501e102be04c8da0811b023401080cb213d02360108f910076426400d8469032a13bc089908c80e301c40108019011a00ec7bd408d811a032c00c9067003611a40ca84ef02264132046c021003240aa038c0190196419c038904d0456044c05781b109de41ac01b87f880e301c400d8463011a01c400d906b205a018c39d80988197032c2ce810e819701c400d84d306a2032c13d846b044a1eec3d98753040a1dcc05180a522a20fdc1fd82150cb212e42e584210dd20aa42838465107d032e0658127003240ac06c8372824f049c06580d90036021c038800100a6099c8f7412780324182065c0211f22006c01d926704f6426204ec10722dd024e049834d21dd024e03c82ff005636e203fc07f211901d6000814900c9019e000806580ca01d201cc2e505ce11ac3ba4035813a0f1a010c03500fe00e40138001019604fc010813504be0764583824f066208b416e8307024e05ba010c001006a008401c80a900fe032c09f809300ce3fbc1a581ff01a242ec24286190496162416990cc827f04fc013800100c2097c0ec824f06620b540618307023206b40a981558c6216dc066413f84b2018609a8060824f027c00f8069020e05540ac40cb824e01e406580350072))) (q (q (ReplayFast.packedGroup 6 0x166400180fb07d1010e01a801f001e00a48558e512106004486e4035806a003c7fe40358002403400180171fde04d4014801f006a015480a40398002372c02a8dd4806b020403c80eb051e322a009c01300e60bfa012c00f20e5007e00080170052007c01182ab05ba07b414081b9015204cc11c85110c66176c114402381de000a00fc017001e008c00f80a901c1008e01483d905ba07b4152401f8002007c001802500ae005c0078029131e00e408f8239009e09cc100814b03820cf41aa84ef05c201e4011803520f222647f5403980060b6c17540258656000a011c135004605a41fc880518023a6a011cfc523a60d64533401f803e00940148231004500960018025049900d60008809217e3fbc7ce9079061e14941f290cc804b000c014801f00460b6c155802507560baa012c00305260d22011c00102ca47a40af401f802e036c0014017801e000c014825f160e25bc13183ab002e080434d82dd02e205bc04f801f00d206fc0568158802f000c58382f104be003c03581bf0002097c0148997174e0b1c16e869b13d2048c099400f8726000c0118001000602ac00b8025057e265c0079079036a18e489a814b1c2a072424082ab02de0a4c12882e1000242fc7f7886521750096000800301de265c15582dd03da0a040dc81330a2218cc2ed923e801300240e140178002000c09a82bf0156005c8468fe321263adc6838d9a802f00040018135057e02ac00b900d21ea3b740728dca802f000c09a82bf015609b40368395002e3a6c015839b2029005e24d8d510a363b5a007c997038a003c1e782ab002d003e4cb83c9001d005e0148017039205bc16e82ae804709b4020818a802f0f6414182f4801300b41c740038032000c10380030012001400b80230102078c4f04017802e07aa011c00908c2000c7ea800507be418a004c019204200640048fcb0032000c020904d1c460c9c1a585990043139481b40098032000c1938041209a10cc00490671f9616641a580ab1d4a00946c289e520761c1c0d18f8508fa1e343c7915904ee077c08681ff008e18642408b8d00ed00267e581fd206d000e00c8005000601cc00180091336006c01040038012266c81480050012000c7e9807d0043015483140038012000c00b80651c523f4c6c5834b01be3e1412c904d0b32017c0a090668013008471282bf0012418a010c02903b640bc7e6904300230d2c13d81e501290026000902f030a40fa003c02b005a3a9406e8f84800b415c000c001000a266c00480050032001c78f8023000a0064752904d0002418c01a90608013002400c800503de001400c82cd20ce051483180071e3e001401180191d4a000401b8079035640a2000c007000a008c00c8ea500f20004821902f1e320074004902300420af45bb858909de063482682cd20ce02d483140078002001c0028064800f001400c9061000a00648318001000e00845bb854b057a08242e985890022413406882cd030e00e4833835d069601643748b8916fa06bc2048e24802310f40088020800f00640034035844e44a455a40238032001c0108035000e02a401080050002008c01480650a962ddc15e83d10ba6481c059847f046900e600280011c1a3f2c0218fcc806b0a3c008c00500e900260028066800f40a4002c011015200140088027000e0c1c0fb80c30012012401a825b00ae073c0288039002204bc0028001037500d60248009000a0044013800703ee030c1808307006a08e41ed8051242206b401c4049800a0364003830100120464008802701860c1c000825f04b2054c00f81ad02a90026002800706020c1c008800903b20b741584009800a004406c800706020c1c04e82ab05d5001e00280d9004200444b78007063a034400080e1012203a402481bb06b20d7402c85b7001209a409a8116800f001406c80110042009c909809101d2012400080e1049e097412d80570fd208041ae841b06b2001c89380510df200241fc812509de16dc13440398022031401c81a480a3004431981f304de48fa01cc011018a48a41344035804e0c040fb8e2a8023001406c8021070a001406c8021002238e402190988023001406c802120f100260108f891fb60454757908120f60d0c83e4005800a0144004800505e22c1c12f802301f201ac12782550105002600880050012000412481131ffa13bc01a90e91ca642bc09a81d0806b08146a89084802300140048001087a421402e8135017e004427783fb040a35447fe4011800202041348ffd0b122c546a840058002001401090850072001600880090152001411080ef006a0aac0528062806b00d4031c0110012088400082490442000402e8135004e073c03680a9000a05b4015845f1b7d017600090b1216a04148554035801202a400280370022009c0e7803504a20a14036837700ba202409a8b5280bb0d2c4b5403581de0a0401380110012041c1ec81cb05ba08e411080a905d21f044d781a50db61b5c0314011804e02a4000825f0182093c096815b0106054a004c001001200d4008825f049e06940668153032e030407c4011806a002405780ef1302073c038807f0a8a1c441348011010a0d7402e8633240e1be4049405d8002129c6634011815e01fc2a28011050a00d413489810e2214e40388009039e01b407783d90002022490381cb198e) (ReplayFast.packedGroup 6 0x2e35a8012800f001c0059078800f005c00c8101000d005e00b8256800f000400c80068037005c83a4007800e409a00bc04100270014008d085001f003c03e80790102002c0028e9500a6436a007c005215e0004002800f21da438c009800d09f643ac008800c80270004006800b000a36e4871896f215e43ac1708016801f002c002801b24ee097c6dc8013001a003c27d801d003e0fec1fc800b003605ac344800519da33c42128427004237f47fe4021801a13ec00291b509b2170401e401f8016006c93b825f04ba0c2c009800d001e13ec00188012296136428c80c90341006e00f801b0026003400784fb003a1a24005823b000a0084070814703ae0a443988fab084a109c2e0914b19da33c432584d90a42216a010c0210faa002c0028c8705320b845a890ee8043007c006800504163eaa00fc01b0026003400784fb003a002c0028d6b1b7a0b3c0bb8d4700a60a646da82f71b81006e009800d001e002c0028b0712de0a14170897b0696400400bc01d1352090c109400f8002004c006800b000a005c7d4801b1b6e25bc5d390e505c2003c765401b8002001400b800d0026007400582fd1c3a0bfa00bc001000a0034009801d0016473c93b88771d96097c1428db700560eb47fd4013800200148568005002642dc00680052166091c8584013801a002c002800305323af4009825f12de49dc4cb832b21660c047cb82cf09fa06b40cc81768027001400582991d7a003400182111b4a00ac398885921660b3c27e812a801f00cc0ae400d8002004c00683930016003c00186b5002e3d346af8f391cea01e4015839b1ea5005e000800b001a1ad400983930006005c6b08e7701ca3c2200bc00b001a126c0018f0a8027000400683930016003c00181351e7209f424d8f04801f0104006c00500063d22005c019000f0004001800d000e419c00583271e2e01040f3834d209a012c6c2800f0042388a007c02705123a94015814320c5002e000800b000e419c006800f209a020444190568017003400180130016081a009c2e3003604a46f64007801a003c82680070026005c9519060802f000c78b800d0026001c007804b07e6279481d875920c6068c75282cf02ee3e12009c00100061ef2003c001000640cc3bc80010006003400784450096362481983f3002641740378007141d004e00080031e3a0034007844500963624819906300230b3c02287d510fa0b2a007c041001b00147e6800500063c6400682cf20c5003600080050696000c78c903f205e13ec00e91e7058a41343ea87d70ede19748a080851c49001600286490006003c008803f00060184006802520f10036008803f0006018400b801f00a6004c0028031004a3cf48648253001a008c5b48f9c804b004401880130e72001400191532339008e04d90cc803f19140018f61002600141608808802f007c0028011007e000c05482d7002e007c64382e100260014008803f00060b0440491cf1f3a14941ce401f8006004401f802500460b5c009801f00090096009800500063d3c16090ba8047004c00280110006008c11f8f3c8047004c0028011007e000c00a82c1041a008c4b5800d804e3e74185887724ee260407981cf04ba02ec00681ca8047004400980050582094c8644013800a19240018013001f003c78f401380f2020400280110006004c76b8f4f010e473c7d8854d2175004e03c807d00a63a6a002c0010c920014009808100f2091487a40138002004401880031eae1924002801521262b5417f40118002000c00880131eae372c178896f174e42fc036910505c23b74849803702b9004e00886450006004c6b18dd71b36008c6a68053239e321c6e28d6f05c2020401d8525027204f2011c0130006358c03c82c11b55004e008800305e22e9c036801304b2008c160830d1e9d008e008801304b2097c7f788091d8242ec77a832524ee3e4200fc01705823fbc76082ed2175005e0018f4f041a3c2a009c01112de0b84178806d160e097c001806b034e005c0098f3d00aa3d7a00bc0032522006c1608df680270b0486489a920f1004632480031e3e0014007c99b0c920b04036808100f2413422e8ea48007005c0018d9b0022000c0078035003e38e41969098802341e4001c00f006a007c00b80030022391c6d580310696004a008c00f003e005c0018029026a0044011828f067600e2011c0010022005c6e58011002e000c09a800f006a08346e24011802e000c09a8035001e00c4211802306ca004413283f121f500460078031002e000c09a801f00520a3c19d87350021008e000800f006a007c0148023004a0a3c6f3832d1dbd00960078031002e000c09a83ef0069008e0078017000604d403c8163002300d46a88002801f000c0148023051e003c00f84cd002e004401281351c6a3654758810300561cb43a78297210d004601a802900460a3c00f8017001e0d2c0088da51c863af40c082ad2161004601a801f002e003c01480431a6200446dd4043808600d400b8003026a003c00f84cd03a9010e0148023051e00d400f800f1bc6004476740238002003c8718043006a007c00b800f0b32008c0128e351b2a31e40bc40238086003c01a801f00061334014834b008e390c06f8e03004635446fe898305ba1e4c050863a808f00d41a580430b32003c27290b1006a)) (q (ReplayFast.packedGroup 4 0x5c23083f7040a01ec6bd80199aa2366200bc0011a963ad46f3812f1daa3a6418b82051aa10056006800300120b8c00080791b8600ac8038b1f211500460008073009a06cc13d846b050a19bc1fb87ff0e9e206c05180410cd21204586808e801b0104001800d1dca39e445b8ed6801b000c0048011001a01e41718d5b1e0600ac39c89a700823caa008c00300120b8c020807917e200ac1ca400b8016001a007c0011cb100261c98012800b000c00080070012001400880f50002005c0028011086609f46d49077033635447f64009801200347944009800e002483c800f20f2005c24d815100b63fdc10d9079002e126c7f84009802e00640048f89000a004401680151a3e3f6a004c019000e005401f80170102003c24d86b500121cc43b68f6b03520c6c7f94019800e005c21e8019003a006c6c98dad1b5e0b3c12389851b660b84245401d802e00746c98d690a4a004424d8d74803b005c21e804b002214947ce4019800e005c00c836f002200bc219815106d636ca00cc017087a00641b5801b8096004a00cc017010210f400c90811b66435c7d2804b0276004200cc0170102165c0678b11187e12ac41984b705f2006400b85970102006c1a68721218d006e565907a8033005c0458115039a0f8c14d86d2802f006c85d8041001d) (q (ReplayFast.packedGroup 2 0x2c007800d000600241718edf1b9a425403c802b163e403a007c001001a0024008800f04f611ac4598dca8023000476e400f8002000c004800d00221074007812f082e12041718079002a11845868905225a00ac00c81dc80230034001800905c6004400b801b0082005200dc0010012003400182e30022) (ReplayFast.packedGroup 0 0x4c0008007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31173 : (runProg 6 (evenMask 217) (s31173,get4 s31173 0) p31173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [15] 0 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [63] 0 0 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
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
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h52 h57 h67 h77 h82 h85 h89 h114 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u118 := (R u114 (R u113 (R u82 Z2555 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2557 82) 113) 114)
  have u98 := (R u114 (R u113 (R u82 Z2558 82) 113) 114)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s31173 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R (R Z7458 u77 77) u122 122),(R u1 Z3 1)⟩,⟨Z736,Z5066,Z736,Z736⟩,⟨(R u51 Z1771 51),Z6108,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2429 112),(R Z6917 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u21 (R u1 Z213 1) 21),Z3852,(R (R Z7696 u89 89) u98 98),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u82 Z1138 82),Z5258,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1977,(R Z6317 u77 77),Z1977,Z1977⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7057 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z353,Z4810,(R Z7811 u118 118),Z353⟩,⟨Z1395,Z5492,Z1395,Z1395⟩,⟨Z2156,(R Z6618 u122 122),Z2156,Z2156⟩,⟨Z3224,(R Z7189 u77 77),Z3224,Z3224⟩⟩,⟨⟨(R Z533 u9 9),Z4950,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1557 96),Z5735,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2281 112),(R Z6791 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3433,Z7324,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,(R (R Z7578 u89 89) u98 98),(R u65 Z63 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5116,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1820,(R (R Z6146 u52 52) u116 116),Z1820,Z1820⟩,⟨(R u48 Z2467 48),(R Z6960 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z269,Z3872,(R (R (R Z7724 u89 89) u118 118) u122 122),Z269⟩,⟨(R u32 Z1212 32),Z5275,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u119 Z2020 119),(R Z6410 u98 98),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z3032,(R Z7097 u98 98),Z3032,Z3032⟩⟩,⟨⟨Z400,Z4856,Z400,Z400⟩,⟨(R u32 Z1424 32),Z5603,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2202,(R Z6685 u118 118),Z2202,Z2202⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7222 u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z562 u67 67),Z4978,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1582 32),Z5800,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2318,(R Z6837 u89 89),Z2318,Z2318⟩,⟨Z3460,(R (R Z7359 u98 98) u122 122),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z146,Z3713,(R (R Z7599 u52 52) u116 116),Z146⟩,⟨Z953,Z5184,Z953,Z953⟩,⟨(R (R Z1894 u33 33) u53 53),Z6201,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u112 Z2485 112),(R Z6991 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z294,Z4740,(R (R Z7749 u98 98) u118 118),Z294⟩,⟨(R (R Z1275 u9 9) u17 17),Z5360,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2064 112),(R Z6501 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3101 u122 122),(R (R (R Z7131 u52 52) u98 98) u116 116),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z478,Z4912,Z478,Z478⟩,⟨(R u21 Z1474 21),Z5641,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2226,Z6735,Z2226,Z2226⟩,⟨Z3335,(R (R Z7254 u98 98) u122 122),Z3335,Z3335⟩⟩,⟨⟨Z607,Z5002,Z607,Z607⟩,⟨(R u32 Z1632 32),(R Z5970 u77 77),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2350 48),Z6855,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3530,(R (R Z7386 u52 52) u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z186,Z3791,(R (R (R Z7618 u52 52) u116 116) u118 118),Z186⟩,⟨Z1021,Z5214,Z1021,Z1021⟩,⟨Z1930,Z6262,Z1930,Z1930⟩,⟨(R u119 Z2823 119),(R (R Z7025 u52 52) u116 116),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z326,Z4770,Z7775,Z326⟩,⟨Z1360,Z5435,Z1360,Z1360⟩,⟨Z2113,(R (R Z6558 u98 98) u122 122),Z2113,Z2113⟩,⟨(R Z3155 u117 117),(R Z7155 u122 122),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z507,Z4932,Z507,Z507⟩,⟨Z1519,Z5702,Z1519,Z1519⟩,⟨(R u48 Z2243 48),Z6757,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3393,(R (R Z7281 u52 52) u116 116),Z3393,Z3393⟩⟩,⟨⟨Z676,Z5031,Z676,Z676⟩,⟨(R u96 Z1652 96),(R Z6042 u77 77),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2388 112),(R Z6891 u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3569,(R (R Z7437 u77 77) u89 89),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R (R Z7463 u77 77) u118 118),(R u65 Z20 65)⟩,⟨Z746,Z5072,Z746,Z746⟩,⟨(R u51 Z1782 51),Z6118,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2433 112),(R Z6929 u122 122),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z3857,(R Z7704 u89 89),(R (R Z244 u77 77) u85 85)⟩,⟨(R u21 Z1160 21),Z5262,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z1998 u55 55),(R Z6324 u77 77),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2999,(R (R Z7062 u52 52) u116 116),Z2999,Z2999⟩⟩,⟨⟨Z360,Z4831,(R (R Z7822 u52 52) u116 116),Z360⟩,⟨Z1405,Z5511,Z1405,Z1405⟩,⟨Z2161,(R (R Z6630 u52 52) u116 116),Z2161,Z2161⟩,⟨(R u119 Z3251 119),(R Z7195 u77 77),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z537,Z4957,Z537,Z537⟩,⟨(R u96 Z1561 96),Z5741,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2295,Z6811,Z2295,Z2295⟩,⟨Z3439,(R (R Z7343 u89 89) u98 98),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3680,(R (R (R Z7582 u52 52) u89 89) u116 116),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5141,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1840,Z6164,Z1840,Z1840⟩,⟨(R u112 Z2473 112),(R (R Z6965 u52 52) u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z276,Z3876,(R Z7732 u89 89),Z276⟩,⟨(R u32 Z1221 32),Z5306,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2030,Z6418,Z2030,Z2030⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7104 u122 122),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4886,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1440 96),Z5611,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2208,(R Z6716 u77 77),Z2208,Z2208⟩,⟨Z3319,(R (R Z7238 u89 89) u98 98),Z3319,Z3319⟩⟩,⟨⟨Z567,Z4983,Z567,Z567⟩,⟨(R u96 Z1602 96),Z5816,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2329,(R Z6841 u98 98),Z2329,Z2329⟩,⟨Z3508,Z7363,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z153,Z3733,Z7604,Z153⟩,⟨(R Z957 u17 17),Z5194,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1901,(R Z6213 u118 118),Z1901,Z1901⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z6996 u98 98) u118 118),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z298,Z4752,(R (R (R (R Z7756 u52 52) u98 98) u116 116) u122 122),Z298⟩,⟨Z1307,Z5373,Z1307,Z1307⟩,⟨(R u112 Z2071 112),(R (R (R Z6510 u52 52) u89 89) u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3108,Z7137,Z3108,Z3108⟩⟩,⟨⟨(R Z484 u9 9),Z4916,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1482,Z5653,Z1482,Z1482⟩,⟨Z2230,Z6740,Z2230,Z2230⟩,⟨Z3352,(R (R Z7259 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z616,Z5006,Z616,Z616⟩,⟨(R u32 Z1637 32),Z5998,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2360 48),Z6862,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3540,(R (R Z7412 u77 77) u89 89),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3817,(R (R Z7624 u118 118) u122 122),(R Z190 u67 67)⟩,⟨(R u21 Z1044 21),Z5237,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1936,(R Z6274 u118 118),Z1936,Z1936⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z7034 u122 122),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z334,Z4774,(R (R (R Z7782 u52 52) u116 116) u118 118),Z334⟩,⟨Z1370,Z5446,Z1370,Z1370⟩,⟨(R (R Z2133 u97 97) u121 121),Z6569,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3163,(R (R Z7161 u52 52) u116 116),Z3163,Z3163⟩⟩,⟨⟨Z511,Z4936,Z511,Z511⟩,⟨(R u32 Z1523 32),Z5711,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2253 48),(R Z6769 u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3399,(R (R Z7296 u77 77) u89 89),Z3399,Z3399⟩⟩,⟨⟨Z694,Z5036,Z694,Z694⟩,⟨(R u96 Z1656 96),(R Z6062 u98 98),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2402 48),(R (R Z6895 u52 52) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3589,(R (R Z7442 u77 77) u89 89),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3656,(R (R Z7471 u77 77) u122 122),Z35⟩,⟨(R Z771 u77 77),Z5090,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R Z1787 u33 33),(R Z6129 u98 98),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2437 112),(R (R Z6936 u77 77) u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z260,Z3862,(R (R Z7709 u89 89) u122 122),Z260⟩,⟨Z1191,Z5266,Z1191,Z1191⟩,⟨Z2004,(R (R Z6329 u77 77) u118 118),Z2004,Z2004⟩,⟨(R u51 Z3007 51),(R (R Z7071 u77 77) u89 89),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z378,Z4841,(R (R (R (R Z7834 u52 52) u116 116) u118 118) u122 122),Z378⟩,⟨(R Z1409 u89 89),Z5544,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R (R Z2183 u98 98) u122 122),(R (R (R Z6656 u52 52) u116 116) u118 118),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨Z3260,(R Z7200 u77 77),Z3260,Z3260⟩⟩,⟨⟨Z542,Z4969,Z542,Z542⟩,⟨(R u32 Z1574 32),Z5746,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2306,Z6817,Z2306,Z2306⟩,⟨Z3446,(R (R (R Z7347 u52 52) u89 89) u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3699,(R Z7589 u98 98),(R u1 Z92 1)⟩,⟨(R u114 (R u82 Z924 82) 114),Z5145,(R u114 (R u82 Z924 82) 114),(R u114 (R u82 Z924 82) 114)⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z6174 u77 77),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u112 Z2477 112),Z6970,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z283,Z3880,(R (R Z7736 u98 98) u118 118),Z283⟩,⟨(R u96 Z1236 96),Z5340,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2039 48),(R (R Z6427 u52 52) u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3052,(R Z7119 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z459,Z4901,Z459,Z459⟩,⟨(R u96 Z1450 96),Z5623,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2212,Z6722,Z2212,Z2212⟩,⟨Z3323,(R (R Z7243 u89 89) u118 118),Z3323,Z3323⟩⟩,⟨⟨Z588,Z4992,Z588,Z588⟩,⟨(R u96 Z1606 96),Z5847,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2338,(R Z6846 u98 98),Z2338,Z2338⟩,⟨Z3515,(R (R Z7371 u52 52) u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z178,Z3757,(R Z7609 u122 122),Z178⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5198,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1919 u97 97),Z6242,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2750,Z7001,Z2750,Z2750⟩⟩,⟨⟨Z306,Z4758,(R (R Z7761 u98 98) u118 118),Z306⟩,⟨(R Z1328 u18 18),Z5377,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2079,(R Z6532 u89 89),Z2079,Z2079⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7142 u122 122),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z491,Z4924,Z491,Z491⟩,⟨(R u21 Z1486 21),Z5665,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2235,(R Z6745 u122 122),Z2235,Z2235⟩,⟨Z3376,(R Z7267 u118 118),Z3376,Z3376⟩⟩,⟨⟨Z626,Z5016,Z626,Z626⟩,⟨(R u96 Z1644 96),Z6022,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2364 48),Z6867,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3557,(R Z7416 u77 77),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3829,Z7632,(R u1 Z199 1)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5244,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1948,(R (R Z6306 u77 77) u89 89),Z1948,Z1948⟩,⟨(R Z2864 u55 55),(R Z7043 u98 98),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z341,Z4778,(R (R Z7788 u118 118) u122 122),Z341⟩,⟨Z1375,Z5458,Z1375,Z1375⟩,⟨Z2138,(R (R Z6579 u52 52) u116 116),Z2138,Z2138⟩,⟨Z3180,(R Z7173 u77 77),Z3180,Z3180⟩⟩,⟨⟨Z519,Z4941,Z519,Z519⟩,⟨(R u32 Z1533 32),Z5720,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2260 48),Z6777,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3420,(R Z7300 u77 77),Z3420,Z3420⟩⟩,⟨⟨Z716,Z5055,Z716,Z716⟩,⟨Z1727,(R (R Z6079 u52 52) u116 116),Z1727,Z1727⟩,⟨(R u48 Z2406 48),(R Z6907 u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3616,(R (R (R Z7448 u77 77) u98 98) u118 118),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3663,(R (R (R Z7478 u52 52) u77 77) u116 116),(R u1 Z40 1)⟩,⟨Z775,Z5100,Z775,Z775⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6136,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2461 48),(R (R Z6941 u77 77) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z264,Z3868,(R (R (R (R Z7718 u52 52) u89 89) u116 116) u118 118),Z264⟩,⟨Z1201,Z5270,Z1201,Z1201⟩,⟨(R u119 Z2015 119),(R Z6346 u77 77),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z3018,(R Z7075 u77 77),Z3018,Z3018⟩⟩,⟨⟨Z385,Z4851,(R (R (R Z7841 u52 52) u116 116) u122 122),Z385⟩,⟨(R u32 Z1414 32),Z5588,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2189,(R (R Z6670 u52 52) u116 116),Z2189,Z2189⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7218,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z550,Z4973,Z550,Z550⟩,⟨(R u32 Z1578 32),Z5750,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2313,(R Z6832 u89 89),Z2313,Z2313⟩,⟨Z3452,(R Z7354 u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3706,(R (R Z7594 u98 98) u122 122),(R u1 Z102 1)⟩,⟨(R u82 (R Z930 u81 81) 82),Z5163,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R Z1869 u116 116),(R Z6190 u89 89),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2481 112),(R (R (R Z6986 u52 52) u89 89) u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z288,Z4733,(R Z7741 u98 98),Z288⟩,⟨(R u96 Z1244 96),Z5353,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),(R (R Z6494 u89 89) u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3077 u52 52),(R (R Z7125 u89 89) u122 122),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z473,Z4906,Z473,Z473⟩,⟨(R u96 Z1457 96),Z5629,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2219,Z6729,Z2219,Z2219⟩,⟨Z3327,(R Z7249 u98 98),Z3327,Z3327⟩⟩,⟨⟨Z595,Z4997,Z595,Z595⟩,⟨(R u32 Z1628 32),Z5871,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2346 u77 77),(R (R Z6850 u52 52) u116 116),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3522,(R Z7378 u118 118),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z182,Z3761,(R Z7613 u118 118),Z182⟩,⟨(R (R Z1015 u18 18) u52 52),Z5209,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1924,(R Z6254 u98 98),Z1924,Z1924⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7016 u52 52) u116 116),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z320,Z4763,Z7769,Z320⟩,⟨(R Z1333 u18 18),Z5397,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6541 u98 98),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3141,(R Z7149 u122 122),Z3141,Z3141⟩⟩,⟨⟨Z501,Z4928,Z501,Z501⟩,⟨(R (R Z1515 u77 77) u89 89),Z5684,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2239,Z6751,Z2239,Z2239⟩,⟨Z3385,(R Z7273 u118 118),Z3385,Z3385⟩⟩,⟨⟨(R Z640 u9 9),Z5021,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1648 96),Z6037,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2378 112),(R (R Z6873 u52 52) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3563,(R Z7422 u77 77),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3842,(R (R (R (R Z7691 u52 52) u89 89) u98 98) u116 116),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u21 Z1104 21),Z5249,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z1971 u98 98) u118 118),(R (R Z6312 u77 77) u98 98),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z2958,(R (R Z7047 u52 52) u116 116),Z2958,Z2958⟩⟩,⟨⟨(R Z348 u67 67),Z4782,(R (R (R Z7803 u52 52) u116 116) u118 118),(R Z348 u67 67)⟩,⟨Z1380,Z5462,Z1380,Z1380⟩,⟨Z2144,(R (R Z6606 u52 52) u116 116),Z2144,Z2144⟩,⟨(R (R Z3205 u118 118) u122 122),Z7180,(R (R Z3205 u118 118) u122 122),(R (R Z3205 u118 118) u122 122)⟩⟩,⟨⟨Z529,Z4945,Z529,Z529⟩,⟨(R u96 Z1547 96),Z5728,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2274 112),(R Z6785 u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3427,(R Z7306 u77 77),Z3427,Z3427⟩⟩,⟨⟨(R Z720 u77 77),Z5062,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R (R Z1736 u33 33) u50 50),Z6098,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2410 48),(R Z6912 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3620,(R Z7453 u77 77),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R Z7460 u77 77),(R u1 Z4 1)⟩,⟨Z738,Z5067,Z738,Z738⟩,⟨Z1772,(R Z6109 u77 77),Z1772,Z1772⟩,⟨(R u112 Z2430 112),Z6923,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R Z7697 u89 89),(R u65 Z221 65)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5259,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1981,(R Z6318 u77 77),Z1981,Z1981⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7058 u98 98),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z354,Z4811,(R (R (R Z7818 u52 52) u116 116) u118 118),Z354⟩,⟨Z1396,Z5505,Z1396,Z1396⟩,⟨Z2157,Z6622,Z2157,Z2157⟩,⟨Z3234,(R (R Z7191 u77 77) u89 89),Z3234,Z3234⟩⟩,⟨⟨(R Z534 u9 9),Z4951,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1558 96),Z5736,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2285 112),(R Z6807 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3434,Z7325,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3672,(R Z7579 u89 89),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5120,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1822,(R Z6152 u118 118),Z1822,Z1822⟩,⟨(R u48 Z2469 48),(R Z6961 u98 98),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z270,Z3873,(R (R Z7725 u89 89) u118 118),Z270⟩,⟨(R u32 Z1215 32),Z5303,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2021,Z6413,Z2021,Z2021⟩,⟨Z3035,Z7100,Z3035,Z3035⟩⟩,⟨⟨Z403,Z4857,Z403,Z403⟩,⟨(R u32 Z1425 32),Z5604,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2203,(R Z6688 u118 118),Z2203,Z2203⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7224 u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z563 u67 67),Z4979,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1599 96),Z5809,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2319,(R Z6838 u89 89),Z2319,Z2319⟩,⟨Z3467,(R Z7360 u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z148,Z3716,(R Z7600 u118 118),Z148⟩,⟨(R u51 Z954 51),Z5185,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6202,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u112 Z2487 112),(R Z6992 u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z295,Z4742,(R Z7752 u98 98),Z295⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5363,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),(R Z6505 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3103 u116 116),(R (R Z7132 u98 98) u118 118),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z479,Z4913,Z479,Z479⟩,⟨Z1476,Z5647,Z1476,Z1476⟩,⟨Z2227,(R Z6737 u89 89),Z2227,Z2227⟩,⟨Z3337,(R Z7255 u98 98),Z3337,Z3337⟩⟩,⟨⟨Z612,Z5003,Z612,Z612⟩,⟨(R u32 Z1634 32),(R Z5986 u89 89),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2351 48),Z6856,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3531,(R (R Z7387 u52 52) u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z187,Z3810,(R (R (R Z7620 u52 52) u116 116) u122 122),Z187⟩,⟨Z1023,Z5216,Z1023,Z1023⟩,⟨Z1931,Z6265,Z1931,Z1931⟩,⟨(R u119 Z2833 119),(R (R Z7026 u52 52) u116 116),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z328,Z4771,(R (R Z7776 u52 52) u116 116),Z328⟩,⟨Z1363,Z5436,Z1363,Z1363⟩,⟨Z2122,(R Z6562 u98 98),Z2122,Z2122⟩,⟨(R (R Z3156 u117 117) u121 121),Z7156,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z508,Z4933,Z508,Z508⟩,⟨(R u32 Z1520 32),Z5705,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2247 48),(R (R Z6758 u52 52) u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3394,(R (R Z7282 u52 52) u116 116),Z3394,Z3394⟩⟩,⟨⟨Z678,Z5033,Z678,Z678⟩,⟨(R u96 Z1653 96),(R Z6044 u77 77),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2389 112),Z6892,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3572,(R (R (R (R Z7438 u52 52) u77 77) u89 89) u116 116),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R (R Z7465 u77 77) u122 122),(R u65 Z21 65)⟩,⟨Z747,Z5073,Z747,Z747⟩,⟨Z1783,(R Z6125 u89 89),Z1783,Z1783⟩,⟨(R u112 Z2434 112),Z6931,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z247,Z3859,(R Z7705 u89 89),Z247⟩,⟨(R u21 Z1162 21),Z5263,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1999,(R (R (R Z6325 u52 52) u77 77) u116 116),Z1999,Z1999⟩,⟨(R u51 Z3004 51),(R Z7063 u118 118),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z365,Z4834,(R (R Z7824 u118 118) u122 122),Z365⟩,⟨Z1406,Z5538,Z1406,Z1406⟩,⟨Z2162,(R (R Z6632 u52 52) u116 116),Z2162,Z2162⟩,⟨(R u119 Z3252 119),(R (R (R Z7196 u52 52) u77 77) u116 116),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R Z538 u9 9),Z4966,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1570,Z5743,Z1570,Z1570⟩,⟨Z2300,(R (R Z6812 u52 52) u116 116),Z2300,Z2300⟩,⟨Z3441,(R Z7344 u89 89),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,(R (R Z7583 u89 89) u118 118),(R u1 Z89 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5142,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1843 u52 52),Z6166,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2474 112),(R Z6966 u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z277,Z3877,(R Z7733 u98 98),Z277⟩,⟨(R u96 Z1229 96),Z5307,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2032 48),Z6422,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3049 u115 115) u121 121),Z7105,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4887,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1444 96),Z5613,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2209,Z6718,Z2209,Z2209⟩,⟨Z3320,(R Z7240 u89 89),Z3320,Z3320⟩⟩,⟨⟨Z568,Z4984,Z568,Z568⟩,⟨(R u96 Z1603 96),Z5820,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2332,(R (R (R Z6842 u52 52) u98 98) u116 116),Z2332,Z2332⟩,⟨Z3509,(R (R Z7364 u52 52) u116 116),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z154,Z3739,Z7605,Z154⟩,⟨Z967,Z5195,Z967,Z967⟩,⟨Z1906,(R Z6222 u122 122),Z1906,Z1906⟩,⟨(R (R (R u51 Z2600 51) u52 52) u55 55),(R (R Z6998 u98 98) u122 122),(R (R (R u51 Z2600 51) u52 52) u55 55),(R (R (R u51 Z2600 51) u52 52) u55 55)⟩⟩,⟨⟨Z299,Z4754,(R (R (R Z7757 u52 52) u98 98) u116 116),Z299⟩,⟨Z1311,Z5374,Z1311,Z1311⟩,⟨(R u112 Z2073 112),(R (R (R Z6511 u52 52) u89 89) u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3109,Z7138,Z3109,Z3109⟩⟩,⟨⟨Z486,Z4921,Z486,Z486⟩,⟨(R u21 Z1483 21),Z5658,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2231,Z6741,Z2231,Z2231⟩,⟨Z3372,(R Z7262 u122 122),Z3372,Z3372⟩⟩,⟨⟨Z617,Z5007,Z617,Z617⟩,⟨(R u32 Z1639 32),(R (R Z6006 u52 52) u116 116),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2361 48),(R (R Z6863 u52 52) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3543,(R (R Z7413 u77 77) u98 98),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3823,(R Z7625 u118 118),(R Z191 u67 67)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z5238,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1943,(R Z6276 u118 118),Z1943,Z1943⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7037,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z335,Z4775,(R (R (R Z7784 u52 52) u116 116) u122 122),Z335⟩,⟨Z1372,Z5451,Z1372,Z1372⟩,⟨(R (R Z2134 u97 97) u121 121),Z6573,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3165,(R (R Z7162 u52 52) u116 116),Z3165,Z3165⟩⟩,⟨⟨Z512,Z4938,Z512,Z512⟩,⟨(R u32 Z1530 32),Z5713,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2254 48),Z6770,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3412,(R (R Z7297 u77 77) u98 98),Z3412,Z3412⟩⟩,⟨⟨Z697,Z5042,Z697,Z697⟩,⟨(R u96 Z1658 96),Z6065,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2403 48),(R Z6902 u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3613,(R (R Z7444 u77 77) u98 98),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3658,(R (R (R (R Z7474 u52 52) u77 77) u116 116) u118 118),(R u1 Z36 1)⟩,⟨(R Z772 u77 77),Z5091,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1796,(R Z6130 u98 98),Z1796,Z1796⟩,⟨(R u48 Z2456 48),(R Z6937 u77 77),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z261,Z3863,(R (R (R Z7712 u52 52) u89 89) u116 116),Z261⟩,⟨(R u119 Z1192 119),Z5267,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2006 119),(R (R Z6332 u77 77) u118 118),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u51 Z3008 51),(R (R Z7072 u77 77) u98 98),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z379,Z4846,(R (R (R Z7835 u52 52) u116 116) u118 118),Z379⟩,⟨(R Z1410 u89 89),Z5545,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R Z2184 u98 98),(R (R (R Z6664 u52 52) u116 116) u122 122),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3264,(R Z7201 u77 77),Z3264,Z3264⟩⟩,⟨⟨Z544,Z4970,Z544,Z544⟩,⟨(R u32 Z1575 32),Z5747,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2307,(R (R Z6829 u89 89) u98 98),Z2307,Z2307⟩,⟨Z3447,(R (R Z7348 u89 89) u118 118),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3701,(R Z7590 u98 98),(R u1 Z99 1)⟩,⟨(R u114 (R u82 Z925 82) 114),Z5146,(R u114 (R u82 Z925 82) 114),(R u114 (R u82 Z925 82) 114)⟩,⟨(R Z1866 u98 98),(R Z6176 u77 77),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2478 112),(R (R Z6982 u89 89) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z285,Z3881,(R (R Z7738 u98 98) u122 122),Z285⟩,⟨(R u96 Z1238 96),Z5342,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2041 48),(R (R Z6428 u52 52) u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3055,(R Z7120 u89 89),Z3055,Z3055⟩⟩,⟨⟨Z470,Z4902,Z470,Z470⟩,⟨(R u96 Z1451 96),Z5624,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2214,Z6724,Z2214,Z2214⟩,⟨Z3324,(R (R Z7245 u89 89) u122 122),Z3324,Z3324⟩⟩,⟨⟨Z590,Z4994,Z590,Z590⟩,⟨(R u96 Z1607 96),Z5848,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2343 u77 77),(R Z6847 u98 98),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3517,(R Z7372 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z179,Z3758,Z7610,Z179⟩,⟨Z989,Z5199,Z989,Z989⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6250 u89 89),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2754,(R (R Z7003 u52 52) u116 116),Z2754,Z2754⟩⟩,⟨⟨Z308,Z4760,(R (R Z7762 u98 98) u118 118),Z308⟩,⟨(R Z1329 u18 18),Z5379,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2083,(R Z6534 u98 98),Z2083,Z2083⟩,⟨(R (R Z3130 u53 53) u57 57),Z7144,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z492,Z4925,Z492,Z492⟩,⟨Z1489,Z5669,Z1489,Z1489⟩,⟨Z2236,Z6746,Z2236,Z2236⟩,⟨Z3378,(R Z7269 u122 122),Z3378,Z3378⟩⟩,⟨⟨Z628,Z5018,Z628,Z628⟩,⟨(R u96 Z1645 96),Z6030,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2375 112),(R (R (R Z6869 u52 52) u116 116) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3559,(R (R (R Z7417 u52 52) u77 77) u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3830,(R (R Z7688 u89 89) u98 98),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1095,Z5245,Z1095,Z1095⟩,⟨Z1950,(R (R Z6308 u77 77) u89 89),Z1950,Z1950⟩,⟨(R (R Z2865 u52 52) u55 55),Z7044,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z342,Z4779,(R Z7790 u118 118),Z342⟩,⟨Z1376,Z5459,Z1376,Z1376⟩,⟨Z2139,(R (R Z6580 u52 52) u116 116),Z2139,Z2139⟩,⟨Z3181,Z7175,Z3181,Z3181⟩⟩,⟨⟨Z520,Z4942,Z520,Z520⟩,⟨(R u32 Z1534 32),Z5721,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2261 48),(R Z6780 u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3422,(R (R (R Z7301 u52 52) u77 77) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z717,Z5057,Z717,Z717⟩,⟨Z1730,(R Z6082 u118 118),Z1730,Z1730⟩,⟨(R u48 Z2407 48),Z6908,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3617,(R (R (R Z7450 u77 77) u98 98) u122 122),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3665,(R (R (R Z7480 u77 77) u118 118) u122 122),(R u1 Z42 1)⟩,⟨Z777,Z5101,Z777,Z777⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6137,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2463 48),(R (R Z6943 u77 77) u122 122),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z265,Z3869,(R (R (R (R Z7720 u52 52) u89 89) u116 116) u122 122),Z265⟩,⟨(R u32 Z1203 32),Z5271,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2016,(R Z6348 u77 77),Z2016,Z2016⟩,⟨(R u51 Z3019 51),(R (R (R Z7076 u52 52) u77 77) u116 116),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z386,Z4852,(R (R Z7842 u52 52) u116 116),Z386⟩,⟨(R u32 Z1418 32),Z5596,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2192,(R (R Z6672 u52 52) u116 116),Z2192,Z2192⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7219,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z557,Z4974,Z557,Z557⟩,⟨(R u32 Z1579 32),Z5752,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2314,(R (R (R Z6833 u52 52) u89 89) u116 116),Z2314,Z2314⟩,⟨Z3454,(R Z7355 u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3708,(R Z7595 u98 98),(R u1 Z103 1)⟩,⟨Z936,Z5173,Z936,Z936⟩,⟨(R (R Z1870 u98 98) u116 116),(R Z6192 u89 89),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u112 Z2482 112),(R (R Z6987 u89 89) u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z291,Z4734,(R (R (R Z7742 u52 52) u98 98) u116 116),Z291⟩,⟨(R u96 Z1245 96),Z5355,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),(R (R Z6495 u89 89) u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3078 u52 52),(R Z7127 u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z474,Z4907,Z474,Z474⟩,⟨(R u96 Z1458 96),Z5630,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2223,Z6730,Z2223,Z2223⟩,⟨Z3328,(R Z7250 u98 98),Z3328,Z3328⟩⟩,⟨⟨Z600,Z4999,Z600,Z600⟩,⟨(R u32 Z1629 32),Z5958,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2347 u77 77),(R Z6851 u118 118),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3524,(R Z7380 u122 122),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z183,Z3762,(R Z7615 u122 122),Z183⟩,⟨(R u82 Z1016 82),Z5211,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1925,Z6257,Z1925,Z1925⟩,⟨(R (R Z2759 u50 50) u53 53),Z7021,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z321,Z4765,(R (R Z7770 u52 52) u116 116),Z321⟩,⟨(R u82 Z1347 82),Z5403,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z6546 u52 52) u98 98) u116 116),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3147,Z7151,Z3147,Z3147⟩⟩,⟨⟨Z503,Z4929,Z503,Z503⟩,⟨(R (R Z1516 u77 77) u85 85),Z5685,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2240,(R Z6753 u89 89),Z2240,Z2240⟩,⟨Z3386,(R Z7275 u122 122),Z3386,Z3386⟩⟩,⟨⟨(R Z643 u9 9),Z5022,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1649 96),Z6038,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2385 112),(R (R Z6875 u118 118) u122 122),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3564,(R (R (R Z7434 u77 77) u89 89) u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3847,(R (R (R Z7692 u89 89) u98 98) u118 118),(R u1 Z207 1)⟩,⟨(R u21 Z1105 21),Z5251,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1972 u98 98),(R Z6313 u77 77),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2959,(R Z7050 u122 122),Z2959,Z2959⟩⟩,⟨⟨(R Z349 u67 67),Z4801,(R (R (R Z7805 u52 52) u116 116) u122 122),(R Z349 u67 67)⟩,⟨Z1381,Z5479,Z1381,Z1381⟩,⟨Z2145,(R (R Z6608 u52 52) u116 116),Z2145,Z2145⟩,⟨(R Z3207 u122 122),(R (R Z7182 u52 52) u116 116),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z530,Z4946,Z530,Z530⟩,⟨(R u96 Z1548 96),Z5729,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2275 112),(R Z6786 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3428,(R Z7321 u89 89),Z3428,Z3428⟩⟩,⟨⟨(R Z721 u77 77),Z5063,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1737 u33 33) u50 50),Z6102,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2411 48),(R Z6914 u122 122),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3632,(R Z7454 u77 77),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R Z7461 u77 77),(R u1 Z8 1)⟩,⟨Z741,Z5069,Z741,Z741⟩,⟨(R u51 Z1773 51),(R Z6110 u77 77),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2431 112),Z6925,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u65 Z227 65),Z3855,(R (R (R Z7699 u52 52) u89 89) u116 116),(R u65 Z227 65)⟩,⟨Z1148,Z5260,Z1148,Z1148⟩,⟨Z1990,(R Z6321 u77 77),Z1990,Z1990⟩,⟨(R (R Z2970 u50 50) u57 57),Z7059,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z357,Z4812,(R (R (R Z7820 u52 52) u116 116) u122 122),Z357⟩,⟨Z1403,Z5506,Z1403,Z1403⟩,⟨Z2158,Z6628,Z2158,Z2158⟩,⟨(R Z3236 u55 55),(R (R Z7192 u77 77) u98 98),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R Z535 u9 9),Z4952,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u96 Z1559 96),Z5738,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2286 112),(R Z6808 u98 98),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3436,(R (R Z7326 u52 52) u116 116),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R Z7580 u89 89),(R u65 Z66 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5127,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1831,(R Z6158 u122 122),Z1831,Z1831⟩,⟨(R u48 Z2471 48),Z6962,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z272,Z3874,(R (R Z7726 u89 89) u118 118),Z272⟩,⟨(R u32 Z1216 32),Z5304,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2022 119),Z6414,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3044,(R (R Z7101 u52 52) u116 116),Z3044,Z3044⟩⟩,⟨⟨Z404,Z4858,Z404,Z404⟩,⟨(R u32 Z1426 32),Z5606,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2204,Z6713,Z2204,Z2204⟩,⟨Z3317,Z7225,Z3317,Z3317⟩⟩,⟨⟨(R Z564 u67 67),Z4980,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1600 96),Z5813,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2326,(R Z6839 u98 98),Z2326,Z2326⟩,⟨Z3500,(R Z7361 u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z150,Z3719,(R Z7602 u122 122),Z150⟩,⟨(R u51 Z955 51),Z5186,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6206,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z6994 u98 98),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z296,Z4744,(R Z7753 u98 98),Z296⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5365,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),(R Z6506 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3104 u116 116) u122 122),(R Z7135 u98 98),(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨(R Z481 u9 9),Z4914,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u21 Z1477 21),Z5648,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2228,(R Z6738 u98 98),Z2228,Z2228⟩,⟨Z3339,(R Z7256 u98 98),Z3339,Z3339⟩⟩,⟨⟨Z613,Z5004,Z613,Z613⟩,⟨(R u32 Z1635 32),(R Z5990 u98 98),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2352 48),(R (R Z6857 u52 52) u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3533,(R (R Z7389 u118 118) u122 122),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3813,(R (R Z7621 u52 52) u116 116),(R Z188 u67 67)⟩,⟨(R u82 Z1029 82),Z5225,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1932,(R (R Z6270 u52 52) u116 116),Z1932,Z1932⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z7029 u118 118),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z329,Z4772,(R Z7779 u122 122),Z329⟩,⟨Z1364,Z5440,Z1364,Z1364⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6566 u98 98),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R (R Z7158 u52 52) u116 116) u118 118),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z509,Z4934,Z509,Z509⟩,⟨(R u32 Z1521 32),Z5708,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2248 48),Z6762,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3395,(R (R Z7284 u118 118) u122 122),Z3395,Z3395⟩⟩,⟨⟨Z692,Z5034,Z692,Z692⟩,⟨(R u96 Z1654 96),Z6050,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2390 112),Z6893,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3575,(R (R (R Z7439 u77 77) u89 89) u118 118),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,(R (R (R Z7468 u52 52) u77 77) u116 116),(R u65 Z28 65)⟩,⟨Z749,Z5074,Z749,Z749⟩,⟨(R u51 Z1784 51),(R Z6126 u89 89),(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2435 112),(R Z6933 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z250,Z3860,(R (R (R Z7706 u52 52) u89 89) u116 116),Z250⟩,⟨(R Z1173 u55 55),Z5264,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z2001 u55 55),(R (R (R Z6326 u52 52) u77 77) u116 116),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z3005,Z7067,Z3005,Z3005⟩⟩,⟨⟨Z372,Z4835,(R Z7825 u118 118),Z372⟩,⟨(R Z1407 u89 89),Z5542,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2166,(R Z6633 u118 118),Z2166,Z2166⟩,⟨(R u119 Z3254 119),(R (R Z7197 u77 77) u118 118),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z539,Z4967,Z539,Z539⟩,⟨Z1572,Z5744,Z1572,Z1572⟩,⟨Z2302,(R Z6813 u118 118),Z2302,Z2302⟩,⟨Z3443,(R Z7345 u89 89),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3688,(R Z7586 u89 89),(R u1 Z90 1)⟩,⟨(R u82 Z920 82),Z5143,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1851,Z6168,Z1851,Z1851⟩,⟨(R u112 Z2475 112),(R Z6968 u122 122),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z281,Z3878,(R Z7734 u98 98),Z281⟩,⟨(R u96 Z1232 96),Z5327,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2035 48),(R (R Z6425 u52 52) u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3050 u115 115),Z7106,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u65 Z447 65),Z4895,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1445 96),Z5618,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2210,(R Z6720 u89 89),Z2210,Z2210⟩,⟨Z3321,(R Z7241 u89 89),Z3321,Z3321⟩⟩,⟨⟨Z569,Z4985,Z569,Z569⟩,⟨(R u96 Z1604 96),Z5821,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2333,(R (R Z6843 u98 98) u118 118),Z2333,Z2333⟩,⟨Z3510,Z7369,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z159,Z3741,(R (R Z7606 u52 52) u116 116),Z159⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5196,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1912,Z6230,Z1912,Z1912⟩,⟨Z2748,(R Z6999 u98 98),Z2748,Z2748⟩⟩,⟨⟨Z300,Z4756,(R (R (R Z7758 u52 52) u98 98) u116 116),Z300⟩,⟨Z1314,Z5375,Z1314,Z1314⟩,⟨(R u112 Z2074 112),(R (R Z6515 u89 89) u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3115,(R (R Z7139 u52 52) u116 116),Z3115,Z3115⟩⟩,⟨⟨Z488,Z4922,Z488,Z488⟩,⟨(R u21 Z1484 21),Z5659,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2232,(R (R Z6742 u52 52) u116 116),Z2232,Z2232⟩,⟨Z3373,Z7265,Z3373,Z3373⟩⟩,⟨⟨Z621,Z5008,Z621,Z621⟩,⟨(R u32 Z1642 32),(R (R Z6008 u52 52) u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2362 48),(R Z6864 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3553,(R Z7414 u77 77),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z194,Z3826,(R Z7630 u122 122),Z194⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5240,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1945,(R Z6282 u122 122),Z1945,Z1945⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z7040,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z336,Z4776,(R (R Z7785 u52 52) u116 116),Z336⟩,⟨Z1373,Z5455,Z1373,Z1373⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z6577 u52 52) u116 116),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3167,(R (R Z7164 u118 118) u122 122),Z3167,Z3167⟩⟩,⟨⟨Z517,Z4939,Z517,Z517⟩,⟨(R u32 Z1531 32),Z5715,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2255 48),Z6771,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3417,(R Z7298 u77 77),Z3417,Z3417⟩⟩,⟨⟨Z714,Z5044,Z714,Z714⟩,⟨Z1723,Z6070,Z1723,Z1723⟩,⟨(R u48 Z2404 48),Z6904,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3614,(R (R Z7446 u77 77) u98 98),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3660,(R (R (R (R Z7476 u52 52) u77 77) u116 116) u122 122),(R u1 Z37 1)⟩,⟨(R Z773 u77 77),Z5093,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6133,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2458 48),(R Z6939 u77 77),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z262,Z3864,(R (R Z7713 u89 89) u118 118),Z262⟩,⟨(R u119 Z1193 119),Z5268,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2009 119),(R (R Z6338 u77 77) u122 122),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z3009,(R Z7073 u77 77),Z3009,Z3009⟩⟩,⟨⟨Z380,Z4849,(R (R (R Z7836 u52 52) u116 116) u118 118),Z380⟩,⟨(R Z1412 u89 89),Z5546,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R Z2185 u122 122),(R (R Z6666 u52 52) u116 116),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7216 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z545,Z4971,Z545,Z545⟩,⟨(R u32 Z1576 32),Z5748,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2311,(R Z6830 u89 89),Z2311,Z2311⟩,⟨Z3449,(R (R Z7350 u89 89) u122 122),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3703,(R (R (R Z7591 u52 52) u98 98) u116 116),(R u1 Z100 1)⟩,⟨(R u114 (R u82 Z927 82) 114),Z5147,(R u114 (R u82 Z927 82) 114),(R u114 (R u82 Z927 82) 114)⟩,⟨(R (R Z1867 u98 98) u116 116),Z6182,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u112 Z2479 112),(R Z6983 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z286,Z3885,(R Z7739 u98 98),Z286⟩,⟨(R u96 Z1241 96),Z5344,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2045 48),(R Z6430 u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3056,(R Z7121 u89 89),Z3056,Z3056⟩⟩,⟨⟨Z471,Z4904,Z471,Z471⟩,⟨(R u96 Z1452 96),Z5625,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2217,(R (R Z6725 u52 52) u116 116),Z2217,Z2217⟩,⟨Z3325,(R Z7247 u89 89),Z3325,Z3325⟩⟩,⟨⟨Z591,Z4995,Z591,Z591⟩,⟨(R u96 Z1608 96),Z5869,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2344 u77 77),Z6848,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3519,(R Z7374 u122 122),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z180,Z3759,Z7611,Z180⟩,⟨(R Z1010 u18 18),Z5201,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6252 u89 89),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R Z2755 u50 50) u53 53),Z7007,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z309,Z4761,(R (R Z7767 u98 98) u122 122),Z309⟩,⟨Z1330,Z5380,Z1330,Z1330⟩,⟨Z2084,(R Z6537 u98 98),Z2084,Z2084⟩,⟨(R (R Z3131 u53 53) u57 57),Z7145,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z497,Z4926,Z497,Z497⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5677,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2237,Z6748,Z2237,Z2237⟩,⟨Z3380,Z7271,Z3380,Z3380⟩⟩,⟨⟨Z634,Z5019,Z634,Z634⟩,⟨(R u96 Z1646 96),Z6032,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2376 112),(R (R (R Z6871 u52 52) u116 116) u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3560,(R (R Z7418 u77 77) u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3831,(R (R Z7689 u89 89) u98 98),(R u1 Z201 1)⟩,⟨(R u21 Z1098 21),Z5247,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1954,(R (R Z6309 u77 77) u98 98),Z1954,Z1954⟩,⟨(R u119 Z2876 119),Z7045,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z346,Z4780,(R (R Z7797 u52 52) u116 116),Z346⟩,⟨Z1377,Z5460,Z1377,Z1377⟩,⟨Z2141,(R Z6590 u122 122),Z2141,Z2141⟩,⟨Z3182,(R Z7177 u89 89),Z3182,Z3182⟩⟩,⟨⟨Z521,Z4943,Z521,Z521⟩,⟨(R u32 Z1535 32),Z5722,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2269 112),(R (R Z6783 u77 77) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3424,(R (R Z7302 u77 77) u118 118),Z3424,Z3424⟩⟩,⟨⟨(R Z718 u77 77),Z5058,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6084 u118 118),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),Z6910,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3618,(R (R Z7451 u77 77) u98 98),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3666,(R (R Z7482 u77 77) u118 118),(R u1 Z44 1)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5104,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1818,Z6138,Z1818,Z1818⟩,⟨(R u48 Z2464 48),(R Z6944 u77 77),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z267,Z3870,(R (R (R Z7721 u52 52) u89 89) u116 116),Z267⟩,⟨(R u32 Z1209 32),Z5272,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2017 119),(R Z6406 u89 89),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z3022 u57 57),(R (R Z7077 u77 77) u118 118),(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨Z391,Z4854,(R (R Z7846 u118 118) u122 122),Z391⟩,⟨(R u32 Z1419 32),Z5601,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2193,(R (R Z6677 u118 118) u122 122),Z2193,Z2193⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7220,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z559 u67 67),Z4976,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1580 32),Z5771,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2315,(R (R Z6834 u89 89) u118 118),Z2315,Z2315⟩,⟨Z3455,(R (R (R Z7356 u52 52) u98 98) u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3710,(R Z7596 u98 98),(R u1 Z104 1)⟩,⟨Z941,Z5176,Z941,Z941⟩,⟨Z1871,(R Z6194 u98 98),Z1871,Z1871⟩,⟨(R u112 Z2483 112),(R (R Z6989 u89 89) u122 122),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z292,Z4736,(R Z7747 u98 98),Z292⟩,⟨(R u96 Z1247 96),Z5356,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),(R Z6497 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3099 u116 116) u122 122),(R Z7128 u98 98),(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩⟩,⟨⟨Z475,Z4910,Z475,Z475⟩,⟨Z1463,Z5634,Z1463,Z1463⟩,⟨Z2224,Z6732,Z2224,Z2224⟩,⟨Z3331,(R (R (R Z7251 u52 52) u98 98) u116 116),Z3331,Z3331⟩⟩,⟨⟨Z605,Z5000,Z605,Z605⟩,⟨(R u32 Z1630 32),Z5962,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2348,(R Z6853 u122 122),Z2348,Z2348⟩,⟨Z3525,(R (R (R Z7383 u52 52) u116 116) u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z184,Z3763,Z7616,Z184⟩,⟨(R u82 Z1017 82),Z5212,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1927,Z6258,Z1927,Z1927⟩,⟨(R u119 Z2821 119),(R (R (R Z7022 u52 52) u116 116) u118 118),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z322,Z4767,(R Z7771 u118 118),Z322⟩,⟨(R u82 Z1350 82),Z5405,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z6548 u52 52) u98 98) u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7152 u52 52) u116 116),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z504,Z4930,Z504,Z504⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5690,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2241,(R Z6754 u98 98),Z2241,Z2241⟩,⟨Z3390,(R (R (R Z7278 u52 52) u116 116) u118 118),Z3390,Z3390⟩⟩,⟨⟨(R Z644 u9 9),Z5029,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1650 96),Z6040,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2386 112),(R Z6876 u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3566,(R (R Z7435 u77 77) u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3848,(R (R (R Z7694 u89 89) u98 98) u122 122),(R u21 (R u1 Z211 1) 21)⟩,⟨(R Z1121 u18 18),Z5255,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R Z1974 u118 118),(R Z6314 u77 77),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2962,Z7051,Z2962,Z2962⟩⟩,⟨⟨(R Z351 u67 67),Z4802,(R (R Z7806 u52 52) u116 116),(R Z351 u67 67)⟩,⟨Z1385,Z5480,Z1385,Z1385⟩,⟨Z2146,(R Z6610 u118 118),Z2146,Z2146⟩,⟨(R (R Z3210 u118 118) u122 122),(R Z7185 u122 122),(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨Z531,Z4947,Z531,Z531⟩,⟨(R u96 Z1549 96),Z5730,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2279 112),(R (R (R Z6787 u52 52) u77 77) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3430,(R Z7322 u98 98),Z3430,Z3430⟩⟩,⟨⟨Z724,Z5064,Z724,Z724⟩,⟨Z1765,Z6105,Z1765,Z1765⟩,⟨Z2427,Z6915,Z2427,Z2427⟩,⟨Z3633,(R (R (R Z7455 u52 52) u77 77) u116 116),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3644,(R (R (R Z7462 u52 52) u77 77) u116 116),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z742,Z5071,Z742,Z742⟩,⟨(R u51 Z1775 51),(R Z6112 u77 77),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2432 112),(R (R Z6926 u52 52) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u65 Z233 65),Z3856,(R (R Z7700 u89 89) u118 118),(R u65 Z233 65)⟩,⟨(R u21 Z1151 21),Z5261,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1992,(R Z6322 u77 77),Z1992,Z1992⟩,⟨(R (R Z2971 u50 50) u57 57),Z7060,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z359,Z4816,(R (R Z7821 u52 52) u116 116),Z359⟩,⟨Z1404,Z5508,Z1404,Z1404⟩,⟨Z2159,(R (R Z6629 u52 52) u116 116),Z2159,Z2159⟩,⟨(R u119 Z3248 119),(R Z7194 u77 77),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R Z536 u9 9),Z4956,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1560 96),Z5739,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2287 112),Z6809,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3437,Z7331,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3677,(R Z7581 u89 89),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5140,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1833,Z6162,Z1833,Z1833⟩,⟨(R u112 Z2472 112),Z6964,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z275,Z3875,(R (R Z7731 u89 89) u122 122),Z275⟩,⟨(R u32 Z1219 32),Z5305,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2025,Z6417,Z2025,Z2025⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7102 u118 118),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z405,Z4860,Z405,Z405⟩,⟨(R u32 Z1432 32),Z5610,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2205,Z6714,Z2205,Z2205⟩,⟨Z3318,Z7226,Z3318,Z3318⟩⟩,⟨⟨Z565,Z4981,Z565,Z565⟩,⟨(R u96 Z1601 96),Z5815,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2327,(R Z6840 u98 98),Z2327,Z2327⟩,⟨Z3503,Z7362,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z152,Z3724,Z7603,Z152⟩,⟨(R u51 Z956 51),Z5193,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1899,(R (R Z6210 u52 52) u116 116),Z1899,Z1899⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R (R Z6995 u52 52) u98 98) u116 116),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z297,Z4751,(R (R (R (R Z7754 u52 52) u98 98) u116 116) u118 118),Z297⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5369,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2070 112),(R (R (R Z6509 u52 52) u89 89) u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3105,(R Z7136 u98 98),Z3105,Z3105⟩⟩,⟨⟨(R Z483 u9 9),Z4915,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u21 Z1480 21),Z5650,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2229,Z6739,Z2229,Z2229⟩,⟨Z3341,Z7257,Z3341,Z3341⟩⟩,⟨⟨Z614,Z5005,Z614,Z614⟩,⟨(R u32 Z1636 32),Z5994,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2359 48),(R Z6860 u122 122),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3536,(R Z7396 u122 122),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3816,(R (R Z7622 u52 52) u116 116),(R Z189 u67 67)⟩,⟨(R Z1040 u116 116),Z5236,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1934,(R (R Z6272 u52 52) u116 116),Z1934,Z1934⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z7030 u118 118),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z330,Z4773,Z7781,Z330⟩,⟨Z1368,Z5441,Z1368,Z1368⟩,⟨(R Z2131 u97 97),(R Z6568 u98 98),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3158,(R (R (R Z7160 u52 52) u116 116) u122 122),Z3158,Z3158⟩⟩,⟨⟨Z510,Z4935,Z510,Z510⟩,⟨(R u32 Z1522 32),Z5709,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2249 48),(R Z6768 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3397,(R Z7290 u122 122),Z3397,Z3397⟩⟩,⟨⟨Z693,Z5035,Z693,Z693⟩,⟨(R u96 Z1655 96),(R Z6058 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2401,Z6894,Z2401,Z2401⟩,⟨Z3579,(R (R (R Z7441 u77 77) u89 89) u122 122),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3654,(R (R Z7469 u77 77) u118 118),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z768,Z5078,Z768,Z768⟩,⟨(R u51 Z1785 51),(R Z6128 u89 89),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2436 112),(R (R Z6935 u77 77) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z259,Z3861,(R (R Z7707 u89 89) u118 118),Z259⟩,⟨(R u119 Z1181 119),Z5265,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z2002 u55 55),(R (R (R Z6327 u52 52) u77 77) u116 116),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3006,(R Z7069 u77 77),Z3006,Z3006⟩⟩,⟨⟨Z377,Z4836,(R Z7826 u118 118),Z377⟩,⟨(R Z1408 u89 89),Z5543,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2169,(R Z6641 u122 122),Z2169,Z2169⟩,⟨(R u119 Z3255 119),(R (R Z7199 u77 77) u122 122),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z541,Z4968,Z541,Z541⟩,⟨(R u32 Z1573 32),Z5745,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2305,Z6816,Z2305,Z2305⟩,⟨Z3445,(R Z7346 u89 89),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3697,(R Z7588 u98 98),(R u1 Z91 1)⟩,⟨(R u114 (R u82 Z922 82) 114),Z5144,(R u114 (R u82 Z922 82) 114),(R u114 (R u82 Z922 82) 114)⟩,⟨Z1853,Z6170,Z1853,Z1853⟩,⟨(R u112 Z2476 112),Z6969,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z282,Z3879,(R (R (R Z7735 u52 52) u98 98) u116 116),Z282⟩,⟨(R u96 Z1235 96),Z5337,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2038 48),(R (R Z6426 u52 52) u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7118 u89 89) u98 98),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4898,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u96 Z1446 96),Z5622,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2211,(R Z6721 u98 98),Z2211,Z2211⟩,⟨Z3322,(R (R (R Z7242 u52 52) u89 89) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z575,Z4991,Z575,Z575⟩,⟨(R u96 Z1605 96),Z5835,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2335,(R (R Z6845 u98 98) u122 122),Z2335,Z2335⟩,⟨Z3514,Z7370,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z165,Z3756,(R Z7607 u118 118),Z165⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5197,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6234 u77 77),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2749,(R Z7000 u98 98),Z2749,Z2749⟩⟩,⟨⟨Z305,Z4757,(R (R (R Z7760 u98 98) u118 118) u122 122),Z305⟩,⟨Z1317,Z5376,Z1317,Z1317⟩,⟨(R u112 Z2076 112),(R Z6530 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3121,(R Z7140 u118 118),Z3121,Z3121⟩⟩,⟨⟨Z489,Z4923,Z489,Z489⟩,⟨Z1485,Z5660,Z1485,Z1485⟩,⟨Z2233,(R Z6743 u118 118),Z2233,Z2233⟩,⟨Z3375,(R (R Z7266 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z622,Z5013,Z622,Z622⟩,⟨(R u96 Z1643 96),(R Z6010 u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2363 48),(R Z6866 u122 122),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3555,(R Z7415 u77 77),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3828,(R Z7631 u122 122),(R u1 Z195 1)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5243,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1946,(R Z6298 u77 77),Z1946,Z1946⟩,⟨Z2840,(R Z7042 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z340,Z4777,(R (R Z7786 u52 52) u116 116),Z340⟩,⟨Z1374,Z5456,Z1374,Z1374⟩,⟨Z2136,(R (R Z6578 u52 52) u116 116),Z2136,Z2136⟩,⟨Z3176,(R Z7170 u122 122),Z3176,Z3176⟩⟩,⟨⟨Z518,Z4940,Z518,Z518⟩,⟨(R u32 Z1532 32),Z5717,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2259 48),(R (R Z6773 u52 52) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3418,(R Z7299 u77 77),Z3418,Z3418⟩⟩,⟨⟨Z715,Z5046,Z715,Z715⟩,⟨Z1725,(R (R Z6078 u52 52) u116 116),Z1725,Z1725⟩,⟨(R u48 Z2405 48),(R Z6906 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3615,(R (R (R (R Z7447 u52 52) u77 77) u98 98) u116 116),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3661,(R (R (R Z7477 u52 52) u77 77) u116 116),(R u1 Z39 1)⟩,⟨(R Z774 u77 77),Z5095,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6134,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2460 48),(R (R (R Z6940 u52 52) u77 77) u116 116),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z263,Z3866,(R (R Z7715 u89 89) u122 122),Z263⟩,⟨(R Z1195 u85 85),Z5269,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2014,(R Z6344 u77 77),Z2014,Z2014⟩,⟨(R u51 Z3017 51),(R Z7074 u77 77),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z383,Z4850,(R (R (R Z7840 u52 52) u116 116) u122 122),Z383⟩,⟨Z1413,Z5548,Z1413,Z1413⟩,⟨(R (R Z2188 u98 98) u122 122),(R (R Z6668 u52 52) u116 116),(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7217 u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z548,Z4972,Z548,Z548⟩,⟨(R u32 Z1577 32),Z5749,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2312,(R Z6831 u89 89),Z2312,Z2312⟩,⟨Z3451,(R Z7353 u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3704,(R (R Z7592 u98 98) u118 118),(R u1 Z101 1)⟩,⟨(R u114 (R u82 Z929 82) 114),Z5158,(R u114 (R u82 Z929 82) 114),(R u114 (R u82 Z929 82) 114)⟩,⟨(R (R Z1868 u98 98) u116 116),Z6184,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u112 Z2480 112),(R Z6985 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z287,Z3886,(R Z7740 u98 98),Z287⟩,⟨(R u96 Z1242 96),Z5346,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),(R Z6438 u122 122),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3075,(R (R (R Z7122 u52 52) u89 89) u116 116),Z3075,Z3075⟩⟩,⟨⟨Z472,Z4905,Z472,Z472⟩,⟨(R u96 Z1456 96),Z5628,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2218,(R Z6726 u118 118),Z2218,Z2218⟩,⟨Z3326,(R Z7248 u98 98),Z3326,Z3326⟩⟩,⟨⟨Z593,Z4996,Z593,Z593⟩,⟨Z1624,Z5870,Z1624,Z1624⟩,⟨(R Z2345 u77 77),Z6849,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3521,(R (R Z7377 u52 52) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z181,Z3760,(R (R Z7612 u52 52) u116 116),Z181⟩,⟨(R Z1014 u52 52),Z5205,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6253 u98 98),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7010 u52 52) u116 116),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z310,Z4762,(R Z7768 u98 98),Z310⟩,⟨(R Z1332 u18 18),Z5394,(R Z1332 u18 18),(R Z1332 u18 18)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6538 u98 98),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3134,(R (R Z7146 u52 52) u116 116),Z3134,Z3134⟩⟩,⟨⟨Z498,Z4927,Z498,Z498⟩,⟨(R (R Z1514 u85 85) u89 89),Z5683,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2238,(R Z6749 u77 77),Z2238,Z2238⟩,⟨Z3384,(R (R Z7272 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z639 u9 9),Z5020,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1647 96),Z6034,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2377 112),(R (R Z6872 u52 52) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3561,(R Z7421 u77 77),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3832,(R (R Z7690 u89 89) u98 98),(R u1 Z205 1)⟩,⟨(R u21 Z1099 21),Z5248,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1959,(R (R Z6310 u77 77) u98 98),Z1959,Z1959⟩,⟨(R (R Z2892 u116 116) u118 118),Z7046,(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨(R Z347 u67 67),Z4781,(R Z7800 u122 122),(R Z347 u67 67)⟩,⟨Z1379,Z5461,Z1379,Z1379⟩,⟨Z2142,Z6601,Z2142,Z2142⟩,⟨Z3184,(R Z7178 u98 98),Z3184,Z3184⟩⟩,⟨⟨Z522,Z4944,Z522,Z522⟩,⟨(R u96 Z1546 96),Z5723,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2273 112),(R Z6784 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3425,(R (R Z7304 u77 77) u122 122),Z3425,Z3425⟩⟩,⟨⟨(R Z719 u77 77),Z5059,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6090 u122 122),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2409 48),(R (R Z6911 u52 52) u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3619,(R (R Z7452 u77 77) u98 98),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3668,(R Z7488 u77 77),(R u65 Z62 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5108,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1819,Z6142,Z1819,Z1819⟩,⟨(R u48 Z2465 48),(R Z6945 u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z268,Z3871,(R (R (R Z7722 u52 52) u89 89) u116 116),Z268⟩,⟨(R u32 Z1210 32),Z5274,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2019 119),(R Z6409 u98 98),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3031,(R (R Z7079 u77 77) u122 122),Z3031,Z3031⟩⟩,⟨⟨Z392,Z4855,Z392,Z392⟩,⟨(R u32 Z1420 32),Z5602,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2201,(R (R Z6679 u118 118) u122 122),Z2201,Z2201⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7221 u52 52) u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z560 u67 67),Z4977,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1581 32),Z5776,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2316,(R (R Z6836 u89 89) u122 122),Z2316,Z2316⟩,⟨Z3456,(R (R Z7357 u98 98) u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3712,Z7598,Z141⟩,⟨(R u51 Z943 51),Z5183,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1873,(R Z6196 u98 98),Z1873,Z1873⟩,⟨(R u112 Z2484 112),(R Z6990 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z293,Z4737,(R (R (R Z7748 u52 52) u98 98) u116 116),Z293⟩,⟨Z1255,Z5358,Z1255,Z1255⟩,⟨(R u112 Z2061 112),(R Z6498 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3100 u116 116) u122 122),(R Z7130 u98 98),(R (R Z3100 u116 116) u122 122),(R (R Z3100 u116 116) u122 122)⟩⟩,⟨⟨Z476,Z4911,Z476,Z476⟩,⟨Z1466,Z5636,Z1466,Z1466⟩,⟨Z2225,(R Z6733 u77 77),Z2225,Z2225⟩,⟨Z3333,(R (R Z7252 u98 98) u118 118),Z3333,Z3333⟩⟩,⟨⟨Z606,Z5001,Z606,Z606⟩,⟨(R u32 Z1631 32),Z5966,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2349 48),Z6854,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3528,(R (R (R Z7385 u52 52) u116 116) u122 122),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z185,Z3764,Z7617,Z185⟩,⟨(R u82 Z1018 82),Z5213,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1929,Z6261,Z1929,Z1929⟩,⟨(R u119 Z2822 119),(R (R (R Z7024 u52 52) u116 116) u122 122),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z323,Z4769,(R Z7773 u122 122),Z323⟩,⟨(R (R Z1356 u89 89) u122 122),Z5434,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨Z2110,(R (R Z6550 u98 98) u118 118),Z2110,Z2110⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7153 u118 118),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z506,Z4931,Z506,Z506⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5691,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2242,Z6756,Z2242,Z2242⟩,⟨Z3392,(R (R (R Z7280 u52 52) u116 116) u122 122),Z3392,Z3392⟩⟩,⟨⟨Z671,Z5030,Z671,Z671⟩,⟨(R u96 Z1651 96),(R Z6041 u77 77),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2387 112),(R Z6886 u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3568,(R (R Z7436 u77 77) u89 89),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3849,(R (R Z7695 u89 89) u98 98),(R u1 Z212 1)⟩,⟨(R u82 Z1133 82),Z5256,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z6315 u77 77),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2965,(R Z7053 u77 77),Z2965,Z2965⟩⟩,⟨⟨(R Z352 u67 67),Z4809,(R (R Z7807 u52 52) u116 116),(R Z352 u67 67)⟩,⟨Z1394,Z5491,Z1394,Z1394⟩,⟨Z2153,(R Z6617 u122 122),Z2153,Z2153⟩,⟨Z3211,Z7186,Z3211,Z3211⟩⟩,⟨⟨Z532,Z4949,Z532,Z532⟩,⟨(R u96 Z1556 96),Z5734,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2280 112),(R (R Z6788 u77 77) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3432,Z7323,Z3432,Z3432⟩⟩,⟨⟨Z735,Z5065,Z735,Z735⟩,⟨Z1770,Z6106,Z1770,Z1770⟩,⟨(R u112 Z2428 112),Z6916,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3635,(R (R Z7456 u77 77) u118 118),Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31173 ok31173)
