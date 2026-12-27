import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s42178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 693636810953408534) (lf 57349)) (node (lf 12416524453) (lf 918841537642201128) (lf 1062958370958950470) (lf 12416524453)) (node (lf 114912455614661) (lf 9150422815860589019164) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876133) (lf 10805133350) (lf 1876133) (lf 1876133))) (node (node (lf 112161730035856) (lf 3391821) (lf 882790193923670042) (lf 112161730035856)) (node (lf 32439284441139) (lf 927848737836482614) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448521) (lf 9371765739143089799212) (lf 14027448521) (lf 14027448521)) (node (lf 13503584177088541343790) (lf 141301337931858) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 118208171548823) (lf 3342715) (lf 882795694300626980) (lf 118208171548823)) (node (lf 67624059232283) (lf 963886881576763476) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804116164807) (lf 9371873843126332932172) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950812216) (lf 74774172975112) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 17044242358287) (lf 878288799225069596) (lf 134148204118054) (lf 17044242358287)) (node (lf 499761) (lf 8855220860888101011472) (lf 499761) (lf 499761)) (node (lf 6241869853) (lf 738672804677034006) (lf 6241869853) (lf 6241869853)) (node (lf 140754603163838) (lf 7231862345302922264590) (lf 140754603163838) (lf 140754603163838)))) (node (node (node (lf 4764852231) (lf 3309867) (lf 82468338450454) (lf 4764852231)) (node (lf 7315365933) (lf 927836092177694764) (lf 1126008766681956422) (lf 7315365933)) (node (lf 1486237360290627659) (lf 6862963501421172195358) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16712081609) (lf 17247584306) (lf 16712081609) (lf 16712081609))) (node (node (lf 113811198713999) (lf 3424597) (lf 1125984577425653786) (lf 113811198713999)) (node (lf 16443220149) (lf 954865386523361338) (lf 16443220149) (lf 16443220149)) (node (lf 133605361377491) (lf 7600896323561772761134) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846348531) (lf 1157560360539963508) (lf 16846348531) (lf 16846348531))) (node (node (lf 12416393367) (lf 878285499884830736) (lf 9076743930354720194596) (lf 12416393367)) (node (lf 137451705688218) (lf 1080983768276009050) (lf 137451705688218) (lf 137451705688218)) (node (lf 5973385241) (lf 9372062995410194464846) (lf 5973385241) (lf 5973385241)) (node (lf 13946306041455445753914) (lf 891787497976676360) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 720663361889681550) (lf 954870333855924252) (lf 1062958370958917682) (lf 720663361889681550)) (node (lf 1515697) (lf 5829873772398985314328) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 738675003700289562) (lf 16980353181) (lf 16980353181)) (node (lf 3260675) (lf 1107963581577871374) (lf 3260675) (lf 3260675)))) (node (node (node (lf 110511187435657) (lf 3424567) (lf 7748515298953851863062) (lf 110511187435657)) (node (lf 7449468967) (lf 918829992434565166) (lf 1062964968163213394) (lf 7449468967)) (node (lf 15906480325) (lf 7600896314765679738910) (lf 15906480325) (lf 15906480325)) (node (lf 68726792233005) (lf 1157540566109143108) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11879456911) (lf 3539297) (lf 8707809043382299934746) (lf 11879456911)) (node (lf 135252682408119) (lf 1080973872671359048) (lf 135252682408119) (lf 135252682408119)) (node (lf 134705007206611) (lf 9372026949020989390894) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028021) (lf 9002650693891923230728) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 50031738740763) (lf 981891930814890000) (lf 135247849472038) (lf 50031738740763)) (node (lf 12685058221) (lf 6346364587667236257808) (lf 12685058221) (lf 12685058221)) (node (lf 1794139) (lf 725162012505718792) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 9076861008551869251592) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 29139809902597) (lf 810737553727979550) (lf 1108015258624950322) (lf 29139809902597)) (node (lf 1459208065542299652) (lf 6420178592157042720796) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 761945) (lf 84669777584154) (lf 761945) (lf 761945)) (node (lf 3293455) (lf 9224254820455253835790) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1269899) (lf 3293509) (lf 1062931982814380054) (lf 1269899)) (node (lf 3288702993) (lf 927840490224205876) (lf 3288702993) (lf 3288702993)) (node (lf 114363102445710) (lf 8043735266125826129950) (lf 114363102445710) (lf 114363102445710)) (node (lf 139104127393965) (lf 1098987169387544646) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 116560313417880) (lf 3178869) (lf 945846087204519972) (lf 116560313417880)) (node (lf 12416639157) (lf 1144026466477916236) (lf 12416639157) (lf 12416639157)) (node (lf 65426915254295) (lf 9372026953419035902006) (lf 65426915254295) (lf 65426915254295)) (node (lf 8523800663) (lf 9002704737087451774984) (lf 8523800663) (lf 8523800663))) (node (node (lf 981886983952621706) (lf 837759151089598488) (lf 1126008766681628710) (lf 981886983952621706)) (node (lf 8523341855) (lf 9371648630159615164432) (lf 8523341855) (lf 8523341855)) (node (lf 67626072629275) (lf 738678859104550926) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872513900345131196) (lf 675618016813301774) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3154452519) (lf 981891931754414110) (lf 1098986069003157572) (lf 3154452519)) (node (lf 5839118407) (lf 6862963500321660567580) (lf 5839118407) (lf 5839118407)) (node (lf 1712289) (lf 90170758610980) (lf 1712289) (lf 1712289)) (node (lf 3244315) (lf 9002956941965119864846) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1597579) (lf 3326245) (lf 9224065673668950442006) (lf 1597579)) (node (lf 828759099802157192) (lf 963877533915988008) (lf 1126008766681661510) (lf 828759099802157192)) (node (lf 14027399367) (lf 8043699236229295472668) (lf 14027399367) (lf 14027399367)) (node (lf 16443547845) (lf 129753177489446) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863553039) (lf 3539277) (lf 1062934181702844442) (lf 43433863553039)) (node (lf 1482805) (lf 963877534855512118) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 9150503889449974857772) (lf 16174948557) (lf 16174948557)) (node (lf 13577380161132323242032) (lf 141303082762348) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 117658348617879) (lf 3441021) (lf 7748524313849688014884) (lf 117658348617879)) (node (lf 8254906427) (lf 1117009266760155220) (lf 8254906427) (lf 8254906427)) (node (lf 1108004270019068102) (lf 9298122895628379537484) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16712130777) (lf 882780298319118344) (lf 16712130777) (lf 16712130777))) (node (node (lf 52228882915343) (lf 878297595318222876) (lf 1126034055449444390) (lf 52228882915343)) (node (lf 1056825) (lf 7600896307069098344464) (lf 1056825) (lf 1056825)) (node (lf 8389369933) (lf 88520752775190) (lf 8389369933) (lf 8389369933)) (node (lf 1056893) (lf 8707601871202370748430) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1122313) (lf 3506477) (lf 1098960780235423766) (lf 1122313)) (node (lf 15906250925) (lf 963877534184423468) (lf 1062964968028782666) (lf 15906250925)) (node (lf 1679437) (lf 7600842271570151194654) (lf 1679437) (lf 1679437)) (node (lf 136355549839560) (lf 10805428274) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 783713206245908618) (lf 3424599) (lf 9076680874462378754074) (lf 783713206245908618)) (node (lf 31339772796967) (lf 1080966176089964602) (lf 31339772796967) (lf 31339772796967)) (node (lf 1089990970954113218) (lf 8043699246124900122670) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867093) (lf 1126035157578367094) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14563877001) (lf 756694357259911184) (lf 9224434976534976888868) (lf 14563877001)) (node (lf 4094124061) (lf 1135026963804553306) (lf 4094124061) (lf 4094124061)) (node (lf 103972048106303450790821912) (lf 9298239994716249522262) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 140204713140459) (lf 9076689871766028861448) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1318945) (lf 981891931620196380) (lf 1126008766681628722) (lf 1318945)) (node (lf 2105521) (lf 6862900447727854010392) (lf 2105521) (lf 2105521)) (node (lf 8523604059) (lf 84671052693530) (lf 8523604059) (lf 8523604059)) (node (lf 3326211) (lf 78070292037646) (lf 3326211) (lf 3326211)))) (node (node (node (lf 109961364504713) (lf 3350935) (lf 9224254824853300346902) (lf 109961364504713)) (node (lf 104465417232526) (lf 954858789453594670) (lf 1126015363751723090) (lf 104465417232526)) (node (lf 44535523139599) (lf 8855274911780210950174) (lf 44535523139599) (lf 44535523139599)) (node (lf 1639378441399271468) (lf 1157559257807093828) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 114910844559503) (lf 3309933) (lf 9224317877447106904090) (lf 114910844559503)) (node (lf 135252682399894) (lf 1144024267454660680) (lf 135252682399894) (lf 135252682399894)) (node (lf 16443416787) (lf 9371765743541136310324) (lf 16443416787) (lf 16443416787)) (node (lf 9298276040563618513108) (lf 675614714251886600) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10404369013426366930954) (lf 1144003925214478352) (lf 945863679390810150) (lf 10404369013426366930954)) (node (lf 16980091053) (lf 8043465042451602014224) (lf 16980091053) (lf 16980091053)) (node (lf 67626206978123) (lf 88519813447688) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329366109) (lf 1125974681821495304) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1315079681179164676) (lf 878304192522305566) (lf 137447141654578) (lf 1315079681179164676)) (node (lf 125907840344261) (lf 7379409283991684235292) (lf 125907840344261) (lf 125907840344261)) (node (lf 729121) (lf 1157559254988521498) (lf 729121) (lf 729121)) (node (lf 3457297) (lf 891790798927478798) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13758505099) (lf 3408201) (lf 9076897045045469675542) (lf 13758505099)) (node (lf 7583703057) (lf 981883685752750132) (lf 7583703057) (lf 7583703057)) (node (lf 1712209) (lf 9298140884738121613342) (lf 1712209) (lf 1712209)) (node (lf 9298240007368015970476) (lf 1157562556476244038) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 17044108140551) (lf 3252619) (lf 1107975676205776932) (lf 17044108140551)) (node (lf 12416622761) (lf 963883580894396494) (lf 12416622761) (lf 12416622761)) (node (lf 65426781003799) (lf 8043699252721969889338) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204444672243) (lf 738665109035188232) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10478164998020239958042) (lf 927831143637172248) (lf 134148203823142) (lf 10478164998020239958042)) (node (lf 17114325179) (lf 6641539514444890226704) (lf 17114325179) (lf 17114325179)) (node (lf 121510733439131) (lf 78073982926862) (lf 121510733439131) (lf 121510733439131)) (node (lf 2089087) (lf 6051225688587089690638) (lf 2089087) (lf 2089087))) (node (node (lf 3154436103) (lf 1116999920575774750) (lf 9076743947946906239044) (lf 3154436103)) (node (lf 118211393167559) (lf 8043564128240474112028) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876163) (lf 90170758905892) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 9003074035555431710734) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 4630814725) (lf 3424553) (lf 738672807227195414) (lf 4630814725)) (node (lf 163830319906826) (lf 1116985077504344104) (lf 9076743949046417866822) (lf 163830319906826)) (node (lf 14027399365) (lf 8043744272225569259548) (lf 14027399365) (lf 14027399365)) (node (lf 909383) (lf 8657944614) (lf 909383) (lf 909383))) (node (node (lf 81605370651179753903570950) (lf 3539279) (lf 1125984577425555482) (lf 81605370651179753903570950)) (node (lf 64324987412517) (lf 1135007172595253302) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948497) (lf 9298086849239174463532) (lf 16174948497) (lf 16174948497)) (node (lf 16175177937) (lf 1157562559026380908) (lf 16175177937) (lf 16175177937))) (node (node (lf 1253401) (lf 3359103) (lf 9076689887159191650340) (lf 1253401)) (node (lf 8254873627) (lf 981902377450422358) (lf 8254873627) (lf 8254873627)) (node (lf 1108003719927611542) (lf 9298239989218691383372) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16711884985) (lf 74774173073416) (lf 16711884985) (lf 16711884985))) (node (node (lf 86441664369572614550798358) (lf 878304192388087836) (lf 945863679390810162) (lf 86441664369572614550798358)) (node (lf 1564857) (lf 8043681215233716191248) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 1062938032812687382) (lf 14832853197) (lf 14832853197)) (node (lf 2105597) (lf 78068681326606) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13745036271621) (lf 3195187) (lf 891795194289471510) (lf 13745036271621)) (node (lf 15906349229) (lf 1116987276527599660) (lf 1099008059235991626) (lf 15906349229)) (node (lf 59928551710789) (lf 9371729702649489375262) (lf 59928551710789) (lf 59928551710789)) (node (lf 136355549610152) (lf 135247849472033) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 927837191354310794) (lf 3539291) (lf 891797395997245466) (lf 927837191354310794)) (node (lf 65424633258023) (lf 1144016570873266234) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135158341) (lf 8043708253324154880046) (lf 64327135158341) (lf 64327135158341)) (node (lf 1675407239156768852) (lf 639585916427550728) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 17044376608779) (lf 819744752043212816) (lf 9224480012531250675748) (lf 17044376608779)) (node (lf 8389107765) (lf 1144046259834699888) (lf 8389107765) (lf 8389107765)) (node (lf 14564384921) (lf 9372081028500401651824) (lf 14564384921) (lf 14564384921)) (node (lf 139105067032763) (lf 74774173270024) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 270353) (lf 1134996726765027356) (lf 135247849668658) (lf 270353)) (node (lf 1630403) (lf 6863008534118911098904) (lf 1630403) (lf 1630403)) (node (lf 6376054815) (lf 891797393312587802) (lf 6376054815) (lf 6376054815)) (node (lf 3457285) (lf 1098956382189010958) (lf 3457285) (lf 3457285)))) (node (node (node (lf 1138699) (lf 3473729) (lf 891795196973989910) (lf 1138699)) (node (lf 104465417232526) (lf 1080959579020197934) (lf 9224471044914414518380) (lf 104465417232526)) (node (lf 52232104534031) (lf 8043681222930297585694) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104127639725) (lf 108856617779233) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114910844559497) (lf 3342703) (lf 1098962979259269146) (lf 114910844559497)) (node (lf 3825655833) (lf 954875282128011340) (lf 3825655833) (lf 3825655833)) (node (lf 134705007206597) (lf 8855274924974350483510) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298262528114529304756) (lf 675614718278418440) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 120407060603019) (lf 878288798956634136) (lf 1107993268392067110) (lf 120407060603019)) (node (lf 4228341807) (lf 6862891436130552741904) (lf 4228341807) (lf 4228341807)) (node (lf 67626341195859) (lf 1098966828892192776) (lf 67626341195859) (lf 67626341195859)) (node (lf 114852675792889672658288700) (lf 6051207674188580175886) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 125906229502117) (lf 918841536971112478) (lf 891820483325509700) (lf 125906229502117)) (node (lf 1026932878649893058) (lf 7895918118056491204636) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1810649) (lf 1125984577896005658) (lf 1810649) (lf 1810649)) (node (lf 3227927) (lf 945833992576909326) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11611119761) (lf 3539273) (lf 738675006250450970) (lf 11611119761)) (node (lf 16174686383) (lf 1135006073083625524) (lf 16174686383) (lf 16174686383)) (node (lf 5436465169) (lf 9372080983420424912926) (lf 5436465169) (lf 5436465169)) (node (lf 7584210991) (lf 7382581281) (lf 7584210991) (lf 7584210991))) (node (node (lf 30238650327047) (lf 3473785) (lf 90164919943204) (lf 30238650327047)) (node (lf 16711622825) (lf 1080977171206242382) (lf 16711622825) (lf 16711622825)) (node (lf 103367511432038939215151126) (lf 8855419042361449857082) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775308983) (lf 9076536749378697986056) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14832345243) (lf 963877532842246168) (lf 115456103563302) (lf 14832345243)) (node (lf 12819226783) (lf 8043492064049366286352) (lf 12819226783) (lf 12819226783)) (node (lf 120960977617050) (lf 88520216100878) (lf 120960977617050) (lf 120960977617050)) (node (lf 69826975227999) (lf 7305604285601620901902) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 26940786663461) (lf 783718705078321192) (lf 9076861041537218084932) (lf 26940786663461)) (node (lf 117661570228418) (lf 9371765730346996776988) (lf 117661570228418) (lf 117661570228418)) (node (lf 1925283) (lf 1125990077601628196) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 1107963581578461198) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 2617319431) (lf 3162411) (lf 9224110709665224228886) (lf 2617319431)) (node (lf 3288703013) (lf 810742501865848876) (lf 9076861042636729712710) (lf 3288703013)) (node (lf 14027399305) (lf 9371927859933582409756) (lf 14027399305) (lf 14027399305)) (node (lf 581671) (lf 107762944606258) (lf 581671) (lf 581671))) (node (node (lf 96216999387275) (lf 3277139) (lf 945840589646479386) (lf 96216999387275)) (node (lf 11363716799950966136868) (lf 900822190994817082) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 185823237144659) (lf 9372026947921477763116) (lf 185823237144659) (lf 185823237144659)) (node (lf 1153054011597390000) (lf 137447141654561) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10330573028833030774806) (lf 3473791) (lf 1107975676206071844) (lf 10330573028833030774806)) (node (lf 104466222637210) (lf 1135024764781297750) (lf 104466222637210) (lf 104466222637210)) (node (lf 8120901719) (lf 9372081008709192351820) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979451) (lf 882780298721918984) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 105014032031895) (lf 918841536836894748) (lf 1107993268392067122) (lf 105014032031895)) (node (lf 1548473) (lf 8855364976076177129488) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 1107967979624341526) (lf 16980353237) (lf 16980353237)) (node (lf 3187075) (lf 945833992576614414) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926082057) (lf 3326259) (lf 1098960780235522070) (lf 40134926082057)) (node (lf 3288719375) (lf 819750800632234030) (lf 137447141654602) (lf 3288719375)) (node (lf 130306155323589) (lf 8043600158137004769310) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 1157533969039278148) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090458612408334) (lf 3440993) (lf 84669777920026) (lf 10035389090458612408334)) (node (lf 93696104730989123407757334) (lf 963880282359513160) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308438262711230532) (lf 8855419035764380090414) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 139104664576213) (lf 639585918843469832) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 50029725442059) (lf 927848735286345744) (lf 115454224252966) (lf 50029725442059)) (node (lf 12685107381) (lf 1144052854756982908) (lf 12685107381) (lf 12685107381)) (node (lf 16711885001) (lf 141303082745889) (lf 16711885001) (lf 16711885001)) (node (lf 9372081034555501134042) (lf 945830695921139720) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1319057) (lf 878294296917508126) (lf 1108000964973576242) (lf 1319057)) (node (lf 42336097181701) (lf 9372062965723380514840) (lf 42336097181701) (lf 42336097181701)) (node (lf 778333) (lf 1157540563290570778) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 7748515294555805351950) (lf 3547567) (lf 3547567)))) (node (node (node (lf 221195) (lf 3178821) (lf 82470754664470) (lf 221195)) (node (lf 3288719401) (lf 819754099167117364) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929465414) (lf 8043708244528061857822) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057627309) (lf 1157554859894734918) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14295670937) (lf 3457393) (lf 90163309232164) (lf 14295670937)) (node (lf 8120639541) (lf 1080976071694614604) (lf 8120639541) (lf 8120639541)) (node (lf 9003002018649834406084) (lf 9371873831031705026614) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827109511255) (lf 693629111956094984) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 837756402579759242) (lf 783715955561054232) (lf 1062958370958917670) (lf 837756402579759242)) (node (lf 4228309023) (lf 7895909104260166680592) (lf 4228309023) (lf 4228309023)) (node (lf 67626341195803) (lf 693632410155433998) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067245789) (lf 7305586271203111387150) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1026919682362613922) (lf 954870333990141982) (lf 9076689904751377694788) (lf 1026919682362613922)) (node (lf 47834058006599) (lf 9297870667660967264284) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777873) (lf 882795691481792545) (lf 1777873) (lf 1777873)) (node (lf 3408153) (lf 1107963581578166286) (lf 3408153) (lf 3408153)))) (node (node (node (lf 94568470151306) (lf 3260747) (lf 9002749782979330211866) (lf 94568470151306)) (node (lf 11879653521) (lf 900827140072210486) (lf 11879653521) (lf 11879653521)) (node (lf 7583965257) (lf 7600842279266732589100) (lf 7583965257) (lf 7583965257)) (node (lf 8523735119) (lf 135250735710282) (lf 8523735119) (lf 8523735119))) (node (node (lf 10256777044238889312262) (lf 3219847) (lf 1125990074983792676) (lf 10256777044238889312262)) (node (lf 4094124083) (lf 1135020368882270286) (lf 4094124083) (lf 4094124083)) (node (lf 119311441748119) (lf 9372026955618059157562) (lf 119311441748119) (lf 119311441748119)) (node (lf 1117028513516011702) (lf 891787497707978760) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1548445) (lf 1134996726496591896) (lf 129749754937382) (lf 1548445)) (node (lf 516157) (lf 6862963493724590800912) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 78073983516686) (lf 1810525) (lf 1810525)) (node (lf 115457138711701987074490430) (lf 9076491716680959082510) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10920724719606218145800) (lf 837761900606865448) (lf 9076897070334237114436) (lf 10920724719606218145800)) (node (lf 48933166948361) (lf 7822257242551085383708) (lf 48933166948361) (lf 48933166948361)) (node (lf 1089999767986520226) (lf 108856349081633) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3440927) (lf 693636808537489430) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 7748326147769501958166) (lf 90117)) (node (lf 11342749833) (lf 927833893154439208) (lf 108859033731142) (lf 11342749833)) (node (lf 119310502125765) (lf 9297996768450533867548) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443613413) (lf 8657649702) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3440973) (lf 891797393312628762) (lf 1171471)) (node (lf 168228903354419) (lf 954863187500105782) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948559) (lf 8043618180232095678508) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 1157559258746617938) (lf 1974385) (lf 1974385))) (node (node (lf 118209782161559) (lf 3375485) (lf 9076680879959936892964) (lf 118209782161559)) (node (lf 4228341811) (lf 981901277938794580) (lf 4228341811) (lf 4228341811)) (node (lf 118211661586583) (lf 9371900864724097204300) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710259286072) (lf 1098953083654029320) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 34636696870935) (lf 756694358065217564) (lf 135247849963558) (lf 34636696870935)) (node (lf 499745) (lf 6863008529720864587792) (lf 499745) (lf 499745)) (node (lf 6241820749) (lf 88520752676886) (lf 6241820749) (lf 6241820749)) (node (lf 140754603131070) (lf 7305649321597894688782) (lf 140754603131070) (lf 140754603131070)))) (node (node (node (lf 2617434119) (lf 3326251) (lf 945838390623125526) (lf 2617434119)) (node (lf 11068532865974057410596) (lf 927848737165393964) (lf 9076897071433748742214) (lf 11068532865974057410596)) (node (lf 1486230763086635018) (lf 8043555122140730982430) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16712081577) (lf 141301337702450) (lf 16712081577) (lf 16712081577))) (node (node (lf 113810124955787) (lf 3539285) (lf 8707745992987516633114) (lf 113810124955787)) (node (lf 16443154597) (lf 963872585778118714) (lf 16443154597) (lf 16443154597)) (node (lf 981902380739748034) (lf 8043618181331607306286) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16577880275) (lf 1126034055449444385) (lf 16577880275) (lf 16577880275))) (node (node (lf 14563877015) (lf 734172510832263184) (lf 9224317882944665042980) (lf 14563877015)) (node (lf 1548349) (lf 1080983770423492698) (lf 1548349) (lf 1548349)) (node (lf 8120901705) (lf 9372081009808703979598) (lf 8120901705) (lf 8120901705)) (node (lf 1702428837122097210) (lf 8707754990291166740488) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 855771900802187414) (lf 963859940924637212) (lf 108859033698354) (lf 855771900802187414)) (node (lf 1515681) (lf 6862891440528599253016) (lf 1515681) (lf 1515681)) (node (lf 9298154428528259072156) (lf 738678859909857306) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3285391) (lf 1125977980355788814) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110512261177481) (lf 3522871) (lf 882787997719232534) (lf 110512261177481)) (node (lf 7449468943) (lf 918841538044854318) (lf 9076861049233799479378) (lf 7449468943)) (node (lf 15906611405) (lf 7822257243650597011486) (lf 15906611405) (lf 15906611405)) (node (lf 1639378441600868428) (lf 1157554859760517188) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 14026940559) (lf 3424615) (lf 945840591525789722) (lf 14026940559)) (node (lf 1107989974287310998) (lf 1117002669690388552) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14832804051) (lf 9298276001523035996206) (lf 14832804051) (lf 14832804051)) (node (lf 136905641074869) (lf 9076437670186895654920) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50031738707979) (lf 1080953530431176720) (lf 137447141163046) (lf 50031738707979)) (node (lf 12685058205) (lf 6420151563962208682000) (lf 12685058205) (lf 12685058205)) (node (lf 51133398278219) (lf 725164211529007112) (lf 51133398278219) (lf 51133398278219)) (node (lf 9372076526007534436538) (lf 9224434961141814099976) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 29140078338053) (lf 878300893987373086) (lf 1126029657402867762) (lf 29140078338053)) (node (lf 1459212463588810756) (lf 6641539521041959993372) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 761937) (lf 88521021702170) (lf 761937) (lf 761937)) (node (lf 3375377) (lf 891790796511559694) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10403045515) (lf 3342661) (lf 9076861016248450646038) (lf 10403045515)) (node (lf 7583703085) (lf 927848737702264884) (lf 7583703085) (lf 7583703085)) (node (lf 13960339598) (lf 8043744273325080887326) (lf 13960339598) (lf 13960339598)) (node (lf 9298240007368016167116) (lf 1157559257941311558) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14228553880) (lf 3277173) (lf 1062939679260983332) (lf 14228553880)) (node (lf 12416639145) (lf 1144026468625399884) (lf 12416639145) (lf 12416639145)) (node (lf 52232641470487) (lf 9372062982216054931510) (lf 52232641470487) (lf 52232641470487)) (node (lf 8523800631) (lf 9076491713382424199176) (lf 8523800631) (lf 8523800631))) (node (node (lf 1286173) (lf 878304192119652376) (lf 115454224449574) (lf 1286173)) (node (lf 12819325111) (lf 6198817656675055681552) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357961242) (lf 738668412871671822) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345000124) (lf 9002686725987477143566) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3691323431) (lf 1080953531370700830) (lf 1107993268392116292) (lf 3691323431)) (node (lf 5302181895) (lf 8043555121041219354652) (lf 5302181895) (lf 5302181895)) (node (lf 1153042465383121056) (lf 141298250629156) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3277083) (lf 9076743918260092289038) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 13020446858) (lf 3211559) (lf 738672804811276310) (lf 13020446858)) (node (lf 3959808045) (lf 981877088682983464) (lf 8707809067571555745862) (lf 3959808045)) (node (lf 14564270279) (lf 9371864809538799108124) (lf 14564270279) (lf 14564270279)) (node (lf 16443547813) (lf 141303082745894) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603750407) (lf 3359055) (lf 84669777625114) (lf 25840603750407)) (node (lf 31339638579237) (lf 981884785264377910) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027432081) (lf 9298077842039919706156) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279995991998988336) (lf 1157559260491448428) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 117659959230615) (lf 3473789) (lf 8707755005684329529380) (lf 117659959230615)) (node (lf 3959840795) (lf 1135023665269669972) (lf 3959840795) (lf 3959840795)) (node (lf 972895731106496662) (lf 8855419052257054507084) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16712130745) (lf 891787497708077064) (lf 16712130745) (lf 16712130745))) (node (node (lf 52231030431771) (lf 810737553593761820) (lf 1126035154961088550) (lf 52231030431771)) (node (lf 401441) (lf 8043618164838932889616) (lf 401441) (lf 401441)) (node (lf 6241755165) (lf 141297310908438) (lf 6241755165) (lf 6241755165)) (node (lf 1056889) (lf 738668411596603406) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13745036271623) (lf 3359023) (lf 1107967979624382486) (lf 13745036271623)) (node (lf 12684992677) (lf 981879287706239020) (lf 115456103563338) (lf 12684992677)) (node (lf 44535388921925) (lf 8043564129339985739806) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355549839528) (lf 8657944626) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 927828394321764490) (lf 3178841) (lf 9224254827052323602458) (lf 927828394321764490)) (node (lf 31339772698647) (lf 1116994973108994106) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 8855355985369596788782) (lf 1744981) (lf 1744981)) (node (lf 68727597867061) (lf 1157562559697469558) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14564139161) (lf 774708755769425936) (lf 1098968476817408036) (lf 14564139161)) (node (lf 8389107771) (lf 1117024659922944112) (lf 8389107771) (lf 8389107771)) (node (lf 14564384981) (lf 9298239996915272777818) (lf 14564384981) (lf 14564384981)) (node (lf 140204713140443) (lf 9224263824355973709832) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 270367) (lf 1080953531236483100) (lf 115454224449586) (lf 270367)) (node (lf 2105505) (lf 7600770210677578252312) (lf 2105505) (lf 2105505)) (node (lf 6376087583) (lf 88521021210650) (lf 6376087583) (lf 6376087583)) (node (lf 3350935) (lf 945833992576712718) (lf 3350935) (lf 3350935)))) (node (node (node (lf 109962438246537) (lf 3375425) (lf 891795194558070806) (lf 109962438246537)) (node (lf 12752126127) (lf 963865988708352046) (lf 9224480037820018114642) (lf 12752126127)) (node (lf 61028197556295) (lf 9150422816960100646942) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057873101) (lf 1157560357318737988) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11879456905) (lf 3342701) (lf 1062934181837635610) (lf 11879456905)) (node (lf 1515577) (lf 1144024269602144328) (lf 1515577) (lf 1515577)) (node (lf 134704738771141) (lf 8043618184630142189620) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298276040563618513076) (lf 7305586267904576503816) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10404369013426501148682) (lf 734172511369134104) (lf 1062957271447273510) (lf 10404369013426501148682)) (node (lf 16980091037) (lf 5829873768000938803216) (lf 16980091037) (lf 16980091037)) (node (lf 51133398212635) (lf 1157554855733985288) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329366077) (lf 9224470989938833129480) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1315079681447600132) (lf 900809546275553310) (lf 1108019656671526962) (lf 1315079681447600132)) (node (lf 125908377247941) (lf 7526983236581629083676) (lf 125908377247941) (lf 125908377247941)) (node (lf 1056849) (lf 1107974029354909722) (lf 1056849) (lf 1056849)) (node (lf 3490065) (lf 9002902898769591320590) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11611119755) (lf 3424585) (lf 9224480004834669281302) (lf 11611119755)) (node (lf 11879702701) (lf 981891933230809140) (lf 11879702701) (lf 11879702701)) (node (lf 5436465229) (lf 9371927861033094037534) (lf 5436465229) (lf 5436465229)) (node (lf 9298226494919463764140) (lf 115459526115402) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 30238650343447) (lf 3408249) (lf 1125990074983694372) (lf 30238650343447)) (node (lf 12416622745) (lf 963883583041880142) (lf 12416622745) (lf 12416622745)) (node (lf 65427317907479) (lf 9371864826031473524794) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775538359) (lf 738665110645800968) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1279072875734892573) (lf 927848735823216664) (lf 135247849668646) (lf 1279072875734892573)) (node (lf 12819292335) (lf 6862900443329807499280) (lf 12819292335) (lf 12819292335)) (node (lf 138003542139035) (lf 141296773939214) (lf 138003542139035) (lf 138003542139035)) (node (lf 69827243729007) (lf 693632410490978318) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 3691307015) (lf 1134996726899245086) (lf 9224317900536851087428) (lf 3691307015)) (node (lf 963883583378350274) (lf 8043591149838238384156) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1876131) (lf 141298250924068) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 9076861011850404134926) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1170973288927657989) (lf 3457321) (lf 7748371183765775745046) (lf 1170973288927657989)) (node (lf 163831125213194) (lf 1134999476013858856) (lf 9224317901636362715206) (lf 163831125213194)) (node (lf 14564270277) (lf 8855419025868775440412) (lf 14564270277) (lf 14564270277)) (node (lf 909351) (lf 17247879206) (lf 909351) (lf 909351))) (node (node (lf 81605370723237347941498886) (lf 3162451) (lf 882790193923768346) (lf 81605370723237347941498886)) (node (lf 64325255864357) (lf 1135014320695902262) (lf 64325255864357) (lf 64325255864357)) (node (lf 8855378520966094717072) (lf 9371873825534146887724) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175177905) (lf 141303619682414) (lf 16175177905) (lf 16175177905))) (node (node (lf 48929945346057) (lf 3383707) (lf 9224263839749136498724) (lf 48929945346057)) (node (lf 94905178124558541550665754) (lf 981902379597906006) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 9372026965513663807564) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812229816) (lf 1098953083654127624) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86441664369572614550798350) (lf 900809546141335580) (lf 1062957271447273522) (lf 86441664369572614550798350)) (node (lf 1564849) (lf 8043699229632225706000) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 1157554856673509398) (lf 16980353243) (lf 16980353243)) (node (lf 2105593) (lf 882783596853903374) (lf 2105593) (lf 2105593)))) (node (node (node (lf 22541666230281) (lf 3227955) (lf 82468338548758) (lf 22541666230281)) (node (lf 1062952877965025444) (lf 1135001675037114412) (lf 1126029657402867786) (lf 1062952877965025444)) (node (lf 59929625469003) (lf 6862999530218191224862) (lf 59929625469003) (lf 59929625469003)) (node (lf 1117024664285675688) (lf 141303753916466) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 1187857) (lf 3318163) (lf 9002902905366661087258) (lf 1187857)) (node (lf 65424633258007) (lf 927851485340483656) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327403610181) (lf 8855364992568851546158) (lf 64327403610181) (lf 64327403610181)) (node (lf 1675407239156768820) (lf 639585917232857096) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 32437673631771) (lf 837759150552727568) (lf 107756703334438) (lf 32437673631771)) (node (lf 4094009373) (lf 1135043456478969976) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 9372081032898448162936) (lf 14564368585) (lf 14564368585)) (node (lf 140204578791643) (lf 1098953083654324232) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1319071) (lf 1135014318951071772) (lf 137447141359666) (lf 1319071)) (node (lf 1728707) (lf 9371765728147973521432) (lf 1728707) (lf 1728707)) (node (lf 8523604047) (lf 891801247240732698) (lf 8523604047) (lf 8523604047)) (node (lf 3482023) (lf 1107963581577969678) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1812062219) (lf 3506497) (lf 9002902903167637831702) (lf 1812062219)) (node (lf 12752117902) (lf 1116988376039227438) (lf 1108019656671527022) (lf 12752117902)) (node (lf 61028197556239) (lf 8043699237328807100446) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104396091621) (lf 141300532330566) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7674638256168252850312) (lf 3375473) (lf 1107970178648227866) (lf 7674638256168252850312)) (node (lf 8120639543) (lf 963882483530252364) (lf 8120639543) (lf 8120639543)) (node (lf 14832804037) (lf 9371783759039157452854) (lf 14832804037) (lf 14832804037)) (node (lf 9298276040562678857908) (lf 9002686722688942260232) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 120409073885339) (lf 756694357796782104) (lf 1126007667169984550) (lf 120409073885339)) (node (lf 4228341791) (lf 7526974222785304559632) (lf 4228341791) (lf 4228341791)) (node (lf 52232909905947) (lf 1107974028146950152) (lf 52232909905947) (lf 52232909905947)) (node (lf 114852675792889672121417788) (lf 675618011981463566) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 810742502202319010) (lf 927831144039825438) (lf 8707755023276515573828) (lf 810742502202319010)) (node (lf 1026937276696404162) (lf 8043492070646436053020) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1810641) (lf 1157562553523453978) (lf 1810641) (lf 1810641)) (node (lf 3277079) (lf 1062927584633372686) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13758603409) (lf 3162443) (lf 7748371185964799000602) (lf 13758603409)) (node (lf 11879686313) (lf 1144013272338382900) (lf 11879686313) (lf 11879686313)) (node (lf 5436448841) (lf 9371765736944066543656) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574799) (lf 10805428298) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 47832447049751) (lf 3506553) (lf 945846087204618276) (lf 47832447049751)) (node (lf 16711622809) (lf 1117005968225271886) (lf 16711622809) (lf 16711622809)) (node (lf 103367511432038939215052822) (lf 9150566947541339553850) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310192311) (lf 9224110701968642834440) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12684861595) (lf 981874339165716504) (lf 1098993765584617510) (lf 12684861595)) (node (lf 17114325167) (lf 8855148803294062952464) (lf 17114325167) (lf 17114325167)) (node (lf 1126020867820241050) (lf 1157554856136638478) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 115457138711704186634747966) (lf 693632412906897422) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 31338833174565) (lf 878297596123529256) (lf 1098986069003452484) (lf 31338833174565)) (node (lf 1646665) (lf 7379535384781250838556) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 1157562554194542628) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 1125977980356378638) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 4764803079) (lf 3195179) (lf 82466727837718) (lf 4764803079)) (node (lf 7315267629) (lf 819749701120606252) (lf 9224434995226674561094) (lf 7315267629)) (node (lf 14564270217) (lf 9372080982320913285148) (lf 14564270217) (lf 14564270217)) (node (lf 1612353545167224870) (lf 141300398063666) (lf 1612353545167224870) (lf 1612353545167224870))) (node (node (lf 113809185431691) (lf 3293523) (lf 84669777723418) (lf 113809185431691)) (node (lf 12416622757) (lf 918836589504331834) (lf 12416622757) (lf 12416622757)) (node (lf 185823505580115) (lf 9372080991117006307372) (lf 185823505580115) (lf 185823505580115)) (node (lf 16577896691) (lf 137449758998638) (lf 16577896691) (lf 16577896691))) (node (node (lf 84628054252200188107210760) (lf 3506559) (lf 1125990074983989284) (lf 84628054252200188107210760)) (node (lf 137451705696443) (lf 1135024766928781398) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401625) (lf 8855392031758801862734) (lf 5973401625) (lf 5973401625)) (node (lf 68727731871803) (lf 882780301137838088) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 105014032031887) (lf 927831143905607708) (lf 1126007667169984562) (lf 105014032031887)) (node (lf 1548465) (lf 9372026932528314974224) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 1107974029086474262) (lf 14832803997) (lf 14832803997)) (node (lf 3195139) (lf 1062927584633077774) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79791760605864921497911300) (lf 3391797) (lf 1107967979624480790) (lf 79791760605864921497911300)) (node (lf 7449485359) (lf 837765199141748782) (lf 1108019656671526986) (lf 7449485359)) (node (lf 14027432133) (lf 9371765731446508404766) (lf 14027432133) (lf 14027432133)) (node (lf 68727060930637) (lf 107762944655428) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82209907429036952849072136) (lf 3473761) (lf 1098962979258974234) (lf 82209907429036952849072136)) (node (lf 135802102669463) (lf 963880284506996808) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307530437) (lf 9298140893534214635566) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664576181) (lf 7748272096877392019464) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 50031738724379) (lf 954852740864573456) (lf 129749620244518) (lf 50031738724379)) (node (lf 12685107373) (lf 1144052856904466556) (lf 12685107373) (lf 12685107373)) (node (lf 14564270233) (lf 134151224172660) (lf 14564270233) (lf 14564270233)) (node (lf 9372081034555501134010) (lf 9002956938666584981512) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1351843) (lf 774708756708950046) (lf 1126015363751493682) (lf 1351843)) (node (lf 46734143692805) (lf 9372080980121890029592) (lf 46734143692805) (lf 46734143692805)) (node (lf 778329) (lf 1062934181702803482) (lf 778329) (lf 778329)) (node (lf 3211529) (lf 882783599672721422) (lf 3211529) (lf 3211529)))) (node (node (node (lf 5033385995) (lf 3195205) (lf 1125982378402594838) (lf 5033385995)) (node (lf 3288719377) (lf 837768497676632116) (lf 3288719377) (lf 3288719377)) (node (lf 100949364644900102929432590) (lf 8855364983772758523934) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590605) (lf 108862456578118) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14295670941) (lf 3482023) (lf 882795691481808932) (lf 14295670941)) (node (lf 3825541145) (lf 1117004868713644108) (lf 3825541145) (lf 3825541145)) (node (lf 1761367) (lf 9371900852629469298742) (lf 1761367) (lf 1761367)) (node (lf 69827109511223) (lf 693629114372014088) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 981871590655615114) (lf 878297595049787416) (lf 108859033698342) (lf 981871590655615114)) (node (lf 8523341879) (lf 8043483056850111528976) (lf 8523341879) (lf 8523341879)) (node (lf 67626072694859) (lf 725164211931660302) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245757) (lf 675618014397382670) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1026919682631049378) (lf 963859941058854942) (lf 9224263857341322543172) (lf 1026919682631049378)) (node (lf 43435608825863) (lf 9371657643955939688476) (lf 43435608825863) (lf 43435608825863)) (node (lf 2105561) (lf 882795697723179044) (lf 2105561) (lf 2105561)) (node (lf 3424537) (lf 1125977980356083726) (lf 3424537) (lf 3424537)))) (node (node (node (lf 112160656195722) (lf 3293515) (lf 9076536759274302636058) (lf 112160656195722)) (node (lf 16174686377) (lf 918834390481076278) (lf 16174686377) (lf 16174686377)) (node (lf 5436416017) (lf 8855220876281263800364) (lf 5436416017) (lf 5436416017)) (node (lf 8523735087) (lf 141303753916490) (lf 8523735087) (lf 8523735087))) (node (node (lf 84023517546408279848181766) (lf 3244411) (lf 7305793448880598712356) (lf 84023517546408279848181766)) (node (lf 33539064487963) (lf 1144027565989544014) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804250415303) (lf 9371864833728054919240) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050111280234678) (lf 74771757056008) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1810589) (lf 1135014318682636312) (lf 1099008059235991590) (lf 1810589)) (node (lf 516153) (lf 8043555114444149587984) (lf 516153) (lf 516153)) (node (lf 6241869909) (lf 141296774529038) (lf 6241869909) (lf 6241869909)) (node (lf 140204578889919) (lf 9224065669270903930894) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 97318121808009) (lf 900812295390167080) (lf 9224471022924181962820) (lf 97318121808009)) (node (lf 12101460473106039095364) (lf 7896044218846057807900) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1941733) (lf 108862456250406) (lf 1941733) (lf 1941733)) (node (lf 3473695) (lf 693636809342795798) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 141837671120900) (lf 3260709) (lf 693636813369327638) (lf 141837671120900)) (node (lf 11879653513) (lf 927848736896958504) (lf 1098987168514785350) (lf 11879653513)) (node (lf 13490512069) (lf 9371783744745506291740) (lf 13490512069) (lf 13490512069)) (node (lf 15906676933) (lf 17247584294) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603766799) (lf 3457357) (lf 84667361706010) (lf 25840603766799)) (node (lf 168229171789875) (lf 954870335600754742) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448465) (lf 7600977387255553949740) (lf 14027448465) (lf 14027448465)) (node (lf 62129856946257) (lf 1126015366369067090) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782210711) (lf 3391869) (lf 9224254832549881741348) (lf 118209782210711)) (node (lf 34638576115739) (lf 981901280086278228) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804116164759) (lf 8855401037858544992332) (lf 135804116164759) (lf 135804116164759)) (node (lf 13872528070710125068344) (lf 1107960283042988040) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 52228882915351) (lf 774708756574732316) (lf 137447141654566) (lf 52228882915351)) (node (lf 466993) (lf 9371765723749927010320) (lf 466993) (lf 466993)) (node (lf 8389369941) (lf 82472029437974) (lf 8389369941) (lf 8389369941)) (node (lf 2105473) (lf 738668409180684302) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764917767) (lf 3391789) (lf 1062931982679588886) (lf 4764917767)) (node (lf 11879686309) (lf 954857689941966892) (lf 9224471024023693590598) (lf 11879686309)) (node (lf 1486237360156401674) (lf 6715398556030482104350) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16174882985) (lf 141303082745906) (lf 16174882985) (lf 16174882985))) (node (node (lf 113811198697611) (lf 3359063) (lf 882790196742488090) (lf 113811198697611)) (node (lf 1098981675520925860) (lf 981886984287633466) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1089988771796639938) (lf 8855274920576303972398) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 16846315731) (lf 1126034055919255668) (lf 16846315731) (lf 16846315731))) (node (node (lf 119307280507017) (lf 734173610343907344) (lf 1062939679395774500) (lf 119307280507017)) (node (lf 4094124085) (lf 1117012565295038554) (lf 4094124085) (lf 4094124085)) (node (lf 5973286937) (lf 9298140914424935563348) (lf 5973286937) (lf 5973286937)) (node (lf 1702429936633724986) (lf 891787500392595464) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 855771900802187406) (lf 963877533110681628) (lf 1098987168514752562) (lf 855771900802187406)) (node (lf 2105529) (lf 8043483061248158040088) (lf 2105529) (lf 2105529)) (node (lf 6376087639) (lf 84664945745946) (lf 6376087639) (lf 6376087639)) (node (lf 3293443) (lf 882783596854001678) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110512261243017) (lf 3359035) (lf 9002893895968383074326) (lf 110512261243017)) (node (lf 61026049777679) (lf 927837191689322542) (lf 1098993765584846930) (lf 61026049777679)) (node (lf 1062970472298815684) (lf 7896044219945569435678) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1639378441600868396) (lf 107762944950340) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 97316511015049) (lf 3178861) (lf 9002956948562189631514) (lf 97316511015049)) (node (lf 135252279746710) (lf 1135017068199903304) (lf 135252279746710) (lf 135252279746710)) (node (lf 134704470319301) (lf 9372062977818008420398) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 6051207670890045292552) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10404224882845128286218) (lf 1116982327450206224) (lf 891820483057057830) (lf 10404224882845128286218)) (node (lf 16980091061) (lf 6862873421732043227152) (lf 16980091061) (lf 16980091061)) (node (lf 67626206978131) (lf 738678858701897736) (lf 67626206978131) (lf 67626206978131)) (node (lf 2072701) (lf 1098953083654619144) (lf 2072701) (lf 2072701))) (node (node (lf 1315079681447624741) (lf 819744752982736926) (lf 134148204118066) (lf 1315079681447624741)) (node (lf 1459212463857246212) (lf 6715326497336932417564) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 729169) (lf 84671053283354) (lf 729169) (lf 729169)) (node (lf 3408145) (lf 7748524301755060109326) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10537279627) (lf 3211591) (lf 1098960780236013590) (lf 10537279627)) (node (lf 3288670225) (lf 954862087988478004) (lf 3288670225) (lf 3288670225)) (node (lf 114363102445710) (lf 8855419026968287068190) (lf 114363102445710) (lf 114363102445710)) (node (lf 9298240007368016167084) (lf 1107994367903711265) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14228553884) (lf 3309941) (lf 90167335764004) (lf 14228553884)) (node (lf 12416639129) (lf 954876381639639118) (lf 12416639129) (lf 12416639129)) (node (lf 65426781003847) (lf 9372080996614564446262) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826975031351) (lf 9224065665972369047560) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1279055281669775386) (lf 900809545872900120) (lf 129749620441126) (lf 1279055281669775386)) (node (lf 12819325103) (lf 6346391609265000529936) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825608357357895706) (lf 1157515273717448718) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513899808129212) (lf 9076473702282449567758) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2751782919) (lf 1080971123556745246) (lf 1126007667170033732) (lf 2751782919)) (node (lf 5839052807) (lf 9297933718055750565916) (lf 5839052807) (lf 5839052807)) (node (lf 1925349) (lf 1157540563961659428) (lf 1925349) (lf 1925349)) (node (lf 3293467) (lf 9224317870850037137422) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 2483101701) (lf 3309863) (lf 738672805616582678) (lf 2483101701)) (node (lf 1342104577880981514) (lf 981891932425502760) (lf 945864780781600838) (lf 1342104577880981514)) (node (lf 119310502125705) (lf 8043708243428550230044) (lf 119310502125705) (lf 119310502125705)) (node (lf 15369543845) (lf 7382286369) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863536647) (lf 3440975) (lf 1098962979258679322) (lf 43433863536647)) (node (lf 33538661834789) (lf 1080963977066709046) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948553) (lf 9371864818334892130348) (lf 16174948553) (lf 16174948553)) (node (lf 13577380161132323012656) (lf 1157560360003092588) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 963870386419859607) (lf 3506557) (lf 891802893555384356) (lf 963870386419859607)) (node (lf 8254873651) (lf 1135023667417153620) (lf 8254873651) (lf 8254873651)) (node (lf 1108004270019068054) (lf 9371927886321861476428) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16712114393) (lf 74771757154312) (lf 16712114393) (lf 16712114393))) (node (node (lf 34636696838159) (lf 819744752848519196) (lf 891820483057057842) (lf 34636696838159)) (node (lf 96718788214909369626001440) (lf 9297996761853464100880) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 88520752971798) (lf 8389369885) (lf 8389369885)) (node (lf 1056881) (lf 9076536752677232869390) (lf 1056881) (lf 1056881)))) (node (node (node (lf 22541666164743) (lf 3522863) (lf 1125982378402299926) (lf 22541666164743)) (node (lf 130304812884133) (lf 981891932693938220) (lf 1108000964973576266) (lf 130304812884133)) (node (lf 59928820162635) (lf 8855220868584682405918) (lf 59928820162635) (lf 59928820162635)) (node (lf 131956697792680) (lf 17247879218) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 927837190414786698) (lf 3359067) (lf 891797393581326362) (lf 927837190414786698)) (node (lf 34638307680295) (lf 1135009371618508858) (lf 34638307680295) (lf 34638307680295)) (node (lf 48933972369477) (lf 9298077843139431333934) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528305913909) (lf 5534662808028219293704) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7969822190145161576584) (lf 783715955024183312) (lf 1107975676206366756) (lf 7969822190145161576584)) (node (lf 4094074925) (lf 1135039058432458864) (lf 4094074925) (lf 4094074925)) (node (lf 14564384969) (lf 9372026973210245202010) (lf 14564384969) (lf 14564384969)) (node (lf 140204713140411) (lf 945830694042025992) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 270365) (lf 1116982328255512604) (lf 7382581298) (lf 270365)) (node (lf 9445588753034933305504) (lf 8043492068447412797464) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054863) (lf 84671052791834) (lf 6376054863) (lf 6376054863)) (node (lf 3416479) (lf 1062927584633176078) (lf 3416479) (lf 3416479)))) (node (node (node (lf 109962438312073) (lf 3408193) (lf 7748524306153106620438) (lf 109962438312073)) (node (lf 11812593806) (lf 981880387217866798) (lf 1099008059236008044) (lf 11812593806)) (node (lf 43435743043599) (lf 9297996769550045495326) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057873069) (lf 1126007669787672644) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14026940553) (lf 3285391) (lf 9003074042152501477402) (lf 14026940553)) (node (lf 3825655861) (lf 927853684363739212) (lf 3825655861) (lf 3825655861)) (node (lf 14564368581) (lf 9371864822732938641460) (lf 14564368581) (lf 14564368581)) (node (lf 9298276040563618382004) (lf 675614715862499336) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 102815008792731) (lf 878287699444989976) (lf 107759522054182) (lf 102815008792731)) (node (lf 1564735) (lf 6346382602065745772560) (lf 1564735) (lf 1564735)) (node (lf 67626206978075) (lf 88519813742600) (lf 67626206978075) (lf 67626206978075)) (node (lf 114852675792889672658419804) (lf 9224479997138087886856) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 99517413531813) (lf 900827138461597726) (lf 1126034055449444402) (lf 99517413531813)) (node (lf 8412670172896167502018) (lf 7600770212876601507868) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 663585) (lf 1125984577425514522) (lf 663585) (lf 663585)) (node (lf 3522833) (lf 9076689875064563744782) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13758603403) (lf 3457353) (lf 738675003834531866) (lf 13758603403)) (node (lf 11879702697) (lf 1080962877555081268) (lf 11879702697) (lf 11879702697)) (node (lf 5436465225) (lf 9298239963929923944478) (lf 5436465225) (lf 5436465225)) (node (lf 9298240007367613317292) (lf 141301337702474) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 47830836387863) (lf 3424633) (lf 882795691481907236) (lf 47830836387863)) (node (lf 16711622837) (lf 981897979403911246) (lf 16711622837) (lf 16711622837)) (node (lf 65426780905495) (lf 8043708259921224646714) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672215) (lf 7748371176069194350600) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1286299) (lf 954852741401444376) (lf 137447141359654) (lf 1286299)) (node (lf 12819292319) (lf 7526983229984559317008) (lf 12819292319) (lf 12819292319)) (node (lf 138003407855771) (lf 882794047180668942) (lf 138003407855771) (lf 138003407855771)) (node (lf 69827243663455) (lf 693632411296284686) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 10846928735012546469894) (lf 1135014319085289502) (lf 1062957271581818948) (lf 10846928735012546469894)) (node (lf 113263121064130) (lf 6863008536317934354460) (lf 113263121064130) (lf 113263121064130)) (node (lf 1990891) (lf 1098968479837356068) (lf 1990891) (lf 1990891)) (node (lf 3440925) (lf 9224434964440348983310) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1006706695) (lf 3506473) (lf 738672809643114518) (lf 1006706695)) (node (lf 163831125229578) (lf 1144006675268616232) (lf 1062958371093446726) (lf 163831125229578)) (node (lf 119310502109321) (lf 9150566931048665137180) (lf 119310502109321) (lf 119310502109321)) (node (lf 974919) (lf 141303753916454) (lf 974919) (lf 974919))) (node (node (lf 81605370723245044522893318) (lf 3195219) (lf 891797393312727066) (lf 81605370723245044522893318)) (node (lf 64325524299813) (lf 1144014371850010678) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728595) (lf 9298140892434703007788) (lf 1728595) (lf 1728595)) (node (lf 132507057660081) (lf 135250735710318) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10330428900450345598984) (lf 3408255) (lf 945846087204814884) (lf 10330428900450345598984)) (node (lf 138001394393243) (lf 1080981569252753494) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401685) (lf 9298276018015710412876) (lf 5973401685) (lf 5973401685)) (node (lf 2056315) (lf 1107960283043086344) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614550765582) (lf 900827138327379996) (lf 107759522054194) (lf 86441664369572614550765582)) (node (lf 1564833) (lf 9371864802941729341456) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 88520753266710) (lf 14832853149) (lf 14832853149)) (node (lf 2105585) (lf 891790796242862094) (lf 2105585) (lf 2105585)))) (node (node (node (lf 40133852274697) (lf 3277107) (lf 945838390623223830) (lf 40133852274697)) (node (lf 1433647) (lf 1144008874291871788) (lf 134148204118090) (lf 1433647)) (node (lf 12249124504285802504266) (lf 8043591150937750011934) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16846266603) (lf 137447141163041) (lf 16846266603) (lf 16846266603))) (node (node (lf 10035244966473436872712) (lf 3375457) (lf 9076689881661633511450) (lf 10035244966473436872712)) (node (lf 65424633159703) (lf 927851487487967304) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327672045637) (lf 9298086850338686091310) (lf 64327672045637) (lf 64327672045637)) (node (lf 1675405039931916340) (lf 7231763262812585050120) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 50029859676187) (lf 900809545336029200) (lf 108856349179942) (lf 50029859676187)) (node (lf 8389107757) (lf 1135043458626453624) (lf 8389107757) (lf 8389107757)) (node (lf 16711885013) (lf 141296773898254) (lf 16711885013) (lf 16711885013)) (node (lf 140204578660539) (lf 1107960283043282952) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1319069) (lf 1144003926019784732) (lf 115456103563314) (lf 1319069)) (node (lf 1613893) (lf 8043618169236979400728) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 88521021407258) (lf 6375989279) (lf 6375989279)) (node (lf 3514795) (lf 7305793436785970806798) (lf 3514795) (lf 3514795)))) (node (node (node (lf 122891) (lf 3522881) (lf 9076689879462610255894) (lf 122891)) (node (lf 1450033) (lf 1135002774548742190) (lf 1126034055449444462) (lf 1450033)) (node (lf 61028197523471) (lf 9298077834343338311710) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091597) (lf 945864778902454305) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12147990681) (lf 3408241) (lf 1125984577426145306) (lf 12147990681)) (node (lf 3825639465) (lf 981896879892283468) (lf 3825639465) (lf 3825639465)) (node (lf 16443482325) (lf 9371846809433940754486) (lf 16443482325) (lf 16443482325)) (node (lf 2023543) (lf 9076473698983914684424) (lf 2023543) (lf 2023543))) (node (node (lf 120407194820747) (lf 774708756306296856) (lf 108856617779238) (lf 120407194820747)) (node (lf 8523341883) (lf 7600761199080276983824) (lf 8523341883) (lf 8523341883)) (node (lf 67626341195851) (lf 1125988426656464904) (lf 67626341195851) (lf 67626341195851)) (node (lf 114852675792886373586534460) (lf 675618012786769934) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8412526040113757855906) (lf 927848736225869854) (lf 891820485741428804) (lf 8412526040113757855906)) (node (lf 1026937276964839618) (lf 8855148809891132719132) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2105565) (lf 90162503909409) (lf 2105565) (lf 2105565)) (node (lf 3293463) (lf 78072708153358) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13758734481) (lf 3195211) (lf 8707601877799440515098) (lf 13758734481)) (node (lf 11879686289) (lf 837769597188259894) (lf 11879686289) (lf 11879686289)) (node (lf 7583965261) (lf 8043618178033072422952) (lf 7583965261) (lf 7583965261)) (node (lf 69826572574767) (lf 17247879242) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47832446984199) (lf 3539321) (lf 90167335862308) (lf 47832446984199)) (node (lf 9150418326558640242840) (lf 1117005970372755534) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 119311441748167) (lf 9298140900131284402234) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144050661371822294) (lf 74770146443272) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 14832345243) (lf 981891931351760920) (lf 1108000964973576230) (lf 14832345243)) (node (lf 17114325151) (lf 9297870661063897497616) (lf 17114325151) (lf 17114325151)) (node (lf 137453719216282) (lf 78072707817486) (lf 137453719216282) (lf 137453719216282)) (node (lf 115457138711704186634616894) (lf 7748326143371455447054) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 22542605918217) (lf 810740302842593320) (lf 1107993268392411204) (lf 22542605918217)) (node (lf 48933166964805) (lf 7527109337371195686940) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990819) (lf 17247387686) (lf 1990819) (lf 1990819)) (node (lf 3359007) (lf 9224470993237368012814) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1543626759) (lf 3244331) (lf 882787994900414486) (lf 1543626759)) (node (lf 4094009381) (lf 837764099630121004) (lf 1098987168515080262) (lf 4094009381)) (node (lf 7969930299079227113608) (lf 6862945487022662680606) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16711983305) (lf 108856349179937) (lf 16711983305) (lf 16711983305))) (node (node (lf 96217938927759) (lf 3342675) (lf 1098962979258777626) (lf 96217938927759)) (node (lf 16443187381) (lf 927843788759089210) (lf 16443187381) (lf 16443187381)) (node (lf 185823505596499) (lf 7600878309163263246382) (lf 185823505596499) (lf 185823505596499)) (node (lf 16846332147) (lf 137447611514990) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330573028833030774792) (lf 3539327) (lf 8707809048879858073636) (lf 10330573028833030774792)) (node (lf 1126004373065261210) (lf 1144031964036055126) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973385289) (lf 9150666037728258162766) (lf 5973385289) (lf 5973385289)) (node (lf 69827243499579) (lf 9002893888271801679880) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 105014031999119) (lf 927848736091652124) (lf 108856617779250) (lf 105014031999119)) (node (lf 1548449) (lf 9372062961325334003728) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 1107967980363235350) (lf 16980353229) (lf 16980353229)) (node (lf 3227907) (lf 78072707858446) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760605869319544422404) (lf 3424565) (lf 7305793441184017317910) (lf 79791760605869319544422404)) (node (lf 4228243495) (lf 900815593925050414) (lf 1126034055449444426) (lf 4228243495)) (node (lf 15906513101) (lf 7379535385880762466334) (lf 15906513101) (lf 15906513101)) (node (lf 68727060930605) (lf 141300398112836) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10035389090458612408328) (lf 3490145) (lf 1107970178647932954) (lf 10035389090458612408328)) (node (lf 135802505322647) (lf 981894680869027912) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564368595) (lf 9371927869829187059758) (lf 14564368595) (lf 14564368595)) (node (lf 139104933028069) (lf 8707502788712033533960) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 32437673615371) (lf 963859940119330832) (lf 7382384678) (lf 32437673615371)) (node (lf 12685107357) (lf 5756068777307456864272) (lf 12685107357) (lf 12685107357)) (node (lf 16711884953) (lf 137449759055994) (lf 16711884953) (lf 16711884953)) (node (lf 9372081034555501002938) (lf 9224317867551502254088) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1351717) (lf 878296495940796446) (lf 129749754937394) (lf 1351717)) (node (lf 46734412128261) (lf 6198817663272125448220) (lf 46734412128261) (lf 46734412128261)) (node (lf 778321) (lf 1062938033081122842) (lf 778321) (lf 778321)) (node (lf 3211535) (lf 9002893891570336563214) (lf 3211535) (lf 3211535)))) (node (node (node (lf 614411) (lf 3227973) (lf 9076743922658138800150) (lf 614411)) (node (lf 7583703087) (lf 900818892459933748) (lf 7583703087) (lf 7583703087)) (node (lf 114912858267791) (lf 9298086841542593069086) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127590573) (lf 141300532625478) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12080873624) (lf 3506545) (lf 891802890870767652) (lf 12080873624)) (node (lf 8120639529) (lf 1135019267223158860) (lf 8120639529) (lf 8120639529)) (node (lf 48934106587159) (lf 9371909859828724056118) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147447) (lf 7748326140072920563720) (lf 8121147447) (lf 8121147447))) (node (node (lf 981886983952629915) (lf 810737553325326360) (lf 1098987168514752550) (lf 981886983952629915)) (node (lf 4228243487) (lf 8855139796094808195088) (lf 4228243487) (lf 4228243487)) (node (lf 50033349713947) (lf 693632416597884942) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067180221) (lf 7748308128972945932302) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 30239724216359) (lf 963877533244899358) (lf 945863679390859332) (lf 30239724216359)) (node (lf 5839069255) (lf 6862945485923151052828) (lf 5839069255) (lf 5839069255)) (node (lf 1777825) (lf 1157532867380150308) (lf 1777825) (lf 1777825)) (node (lf 3490073) (lf 8707809036785230168078) (lf 3490073) (lf 3490073)))) (node (node (node (lf 112161729937546) (lf 3342667) (lf 9224110711864247484442) (lf 112161729937546)) (node (lf 16174686353) (lf 918841538581725238) (lf 16174686353) (lf 16174686353)) (node (lf 7583965201) (lf 9297942734051098345516) (lf 7583965201) (lf 7583965201)) (node (lf 7449731119) (lf 141304022384714) (lf 7449731119) (lf 7449731119))) (node (node (lf 10256777044239291965446) (lf 3277179) (lf 882795691884707876) (lf 10256777044239291965446)) (node (lf 67624059232307) (lf 1144027568137027662) (lf 67624059232307) (lf 67624059232307)) (node (lf 119311441649815) (lf 8855365009061525962828) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 945830694041731080) (lf 2039929) (lf 2039929))) (node (node (lf 14832607389) (lf 1144003925751349272) (lf 1108015258624950310) (lf 14832607389)) (node (lf 516129) (lf 9297933711458680799248) (lf 516129) (lf 516129)) (node (lf 6241869901) (lf 1157562552718147598) (lf 6241869901) (lf 6241869901)) (node (lf 140754603163894) (lf 738668406764765198) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 11879653541) (lf 900827139132686376) (lf 9224480030123436720196) (lf 11879653541)) (node (lf 99135164195684672269221896) (lf 8043618171436002656284) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2007269) (lf 108860308766758) (lf 2007269) (lf 2007269)) (node (lf 3490079) (lf 7231817313704694988822) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 1335435) (lf 3309861) (lf 9076491721079005593622) (lf 1335435)) (node (lf 12416524425) (lf 963862690173468712) (lf 1107994367903744070) (lf 12416524425)) (node (lf 110514274869385) (lf 8043681221830785957916) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676901) (lf 115459526115366) (lf 15906676901) (lf 15906676901))) (node (node (lf 43432789811215) (lf 3490125) (lf 945840589646381082) (lf 43432789811215)) (node (lf 168229171806259) (lf 963870386754863158) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027432137) (lf 8855355984270085161004) (lf 14027432137) (lf 14027432137)) (node (lf 62129856946225) (lf 129753177505900) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 100066162573463) (lf 3416479) (lf 891802891139465252) (lf 100066162573463)) (node (lf 4228341787) (lf 1080980469741125716) (lf 4228341787) (lf 4228341787)) (node (lf 135804116066455) (lf 9150548943038434689100) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130805) (lf 1125974681820905480) (lf 16712130805) (lf 16712130805))) (node (node (lf 34636696870927) (lf 783715955829489692) (lf 1108019656671526950) (lf 34636696870927)) (node (lf 466977) (lf 7527109330774125920272) (lf 466977) (lf 466977)) (node (lf 6241820701) (lf 141297310810134) (lf 6241820701) (lf 6241820701)) (node (lf 1056895) (lf 7748371179367729233934) (lf 1056895) (lf 1056895)))) (node (node (node (lf 4765048839) (lf 3457325) (lf 82470754369558) (lf 4765048839)) (node (lf 130304007577765) (lf 963864889196724268) (lf 9224480031222948347974) (lf 130304007577765)) (node (lf 1486237360290619402) (lf 6862972508620426952734) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16711753897) (lf 7382384673) (lf 16711753897) (lf 16711753897))) (node (node (lf 113811198828687) (lf 3408215) (lf 9002893898167406329882) (lf 113811198828687)) (node (lf 1499191) (lf 981891933633462330) (lf 1499191) (lf 1499191)) (node (lf 1089990970819895490) (lf 9371783754641110941742) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 2007157) (lf 1157562559563251828) (lf 2007157) (lf 2007157))) (node (node (lf 12416393353) (lf 878288798419763216) (lf 9003074047650059616292) (lf 12416393353)) (node (lf 4094124077) (lf 1117012567442522202) (lf 4094124077) (lf 4094124077)) (node (lf 8120901657) (lf 9371927890719907987540) (lf 8120901657) (lf 8120901657)) (node (lf 140204713140467) (lf 9002902895471056437256) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 855771900802154638) (lf 981874339434151964) (lf 1107994367903711282) (lf 855771900802154638)) (node (lf 1450145) (lf 6420178589958019465240) (lf 1450145) (lf 1450145)) (node (lf 6376087631) (lf 88521021112346) (lf 6376087631) (lf 6376087631)) (node (lf 3318163) (lf 891790796242960398) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92369178460297) (lf 3391803) (lf 9076680872263355498518) (lf 92369178460297)) (node (lf 91277957943850287122137102) (lf 927848737299611694) (lf 1108000964973805650) (lf 91277957943850287122137102)) (node (lf 1695823) (lf 8043618172535514284062) (lf 1695823) (lf 1695823)) (node (lf 1639371844329504812) (lf 141300398407748) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 114908697059465) (lf 3244397) (lf 9076743924857162055706) (lf 114908697059465)) (node (lf 1107989974287310998) (lf 1135017070347386952) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14295916741) (lf 9372080992216517935150) (lf 14295916741) (lf 14295916741)) (node (lf 139104664330421) (lf 675614713446580232) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10404369013426501156891) (lf 1134996725959720976) (lf 107757106135078) (lf 10404369013426501156891)) (node (lf 12684992669) (lf 7600743184681767469072) (lf 12684992669) (lf 12684992669)) (node (lf 51133398278171) (lf 882794046778015752) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732084845) (lf 1107960283043577864) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1315075283132653572) (lf 837759151492251678) (lf 135247849963570) (lf 1315075283132653572)) (node (lf 117111747322053) (lf 6862900449926877265948) (lf 117111747322053) (lf 117111747322053)) (node (lf 1056857) (lf 141297579835418) (lf 1056857) (lf 1056857)) (node (lf 3440913) (lf 8707754993589701623822) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11611021451) (lf 3342663) (lf 1107967979624972310) (lf 11611021451)) (node (lf 7583703081) (lf 963869287243235380) (lf 7583703081) (lf 7583703081)) (node (lf 13893157006) (lf 9150566932148176764958) (lf 13893157006) (lf 13893157006)) (node (lf 8855504637150434525356) (lf 1107994368642302022) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1237015) (lf 3342709) (lf 1098968476816818212) (lf 1237015)) (node (lf 16711622839) (lf 954876383787122766) (lf 16711622839) (lf 16711622839)) (node (lf 47834326425623) (lf 8043681238323460374586) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 738665108229881864) (lf 7986667575) (lf 7986667575))) (node (node (lf 10478164998020239958042) (lf 918823944382414872) (lf 7382581286) (lf 10478164998020239958042)) (node (lf 12819325087) (lf 6420178585559972954128) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139091) (lf 88520215805966) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872510601273245884) (lf 9224047654872394416142) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 3691372583) (lf 1116982328389730334) (lf 945863681269973060) (lf 3691372583)) (node (lf 12027664488512367419398) (lf 6862972507520915324956) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1990885) (lf 1157554857613033508) (lf 1990885) (lf 1990885)) (node (lf 3326235) (lf 1062927584767868942) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 4630585349) (lf 3375401) (lf 7305649325995941199894) (lf 4630585349)) (node (lf 163831125229612) (lf 1080956280485314600) (lf 9002956972751445442630) (lf 163831125229612)) (node (lf 13490512009) (lf 8043735265026314502172) (lf 13490512009) (lf 13490512009)) (node (lf 974959) (lf 10805428262) (lf 974959) (lf 974959))) (node (node (lf 43433863667727) (lf 3457359) (lf 1107970178647638042) (lf 43433863667727)) (node (lf 64325524299827) (lf 1116992774085738550) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027399313) (lf 8855364991469339918380) (lf 14027399313) (lf 14027399313)) (node (lf 13577380161132188794928) (lf 1126029660020228204) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 117659959279767) (lf 3539325) (lf 9002902910864219226148) (lf 117659959279767)) (node (lf 67623924949019) (lf 1144030864524427348) (lf 67623924949019) (lf 67623924949019)) (node (lf 1108004270018969750) (lf 9150666036628746534988) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16712114361) (lf 1062924286098292744) (lf 16712114361) (lf 16712114361))) (node (node (lf 52231030431767) (lf 837759151358033948) (lf 107757106135090) (lf 52231030431767)) (node (lf 1564861) (lf 9371783738148436525072) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 945844442500841494) (lf 14832853205) (lf 14832853205)) (node (lf 2105599) (lf 9224110705267177717774) (lf 2105599) (lf 2105599)))) (node (node (node (lf 40134925950983) (lf 3162419) (lf 882787994900512790) (lf 40134925950983)) (node (lf 15906218149) (lf 1080958479508570156) (lf 129749754937418) (lf 15906218149)) (node (lf 51132458688581) (lf 9297942726354516951070) (lf 51132458688581) (lf 51132458688581)) (node (lf 136354744303784) (lf 141303619682354) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 927837191354318991) (lf 3391835) (lf 7748524308352129875994) (lf 927837191354318991)) (node (lf 30239992635415) (lf 1135014320964337722) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995625029) (lf 9371864819434403758126) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329169461) (lf 6051171642093026263048) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269787) (lf 810737552788455440) (lf 1125990074984284196) (lf 1269787)) (node (lf 4094074909) (lf 1144046257687216240) (lf 4094074909) (lf 4094074909)) (node (lf 16711885015) (lf 9298276037806919712880) (lf 16711885015) (lf 16711885015)) (node (lf 139105067163867) (lf 1062924286098489352) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 270361) (lf 1116999920441557020) (lf 134148203823154) (lf 270361)) (node (lf 1614019) (lf 7600842268271616311320) (lf 1614019) (lf 1614019)) (node (lf 8523604055) (lf 882794047985975322) (lf 8523604055) (lf 8523604055)) (node (lf 3449251) (lf 78072707956750) (lf 3449251) (lf 3449251)))) (node (node (node (lf 900812294652559497) (lf 3440961) (lf 8707754997987748134934) (lf 900812294652559497)) (node (lf 104465417232526) (lf 981891932828155950) (lf 1108015258624966764) (lf 104465417232526)) (node (lf 61029271330891) (lf 9371783745845017919518) (lf 61029271330891) (lf 61029271330891)) (node (lf 139104127639757) (lf 1157562556342026308) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14027202705) (lf 3309935) (lf 9224434971037418749978) (lf 14027202705)) (node (lf 3825655849) (lf 927853686511222860) (lf 3825655849) (lf 3825655849)) (node (lf 16443449557) (lf 8043618185729653817398) (lf 16443449557) (lf 16443449557)) (node (lf 9150688575524852891828) (lf 7748308125674411048968) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 120407194837147) (lf 734173610880778264) (lf 1098986069003108390) (lf 120407194837147)) (node (lf 4228341815) (lf 6715317483540607893520) (lf 4228341815) (lf 4228341815)) (node (lf 52232909905995) (lf 141296371875848) (lf 52232909905995) (lf 52232909905995)) (node (lf 114852675792889672658419772) (lf 5682272792713718054926) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 125905692598437) (lf 918823944785068062) (lf 1126035154961088562) (lf 125905692598437)) (node (lf 954875284611965122) (lf 7822131141761518780444) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 106390194915959185433296928) (lf 1125988427864424474) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211543) (lf 9224263827654508593166) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13758734475) (lf 3490121) (lf 738675004639838234) (lf 13758734475)) (node (lf 11879702673) (lf 1116991674574110772) (lf 11879702673) (lf 11879702673)) (node (lf 7583965263) (lf 9372026940224896368670) (lf 7583965263) (lf 7583965263)) (node (lf 8523751535) (lf 141303082745930) (lf 8523751535) (lf 8523751535))) (node (node (lf 47832447000599) (lf 3449251) (lf 891802890870865956) (lf 47832447000599)) (node (lf 12416524441) (lf 981897981551394894) (lf 12416524441) (lf 12416524441)) (node (lf 103366625961301253300994070) (lf 8043735281518988918842) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204444672183) (lf 738665113061720072) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12684861595) (lf 963859940656201752) (lf 1062964968028782630) (lf 12684861595)) (node (lf 17114325175) (lf 7822131135164449013776) (lf 17114325175) (lf 17114325175)) (node (lf 137453719216338) (lf 891790796242821134) (lf 137453719216338) (lf 137453719216338)) (node (lf 69827243663423) (lf 7231817309306648477710) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1384489) (lf 1144003926154002462) (lf 9003074065242245660740) (lf 1384489)) (node (lf 117661167575234) (lf 8043600157037493141532) (lf 117661167575234) (lf 117661167575234)) (node (lf 1925315) (lf 1107975676205760545) (lf 1925315) (lf 1925315)) (node (lf 3473693) (lf 1098956382189502478) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1543577607) (lf 3522857) (lf 9076536757075279380502) (lf 1543577607)) (node (lf 1417261) (lf 783720904101576748) (lf 9003074066341757288518) (lf 1417261)) (node (lf 13490495625) (lf 9298140883638609985564) (lf 13490495625) (lf 13490495625)) (node (lf 974887) (lf 141304022384678) (lf 974887) (lf 974887))) (node (node (lf 87420906365067) (lf 3227987) (lf 84667361804314) (lf 87420906365067)) (node (lf 11363716799950966136882) (lf 1144021519950659638) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 50033618231379) (lf 9298239971626505338924) (lf 50033618231379) (lf 50033618231379)) (node (lf 16174948529) (lf 141303753916526) (lf 16174948529) (lf 16174948529))) (node (node (lf 10330573015638421454856) (lf 3441023) (lf 90167336058916) (lf 10330573015638421454856)) (node (lf 138001528610971) (lf 1117010366271782998) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973401673) (lf 9372062994310682837068) (lf 5973401673) (lf 5973401673)) (node (lf 69827377979483) (lf 7305793433487435923464) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 87421577519247) (lf 918823944650850332) (lf 1098986069003108402) (lf 87421577519247)) (node (lf 2105535) (lf 8043708236831480463376) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 1098966829831716886) (lf 14832804045) (lf 14832804045)) (node (lf 3162371) (lf 78070291939342) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40134926016521) (lf 3309875) (lf 82470754467862) (lf 40134926016521)) (node (lf 3288719399) (lf 810743601377476654) (lf 135247849963594) (lf 3288719399)) (node (lf 12249124504285802504260) (lf 6863008537417445982238) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16779149547) (lf 891820489163980868) (lf 16779149547) (lf 16779149547))) (node (node (lf 10035389081661512728584) (lf 3408225) (lf 9224263834251578359834) (lf 10035389081661512728584)) (node (lf 93696104730989123407855638) (lf 954873083104755784) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262711230546) (lf 9371873826633658515502) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1675407238955171892) (lf 7305550239107557474312) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 32437539397643) (lf 927831143100301328) (lf 4966465574) (lf 32437539397643)) (node (lf 8389107741) (lf 1144050655733727352) (lf 8389107741) (lf 8389107741)) (node (lf 14564368537) (lf 88521021857818) (lf 14564368537) (lf 14564368537)) (node (lf 138004481663163) (lf 8707809033486695284744) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1319065) (lf 756694358199435294) (lf 1098993765584617522) (lf 1319065)) (node (lf 46734412161093) (lf 9371864807339775852568) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 945844442769276954) (lf 8523603999) (lf 8523603999)) (node (lf 3522821) (lf 882783597256802318) (lf 3522821) (lf 3522821)))) (node (node (node (lf 5033287691) (lf 3547567) (lf 945838390623420438) (lf 5033287691)) (node (lf 3288719405) (lf 1144009973803499566) (lf 1126035154961088622) (lf 3288719405)) (node (lf 61029271330831) (lf 9371864810638310735902) (lf 61029271330831) (lf 61029271330831)) (node (lf 139104396091565) (lf 945864782056669254) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14295474329) (lf 3441009) (lf 9224470999834437779482) (lf 14295474329)) (node (lf 3825639449) (lf 981896882039767116) (lf 3825639449) (lf 3825639449)) (node (lf 16443416773) (lf 9371864823832450269238) (lf 16443416773) (lf 16443416773)) (node (lf 8523817079) (lf 9224047651573859532808) (lf 8523817079) (lf 8523817079))) (node (node (lf 120409073901723) (lf 878296495538143256) (lf 945864778902454310) (lf 120409073901723)) (node (lf 4228309039) (lf 7822122127965194256400) (lf 4228309039) (lf 4228309039)) (node (lf 52232909840411) (lf 675618011645919246) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067245805) (lf 7231799294908138962958) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1026915284316102818) (lf 954852741804097566) (lf 9002902928456405270596) (lf 1026915284316102818)) (node (lf 1630279) (lf 9150296715071022415900) (lf 1630279) (lf 1630279)) (node (lf 1810593) (lf 90163309215777) (lf 1810593) (lf 1810593)) (node (lf 3375385) (lf 1098956382189207566) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13758734493) (lf 3244363) (lf 738675008666370074) (lf 13758734493)) (node (lf 16174686381) (lf 900819991971561526) (lf 16174686381) (lf 16174686381)) (node (lf 5436448785) (lf 9372080988917983051816) (lf 5436448785) (lf 5436448785)) (node (lf 62129856700463) (lf 141303619682378) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10256632915856673923078) (lf 3187075) (lf 1107975676205875236) (lf 10256632915856673923078)) (node (lf 1531963) (lf 1135020366734786638) (lf 1531963) (lf 1531963)) (node (lf 135804250415315) (lf 9371927876426256826426) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144050661371822262) (lf 882780298319020040) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 121508719730843) (lf 1116982327987077144) (lf 1126015363751493670) (lf 121508719730843)) (node (lf 9371806279240076607646) (lf 9371657637358869921808) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 137453652033690) (lf 88520216395790) (lf 137453652033690) (lf 137453652033690)) (node (lf 115457138711704186097745982) (lf 693632415322816526) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10920688686960707141640) (lf 819747502097350696) (lf 1126007667170328644) (lf 10920688686960707141640)) (node (lf 40136939708425) (lf 7600896313666168111132) (lf 40136939708425) (lf 40136939708425)) (node (lf 1597603) (lf 107762944606246) (lf 1597603) (lf 1597603)) (node (lf 3408159) (lf 9224480000436622770190) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 2617368583) (lf 3260715) (lf 891795194289373206) (lf 2617368583)) (node (lf 7315234853) (lf 918828892922937388) (lf 1107994367904038982) (lf 7315234853)) (node (lf 50033081294923) (lf 8043537107742221467678) (lf 50033081294923) (lf 50033081294923)) (node (lf 15369576617) (lf 108860308766770) (lf 15369576617) (lf 15369576617))) (node (node (lf 113810124972175) (lf 3391829) (lf 1107970178647736346) (lf 113810124972175)) (node (lf 12685058213) (lf 927848738104918074) (lf 12685058213) (lf 12685058213)) (node (lf 120410953392339) (lf 9371765740242601426990) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662547) (lf 141304022384750) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268893321) (lf 734170311808974864) (lf 945846089083928612) (lf 10268893321)) (node (lf 137451571470490) (lf 1144031966183538774) (lf 137451571470490) (lf 137451571470490)) (node (lf 8120901717) (lf 9298239990318203011150) (lf 8120901717) (lf 8120901717)) (node (lf 1702429936701104186) (lf 9076680864566774104072) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 7010483411371519295630) (lf 954852741669879836) (lf 945864778902454322) (lf 7010483411371519295630)) (node (lf 2105533) (lf 9372080975723843518480) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 1157560354231730198) (lf 14832738461) (lf 14832738461)) (node (lf 3252619) (lf 1098956382188912654) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92919001391241) (lf 3359031) (lf 882787995303313430) (lf 92919001391241)) (node (lf 3154436111) (lf 900827139535339566) (lf 1126035154961088586) (lf 3154436111)) (node (lf 14832738501) (lf 7527109338470707314718) (lf 14832738501) (lf 14832738501)) (node (lf 62129722466349) (lf 945863684692525124) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731956873) (lf 3514795) (lf 1125984577425850394) (lf 9731956873)) (node (lf 104465954168982) (lf 981894683016511560) (lf 104465954168982) (lf 104465954168982)) (node (lf 121510330785989) (lf 9298239972726016966702) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104933028053) (lf 639585921259388936) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 50029859659787) (lf 981874338628845584) (lf 134148203626534) (lf 50029859659787)) (node (lf 16980091067) (lf 5829855753602429288464) (lf 16980091067) (lf 16980091067)) (node (lf 9150562459341049888920) (lf 725157614459142152) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9372081034554964132026) (lf 1062924286232985608) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 29140078370853) (lf 783715955963707422) (lf 1099008059235991602) (lf 29140078370853)) (node (lf 1459212463857270853) (lf 6346391615862070296604) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778273) (lf 1157554856941944858) (lf 778273) (lf 778273)) (node (lf 3244303) (lf 9076680867865308987406) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1171595) (lf 3260741) (lf 9224317875248083648534) (lf 1171595)) (node (lf 3288703017) (lf 918833290969448500) (lf 3288703017) (lf 3288703017)) (node (lf 13960339654) (lf 9371873817837565493278) (lf 13960339654) (lf 13960339654)) (node (lf 130307497500845) (lf 1098987168514752545) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14228357272) (lf 3539313) (lf 90164919844900) (lf 14228357272)) (node (lf 8120639513) (lf 1135019269370642508) (lf 8120639513) (lf 8120639513)) (node (lf 48934106488855) (lf 9371927874227233570870) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440148023) (lf 693629116787933192) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 981886983818403978) (lf 819744752580083736) (lf 1107994367903711270) (lf 981886983818403978)) (node (lf 8523341871) (lf 9297861653864642740240) (lf 8523341871) (lf 8523341871)) (node (lf 67626072694811) (lf 738668406630522894) (lf 67626072694811) (lf 67626072694811)) (node (lf 139104664527069) (lf 8707538820807587446798) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 25841275035655) (lf 981874339568369694) (lf 107759522103364) (lf 25841275035655)) (node (lf 4899528711) (lf 8043537106642709839900) (lf 4899528711) (lf 4899528711)) (node (lf 2105553) (lf 1157533966891794468) (lf 2105553) (lf 2105553)) (node (lf 3522841) (lf 945833994456023054) (lf 3522841) (lf 3522841)))) (node (node (node (lf 112161730035850) (lf 3375437) (lf 84665751093274) (lf 112161730035850)) (node (lf 8855234388183685070992) (lf 927841589735833654) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027448525) (lf 9371729710346070769708) (lf 14027448525) (lf 14027448525)) (node (lf 69826438094895) (lf 1157554860700041298) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 100615985504407) (lf 3309947) (lf 7748515306650433257508) (lf 100615985504407)) (node (lf 4094124059) (lf 963886879429279828) (lf 4094124059) (lf 4094124059)) (node (lf 135804250415255) (lf 9298086866831360507980) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872528070710259515448) (lf 1062924286098194440) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1302559) (lf 734173611149213724) (lf 1126029657402867750) (lf 1302559)) (node (lf 499769) (lf 6715398548333900709904) (lf 499769) (lf 499769)) (node (lf 8389369947) (lf 725164212468531222) (lf 8389369947) (lf 8389369947)) (node (lf 1153061709118619838) (lf 738668407570071566) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 101716168319113) (lf 918826693899681832) (lf 945864778902487110) (lf 101716168319113)) (node (lf 12101460473106039095304) (lf 8855274910680699322396) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1876165) (lf 141300532297766) (lf 1876165) (lf 1876165)) (node (lf 3522847) (lf 7305604289999667413014) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p42178 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e445f89399835a163419b93978eaa24343da87f102d54e463ca8791104e198c33286390f1e1e4c6718ce10f0a4e4438288ed0f5e235c03a8b85272b09a423e868ea7270cc43aa539185be0b645d980d519914e3e19b858d0e0a1d549c6c8eb2717241c48253898d52147c2c28705096e4c8c4754cd399a64e129c3c01127060f129c2c7930f2a18aa9c1c8631012072a717c80710c322cc4304cd38f2a1e4441386650f1e1e4c6718ce5152a2a5c1d2839f072e4e0c2fc86a5260a33243558e2f19a54e0e34f85f8a70320f49bdc8ef12114de63dc87de904f4de49bd8826a6ff0734315537b8bda17943c9879105461b2a669c31b19a54de63c7879319c61e44672937919921aac2f285ed0d961bdc9bd53798bda17943c78a95152e1e4c3c8937f0d924e04749926726f14dfe31a87910f1e33942ea839f072e036c5f8937f063a15d46698cdf02761c6c6e953818f1e1e4c671879119ca0e941cf86ab054a33229bfc78f152a2a5c9a148278c6a179431c878f0f26338c3ca8ce10f22339454a839f072e06f41178c8103b6098c19a8223104e0c6c3d98cd30fde38bc3548cdb01b2036c5d98bf1035e3a9e2c6816a9c5f3a9c1868e2ea6fb4b4c475537b9d42183c74953798f1e1e5467085df07520e5c1278463193e19dc66c537780ae108a9bace890482382a734ce6908963a7a9b8c30d252d4db60318160a6d7127444cc005113223343d0481d842a498444b479fa6d639d43cf8e889003140c44d479f8f2a1e4433186351d3e01743368217042220743cf889710321e64400936d1c8e17bc1ea84ab098e4dc29b9c06300154dc6740936f8ab6126a9b6c7950f2219b410b936d045e37aa9b6c7950f2600440e381ef0c554dae2fd8e88a6d31e3c2f1536786ae0b341c6536584e607341044be5a6ca0cac1938be4a6cb2f8419a8c02a6c74cac4275345890e4d129b0d32902d54d7e1cb81a4a6bb18040eb535b80c201f20a8c151001520a61938828a6a7173c9a988b8a64b173c99284b8a6af173c9ab8774a6b3173c3bc9357922222d29a8c36b26a14d561c6884f26a71ebc4768702a6a309b4128534f836a0cf41b183aca67b4cf42b8534d87424d2e1c88248a69318040ec4ba78112021c5d3534786720c629a2c3c708394d0e030800a97572eac0428baea68321341c6533fa672002a99ec4a3094a1a942ba533b875e0f4a98ed31d07194ce60dd8208a66f05c42f153358d361bda999c06100f14cc635086f497731e1c3c58bb8a65f0c34143532d8f722302995c7af11d94ca62e787eb120e22da993d2fb02c94c9645b9323920e227a45ec7b5117a173a990c335264120a62c1863f105101b6036800aa64316243208829844610dc4148887917e221a98fc38d0ef24c7642589119226244298dc53301c51f3e47c87cea633448c2ae911aa62f241c41d53158936052c44b87e191d21f826eecddd1bb60eb2989c5ff07a54c4631a866aa61f135c15252e3a5c61f3a6f9c6350ccd37c66f88df307594c360b582990fda4c2e477883ca6131a842fc530780de002a982c1cd26070d0415253018c6a17ec2fc52ff868209cc1d652fd8c0e1834222419f8366067a97dc7f1071a1ed442952f98b3a1d9a97bc24322794bd61b18318a5e70ec400552ed81ba4bb407252a9893a4aa43e752f185de4bb2977c8cd103d4bb629b92e4a5d710a421152e9884649fe93f8212a5cf18142fc412d836e14ec09652e5836e04b2971c8f910e94b861d7800aa5bf126c96ec42525b721dc44b52d9916623fa96ac33725a94b5e47487be908b244c42243eb87620faa3bcc7870ef14b563c4858d071a05ac42692d3920e1faa968c78d0d1a4b3e1c688d911b621423d1c00302961f8c3d18879084d4b3648388d4a597225c47dc8e911f54b262e788ad122622d2963c60b0bf10fc600483f0914b244c45252c591a6222e489888a91370ec41f847a791361adc3d388e4918b23dc46252bf8c024afa961c8190f32231432452c18f32231432152bf8546076a3e9c8cd0fa54af63ca87910f1e348c33a8d1ea5770ea41cb824aa5734a1c213479d8f3a001295bc05d256b109c93f8214a5670154958c23f0429208e08f850e8f571eac41152af90421e9600287a70f494ab6213927f24c51ef647c87bca557140c08752a991f2225243bc8e910ed4a9e0089265903a071c3cf880290131eac404525da4ca49743c8878f073e0e5c18c873aa54b4a3c40c52a3a4ee224a934c00524d2072a950c285253f4a5424d529d9166226a94dc8cd11314976350925ca53310143145297893a0a1c94ac89b116620da6cfc2af1b3d4a4e1588286a52320bc947c8f710014a361488284a517233441a5289884a4a1e0028877250b23a43ce528380be02b2940c05d084949be00881c698fb1e543c8926f18f949e693c83c0a4ff208493ec8b310f549ee2188424a4cb1e443c785d50bda499439e85710c26186492e92751cb949e6439927791ee216293ac7930f1e140437a527380be02fc0565271878e1112937c7950f2218fc3208cbe98fb31f431d8c7a99731e543c78cb9197a19cc213526d839249ae0029269900223dc3cb526780be002a932c39f072e0c62931c0590429219647c8864a4c323a440e525f8a0612a292ec6170c263a5a405c8f91015496e02c82410429496623c82670d19) (q (ReplayFast.packedGroup 6 0x1e546898785031a33ec23c8223191a073c314422384c618f419a82230d1e4b34412418d837a1e3c3c88d190f2a344c41d802900862e540d8826908fa02f43e287ad104a063466681cd191a18f419a8222831b1e3c41d8045176e010c5ca87931a2e1e4468c86ab031920ee3c787931a2e1e4468c883b0d561aa46668d03039a036c2ef83ab0752020403f805f01a520ee0de87930f1e345c3c88d190bbe0eac1d4883b172a034c02f883d181601fc2c68337039a333416c8905835a4c3241ec66d0f1e2b843c88d190f2a344c0388c8d0c7a4afc745483b8cda1e3c3c88d190f2a344c41d81cd191a18f41518e8a90771e543c78d1308fa09a40d881bd0f26345c3c88d190f0a333419882d9031a2edc14c883b107a1eb43d787c5109a1fb405c838d120a3a9c605490581061e4c3c8878f075605b406b935f0d9a315c0c38dc8831b1e4c3c78d170a4e0b643c88d1906621e54689847d04d206c40de878507560e5c14c883b0f5a1f143ec884d017204641c6808301ce06340d38c56831f382c16082b1031d23b63558ccc83a3074431548d9878238bc0e347eb8fd6241c3ec466d8f261e3c68b87911a322364355866d199923663c887950cd218e43c78d130f0a177c1d483970bf6198c31a88d9181601c45ca81b104d211f434788dd0f6a1f2c05c8083049e118c65780891a0123663c787911a321e142ea839f072e06b42c683370eaa24343da87f102d204bc18e857519d604ec68648d78f66236246ac067001519b63c787911a321e4c68b86a91a06036c60583370c7216343c281ad02d61fc43da890d0ea62b8c57093430e2a1e3c3c88d190baa0e7c1cb831d0aea33ac38d8d0c8cd319b42f2866890db0ea41cf823290d31e4c3c786f6904f23c4369c8db10d91b3636985e70d9918ce2fd862887f721ac47788d6831f1e3c3ca8ce1104e335423c879319c61e446728633190218f43c282630d1e23643d988bb10a2235c3d787db11aa1eb43f58a9707f63a2c3558cc910d22ecc16f81af120a148c06d8119031e2fc2319c78f0f26338c41383fb0f2233941d4839f11da1aac66482330f2a1e4c0e881cd0c65205e3dc881691db1e3c4348bb3152e1e5467083fb0f223394745863b19ae23b43c788691766209c66a803500ea2e12434c9050f1e1e4c6718cd31876036406b8cc917e20b644344c3b920a1e3c3c98ce30f2230ec6724cd3952e24143c7879519c21e4c67183fb0f223394640863d1d1630ee35580d919912a5e3ca8793104e30ea476c78f0f2a33843c98ce3104e335429184790f0a0b7c38288ed0f5e21a40d787c717e201c45c28269017921a63c7879519c21e4c671882719aa148c3c88ce50f0a4e3c434863b170a01d466b49058f1e209c54b93130f221e3c6728cdb0f2a33844138cd507f6177c2ea8905088a335a639c7950f2630ee2fe8628920b18ec1db8e42913f18241ea48278bbe209c0148905076a1e3c3ca8ce1113e335c23a879119ca18ec2c48a95152e1e141d583a9086e22043d688d50d1e09a45c2926701a5241641380290bb6177c20e8cdf0f1e1e54670879119ca227c66b863b104e00a41fd85df07560ea4030805f26be36fc0698d7318762e140c080871b2633641f4810e913f0fec2ef85d524e21e3c3c98ce3120a31cc16e83fb0f2233943c285df0baa336c354851f0b0a1c1447587ad113e12e41da8444920b24141fd8cd31d1610a430f8d4b104e0fcc1fd878f0f261e442ed86d30d920a2434d869f1d1a39fc7128283105e1e6442c93911c86101472c850909ca33729c8c00f0781352e1fd85df0baa49c266fc78f152a2a5c0054cd387f61e3c3c98ce30f2233942ef85d50d5249c466d48698f221e3c67283370b1a1e54670847d04d206c43c98ce30f0a0eac38288eb11da1eb43d787eb0f8e22e40b480b90b9e04bc0c4808326be30ea0c7c0e70f221e3c672878507560e5c2c683370b9e05a41c6818f025e068c61d48278f1e1e54670879119ca209c31e863b1902335c03a8077170a2fc40d882690b1a0cdc43487c50f5a1fac0b549058f1e1e54670879119ca18ec66b863d19022a5454b930690d301d45c285c583621712413c3fb0f1e1e4c671879519c21e4467287851a96103c434890511ae1ebc4768cd3104e336c354851f0e09209e3c7879319c60fec6a58cd3081e1e546708869120a235c3d788111cb2209c2938bb3008a31cc30c81f899a70b7416f8c73008a2eca413c3fb1a96103c3c7879519c221a448288d70f5e23b43ed8d390f26338c3c88ce50f0a1c1438186ab104e332408d80d9176524163c7879519c21e142ef868f08de11f466c8b85017e1192434c26704d231cc0218b84904f039c36a83fb0f1e176c2078e590a1e13b466e45c588fa02f21fdc5fb104e18e43c7879319c61e54670879119ca1e142ed85d50cca198c66983fb0b82171428f85230a4e336c66a8bb3078e136435380d717e20cdc3aa89050f5a01d446a8b8504d21a3a1fdccd30f2a1e4441386630c721e3c3c98ce319ca1e142ed85d527221a9c35486ab19b6332426c80d901b60ed41e38bb317e233540d7858d066e0fec3d687eb120a059c3a9812f0ae2337c2af85611cd90fee3c7879519c211e43c98ce305be06bc3c285db0fb221a4475811907f61c0c07384ed0daa143466e53918c721e3c3c88ce50f0a) (ReplayFast.packedGroup 6 0x109a698c05d25591e666988d870f320acc6fa4d8b8e4a4b2c24e4d318f320ac415a8d8a99631c6438b92b49943065c0584c7b8e3a1c6c0214c799d12112c72c4c2d80ba4ba25c0c6731702021c6164c5f98f619cc63c43ab8752020c1cb824f0baa0e7c18e857518be0eac6508ced0486371a1d5c5d50aea0eac041935f08a6371c623808f1945317e2ea85750756020c9af87910f1e4a14121845318be32dc65a8cb10e3234c264acc830e3232529b1c67f0cee2cc26e3cdc70ac23a7a942cdc706223a7a62fc7950f1e317c62d8675185132160c687950f2233f45ccc673190a18f467f4b95972a1e543c88cb318b6347c0428b9900d2019c67e8641191d1efe0c0801d012a001494287be8fbf04741ff866d8cda1f7a362c03504c2338a35cc6b90d8a17e29aec12701c54cd6248827d01a54ca624385910bc50f4e2f785e507a51a363c6868ca61f06dc08081a6a61b1b1c2cc8762a59f1e4417686c10e2549d619b87528f9b17fc3e64e2f8c0a0f426b2c52d0902178a69ac6210c46012a699c3b708e610da691c1ab08d6023c64cc5cf19320652426c3310f12095c3209367109a337a1fec51d076e0ff2458c1ad065204ec0b347ff8322158c45887fe9a33146c076811882d706c42c5816a99d706b4199816a99bf1e242c286af0ea9331e34f83b30992129a3e4c2df0a4e173c3e48118993700fc05440438086017c7174c77847a4b4260dc7950f261014675404380861e443c783ab0bbe0ea460d8b9f01a6103c64d4c1b98ee306c69a8b310f0a359431c925f259a4e5263bc7910f1e2ce459d83ab072e31dc9a181a498ef010c64d840f07561e3c3c885df0752034c5cf839718ed326e3c8878f00862cec1f685df08c531de9868c7098371e3c3c885df07520eac60d80d3173e0e5c12884631a45306e021840f0f2a1e4c66f4bbb8d4649d2021c3a9072e1e3c3c885df0756010c06992cf173d19b642b887080871e3c3c88cc70cda00a43c8878f0f2634cc021804118ee2eec16e878f0f224c3c68c87931a66149c59c8b3b001601940338c1b1936162c6b9530f8f221e3c59c8b3b00d2002a6b9c333187519b63c787910cda2eec3c987950c6200fc663cb9f0bbe0ea41cb92ce8cdb1e443c78b3916760444024800b07521e443c7839700d2019c68c8633049219b49ba8cc69acb35943c8878f10da326c10f8d72a61b02141248cc6a59f11941288d238f221e3c6918b31198e19dc3c8878f1a46331c0448d7aa59b23743e5c8bf0f95497e134847d01710f4e26b83d29d4f1a6c725c5fd0bf138be3c8878f16722cec0054e0b8b1a4e5a6e9c503021137261d8840707a1302e34d8c0b09561b226dfc1bb00151ed60d782df0a4e1ed408c4d9f8b1a0cdc3aa81671a1b24343f8c8bf0fe1306634d85f8909b4e2c4264c059a1a3064602814117b534366868c4f026a33da6c9c3b10bf1352e1d8869f24bd34c60a08dd29a5b1e443c785d50aea15c431a86a50e751ee63dc87fe9a2f180c3324d13a59e1a3a686c13b026631aa681c31104251ebe3d788a1096d1f7619b858d0ea24e3438047b58fba1ed447987049a0318341e94cfb866e163467cc1ad02d5336e0d7858d1999204e46d8812987706bc61d4cc18f261e3c99a4c6f871a046c42787db91de1f6a5cdc84f07192e561d5805f17292cc63c7879516622cbc00587950f221e3c1d583a9072e017c0308cf904924d7c6608c6f010a2e6c0348067031a19a43368cdb1c1533e63c8878f0f2a34c42ea839f072e017c0308d6b24ba0c742ba8d7d19f21c6c6964ceb8bfe18a266dc7950f1e0ea41cb8083047e336a672d3630719338e0d7811d017a33863ed88ef0f8d337e3008628908723d415c87b9108533761218e12907f244c41f4cdb849e33020b4c1ad026a16ac994816899b30b7c380811d19af23cc66ac8bf0fb9334e08192e4999b0cdc0b54cc98d564e4a319c7950f2618ca657c5cf01721ecc45d4c998fea22d2646c5cf0f931f6c47788b88f671ecc3e448b18f7222c2640c8d30feb244c3fa4c73a6f6228262bc3af0c0a0f5261dc11d0fd605aa605c7930f221e3c34d86f50dee1b2c26d82a705122fc624c929505052b8e3c9878f15c52ede9c082969767182c3654b9580c24d7a5c2c7930f1e0e941cb82bf05821a6c571c5070de920ee08f810a83a30ebc0e8466d8f2a1e443c7866d107634c254bc55f26e123b671783c2831f389474683a5072e063a44fc1bb0c16076242cce4b086239ea41ec0db0d9120ee31f8c9a8cdb1e543c7866c8f3338cc6cf8e148cdb18ec3208c9883a3135c44f418d8f1e1e4468c818d0cda1e5468981d10c7a21b464641d1831a19b43c9878f1a2e1e4468c83a5073e074415288ed1d1507463cc81ef03a11e66336818d1bce1e3c57187931a2e1e4468c87991a061aa474586cd113e31cc1448e4307e60044412c22307811e663368e25031a379c3c787931a2e1e4468c84ab104a390c00883c50f5a216414486ab0f323a2c41788930bfa1b2c264869b0d3a39fc7468e910932126c36f871b050d2096336818d0f261e3c68b87911a32209466686ab09ae3a2a412c3a5073e4c3a3e6c41707a11eb61e282239c5e07220e8c5fd2709073e3dc87cc831b1e3c570818d26ba073c0c687930f2a07420e7c78f031a2b849a4418d837a1e3c3c987911a32))) (q (ReplayFast.packedGroup 6 0x4eac24e542fa7d20f02a16c289050550ae2448698a853120c34c5427884e509696d849aa66f056c0da93369c971a7472553af8aba4ebaa11d2db084d1f063e08820a843226424c540f856a008c07e540987e60efa2a7c617281e5024307821f00ba3844706914d0862508c2a78211283e21cc212855d2842422a2a7c0110862208440c886124fa4a3c46283c50782153c2115423802210c410f805d042630b4410881910c249f494788c5078a0f042a7c425038e191c25684af08da49642a78b80a84310c470682f7283e21cc21285411a31507e1a88011251e49dc46281cb038e0f04323832505aa096423c92d0a83b136ca0dc89b07de111c1f992790845502630b9408a8331eac108541788020fb239fc40507d91cf639f85ed0e794ee60fa93b8a82b090c10854138f425046255929b0931503e30790e4a8135024a03c615280d503600693a6a813502402e85ff080a0fb4223940b084621e494d849909564c4aa05c42907a150262729405280f183c8ad540589b64feaa01c7cf01f9500615892eea7ff1ff41c653fda656245a9fdc40507dd4fe62ff931307a214ac2cb85e2a7ef18b431482f127eb14bc38953f3a54a08429f8c3af0bfe17e29f7c11f00994fb6008800d1ded4fae1488282a7d349dc00253e7846628d29f2c2c105ca04229f1c0270f494f8611f8210a7bf02fc02553dda53a49f49edc55d2502126c21484ab24e94f6626d889b088e109c211855d0862382c85240f981f24f5e3e987a0a7ab047c02353d3802a1e929e8c7a5106e0a0a9e7c19701514f369459360a78f0c549e353cb8c1a076a9e4c48b01a54f1e18b83aca78b14f407153c38e4e17e29e0c2f7042523ae475938b0ea14efe35a93bd916a20ba9ddc43f07a94e462189390a77300340e353b7884e4ed626d93b3888e226a9d8c55d07da0fbc22384db275f109c96d8baaa75b15745d593aba5b64a029d4c3ed112e111c43b8426a74f005c3d253a586921d9a9d1c3f3088e0fb29d0c69d0eb21d029cfc28325234a440e5539d85d60eb2666c05d19994e6e1858854a71f217445b8648a7130184970536186164c9e142821325ff0a2410b81daa5ab12c424c4d2386ba348a963c7450d06190a93ac60d07a9382e1d88d9f83764d0a448c89108b534ce0dd869d258d3466030816d02bd33661d89342999b15741858427050e332641c887c9757157424e4ba7a4fa109a5c0c8d71155244e02080d28fbf14943ef47ff83561ffa483c1ad26c124160d693269053098c41446c588f61b1247cc67f17011f763c487dc8f9306bc3e448f7835a382a477c32f120923a63c4938e91c71e2c66c41698b0205a2470c1ad1b3d236e3c49388919b2e9c5d548c7835a4b523dac78b0f690ff623983fc918706bc68c48c18b0634ca45fc78924e922ee3c58cc8916706b4666486f85d24bfa42bc2e3057d1c163c587048e071e2c38146ff8f161bfa0b3c1ad02cd05960d681648eeb1e1c3ba47778f0e1dda3b9c7870ee502d60d880b4816f06c405b47018f161c023a7c7890e9d02f60d880bc817306c405c46898f1a1a22347c78d0d1d04760d7811c822f06bc08b4119835e046208ac1af0229046e0d7811a8ea31e243a847558f121d523a6c7890e991d4e3c487528d171e34345479790ae1e5a416c85710591fce42b87f2909322fc43747fd917e1ff23d4c8490f5120e642488388fcf21243f347e591661f923eac8b30fa9004e46d8012911f236c447488591b6221230dc8ef0c3522a647788a8914323bc450486b91de21aa420c8ef108122be48388ae9103241c4404847920e211a456c913115922e646688e28fc723343f148b791d2231a3ddc8f90f7514a647b8528916b23dc470461b9186186a2e7c8c10b9d22ae45d85ce90a722e42e74851916e173a3dbc8b50b9d14a64558528871b214c1c647b190a20e32009c7b100251e5e3db8012800b1e5c00247a98f5200123cdc79b00094e561d79266832306ac0c841938356064a05dc1b1017506560d58194a61b1e449864e2f875e38ba9a4c1bb2691337e1988cdea4bf06c492f48b18b0222c29b2c78d27294d162999344a66b0ba49b25313875e4c4a97cc79125f14c161749304a57b4d8c95e40d38372034a1e8c3af07a1069e0d981a6834706cc0d146998f2a1a621e7c3af079d0f561d783d4894b0ecc25244a38766128a92cc78d24b10f361d783cc87df0ec41f743ed87620fb2253c3b3094d12a61d984a88ecf1e443b347838f1e1e0a389c7930e25075e0dd81d683b306ec0ec41d38376074a0eac1bb03a9076e0dd81da834306cc0d041a5836606923c0c78f0f011dfe3c7877e8efb1e3c3be47658f221d923b1c7910ec51d863c88760a65b06e499a47cd875e1f32427c1f9071a213c408c8ef1021215614388350425212e1c685cf265a2152422c38d06262114425539790960e329c9c38d10ae2152977c287042a20d69778834a703065c055537b80be02fc03e5375832e4db2650c0bf0151094e0318ca0849b09341c982528f7f014c3df4e638bf617f47318e589057244c41553678c32384a96cc72510f74b6443d47a18f4200129afc29103891f0645987c091fb233447e52e98f2a1e44659863d1969337611f8cdc9cc71d1c7314d2b8f2a1e445988d2b0e3233c295ac49d00b62262956c63b031937d602d8d878ac2) (q (ReplayFast.packedGroup 6 0x156c9d584290f3d2b8e3c88d2b0cea2b8c6514ca7a7162142652d365259a497a571c675197521a638a839f072e0c6c9838d7d0f2a1e4c3c8878f0baa183c5718ca5177621a437a856f054e136c65c8e211cda4dc438b86710cde32fa652cae31c660c3433887950cde32925d3cba710412b8e3c78ae31c660c343388ca695c74c1c6be83a5072e21a457182be99734c1c6be88690f1e1e4c37a84db054e2eec3ca879100ba32e47408e23061a4bbc42a828726c6085c41b866924fa10a4a5f4cb980ba156c9b88e2d093a225c43b842726c632e2a62c55b0939530e3398cbea98349f4930842718f6084aa5fc05d084519c633d8671166152f660d8d7c9c2b184c70a4cbb8e3232eaa5dc209081e18a2983c7950f22179c2f686650cc617d46be83b1260d4a7e94f8282a6cf3a5c30b8e129cbb0ec49334d7d9afa37fe9b38e5c9afb184c3088dfe87570eac6be4e538c22394a62fc7950f1e317aa5cc8d7123132ae31a8d3298ff19cc6554c5f9926317c63f4c93a6c61e543c78c8f0cea324aa5bc5fb270910de2c487850e2e15545988475086e22f400885230a3e0f0aa5ac26908fa52ce46e868ea963163c2ba54af86e20692a56c5330a560faa708c6a51c2152ae1f9862ca9530daca53c2e5058152960eb81d9042e0a24a26540186165002a49c60f0119520e02f8f6aa8c70caca08c75128174e2c9a053cd88620f1421284ab0a82129a722d2af042502369e694110a9e023430b94830c7251fca05914d00ba524c43b8423088e0fb42048e451c5238b4a315493a92652941d981bb24cd5296a508ebf28d23d82a49c0832942524aa3fc6010406103ca3f81d707da09dca1454a19002140c1f7840908c5524e81b94691e2150462a794a529054f362a7808d294e185430b915b294a45340dd94a12816524c144860100ba4f342118285088e504441b54938c0201740ed81d9042e080c10994931e01529e2a7808d0c2e0c2c0dd94a0a94b18040dd873f080a0f4423f939508c5502e3008431229a1014a0554a386ce0c62a50d4412115527e306821703b60a24214864124ea12ac35b549d8c0217e2a3bc56d286d512e2238800a8830ecc9a1541d87664dca9ecc56d0e85023604694409b730d0413583ac9b6f36e46db83aca5d7116c962868c811b023430b86150a9e4bac0dd805d22b60ec49ec8203229a3c04218800f283a4eb4a3b53d987624bac30081bb00ba075c10b82111042206493e929d118a4f645d5914d0862191ca258683001e51fc9a18edea5d701749759480a9374abc108549985620a0aa18c43109620efe1df885d10ee108c22394311135525e1539490a92b001493b9466a927003ca25549183b2075c1448217050620d4108548f84ee1a62a46c20303b1522e9958704a5934b242b154898e9615fc4255487842e075aa07c4e9281d504643083ed07e6103c9c88f00a5d70ec49fd92eb080a136c43c94111a014c7698e8776a90b21dc21253c1842e4f02046c08d2907185ca40c61522b551ee25594758a82126a703c05d27ba208441b9360811b023430b91711c0e153c30b83b128ea51ec940855d1f3a422c0318dbea8f70ec430081bb00ba3e7489e93cd0016018c8455475837610c49338f92811b51d430b808d0a9d51e60078efca79b21f43d593cd10f151dea3c800a877f0efc1f983ef2863136ca18408d80ba51eca3b8423088e02341f6840f07e601748a68f01001e50baa3dc87910fa4a2c1d881bb00161804a3d547f8c02080c207862ca8fb12641f984db07dd51ee3d5805d227a4d84a3cc061211551de218914c9c0f153c30683b10c2e017460d873f27f64bac20284db10f234041e8929b095614ac2cb847f0932381c2f154758106153c306873f080a0f44a39c47f08c55066a0c887ca8e30c2c977546f801e3b9a2a7c60f0a9d51b676c830b1de951ae20b9312a8cb140c40083ef09025192a34c00f002e1e72a33c431078951961f79437081650eaa31c4c3097a178a9d1c79d285e21dc9d15461850e517e94587a0a8bb1a9425384a509ea50ea722c6a5094a129c27a8541084a109c21884471c8a391c1f684092875516e39d836f0f0551663a18739067e1d9aa2bc30b050d51561738712a83f507c03d545388120fb2a28c2b3050d4bae2ff840525d60fb21e9c40507a5513e9308212a89b084c41a82848593101c1f742c585920e44162529386164a4aa24c54108524a02a0fc3470465153e30b854e8fff16ac3ff54078bfe10141e8454f8a9e43929f4d3e9078938462b684a69057130c253454f8a9e185ca03805d002210c44159449100d20ae02e80110862512c10f8011038e0174108825904260d440e5832505aa10c47068e11272e507c4158873048e108c0468004a8972084a24c86124fa511e1e093a3a746108aa22c2b11d91510e30b94068a9f185c2a7543d8c5a18a417887128a9f153ca03543b8ace178a2a7d43d043e153c02e94410d4a13d4a1d86d50bfe10141f68447281617fc2118873251e231432486470e8a1a0c316862903de0bc40e287130512131436854418c2e45c2975c44725d60f42a1fc7410ece0e3c3c1543da7f650ee30b914ca873131425254378d4a12a2a1ac0c100f14e76030816d1a32056c06f80e5062a0c5c0d9939ca86749dc1e054318932225c449887724ee108c9d183bea757) (ReplayFast.packedGroup 6 0x39243ca879129821d1c68e8cb71c9d010e59886331d1217f42ff85df07520e5c21b804308be4af412594c28087010c3198e431d161e442ed85d5192e3a443b58e8d1776136473f856f0962156c6924b318c66111c1f68c78886f18cc744820f03de18042ef85d50bfe11142fe8e8b1c862cc46f38cfd0ce210da443d28f039110de3198e89190e10ac02e80111a72083c0f785e70bca38b47488cb904321a3c46e87cb110e2e7435581c9100e218493e8437084d2e763c9878f07520e5c6628d21049e020c050925f1739321e2f385e50c6619d43398cb1190d2cc63198e89166218cc33c8671192e32c47484cfd8f2a1e4c3c8818d0cde34443d68d0e990f38b474847ad80221aac35487ac879706343ca866f190d0f262ae849a841f341c67e80430cde33f41e5820f0bce1e543c987910f1e347c1e494cd0de90f263c8879519fa0f2c68f820f1cb21e543c883c91a2217fc3c887930f2a34bc02188590c621b641f48d28879318cc2ef85d5079133f61e5820f1cb2341c2f386330f2a1e4c2ef85d50bfe11146f885fd0c6238845988d1b1a3a343c67e83e91a0a1b647508747192e3aaa68ec60f10b1346e3ca87930f1e176c2ea86f517760fa426c8d1d19fa346c21886a91c9138862ef85d50c66111431d866f031937c61078e591c4237c473e87470bfa39da710cd070c1e39ea6f8c78f0f2217942f3873b05ee1ce42a087930dea1bdc5dd84db054e39b494b8e209bbf016c2134c978bca179c3388e2c879717fc1e54c93843e321a648c01107810f2e2ef85d50c66111472c8d07192632441e54c938cf2010a648c67325590f2e33c8b30841f39643008d070bce17943c8878f19261ce439d854105ee0f2c9b18c8f043e083c410927d1ca64a0433c94bc991f378c2258dde879718041cf83a90c6608cc2ef845f1cb21e543c885d50796324468f863f079233fa1e5c601073e0ea431982330bbe117c72c8d070baa5024300839f075218cc11985df08be396468387950baa323c31d83ca9927341c7298601073e0ea431982331cb2341c3ca87911926112c7348ddf043e398c0218673192d324e300839f075218cc11985df08be396468385d51be2324c95e94098c820f2e64283c9888a0f241e593129be318041cf83a90c6608cc2ef845f1cb21e543c894091be23244647863b1a5550262ef845f1cb21804683839f075218cc11986111bbe1e443088e63043e324272cc6331a0e396431986011bce341ca0486331cde179c3ca87930f1e1bd437b8bbb09b60a9c73f94bb1d22156c24e889324ee17fc2fe86311c863a2c1f98011299f12c41e154bb8c6639fc2f385e50f221e3c39c873b0a820bdca5d527fa5160a0a65bc78f0f2217942f3873b05ee1ce42a087930dea1bdc5dd84db054e32dc7204e9780ba49fc9404dff80c205b403f4d078bfe391c3ca87930c620fcc3008deb002239d43198e8908620f0442f929b0bfa3a4c2ef85d5088a179c68384db1d2e37fc36a92d51d013a5e2ff87950f26177c2ea8633088a39d47448e4708620634300879107520e7c74b86d71a2a343c31e82331911341e0c687930f1e1bd474b86d70dc2341aa66c3e90c61532e3198e88a9934a3c0e554c780aa024aa61c0430f2a1e44a618cb49d070a24711c16d01c937963c9878f0bce1bdc1538e230bfa18041418e8305223792323c8b70c8d53063378c96a97b2cc431d8042a9774a5c71254b782da056aa0cc011255d50263078e8ca7631f0404a53ab988a30dc0778ba8a70b1c5c62753838bd64dc62f4800a9cb3184472c533f806a338a974c67125d13a0674b8bbb1d014c1e3208210a577016c9d84df18c660ea41d2839f072e3a4410f8df0a54f1b543ba5285832249e63dc85ce9d3f136c24e4e3380220f12716c7910f1e1ce439d854105ee4ada63dcc7b1d3d386e93b881891b3004446c4e17a54612626e3c49f0add34ae02e8d2a9af7004493c4d2d90724a32695d419084518ce95d863299ef4abc10a4cdd83020252661d383078132fe00887ac997b07bc10b926e997723f440f4cb7a52e386a3cfca570ce62942319c6331afa1e543c983a9074a17eca5d93848c671e7c31993071afa0ec40dd86070bf218d463dc6131c2d1e7e31994bd260e35f41d887910f1e39d474f8e470c6a1cec17b879f1bd621a60dd86070bf11e7e02e8cb70f3e085c95382128f3f1e543c885fb0cc918cea5e8d7d07621e543c888691cea391c3cf844718f637ac3198cb71972085c9a185f10bd6199265cc05d24de201ca608802996f07bca5b463390d21e7c73a8715260e35f43c9878f073e0e5c9428dc7063a34b46798cf70dae3a5c37a83e90c6531ee2ef879f08c6017c6be83b11b7d1e7e434879f19ba35ec6be83b107520e9402f92730bf64cfc9c2479f90d239d402e94bd1c8e4c1c6be8639196e111c3cf84291972150463d855b042a3a0441084a710c212aca0483ec997332e43c78a570e2a175465e8575288215ba65bc78f1972295c38a85df0baa32dc2318cbb197a15d4a0e856e9977177c3c78cb9196e118c52b88691cea1c546e3855b283a3a0265cc869197132c602e8cb0997339d402e93071afa18e465c8cc319763a5c3c98791197d330e74b87930f221c5c65fc6d7198532ee38c879f042a10a4410927d084932e673a87930f1e2eec37a8e8109b6)))) (q (q (ReplayFast.packedGroup 6 0x39061d8848308bd338616f85270236338405d4e3d87660ec423085d90a1138e6042835d032938b623b858310a53896215842f10a538861d7859d0eae111270ac2df0e01384e00f80151df138162af849a9be314cc29583ee845b174c2314227845a089c1904deb844a08ac1904de78932379695183c29bc70dbc6eec6f30f0536e61a2930c9afb1d5c39d4d6b89ce12626b2c48f0c59353e30681d89a5334a469ccd3908a611548ce4d39a35a11348d14d3186ea06922c9c5930ec934be35590389a533ebc7d3844b1f5130663058c18997312c465c4d2786e61e0a692c73d0e861a743b34d2186de1dfa68fcca70ea134760ed82e903ad07fe0ff81d89a371f9c43e4d158b2e0eb2688c55b1a11343e29686329a17114c2134d09884e341e96d849c9a0b21dc9bb4cff86da04140d34cfd84e60cec1904cb999720f12662c89d0931330602a87a899734a8c24d4cb7886252fa375d4550dd64c0265ac6f128a932ce2e085c70b921c641aa94109963141435184a4995b0d3c16693409953163464bd38b25a61d4c1888166990f059c63fcd0d0ea531f616c86ab0e0131ee1b786f30efd317e1a486610ec93156296853b0215187e30f85f89847392c3b34c2182f2037260dc50711351fae3f581189817104c3174bbb8bd618aa5cac44107a12e162c88597094d2b8e03f807b04ea034a437c5d102f6130c436c0e501be0bac972485ba06a12c4817403b807636e242cc03b28c9207601d939c8f7700ec9fc47ad80764cda3ccc03b28b91e4601d943a8f1f00ec9e3463380764ca22f1c03b1ac9177e01d886e8bab00ec9a743ad8076178a190c03b07590c7e18f838f06410ea65cc8c68873f04d46014397a6fe08ca111c8390509063e06d81588087004411183c2807700ec63d863307520e7c0c780430376001c40e82330f7601fa021cd7d0762002c02f804319b235f2021cd7d0086177c2318801072e1e443c785d5073e21620c7cd7d0bbe1754319818e8f2716dc1b093568bb70d843bb43a58ce619d46954043808635f41d887930f221e3c1d283970bb6002c2fa82bf15221bdc3cc43ab92221dda0c6cc0918a604cc674408d977e308c09d8c208087017c03087ad008635f41d5885b031a023242dc3ab0f221e3c2ea839f072e125442cc57106321cf21d5c5df08c600ec1d587ac831b018492e818c8f2b127c2b8418d80be0ea41cb824f0bbe118c0c680430f5a1e5410b86791ad62e5433a8c868f2b0ea41cb824f0bbe118c0218d7d0c66175462f8859031e1e5242cc3a9072e093c2ef846325d2010a3cad36318fa1e52046c08d1d011e563ca936318fd20763c8878f0be217d439c47bb8f221e3c1cf83970be217d439d815306311e1604380851a551dbe2f885f50e72055c39d476d817e01222edc0431afa0ec43ca87930f1e0e941cb800b0bb617d415f86f70f32286c31e8a8c8ce31fc40b345db9afa0ec4319800b037621b22a4c16724be1ecc3f7418d9afa177c2ea8633008606340c7cc1b0889010e31980431d1a183c74440438f1e1e4401d86331d221a84021873b0be217546be8bbb0e7a33642b840438c6635f45dd8e7f00763a4435087ad00ba1e4c3c786f509b63a240218c1b1c85010e17b8043093219c440e4043808618cc3c98791095612c43648e8a807718cc2a4803b0bb63a343b5818e8bb715246be8633177639fc2ed8c0b1c49152601d85df0baa18cc6be8c1b088a010c3ca87930c52103c1d483a50c564ce438a87ad072e06343b5854910b22eec2b78cb10ab6092c64b8ae28a9300ec2ef85d50c6635f460d8445031a1dac38a85490f7615bc5dd8e148a9300ec2ef85d50c6635f460d8445031a1dbc3b680430f2a1e4c31487ad0f221e141d483970a92158438b8d111a2a19d43428673195a33fc12880a707d2020c62a8d090356064c28c92788f7706343ca83a9072e342c33a824b19510636a5e818c80771eb46be8c1b00861e543c98629081e18ac0f783f30bbe1754319844529962e1401d403d85be149c659403b8f2a1e4c3c88e931c8e353c70987470862003c00c93911a22345442d87bb007a00ec30b82df0a4e11f41348cb38e061a3446b88f0970b35f45c28cc126cd176e3d686331cfe156c2ea87150ade35f460d8e4300861e543c98629081e0ea41d2862b26721e443c785db1d1613642588d271a4a1c6464b8cee9817010c3c98791181532c63198e7f0862390264bcd7d07620e7c1cb93430639324e21384471d3e226a647c3110429322e15782829913131c1ea4c878f2a1e4465a8d2b0c7632ca642c063270131e628382c08f5b1eb47024b9999ea04cc60b47ad8c2639d221bc30d25dd0f2e28184a8841f15841888d308087083c30f86010c66010c7378de3043e39d410781ef0bfe17f471e8e7724de201c402929d25160f2c1f784db0c1e39ec5dd92d51bc90f2e7298e748087083c0f786330bbe17542ff85fd0c02111402183cb073e0ea431982330f261e447498deb1c8e10c410f8c8b0f5a32221e5c601073e0ea431982330086177c2ea85ff088a0f2c218843717320fb25ced27d100d2e662ef84631663017c9c14437831a1e543c885df08be32145cc8c93191d0f2e300839f075218cc11980430bbe17542ff84450bfa0e941cb8ddd043e0f2c21b86111c7110dea5e83a5073e0ea41cb8ddd043e) (q (ReplayFast.packedGroup 6 0x14943c94c23836e2ed40da8bfd0366311c0d486a70d861b046778b990b0e148468f45c581c22a9455381b3188e32540da839d0bae1e1c3c48d3d180a2e643948c22872f0384a6a8ea9072e06dc5da81b9171606a41c687cb182e339c6338c75006618842e28cf098cf0384a6a8ea9072e319aa6ac1b3188e06d41b08359180a30ac6674ea9836a03845fe81b3188e0e742eb832f066e332c7548b9898cf06dc5da81b9171606a41c68c170c4e339a60bccd50a4a53021cbc1b9171609941348c750c4633c2070cc95037206cc0d481b5175a0e5c099832916e203842dd85c70b82148428d85250a4e31846318c5118ce305ca688c05026e534c9c9826504d2307c3128c64a9a706cc16d8627183d04de2ee83a30366247448787750daa1c4c35386bf026d53461ca94cb8dda1e0a60bc1b3036a0d3c1aa8c39182b30ac60240e183660e5c09981b916e22eb40708c1f0066099416d94bd18ca11f4671437b85b63052070c1b3072e04cc0dc8b71175a32540d481b5073a175c60b80e106f60b4416f82d71872319c61a862318ca11f46158c050ee21b543788c630b5e1dd448d88bd27c23aa636087668ee306cc0da8133185630140dc8b7108fa0ca42ee81a9259e51549f08c690e7a1a9c75487511216243446b88bd0ee2390a615c3950dde1e0a070c397026606cc07083511856228e1d3839504951d26a1d876681c30e5c09981b903662dc42f083a701c209a43a440e1872e04cc60b81b903662dc41948bad03522e6c3ed94c118a203843138c66826f1d4463440e1872e04cc0d980e1186a2eb40dc8b710352305c1948b9b0fb60e34a608c510c4a31943f893931146243c09b839d0bae532c3b386a70d8e31842c394cc81c306a41cb8133182e0ca45cd87db175a038408e54cd823a05ac25c802b006250baa65c397065204cc64a81b3036a0e741d393e118d222fc3a886ab0c7a30d404694c3839a08caa60c0350239305e0d9878d0f1631943118c6681c306cc1cb81330bc20e9c070878d0e931a6463240e1872e06cc0998bad03722dc401a8c5105120ca40d481b50bc2175c1c687f102d60634070927118c103860da81b7095603821cbc1b5073a175c0db8749182e1d9c1cb94bb8d821afc0704c158066099473a811c872f06d43a48c17175a305416f8527072d519636b8774872f06d460a878b0bae0e743b386a703662f4c1a981b916b606a42f083a70bfa1c1434c88f5182609a49c98327064a2f8c1cb8beaa8770e543948ea70f051d260d981b517a60d4c0dc8b5b175a1784195943b182a0b7c293874928ca1d1439e852705be1e240d48395272623d438186d50f051d260da81b3192a0e5474794bb0efe30140d981b517a616dc3c481b916b606a4a5e8c1304d211f49c9884b11ea1d2438254bd8bc20e9c34c54bb8f1206d40dc8b5b0352178436a870311ea4e4ca32c26104d22f8ca478c12a8771d145d6943b0e7a5192a4ac6c3181d519664a81b503722d6ca2e8d55006a00cc603862717bd51760dc81b728ba189c023545d837206dc024543b872a1e0c1958789036606d45e9835303722d6c5d681a90bc20e9c36a86ef17de03ac1688699182609a41859397107e0ada64ac3950e2a1e0464a541190a622a42785409837206cc5b58269189150060d981b5189604d4600439f836606d41cf4ba3836606d40db8ba3026a2ea29fccc150266319a9f0c1330b1a31a25d6c1b3036a06dc5d6813317494d4e3c582df0a4e4d4a64ac5d7073a1c543b281b9036606d42f08c05275e4e845c593e127f209841348c95291e33c29fcc1b517fa175c1ce87150eca33d42c683370366311c2db8361036e2ed40dc8b8b0f0e06a49fc9393123a1de4a008cf10dae33cc3108ce708f61494425540183524e4c46f81b91c862e2a9fcc1b3188e16dc0db8bb503722e2c3c381a905b60b7c63a8cf30c4633c423e86270d1a339c46e852511794f860d981b5180a175c1ce87150eca4ebc9d085e1074e1a643378cf0a78f4e5c41f82b8a76303ac16893ff03294ebe0d981b50e3a1c641d453a1836606d438b839f873e31329cec2412801361e02d830f0ac2361c3b592d8a70716449d0538187da226c1f984db1bcd4dfe02a93e0a6cf06b40d881ab169601045e44def9c620a446f75363820a068a9abc5170b5a173a9a7c04d01a54cde29b84d889a3014c3d444cb899613441d65329843e39fc109530d80b21ea2974c05b275d4b2e1f7848111354af695281caa55b1a8431a8742a5474ec410a529180ba525293cc6350d3a1d5c3a04c898c1a322292ec01508a64ae2755c87d084d3a864198897050a126c14484ab01c934061d78d009d3f126c96587229d2710142ff862c9d2317842eb84451d1b06e40da807a9d170f5c2324c79874606cc1ca81b7020e31e40844e8989d24a5a65cc0031971396e0dc81b3015537ee6fd86190c22383a6fdce5b0c2637ea740c1f511b135c602e80551ae139fe00192910509374e0d981b71ba539f602e80591b6939ee38386ca9cef059c0c887f50fd1330e0088cc29ceb1f6c5cd47eb86f20dec3f58cf89cdf16dc1b081929cdb0cdc3a84e698bfa1c1c3174e6386a20e3272cc22f03b51e562c787949ca7157c24e4e4f881e0fb2724ce01056a3632682c021089a34143ce4e47809a011c296848f0759390e134847d0d19) (ReplayFast.packedGroup 6 0x19bc6e140a5874e0e541278553074e0e5412785d7073a1d9c2f0845f014a0f4c74848d19b8606cc3378c6a8e9303840d981b502ba0e546e787490f02233e467871b0e3231aa467d385188d1d260d981b502ba03846e785d7073a1d941ca8c69189a1c743c08c708d0303840d981b502ba0e742f085d7074e1a043b28dcf0d323124632871b18d91a060d981b502ba03846de86b913ca1da45e182351b861d2434088cf11a249f43d58e7d1b6a4c1c2114bc38d7206cc0dc85e1074e1a6462d8bc308c5279635c80e1036606d40ae81b90bc20e9c39e86990e8a316c73e846313ca2f0e02f80a893cb36d46de81b9036a02944f2842900f5279621192c110e51d262f083a70d3206cc1ce85d713c627943a48c6c8d73111c07081b3036a05746e18db508a6356c2a9c05f1cb504e60d981b50bc20e9c09c869917a904e60d981b502ba03846de8dc302722f6431d863d17962efc6da806f0aa6111c2298e5b1ab5154e0dc81b3036a17845e68d2b08c60e5e11a80a8827306cc0da815d01c2370c4c0897f073a175c3b28767287619bc5ed40e1872e06d40708139028206e40d9813b169652f45ea847d04d21e340db8ba1192a0e742f085d70aa61d9c5ec857f06561ae4602873d06aa3a3c31d8bcb178614842928bcf24e22f225e1c1b3036e06d45d085dd03521edc425891105a20b7c3ba8bc517ae1b54a2a46b9836a038409c8141036604ec35c8bc30bae0e743b38bd9065615fc1cb81b9169652f45ea847d04d21e340db8ba1192a06a41d386bd10a222ac9c587b30ea618f40468233039a02f40198bbc8d7304e40d980e1028204ec0da85d7073a1d9c5ec832b0afe0e5c0dc8b4b297a2f5423e82690f1a06dc5d081a9072a0b5c35c87830daa1af4429884b26560d3c63e8bc518562f5a35ec1b5036606dc5d0851b0a4e2f44a688bd68d73038409c8141036606d409d85d7073a1d9ca5e8bd5192a301439e866f1d35154e1cb81b501c204e40a081b9036604ec5a594bd17aa11f4134878d036e2e8464a81a90d4e154c5ec857f06561d4448688bd0a42146c2938bcf17a22f5c36194d11786301416b8cb28aa71a9c1cb81b501c204e40a081b9036604ec5a594bd17aa11f43c681b7174206a42a986c10d8e2f5c5e782df0a4e15eca4588528aa70e5c0da80e1027205040dc81b302762d2ca5e8bd504d21e340db8ba1192a06a41d3839517860c9416b8553180a0d541c693930f9624743bb86751782093c041925e8aa706d40d985d7073a1d9434e81b9169611f44c081b7174225fc0d483950f061ca436a85f90d721af45e78bd70af64d4a1cbc0e1027205040da81b302760e542d285a90aae154c2d38bd1180a2fec5e64139837206cc2f083a7072e2dac09c847d0d32312209cc5e1074e1a640708ba30272500429381a9036606d41cb8bc70b02300c6198c050b5222f446e81b916d631243378e42986703845d18139280206cc0da8397178e16040d4839518661e0c36a935298834de408e4c3381c206cc1cb85a50aae154c2d38c4518820e545fdc7830bc2117c2808e6a97333a9c3b387408273300c0d9839701c206d45cc8bfb027216942d48c4529a23012601c1b3072e271c4e48c95036a0e742eb87870f1234f4602874918992fee0d98397036a03845d1851b0a4a311461e94d1180a1884a0481b318922e640dc8b6b074e0e543138c1d006602f43e588dd0d1a19d41258c26973306cc0dc8b6b0e9711f423d8c490c4230f209cc0e1036606d41cb8bc70b0206a445e88510b9e2434969932326f203840d981b5072e2f1c09c8581174632541ce85d70e961a9c3b38cdb073d1d2e0d981b916d606d45e3839d0bae39b462687670d7e1b046218c3305ae0cbca6094cc872f03840da839d0bae06dc1cb87670e9652eca00474b836a038409a94bd0b5606cc5cc8c050f0e175c1ce83970ece1a9c3b28d2517460b7c29385e50dfa06e40da8b5117fe11f40d485e10bae18a438288f3117a15f42bd8bf524e22fe21cbc1b9036a038409a8b51297a2ffc23e826903662e646028787072e16ac5d18c9503520e7c39e857f1d1e2feca0082df0a4e212c45e874b11e61c125fdc1b9036a2d44a2e8d55006a00cc5f9862717b92e660da80e1026a17841d38b990d322ffa5ccc39701c204d40da83950f061e0436a8bfb2802347c2bf8c030e522e6268fc0e1174606e40da813516a211f42d581a926a52fee1ca8783037206d409a8b5108fa09a43c685ab174606cc0d4839d0bae06dc61594d117da04345fd80eb05a2364428d87070ece365ca44839e973306d44c8898f073a175c2bf857b18062fe435c8766872f06d4070813506ba228c5f340e181c217841d383970d3233c22edc5b70bb517164758704872f06dc0708bb5072e33cc29382df0b8a06d45fe81b9171606cc62381a9073a175c1d3826908fa062c5cc87650ece347c611832f0666332c6418ce30066530c63a4d1f954a2a9c0d98c47036a0d84a1d8c04984709a41c687cb19aa497c0c08118831709a429382df066e308c0c5818518cf0e3466a811898470cdc2c6847d04d2149c16f884b03061f221cbc5c501c206dc5da81b517fa06e45c581b3188e32542ee83a303520e742eb8ea9072e0b6c16882d718ea333c6658623185633c4602847d0b6e308c3b387130c4e2e6436a8ce70b1a))) (q (ReplayFast.packedGroup 6 0x33c4674858b039a1fbc67c41cd83722e2c23e8269002618e42f087b3110a235c92f84350d16020c22981c588c633b2098c15d0366311c09881b9171606dc5da801307020ccc19783371906332c67a865719e2073401981c518ea1a9c98241cd83722e2c23e80130c7202f43e594b2838b320c0098651199606e45c581b7176a2a945538033006a00c40158c7519ce1e940e68807038a187c35d8dec96a71d5423b8ca6969f09a423e8d12969b06d40dc8b5b17fa0574009826104d22f8c32b89e4969319549d0490b88fa2e049b2474982ba2d2400992790d4e18e40d981b5036e19bc60294bb036606d45e383610b5606e45a88ba3036e0e7c9d0857f0e9a240c485891111ae1dd436a936517fe188c310874917b92d2600992790d4e057431c81b9036606d40db813b02822d2c5d0866f180a1c742d4835516922f64195874f1206242c48888d70eea1b549b28bd50c4618843a48bbc969306dc0da94ba852f06cc0da815d002649e43378c0517a60d4c5d686a703520c049d7830f0d822fac16b9341262e0a5a4f2c1b3036a304c0998c648d7306cc0da815d072a1dfc6028bad037206dc3118621009e279435c803300722e424f2c1b3036a2f7c0998c1e8f0b1c1c3c247a7806602f23c2c1b9171606dc5da86230c4231d43a4c04f00661ae66aa8d530ed63532341c15d0d0633ca1d4c15d036606d41d4468786aa1dd2341c1b3036a4fe232dc15d036606d46678c37026a2fb2216c30b056229d20aec1b3036a05746e186131b4d0e9614887a709310be631a865b2785088639393f082d3007495c41138d46140425440e984d21a2a070c217014b06ec95f40138bc206d40dc8013042e01e402f86b908c606d40098217037206cc0ae80e11b7a01e40288db5010210a421188750f7a017c6ad82210d0602940db8b9717122d545a385ab06a6082c2c081670fd2531c3fa80e90321004e34180a5036606d40ae80e11b7a34dc0dc81a9073a0e9c0db874904660be42148e8d00be36d46ad842d086610c46d7860d00262d6c5a48b8b06520d4c0b48167172e1fa496985b5089a1fd44288db3032237240898d4280270e7434181b90bae0e5400987150eca1e04343401381c206cc0da815d073a0e9c3a4823305f210a47468db5083e36f42188daf24ea12ac219842d00a206f434180a51a6e06e40db816916aa2d1c0098b8882d30be42148e8d00be1784231401386a616ac194816702d21fa43f7851b0fea22b40c8856301d2044c009942085f31a0c07081b3036a05740dc82f9170e2e4c5a98b4d1b690be61ce868301c206cc0da815d0372175c17c87651b9e0e9433786878d0e1c6c38b8b8e8d0f2e3438e8b9e8d0b17842eb83af08890e9607081b3036a05746e7868303722e2c1868daa85f306cc0da815d1cfa0be43a4806f036606d40ae80e11b6a4a0443e87ab0422370c11a81b9036623440548d5a85f31a0c0d981b502ba038405282f91cfa06e40da8b511b7a084c40c88c5074a0cdc32443a5837206d45a88581036e2d142d58dab10aa0d640758e7685f302942d587150d0603840d981b502ba06e40db835305f22cf42c0832913ca059a17cc0e1036606d40ae8db5073a0e9c34180e1036606d40ae83a3037217842eb8395088a2d3417c83a50afe15ec2a18b5f16ae36dc262876685f30be46d543a5969a02942d580a506a61a0c07081b3036a05746de8d37037206a42f083a7072a1e143fa86991b862d7446883a50d0a1a1c9d88b610f6e2d3c3c1851b0de62d623c2c0e1036606d40ae878501492d3605283530b5603840d981b502ba160419481670fd21fd43c2c78503251d2634180e1036606d40ae80a5037202045bc8b7b169a10a41a985ab0e92160419481670e2a27963f487f5115a064c2b2878591a2370a3a4c1b9073a175c3b28dcf0e362df2341c0e1036606d40ae86831b6a10a46de81b9036a0e741d384311b5e0204119860d07a210146d986191b4d1a0e0d981b502ba03846de80a5037217842eb8683042e087c6d1808100f2014402f8d5b1b6a1114043842310f24a6c1d1839d074e0e546d386191b66185c20293fb1b96340426d8501095612646db468381c206cc0da815d014a06e46da878513c90e5e1cb82108d03080c0eb466f872a1e022a4c5fd0e0e18a21e9c5fd0e0e18aa09ccd070849029609c80a50e921a040d981b502ba038439387290bae0e743b386831b7a06e40da85e1072a1e0c2fe87070c5215241e98217043e368c6998e21010115266da8dbd037206d41ce83a7085210c40408daf046606ec9f843d39b8636d42f088d11ab6017c72d8e91080a117a09cc13907a60ca434081b3036a05740708dbd0372370c6da866f0a9218ec46889e59ab6017c72d8447072e34aa468c453048634aa2a4c1b9036617846348b750b021524041845308c63172337c329037206cc1d383950c7a082c6348b75185e1604337455385be149c9aa43d3827206cc6238581138e06e45b589c9014a1d2434081b502ba03846de83951b861e0c1e987291b6a313419b863b0c7a30b4229854887a71a841ce85d7173102963a4868101c206cc0da815d073a175c692873d1b860f4c6278675014a309a1e9c1b3036a057407086811b8604e40dc83a7072a0ca4468858107a62ddc2a9866f849e020c2a44553836630c41208da687a7) (q (ReplayFast.packedGroup 6 0x3b40c28bef18221dd43798c04838b06340da813117fa06cc5e98353134e26a400981a90a4216ec1c68327064a2f8c5f586510cba071437485f88b7706d40988bfd134e26a40ae801303661e343c38d3d13ca301431a87270ca617e2290c1b7036a04c45d282d105ae2fbc5f58c2b038906360e681b502622ff40ae81b317a604f41a981b916b60ea429085b90b1216140c68c0f02d616ec602873d0b961aec05d87c30d16244495346bb836e06d45d281b916b600d4018802b180e50bc35cc3c71c991a2e0b581b502622ff41d4832b0f1206cc5e98353036e2e9400986390bba0e8c0d487c50f964e2c1c6874f05be1a9c38986828b9706cc0da81310b8f2f4c0dc85c716b516ee0da81b302622f4c0dc8b5b0b76171e04288a317d116ee09881b50b7630341d485210b0a303c0d9815d0b1206342dc8bfd06561e240e68bd306a606dc5d281b916b606a49d88bef18561a0c16f87b1071a1ecc3fe80bb032a00a401a80ed180e30441f493448b7706d409883a90a4206cc2dc8bfd06561e240e68bd306a606dc5d281b916b606a404393b117de30ac34182df0d8914861d4852102d71c541ca81b3036a05741d4813102d62ff2290c1b502622ff41958789039a06cc5e98353036e2e940ae80130c7217741d181a90ea6240c486890f12224e4c16882df05ae2fbc3418beb185630142db8775117a1b5429094950e2507360da813117fa06cc5e98353036e2e940dc8b5b02ba004c31c81a90b96170c23b847d031a279432c865507522f940e68753121e4e4c16d82df17be115e3118682839b05740d981b5072a1c540b5c719026f1e04602413182ba04c40b581cd060e04da0e6c1b9036605740988133002606d43c6878913ca31a432a8657010105ae0dc81b302ba04c40998b71002606d41ca826104d202344f2864d0cae05ac3c08783030f1a843a0416b837206cc0ae813102662dc413489e5002606d4130808d0cb2314c32b93e107520ca431c88cf117e24343f8816a826f06cc0ae813102660ca45d681a9036a0e742eb81870b76170428d85210a4e14946318c610d063144a6894d3180a4e4c09b8715275e1afc3b14187836605740988133175a004c31c81b5030e0b4416f82d718721a0c61a8c2b180a07141d493e10e7a4ebc45f890d120624440e685af18c61bc435c877113c907360dc81b302ba04c40998b71035222f423e877513ca1b5435c41c5802617741ce85d7259e1b049568762830f06e40d9815d026204cc5b88329175a004c31c81a9036a1ec49a0838d11ae305c0c3837b038a073442593e10b16063432a8b4f13c907360ae8131026606cc60f8c51002618e40e6868b0c4a27920e6c0830366057409881330bc2115c2318c58838b06a409883292682061c0dc81b302ba04cc3628b70830f06e40d9815d026204cc5b88329002618e40da847708fa06344f2865519520ea2098c15d002606e40d981a9036a06dc6238bb5171604c40e281cd0b8e1a0c3c58527030e49e43378c0506c2308c35d8cf08d8b1ec40c5c7b30171061e0db8bb50b8e1a0c293878b039a04c40dc8b8b0366311c5528aa702ba004c0d481b5073a175c3628cf1031609a423e8c2319ea0d840c381830ec6301467086350e4e00cc01a8c750c3e339a362c1b3188e2a94553815d002606d41ca86c506c23014375c7810f061a8498046c5836e2ed42e386830a4e07340e2813103722e2c00981a90d771e2c31c88e90e0a33d447a86572726098464145c7839a071409881b9171606dc5da815d002618e40d494d50b8e34ec5a78cf10c46188463a804f006635422e3c15d29aa07340e2813103722e2c0db8bb50366311c0098639035206d493c866f180a1e1c2e38cf104d2308c9c985c10a42243c67787550d7e33d22e3c1b3036a057400992790cde1e1460241cd838a04c40db8bb5002618e41c482df05ae1a0c66581cd0d8223dc1d441cd836e2ed416f868305a2196c16d8c75070a2a9455380130bba0e742eb86230dd633c43b186bb075107160db8bb5154a2a9c00985dd073a175c35381cd19ea1d8c0e282d105be196c3758682838b06e45c581c51906098409881b7176a05740d486c50b8e17042938ceb0d061fc4a6a838c8d8b004c1ce85d70d4e073467a87630c6a06e45c581c5190609840db8bb5154a2a9c0ae85dd036606d43628ce70fd6170c2c5858719c606346778033078e31d426c86a50c3d1fae0dc8b8b036e2ed40e28c830d8a339c13081310366311c0ae81a919d630ec3f687f100661f6c63a81190c4e060c341878b071907360dc8b8b038a320c13081b7176a06cc623815d0b1a0734341852705be231c0c187ea839b06e45c581c51906098435d8cf10f1204c40db8bb502ba06a4a6a86230c4231d467382db182e0e320e2c13103722e2c0db8bb50366311c0ae8013039a0ea43c4858d038a0e14132826918ea33c431186590d0633a4293847719f2241c3f681850f4f1f6c08c41c5839a0ea40dc8b8b0366311c00985e10d7633c432c8ce908ee1e9c3d980b90106021c0e247a783722e2c00981cd07521aec678865919d204c43f7816a8d7716343c4813103722e2c0db8bb50366311c0ae80130c7206a40da818b08fa1a0ca6a936511ba237c46b87cb27261e9c1688c750cb6189c6158ce7180a14942db88aa839b04c400986570cc2) (ReplayFast.packedGroup 6 0x5ae0d981b502ba004c09b92790cde30140988bc70b5606e45a886a7022a2e8c16f85270f1618e40d4816b03062ffc0c4838104c22f8432c865717ea2d4c1cf4189836a06a45d181b916a206cc5e385ab03062ffc1b0818908ee0a5c5a48bf4830709a423e818882d70574009813724f204c42a68547198e3a1209bc1b9036a04c40ae816b026a2d4409f8ba300260e742eb81830afe15f42bd8547073e2fd45fc87630c9e04dc01982c317b904de009815d026205ac09a81b503722d4409b8bff0c7209940418085038a2f9a161c1b517ea26444c781b916a200d4018802b17e650bc30f83c70d4a38fa132c1b9036a2d4423e826901761f2ca5a4183837206d4098815d02d604d45a8813717fe16ac08a8ba30a4e1e2c00986390352242a09bc1b5026205740b581350b5604545d185270f16004c0d48385026e2f7413285cf26f206e40da8b5117460b7c293811d006a060a132c13102ba05ac09a81b5026e2f740dc8b5108f6060e3128bf2826f004c0ae8131026a0e140dc81b516a216ac08a8ba305be149c3c581b303520e54161847717ea19541cf81830e2a1c5c09b4183826a06d40dc8b5103522e8c2d58385058611dc5fa8655073e19645f2803304ca18e414b8753030624241d4c7db02350e160da857f0afa0e7c32a8bf4858700cc13281898312173c0e780ba852f06e40da8b510c7206a42e1847717ea196432a8be5073e4e4c487875282d704540ae813117460b7c2938013037206cc0da8b6b178e16040b58c1d00660b0c14b847708fa30fc62482ff8cb235cc04642c3836605ac60e81b916d60454098815d00260e54161847708fa30fc62487830f02192c32a818685872e8c0d981b916d600cc0da8bc70b0227244e382df0a4e1e2c31c81a9073a175c620890f0b9e156445f839f0ec61c9c980416b826206cc0da8bc70b0206e45b5811502ba2e8c16f85270f16004c31c81a902d630142d48251031a30f214bc15d026206cc0da8c05052e16a45e38581022a2e8c293878b002618e42ee83a303520e742eb8395036e22f448688bf073e1d8c31a92ad0e861a943e480e7058614349d54297873a175c38a8763274106360d981b916d606a4312818c84a300d423d824f9882173a0b5c1b31392271c0b58012831b242c624416b872a1baa08ac13102ba004c31c81b9036606a40da81b7022a04d42c0813b16d62ea4625816b0c4e188c61e874b189214943c6936511ba305c45e82d10b52305432d416b8262057408a8135036604ec60e815d0262045409d81b7036604d45d481b916d600cc1328c4b002618e43a580bd036606e45b5874b036e2ea4019826505b61f1c3e587db11ba1a3c6248621052e30f208ac13102ba004c31c81b9036a093c0c6816b04a22e8c5a8811505fe11f423d8bff0c422fca17fc1b9036a2d445ee803304ca0bfc05d4115837206d45a88bdd00660b6c0d98bc70c72020c0c0808717ee0e145ff936511ba335408a4385837217840db8621009e11946a083018a0e0fba17fc1b9036a2d445ee803304ca0b6c3e387cb0fb623743478bff0c422fcc14bc52502390946098818d0daa05740dc81b3036a06dc0a08b4b17420a5c5de82db04ca00cc17f8bd50c42013c5e48d4d0a4a11ec180881503f2094405d87c70fb60472128c1b3036a0e9c1ca8083048a09445e04301836a06e40d98b4b08f606dc5d085250bc21f2c42480bb07fe020c1eb845508ca2f3217fc1b3036e06d40ae813102822e840dc8b4b0066004c31c936511a6237448882ff0d7a301438e868685ff335416d811c82d70574098824f002618e40b58627060206e40da8ba316a22ffc17f8bf2860304c40ae80130c7206e40d981b5036e05045a58ba117aa2f2417fc26908fa4d9401a88dd0f9602f214bc13102ba06cc0da85a90b4a3014a688bd0849f06cc0da940102822f5a0c6c1310bba0e8c3a4871282d706d40b58623180105ae098815d036606d40a0862317ad04c60ae81b9036a04c45fe8b5b031a09941348bdf13ca115c098818d02ba06d45fe81b916b609a44f2824f04ca2f7c1c281b317a606dc5d283950a4e05ac08d80e701d6215c5f7416b826206345a683a9036a06e45ad826117c6004c0ae8bfd04d2279432c8c090b120e0431c87d9271605ac3a9418983020624646811a849f06d40dc8b5b04ca2f7c0db8ba5006a1894603418d836606d409885c70319073629382df18dd07161d38395049d06360c681b502622ff40ae81b317a60d4c0db8ba503520e742eb81c50e2a0c043b186a70cde30143c382970d06149c16f948b173507160da813117fa057417f81b7036a04c45d2818d03722d6c0e2803317be00d460386270d060b7c3c58bfd03662f4c1a989a71352004c0d4838d17361ff499581cd0c6a1484393861e8a43004c0da813117fa06cc5e98353036e2e940ae83a303520e5460292ad0b6e06549d880e70b7507360db81b502622e945ef8c070c4e1a0c16f8527073a175c3b186a70e0907160c681cd036a04c45fe81b317a60d4c0dc8b5b002617741d181a901761f2c0e285cb0d061c4c29092cf24f22fac69e83250719172e0da81b902622d6c0e681b317a606dc5d283a3072a338407380eb0b770b0c5f741c5836a06e40988b5b039a02ec3e189110f962ff40d98bd306a606dc5d2815d0daa07143418ce101d6))))) (q (q (q (ReplayFast.packedGroup 6 0xfba5c8c4f51be212925c7c58911792e367b98f7708963dc25c5cf5506163d3a5c4c07b068e01f25c3c44b1fa52e061b881a696fb05ec0724805839249fc4024b7b86e61e025bcc76725ea1cea5bbc23104520c825bac7690ded2dc62ae92bb09360fcc6f24b6181c603745afc17b09b12226295888896bb4ef435b4b558aba0c2c95047c98aba1092320c85f253635aa1d2c291002212641d28893251e49dc0e586411c651dc644e886309320f741e1442188421dc43e44b5396aa3e7a3b8c77116a612ac30985e7094a140430b8ff08ee32d4c1eb84950bce3e743b888f496b7008c4704b5796a23e723e4c7c916ae184c7cf4b578962184c7cc4b558c263fba3e4cfef09623f7a210cb550f9222fc5a986130bf63e5c6b380111f3610c4a33860f10ba10847d04b5596a61f2445f8f9d1faa17ec6bb80111fce10c4a33861710ba3fc4210c8770a0210825a9cb4f0c262d463088f94969f2d347ce48bf91be3df23e4c8bf11be184c7ea85fb0f923f9a5a6c6191f912d2620584fd07dd27963098fde9323136429b80dc9217184c7e448df8c263e2a45fcf7d1f3a18447ca88df117d23de60d83010902118a47ac60f1f4123a6470889d1755238e093804c91c3016c3d448df89b600442f585e91f2e3e6444d83ef088e0fcc1e1885d10ee4d0c7b588cf8aba377a45fcf971f321264008889324ee519c2fd8f9a91470a44a4c48898a62038a42bc4f9094920a62238e4e8ee312ac3b847eb8b1e0eb23efd28f105e4a3238cc71905051f26008946710ba218c930880900ba087c10881e1038d1ec620783ee8ee33e543b88f988f5b157402d92888f270a446454785913238123b8c501094910862f384a50952163c2a08421088e0faca56840907591d5610b8dfe8e9722e44024749861a1c9a39ec0590616517c9464727843e4af49944719854e1be2375c30b25191ba62148e328daf0a44362c30f0abe4a8235ed2e5025a14c41f546bb804a139c9868cc48d73085c03f468b9132126a343c05926c11a0e0d793b0839b06bc0e6466f83622d3a2a9c1af0aa50dee0d8837a8cbb015c682465b80aa4a8a32ac1ab0f25194e03087ac8ca306bc3ef464b88ea20a209bc34f026d172e0d793528b8f01649ce45c388da4d5a2ddc1b11c5915661928cac8aaf06bc471454d8d3e50e2074c26901d104c612e8130811b0cec04645218bfe302a23bc78911c100ae293802a88af1634736439f8c12135c99d43858042384a1c0c5271c290bfe2c688be82d7181c0b542f986da4d8a161c6071cb10a5e1ba877e84cb0dd40d342518a5e32d2127c605172907162ce8c5e831b18341e84189869216643b2418787260e8415f40e988fa02e496680e8830709ac124416b845e075a0aec25d0d1904de19282cd0f6104c633b868c822b046c15c883f0fad023639b831a80570b7c3814013836606d41ca801302ba05ac602802b0f021e0c31a8186805706cc0da815d02d63014098802b028204ec0098183026e155c2de85b9022a06dc5d082df12fe06e45a589810f1618e40d4866f0c6a1c9c17c85f917961974046843511120c1c0c441838e2a19ba09bc15d00560c1c0d981b502ba05ac6028115026200ac09d81b702822e84293897f13021e2c0098395030606340468327026e15fc2be8bd917960be43c04137921e18e40d981a9036a173c3a9813717b106360da81b903662d2c0d4818d0b9e11dc23e8bcb0cb22f520c6c1b3036a06320c1c11502ba04c4015813b036606dc0da814117420b7c0dc8b4b0f16004c0d48189011a060c0c6c57f0afa2f643308bca830705740da81b3026200ac0a081a9022a1e2c09d81b9169606dc5d082df031202340b58c0512fe2604009839503062f64328865d27861e020c4c32704c24e4a0c1c11502ba04c4015813b036606dc0da814117420b7c29381b916961e2c009863903520cac3a99393121a09a413088bd17aa023423b8659179505ae08a815d026200ac09d81b3036e06d40a08ba105be149c0dc8b4b0f16004c31c81a90e3a16a41aa816b17b215fc1958753121a243c45e939308ee11f41308bcb17aa1964046416b80560d54098811502ba04ec0d981b7036a05045d082df03722d2c3c580130c7206a40b5857d179619543308bd5011a0c9c5a7416b80260574098802b0276050409b83550b521c7408a81b3036e06d45d085270f1606a43db891128c904de0da81b903662d2c23b847d179619545ea402b822a1e2c098815d002606e40d981a9036a2e8c29382df026e49e401581350b022dac3378c050b52094409881b3036a0574009813724f200ac09a866f180a16a40dc8b6b0b021a9c08a8ba30a4e1e2c0d4816b08ee22f4479818882d704c40ae802b026a06cc0da8013026e49e43378c050b52160408a8ba305be149c3c58639187e05ac17f81b303722dac0d48c4908fa093a0b5c1b3187a06e45b585270f1600cc0c68c1c8057004c09b927902ba04c45d181b9036606d45a88bc7027e05ac01a803100562fcc0c1857d0af615345fa942f0d722fe20c1c13102ba06cc0da8bc703722d445d18013026e49e43378c0506c216ac353811505be149c3c581a90306071447988f5117a4e4c23b847d17ea2ffc32c865517c9071629381898dae38520c1c1b503722d440ae8131174605ac01a8bf300662f74134862517fd) (q (ReplayFast.packedGroup 6 0x155aa60c023003a3e6a72dc0231cb539ae0118e6aa97b48e4798830f0abe016469bc01728d21e849b587e1251634daa04d409050952ee2ae93b6a84f0bbc9725381a84e4e02a5ac4b11a094ede3d4936b10fa4edaa59c42b109530062588c00a8c301741869460a937156c18692b6a933229427946d789621b5a6c5c70719cd19e62ad849d1b16225c43b8679084d52563099248a483184c920548b8c264352a44c05d084d5216309922e9bcb079c1434dbd9b7a3792893c01f061a0154893546589b60a2438c545d802a3c1a6f2c4b11bca318a92ec05724b951562ae916ca84f156c223942683bf09d45f241c7838e077c1084c8f80b2323aa23c31125654b3e967943b8c26185c91b52cfa59e459a6d1cda3246950e63099246a6c34d848b8535590c621f49aa53578c2648e2983d30726ae434aa19c2b324fd50be15782b322e95096309916299e733cca07541b843e01649cd4eab843e33ac02c830b10423aac42a4c4980aa3122a04c289275534ce029801d030234cc3d045ed8bda1c1c99887290d95312e1448c4aa8071c1c2a4862f04f650a2a00c67b0e494fe6930821718694fc638386f6a6cb20849b253e18ab60c3474b4bc989d22f24a2853c9a1d21a6c87353c38d364eaa9decd1f1dcd4ece3bc93b1832a4ebe3dc891ca7571c1c36753a182ea2b8a9cece052547225c951889ca70b1a6c9bec7070de94de63099116a6cb20dc34353638ac210929b0c60f22e9062638381db0d9e062436553578c2e422a9aac43100b6511a9a9ccc928a14c5e1869090a60f184c307908ea5bb052c0788286a59f183c8b552c1802e008c77d4ce78df2339c37a52bf8e724abe1b48782a55b114c9bb52a7802a1342951d26110721a1a94ac43100b6506a93fd007055e423a93dc74505121b42070c0e11d2d385e2298e16a4e3184c9064ced8c0233b292dc55d00b610c460352318c1e3c42624c01f189147be3c581cc84470a441118d04a24f4abc9594eab83d61e92754c5fd21cd3a6e3c086fa9d1f0abc9e84245848a0252746c61321a13a1626d80fc9cdb184c88f4e6b80b20c2c72dc2af28c1396630990f49c9b01745f94e3f89560f0a413c703104e0ffa68dc05d1a35311e2b08c4688870604185865a887b10f42214e2d843e0842443c1ef110d385e12187be9c2b3e6c3018f9e9b6b17ec6da4e13848608526f6c6132369373e22e83ac9b97114c9064dbd87e64aea68dd2811a36052a62dcc5b050d36de1c98232980f301c1e24ba58aba227443e8bab09b62e926dac5fd1fd136ce15791589b5717ec9004da78de61ce26d1c61322d1365e30990b89b23450c30991c898931e9462446478c8e0f126b9c431077d34ee2188d3a9a5710c46954d6b843e35526adc0bf00f534363a88d0d19f5355600e8d538486526a6a8d1371a87184c8d64d418c26468a69ed1a30c2644d269dc05d077d34de0a580f3050d34ce3f1814a9a571f2495d887307e650ca692d2bb002e103c7814d1f881e4aea689c30b24b5341e1b582489a0b22744318c009a03184c83b4cf5803a1342679c13f093933c62fe920499db17f48874ceb843e30d2674c01d1981339e1b7878099c3102c27d83ee99b7016c2ae927a8f93016c3e44ccb8ae21d0a662c43118c930f602d844d187a3aaa65ac367034532ce2fe9168995b17f491a4ca997560f842134c458bfe311264ac4e71755323610f8c8b861630d441ac835251931ae2fd8c6a99070c3410a4c3580b230d2638c02b19ae046a636c5fb18d931be02c830b1c8931ae3008c6a98db17f48bd4c6b8bfa449a634c5fb0bfa48c2632c05b0aba4b74631c4b107910f7e25883de98c317ec2fe91be98bf17ec2fe90cc98bb31743a943df87ca0f7c6f34c5d920622b42b24c5b82961f9441b4c5980b20c2c5d14c53822203da628c02508aa090c0c0865a989f18648724c4d804e006c77e4c4b8e8a200a624c82126fd088e1858222988b17f42fd91ee988742ac185919a98830abc1434c3fa80620c261ec02109a130e605f8078986b0c2c1094c339c2e38ca618c619185f18448a643a589620e92616c04911b3011c1f981ef11b1225644a92970f9e04f407e4c2ba21a184c86e490190722402607c429181d309e01284e711d119061fb84b10c820f0a611c55d00b61a2a60fc05b0aba23847554c1d89ce4ba260bc47f088a30562e9845e982717f490746478c8e2172608c26f0641303e10b80b300f930369be802a98171d1439c4c0986e2068a603d48510b930162e8850a8887110c1d64c0390c24a74600d47d07852ffe2ae942525012ff628183ee97f705b406f4be797ce3e825fcc4db0f612fde30b8bf58c263fc25f9c43127452fbe066846297db174c2cb8ae297d709dc13e807c97d301e49e4807e97cf183c7ce4be5868208ca4f2c9e51f312f8e152834301bd2f86175853125c92f7e0da81b900f12f760b18148972b0d0c1a08b9507360d0c1a080d300f12f6601287a497ab0ce41524bd39ad6003c1fb8de4979f1d1c3914bcb82f6037a401c1cb0c9222dc4014bc9a52a12625e3c3f700852f1630c8fc4978710f4066807c975b110c5d4c17b00fd03d61858839261a03d41434ba5a766377a5d1d45f05092e7e3c1873a97330fdca17472786161c9a5cbc41900952e5603f848b00f12e4e1b183209723179c5c8440d881a) (ReplayFast.packedGroup 6 0x138c34d85fd0aba2eac24d84db09561ec49d582a31de5137644b889d24c221dc41c855d09b9138e2fe855d19e10ee607a8223095a10842ae86d5198a318c44b889d24c221dc41c83b909ba18042fd912889bb003c02d8427088e393c3438ef28773318c44e8839061e31041dc4147828e4624257c2af252d051e2ae805b061e051c1de87c910f21f8c945929b0296545c1434147828e1b145ff8a97051210c41579534895b10842ae805b1b7a12b42fe869b095e12ac9d584dd05121c9c15190ea895b186c73591888843157402d8011095a10842fe869b0e0e12bc25593ab09ba0a2439384e31e0e005c9d3871911d1138e3d8840f09b618bc4438baa895f17f43908c230046005c68f8f06895b00446de44218022016c21084af095a186c7528ea32312008c1578e5b0e4e23a43d2830505f60a2c26d84e3100e20343d88f4b03ea4ee40f6825729661eb230dc55d00b60c3c72d8d370a53347c78144218aba016c24d8c23112e227401187e110724b748c4422381ea1b5c11143b98aba0c3c02d84b118c6319474f81470d8a4c5444983b90f121aac54b86790356061407585290c363892111c55d0446003c21085fd0c3a33c639084ab09b918762fe95292225108630e8ced084118762588cc518c6227441c861d050e0a0c18782892a820b0c90d461d81ce0abc6d991610c3a4372210c00f221e4894793830f0406075c0b582172a5e485a111c55d00b6108411184b118c6308c44b889d00461f8441c92dd22c11b5e36b80f489bb17f426e471989b620dc38c46d78022016c36b8223084317f434d855d00b6108425593ab05121c9c8b084dd861e1372393c0231d1d108639084208daf004425886d70843308c011916084474894a73915c81eb03d4678822307621c9c2f586010bfa437c1578da30006499c210823f28e1368e73590de8e4f088c393800f2582184c6d584ab0962368ca8e87570dd63cc2960c3b10d42437c77d81bb260251fa6d5c30b055e184c1438837253a126426d87b11e611c9e11186a10e4e36ac9cf8d0509564eac73582a321bd1c9e2588d0510720c2c735930d050a437c960828929191bae727840f2805088e00886eb0bfa36ac25882228dd7004435086eb1a0a12ac2588dab2756547414487571cd61c9c8b246eb802220e49cf86eb1b554e7e67a883919c20c2c735930d050a38047cb92c10512393c9d584d51b9d36ae02c94e522d133c69cf860119e236ac6469106a73f4e7c8839155055e01641858e6b001e521c790539f802239ac8aa46e98c6a1ba291ec613240548e641c9456a4670a24072511b8e4e4562374c7070bfa1a843ab951d1cf60a2437482a70df214ac28546e980220a0c9cf8837042e2184374866a9c0b004439e4cb385462dd610193488e431c1c34d830f0abe38143628897113a0a2447d88391cf60a1c3a282a716ea1c82483c18113c1187636283a585120b0a07ac90701ea17ec2fe8601241248f488d9233074a136c2f383ef0c3a339a656c00f1de5241e07a8601120e32b436b9116920f03d4300861319661b5c86f43c590660a1a07ac0f5247203d49019167055e2a5c26d87b11e62003ca5e40f5878a03d425884ab0abe0c3c309916909bb1a6c9d5951d05121d1414289010e450f16309916c828f138c26e855f061e38143628e9f112e224c44e878906621f8493b8839050e03cc0a340f5aa7e136c30983c522c21ec4783800f01ea34121e2c55f061e381444b926111f61c9433d8c8e828f4c540a380030b1a0f141e18473120d55068b091130f264892a9fd53f2546126296ec30f25b954fe309916d21be157c18786c50dae3a7c14491690e8a39ee34d8e7aa6231d5c988553d803e3d626f3c0111bcd54b63089166987f087ca964895840e0bd209fc02509ce0acc3e98895028604fc61f9450912b0094273889509392f261858bc8aa77185c9035327a4c24a2c99355398a561be207bc1ab035e03daa9bc613242954d687382c322f554ce874948d1e0954c610f952f8ab654b62188e96aa5718bc13d8698aa530a8ca468f2aaa4f18448c255258c264882a91c6112279548630c86112301521e42a8203290d547e151948caa3b1a6c38386c8aa3739ac8ae55198c2e469a6d9cdb3209d49ee94588fd24f60a12a8bc0f31ca549ee93d87229d130acc7445515a886544c8af4d0380b2340aa76d4ed050d544e3098617243d5446101816aaa1f480c3099154aa1b157c904550b8c26487aa84c615203d541e3ab86628fab008c3ea87a4aa0b183c87a55038c264712a80c05900ba42faa7fc22f014953f62589380a9f709e406954f98d36362aa7bd13d29eb183c8a04887910e224aa79c9010e4953c600e94ef80ae1e92a76c6e30e4953aea7591209fbf08fc7ef54eb8c1e447aa71c61729c51f5627487d4a9d30b8c1604cf386ea1e0a3eac7d5253a33caa73c30f1cb553961858e5aa9c7184c89654e18c1e4612a6fd2bb081e3c123e9c4e905661e849b587d3251603f40a09450881b13f42064bf1856613a45f854dd8486015467b54db8d3a4c02a6cc7390e820da418c52bf8eae4afc93c53b58eae1b4294bc55d061633349da9296a9af15c400954d580ba0c3472d4811902207e2a69c6131e6153463098f3ea99b016c0298fd0a74f003c9d34e6d9cda4382a63cefd2987184c79c45578a4e))) (q (ReplayFast.packedGroup 6 0xdac60841d3892e158a035c1d300d602fc94b41d380be01aa07bc90926160a62036c60d03ad01ae036806500d649ac036803f01aa074c06b811f008206ac1538927137a0ebc4ec89b9139a270c0df8da11abe36046ec8059077603da4dec1ab00d649ac0368927007e03540e9811f05ca002c4e089b7030e06fc2ea8da11bae0c2c3254927937626f4005464b938e2724005406d836206ac49389250c9601b45b6464b835606c4325911b16d52d8e19e83188c9701ac214807d00a206c40d58b6524d60b940d482a704162d9c9a88b63023e035406b817916d2074c5b78da3037e2dcc6af8d810c960ef407b406b80e201ac94bc1b10356249c492800aa4d706ac0d781b1167e25444a78065001536ae02382e31b5548e62fd862e8e0b4e3438252338b421d9a07bc01d01ed488e3c086f4a3bb0db4a744dab868e0c841398daaa253053488dc33d25e936ae13a804681ef4f5c07b44c1898236aa669c2e519a5444e1ae819297270b845c9510fa4f2163c2b8510ba5260164a2f50798bfa132434f84a527861b3c2875075a0ea15742af91e4a0eb47ac2b091dca0e73bcc83e90730ab641c2779d3190ac2157c88a4ea9a30a422c2b091669d4b3a948bb90870ac2458a752cea50abe156c8424ea5a8aa4242751d0750e8e41e2747c2eb020d3a26288850d0a5a0fb273dc1a3015138261928db29bcf1b7c80b4db385aa4e5a416c82d123936ae34f84a69b470dac13883209a6f163c29583ac983b307499d4d2b891218a2692c4811a47120c31446cfa78a1b3a68ac16d00f5168e0bd85a299e318bc676c62904f64ce2670c36d0581333e26786ce997b0b8417386ca992b0c7c632c31b18830d9c0ad4c27800e52da60ec3d51a1e129a60cc4b11bcd2fe62f582e905da18ba5ecca5d14c20f645334bc9868a0a925b8d33b07a214ac68a4a978bd650f23a5c74b0d6523a611f824322e1227e5288a170c7a2952443c2a3113d075611f8c4903da085c0f781d49053085c624480b82da2fa2374c2af00461ba2341c3590d051f562da8d228cdf1e3433746558f0e19523e9c78927311d662fe8e7a8e431864a8947198bfa5472098c46f02611bae17482088dd301543cd8727101608fc0f681bf18911b5e3098f248d7705b40ac467985d60a922f6c5fd0bd9187604a854105ee05fc0b0461b82da0372294ccbd26f5138e11f92ee89bb06ec60c44af86760c62256c7570e7104fe0b19232827b113460e40f581ea186409e813f095e18040078619095a080c30a8f04895f00440a1c61521d104fe09e80f50c3204fc613916a827b03d409e800f0c32050c30084af040612b2257cefb25463252256c1d903ae0a2410b82dd86160a1441992611869050e30c80110c22439209ec0f5027a17f434d80590d760c2c5ec84ab106e502209ec0f52a4212c435d40f581ea039c16282dd027a00440079515076212b427482b3152e185c0a184af195651fc3078f00895f4a5c86f44ad801e00442fe80e7058a12b4a9982a321d112b61d8800f00220abc256830b0c2612bc655947f1e8d12be0978495063e15dc667855f0773157491f42238c263d1a09ec0f504460ee4185813d1d1215743079166828704bc24a831f0aee45b4185855d199d04f627480230faa1f4c41b9451027a050c95443b99cd60164185916b0aba34dca6f42fba4d64ee216ec0f505ba12c417d83b90022003c5e484af113a20e4a2b82af21d2180495144af8962318c24c8bf91e6912b694b911887730bec16e84b101ea2dc45e48e6b22d50bee16e84b101ea0ee40018011001e2f248af91111e520abc30082fa87730b7425880f5179239ac8af413d8046503c09e87d285bb03d425682dd001e0ee430b852922d10ee68c384af24750b761dc80590fa6008c16e9168895b03d4911861722b910869518c62877339ac8c3422381ea54520a3c05b28e103d60a386a101ea088c008800f077217f438384ad084213742188cdb17fe21e4255928b25364eaca328baa89bb17f426e86eb1dfd13761d88cab277910862fe86a1055e13742ae82af08421d5c2fe86eb29a112b625682af21ba32cc77c44ad8bfa1a842ae84210eae12b426ec43119b62ffc43c84ab251650b49d544ad8bfa442ca8f8f22884317f4a8e8e7b09560a2494f43b98446003c00880f5077212bc21086010bf63aa466290e28843157402d852918c6225c94e887726ca109c4148ee68773088c007801101ea10841dc915d21ba3be4662820302d64562210c6010bf633b4662910a87730abc007801101ea0ee4631923911390ee602d910f1e4e0bee10181d7042e4e6a111c14701ea039c11185fd07720bec6708b71095654743ab87591a56005c01194c11c123bfc6e78e4e85f7039c07a814704460ee400b80230bfa0bec86e951f1df10ee638385fd0d4223a461184db09564cc437c93ab0ef60b8415f42fb844617f40a386a101ea039c01182fb09564eaca8e82890eae446a17dc49524b61ba48ac422381ea088c6de855d00b60b7447484db0f620bec1858d36860b06ec98042fb9cd63c0a16ec0231a49088e07a82232a3612c46628c230046005c86e91592a223be2111c55d00b6546c2588c630522308c44992a10e4e005c94788b5060a0bec6fc8dfd0392072c35a82dd04be213a0a3c22301ea1084256800f0772051c2fe84e309ba) (q (ReplayFast.packedGroup 6 0x4c021cbc1b9036e0e5a434c453119d1e5e0098bde874700440e441b38366004c0dc81b5266506ce0d983f0872b06e40da8bdf0cbe01ea0d9c3a303660e540db8797021121260da81b7098e037a3cbc1070a0a0b0239bc00d03ea49b2326c4b1178d187e946800d28bd12860ad8318874f1014989439d8e6e392a163c40506010616350830480df107c9b5403188523a5a009cdfb07460e5425083f11ba60afc1ce8319002615041d3861f1cfa0b1c1eb806f037a085c0dc81b30bc206dc7398e0f1c52370c6ca86991d0e30d41858023055e20845c18bb11d2e30dc668927d0f4a11f40188431030206146ef87971121187e250831d076201bc1f885dd8d4a0c12250c2c7074606e40d985e1072a128404181831c1e38a4231823f0c2e3a5460d82bf1b2a0abc64e8b7f010e3092250c2c7037206cc1d38395049635dc03180a887e30e742eb839510910b1e250805f058e0fc2250c2c7074e0e5412581b9036602a41f8c6131acd0b1e2f0808308c60b1c60d83a3073a175c1ca82bf09421e0418d83f10df6004c280856e894317840418463058e226c28084a10bae01844aa44a18bc2020c23182c707621a841f6806f03764c042028e90858f17840418463076201bc2ee8c79058e523c326886907e21a9430f43f1836606d41ce85d7072a0c6c009856f0aea12841f881588c3f143444d42c7872a1e0c12185e10106118c1d3824b074606cc0db82c70c3e2ebc6148c9d01d6366c6c182b11b11187e1d18395058e06e40d9845311f239e47248c9e80df01bc1d3839d046606e40da861f00f6001c0048061063a18d42fc8957863a175c35289558ae2194a493cba704212236104862c8c3f0e9c1ce85fb04650e5e024861f008d0c762eb8575063901be32f83a7073a08cc220806f1a8e37dc0dc81b70092103c30c8e3680df197c1d3839d0466110471d805d1bb601bc10b81b9036600346fb801918921e946b68821072d212618c94d685f7006417d468581be0a242558cbe8cbf197c037822f0d0a36fa18ec0130bba06cc1ce85e1072a0c7232fc88d08520e741d382330cbe196442448f180362e62329c5dd03660e742f083950026194c18c431d8ca60c72446c5d70bc20ed40378445045e10a40dc81b3074e0e5412580a9042e249c44688f0924f37a44688d6091e335c447888d11a9a383c9dc92a526fd23c66bb8d3f1ace09049f993b8911b085c4464849842e3784424888d837206dc61648499a9237841d183a704123804a558e809087048c26780de902f4a7493e8c92899b133426983ac902b210c38148138bfe18ba3e8c53527891a36300868c821b14dc086468d8d1a4d223b0cd4f0d1b33f40ed45938ec2164c26087648d0314c429b84a48b9b3e5c7ce844b1f291726188830d20dd0ffe3008680871714ac2cc83ac870f0db408581a086fb16cc3c382690ce64c7a0fcc10b034503ee04c90ad2a1a47fa04cc0992426158485740998aba156c85b4097883e15f442888af0ac901ae4aa80fb00d606b40d881ab169626044bf80970132002a04dc3d907fd025e0d6806b0356025c0d88b4b007e2ef407d897f26ce26042e685c907160e1c2df802917822054446837d0daa07e4346809a83f325fc4c0808307fe21c440b81f90482116c04d46d387b2116a1bec1ab035a01ac07d81b1169625fc4c0837d0137026c5e6437d902a223448b806b035a06ac5e0809703622d2c01f8bbd01f64d9c04185cd0b920e2c1c3837d0b7e00a436988f10e062f5c3e88871102e07e4120877908b62f6c377868c8fa30ffc3e883d90de22f42369c8130da607e41ff87d104820f643bc8bd10de62f6a40ac1ab035a01ac014809701f64d9c2e685c9070e4cac4358927179a21243e88bdb0daa1bbc40a4927835a06ac4bf898103622d2c04dc09b00152126435932b00d606b40d58bc1012e03ec9b380830b9a17241c3837d0b7e00a433f87d10daa1de448c888f08b60f645e886f1102b1c0c5eb47d187fe1a361ec8bd102060b121eec5cd07160df42df86730d1a52e43bb40fb812e03ec1edc36d028b03fc0d340fb835a01ac0d5809703622d2c01f8bbd01964d9c07d8029028a06b40d58bbd0b9a17241c5838703f2205442483dd07fd03ee07d809700d617342e4838b070e06b40d881ab0052258c01f80cd0196249c9b38bbd07b607e440a88491d160ffa1edc1ad0356051668381e1178103ee04b806b035a06c40d5895b12c6249c020936707da256c4ab81ad035601ac04b81b112c6249c5e68bd10206032c1ed81ab035a26044bf93430362258c0d782a71a0e2f044de8d591aae016407d87d10fc2051410588d5177d26f622a89b9847e38324abc097124e255a4b1cb4b19fe2d624adc4db1136025c03581ad035625549b38bcd07b2255e6b7806b035606b44ab897f13020a9c9a18db11c3a051c7284957847e37e24aac097124f0b941b68926812f06b40d7806b129625340d58ba1012e0db40d4d3430349025e0d681af00d606c459e81ab1742025c4a5894d001501ae035836d03520b94493c0ff057d06a60d781b1035202fc02f8921123e002a0d4c06b035244a40328071019606bc68383bb0ac7158c0058955041625622b1c9570416256a1ddc96112c6002a0d4c06b06da06bc0d481b11b56011c5a093511686082c5a2814d034901ae0b6806a8533) (ReplayFast.packedGroup 6 0x248c2f885f50a821d04253838f0b4604ec45887ed265624fc5198b331616147c4a3871d16721dfc36a8b6b092e2c6463d8a9105a61c0a4a3c1bb219e087c83e493f83761c6c867907d043e28943548a3092472ab455586a9154122860dd8bdf01be0bac15283390f5e0e3c2d188a091b704ec86b830d21392286003854102be17c42fa8741094e037c0dd907311b622844c289b1131e1c6c10f92509143001c09a813b0c96068c08080ff1141236e85d90c50ab6435a450caad15562a845518a75092e0b4c46d4883843e4332401c15b06ce057a3d7c59d0b4616845eb475f808a4ce22d1c7af0b4616742d0875f03bd1ebe5ef81bb26060bac5e545a397be220c2a085a30ba206ec3d7843d17c91ebe49188a1068217ac44186a7072609d413988030f5e18b2401c94719f61fc448684570e2a1c6c18d89328f5f2f7c1a085f511062284491827504d609cc49f8255072606b42cf84290a82129c3538217000e1ebc67d87ef0fe21ecc48684570e2a1c6c18d8aa902be11f461280bc8f5f17ac5ef93bb0bea150425386a7051217442bc8b0b165a1e3423e87af1632200c1f483d30a11200e52a8b2d03762bdc94180890cee3e2c7dd8011100524fe0d685f50a82129c35385790fa62c2c596894714aa1e3423e87af163224fc4d5c5eb0c5924fe59685d107a63294284808907d22bda491c5d1087a167c45089ab13621e245ef899f03760d042fa85eb0d920bb406f88830a82129c35385d10af2001c5f28075072609ac1398923130e260c0d8847d0f5e268c1e982c10a1a263408081dd02b63042450c1bb04ee19645f248839142220c2cf8591134d220e2fa8bdf0bd61b2435385790be205ec0ef899f132e18e433186211106264a450c5f517be17ac36486a70af217c40b1893f16522c2c2c88add03be18e43318621158a220e28e83b7118212e44508882927f058c1a0800703761f4c67d86390fde1fc45f287b3121a077c1c9827504d609dc22b8591127e2934590871524be0c6c041808502be06944ef47af8b4a125c28a87af10a530462fa8b850be20c649c18ea497bf304426a8bde9823166c2cb863903bd2f7e0dd80d90b1e2f7c2cd85990b2e17c400385eb182219ac1a09303260a0e4416582ed05c201ec60e8c51186e25cc4bc8cfb0fe2243417f87150e360c6c1dd4c51964a2ccc67d87f1121a0bfc38a871b06362aaa61bc1ad0ba615e42fa80070be21e2c2938c3715ba2ca45098c510e2a1d0418c812f02b630a46168af698a32ca400381bb0636057c55690731d4a0ca40fa8c3a986f15e4003833719f630ec3f687f10fb6243408c82ff01ce1c5418d815f0346309454580eb13bd309638a81bb0e3641cc75281f513f130762e98579000e269c4d88997129626b44c68789035e149c60e8c2512121d4c195898f063204bc0ad8c29133630b604f84629853169c2358096984b149c2e8932b0fb6046407380ef1346143436a8702983b1c5438d831b131d30462cd859703bf001c0dd807b03be01fa5efc5f510552f6e2e984cc97af001c03f4bd19162059c50e812f179b0d9c9a34bc784ba398a5e0c2690175004e2638012977f4b2c1d64067823e019c0234bbd832e04225d8c15b067a0c6a2b4c3cb0a061e5c5a48b83259615a41d64baf823e04225d3cedb1e5e3bac7998c8d1e192e8623f8b9988220f425c9c3d108fe2d925c1c4a5296212a25bfc69f098a004a5bbd265042506ce1d981b291ab0ec40dd83ff040623545b947918bfe0f4421d879096e7103c0254b71813e2dbe242846296db185c8544b6ba1920c3484c45638ac60eec3da8aaa8ac72dac2b1820b0f6a28c25b5c9590f6a294a5b4ca7f1502002a5b3c057089a3442009c0130949175e2f383cb0a06175a009c01318390a66009829896cb004c5b844cd802613321c5c01307152d060098da28fd7004c3f549c9802634da4abc01317251d8600987608d1b004c346443d802610f247cc0131b9d233e0098b768997004c2654859802637aa113c013044d21260098e468f77004c6874799802633f201dc01300751e5e00988588f23004c3dd478f80261e6232fc0130f21194e009878e8c67004c31945e38026178a320c01326d1177e00985de875b004c1d6432180260c822f0ccb909624b7a2ebc013259612945c887ea87e3003c32041398ab604e21cbc7a910ce0f9a1cac50128ed0c763d4887d1392109a0dcc44d26ed03f614493ca81034b8c07e40138102212400941b58a024fea009c1b50372004c99983f0836f149c67141b38d4a4c02040c5d70bc202040dc81b50ca6197c999831d12ae0e5c46784450366004400783051a8906ce1cb80810ca60e5402f81b3036e06d406f84ab00a210a49f441b3968206ca1cbc5e10bae0204329839500c2255c32f88cf11f2111418e8635072d194e3cb85410ca51e5e0dc81b50f2e35b45b38b651b5d1e5e02f879696cf020421481b3030238ec68d830b1c312d96009933296b30bdca264b4b876617725a2c60326212d0600b801d1a7d2cf62b08d32810306e40da8013010127260478cf69387090c67b49bda99221ca4b1c4472571256e2558c0692ab0c2c62848f9800e2f7a467c00917bd224631a83af25cd06ce0d9879700c235fc6c681b9036a004c0408429036e037c2558bff1b1e21242f085d7088a0c744ab8009000e)))) (q (q (ReplayFast.packedGroup 6 0xda42e1402f8a1a0374017850d01ca165c37fc2ef000e01fc03d8273007e4ce232bc33b061111de16c88bb0d561c12183c43d0cc500be286802f0b32039211ec3490376195c13b823283e711d4347402f8a1a001c017893f0b2e163c183847714e2262c4fa8337035a07c40f986ff047a251c184423d8a1a29c43c485790bea17c438a87390ea60da44879393047a092c51b46ff8a1a262c1c9839b0612170e18c812f16a911de183893f0b1e165c2f8802f0af217ac2e181f103e606fc37f866b1466261450f8331035a11dc1b487ed07360c2418c8715025e321a23bca2b146617d42f88a350e721c5c18f91c3025e0a4423b47ed8662174c1b48699049628bc50b8475048231da37fc5790bea001c2f8833b061201ec38a873904ea0da41908319025e056c4508291051a22c40b387d30fda4cac67986d50e161bfc59948b18af226c43a98909265633cc36a870b0dfe26b2450c579114226c43c483310ea64e2c1258987048208f47139340914306b419781670fe24b4c48682ff04962954120823d1c564d022e1c5f50be2284c4c1833117ae0cec18487150e721d4c1b4890d06321fc409781668613001c64a4307927e163c017850d0bea001c2f8874102be0c1c4fa8a13130627e4505813b0e36428414885c2860f001c2cb807f03e607c42c7850d0af20c24538898b14b60cdc4588303060d0c262c781f103e62284184883503c228ea184c0070b1e057c2f885f50e8215e4192830705220c2c18684d521ad0c1e003815f0be217d43a0830706121e2445889a70e361d4c71a940a91631e240d68c9726810c264d88b29035a04ec4588dad25f50c1e1838309214122861a6800702be17c42fa87410a1a228453889b1155a2ca4197813b120a37441868dac9143001c0af850d0af21e24463898b131e269c198871b0ea6243c9c98e350616373241ac26b04951ebe20783008b87284c3e98982805f1434072802f0f5e22842e147af8f5e20d25aac50d14e20cdc2bc8715190d251e19d807e805f143401780e51143163c3d784d5098645cc8b4855d134e1f4c59447af8a1a1ebc89d829101ca130c255916f16aa45923d7c50d0bd617c4450866b042e1ebc072850d0ba615e42c79137099a130c899913918c6157444b89a7165229a4930832f19f2340c63f47af842e1eba017c835005d24fe28680e491431434441c59701c920d62868007106a422489d8e230f5e165c35c48358a1a174c2e885eb000e17c421e807f0cc6085c11882770f5e41fc71180dd099a163c899913702b6057c02e836705ee084c19092610242049c80d94691de91ebe2868579052229c44c5833719f21fc448682ff061a39fc41a8212805f17442f580070be21ebc21e807f042e08c40178beb0cc500be28685d3000e037407284d5099a12ac2c7914f211a45a40ad815f002201741b382f704260c84410812710c21e94781802f07851ebe286917b09aa03922e1ca1308ee260a2d1c23f03ea27c2286c17b000e220c2c885f10b8614349c183390f5e17d439c83690632056c5ef871919e51436003817b11061644512815f127e17d45c287af17be17ac2e186c90ba215e42d189b116162ab459483330276059c5b588a10fd2154424b871d0fea2c6459c86ed0a1a1dfc14b80e7069a06444f545a38b46001c0bd88830b2228940af893f0bea2e142e881bb131e269c38d88a1087a41cc185821f23852286003817b11061644512815f127e174421e89468b472f44003817b11061644512815f127e17d45c285c30d4e168c2e981bb0fa618e431e88a1154a087c83948a1800e1c6c59088a100f12f4649f83350b861a9c2bc8d0c9753001c61c493f910616440bd85c30d4e1ebc2d18a33175224fa512c00714492ea62d187af146605ec4c283371106164451585f50b861a9c2bc80070be21c549c1873908ae0ce41b4890d06321fc45e8815a927f001c49f8a1d144b0ce464a493f9456261438d8457121a1fc445848db87b20ff2450c27d0d31220e2d180071751170e0bd85c28b8b1aa42e245c383761ebc2d18bdf0bea001c2f880df05d60a9419c85c311b61d022e1cbdf0bd64eec49f81ad114206ec5ef80df05d60a9419c8323071e1ebc2d185d10af217d40038a25170a1644594815f14562c0c5528789087a01e467c87f30b86277c0998b6b128e3a8c44184b10e8e428a2e1c5d30ba215e40d181a5013e047c080889b15da2c4420e85c315792f2e338838c944b168c5eb493f9142168c00389a711b7164403f48a18b46001c5d6800703762f7c06f82eb054a0ce42a0815f0be217d43d7874107360e3c2d188a1127e236c5128b0b154204ec38d894691b7174417587130be206ec15283390bea1ebc2a0874117be129c2d188db14662ab409d8b6b128e125c38e8b190dda2ce246dc5d105d61c4c2f881bb054a0ce42fa87af0a821d045ef84a7071e168c00388db143a2f2c09a864b0346040407f8e9a979706ec4a387171d462ac444186ed0e8e2a8c24b90c091b717d42a084a70276236c38d8b6b212212c485583a7133f186407d493f800e15040af85f10bea1d0425380df037626144d8899f131e1c6c4a3814112fe068c08f81010412268c4c1849722ee448c0fa8f3c9143001c0dd8bdf01be0bac15283390a82057c3d788a1127e26b44d886a9133d24fe5ef87af0672) (q (ReplayFast.packedGroup 6 0x31e414782e714b231dc1d08391091e34fe125892f14c2001c51b80ad03ba02247584c79808e123c026437b92b200cc496402d85e60bc463b83a10722092c1738c7906f61c3c00381bb0e161e0c69f83f3091e10240568d49123e32e44a4892d005a34a42e6867f050201548c0861f21c935260198969192e256269fc5eb000e18b41f68491192602b44b48959123e325e04485cc98f3257c63c8033091e24c21bdcc1d03ba00e40198a3d091e24b2147cc770e1e06ec1c8837b0e161e0c64b81dd07420e44147824b14ad34de5468ca51261325e173828f15290dee77a8f0305223b9a147c7870e1e06ec63b82e705e60b2c1d08391049634fc1bd8a4514fe25a41ab825903ba06bc77a8f03051e213a1bdc78718ee1c3c01782e705e60e6433f867312b228e4528835b09221884348892d147a1d9c2928a5506620dea63bc70f005e06ec17882ed05ce0bcc1d0839113ea325c3858c77140634dc424824b0f0627c450a867f1a7f3bbc69f8f1098ef31dc17885eb1a8e343a63bcc9705da0bc44fa870f05ce0bcc2978539009a31da6a3c4811a8b120c3164d3f85223d12681c929008e280c4a989f7000e041c4db80ab01d6021c7564c7792a606ec0858c771d8a3b241488ed2992f1c2c17882f312a634cc6818a0305ce27dc2f583a10722092c3c189f1142a19fc69f862d13f6124464b4d3f93e2280c003848f081224a405680891a523e741588ff09a6f254c4fb81bb0722042c5038c771a1a1b943c18a149a671c446874d2ba062139481a4d0f805e0eb2686d03b202e0a448344d03890a120467ec92919f700d44fd4cd185660abc7824cb99566123c49b4c9f806e259264eca8b14d20a045524c97806a24a264aca0313f60f645034c93806600e449a4c8782663fea63fc9f1037e285a63cc9f7007229da63bc9f701de281a62ecc5d150e03ac4ed4c5d81da03bc4e24c519326268c1ec899a986f0e84616c3910495309680f902b09ca408a60ec95303ba2562608ca1b00e226325efc3030b6e0c2c1868bdb83224ebc3ba4bd18f1a099c9cb4bc78b6216dc58e4b858a2614dc29e8a83151e1ab635682d90e012df60878b5582122b561b194a69467139c92348a191424152515c619234d287e30c92109427001c18f83651761282e1578a38930b4ebc3bc48ed8bea23b24a3c409075924fe2fa84bd09492426172836f058123b6299852d0949231e08494a9021d22c630c9054914318648154885a056220e30990668fe300d40198a5d0c4e27d2074c23f048203a23f7c01111da072a335c47f00f9195e242807a8b93001c55281350c95170e2f584871a55168609480de8b3f17ac29d82ef19d9143608581bb16122bfc4b68a8301de379a261c27326710e1e57983d9158505c61c381a4805f001c44185970b3600bc0b8807e85272ac433f8a3a805f220c261802e82e317c400388830b3616642cb858f02e2174c2bc85f509a60cec18486390e2a1ce403d8369063204bc0ad8293185a14344cd89b1132e107c2d3833118b9143614988830b32165c0b88579065e059c3f787f1110a243417f8add15ee107c23584348527220c2cd85990b1e05c42bc8b29134e0cc4643402f8be2001c441859b0b32163c01785f502be1d041498aa502fb06ec2e141718b4200bc28685f50be206ec2cf85c90b2a29a4253817102fa536483945c98a1a167c07245c38b9206ec87c830b20f9167e017850d0bea001c2f881bb0b1e166c2cf8a5b118e057c3a0830b061a41f22cfc50d0b36262c2cb858f0bd617c42cf86390b8619aa2cfc59b0b2e001c03f84d3800e06ec19d88b0852717d400385f10376057c3a09072805f14342fa85eb000e17c40dd802f0c720a4c269859f043e2864441858f0b2e166c5348a5f00f609d4119833b14b6057c3a0830b061a42fc848843121560f4425f8405133d167e01786390b3a2282269c50d0b3e220c484802f0c722284149828d052215e42fa80070be206ec255858f0b3601fc03d827504660cec3a084d30862195c56e8d0d132d134e26a80070b36163c0af82930522134c8fd8647214d2426017863905260a442e980070376220c2c7859b00fe01ec13a82330676057c26a8909099a4782484c01122d23aac85d48838a1a2df22d0c50d0b410a4e2868883052616862cc85a101c9220e017850d043e2864484859f8b3e220a484c1bb0c72143452f88a114e218ec536827704660d1c19d88c70b1e0392463ca5b131629c42fa80070be229a40af874102761c6c85046478ac2191a450c0070376168403f807b06922282323c31115490a4e2868b7d0c8e0a4a32bc05d043e10c44828add15aa217438d944e8c8f1c542c7859b0b2e001c01785d309aa133426186470e8e2b7459488c72356087c2af8a33212e195c0af48c78862156c8c84647a32e46bc8db84310ab62b52149c2930c8e13548d7464797b6163c255802f0bea17c426a9197239a087c4634293852a0a4c32349058022519a323c02f043e163c2cd85970be212ac2e985790bea13342618647237646ac8c888c78e82017400882f7042622ee70d94668c8f191c6a848b180f6228613a82328c8f191c89987ed8c264652323c05d043e00442188cc528ce191c4cb885d0f1a06b40b392610fe2084c5e382108e0b20843f28148805f05ec01745c38bea17c419d83090e72) (ReplayFast.packedGroup 6 0x2b4c58d8b0115762c7c0d585b7132915e687c8b43068220fc13b869d0eae180c36482ed06420d3431086910cb21c3438c83b3076218d431c86a70e2a1d0439d945b1c8214246798d9b0af21654563898113ba2b4c58d8b0115d606ac2da89958f1236b24c0cac70a2e26844c081ab132926863e98aaf152627b419481331aad20fe3ab86350c06198c34e86c90e1a10f215cc83f06ae0ae24cac9a1136626944ca899d0f1216143a685ad08da329a639c009016202ac1378d4c968f14bc2854b43968a18d430187570cca122434e86c90e321c349ac92be967f3dac7c88f5301ea3e4a466c8cd168e2cfc0478b428973161425c8c730e994d2e276934aa6d311b417f5367875a00bc2fc53598b220eb29a5d20d0c26455a9a0c26308f21a3a015c02b0a4e335e66b8118a58f1c64963854887d714041f54df18f52219c43e8df10ee149762ae925ca67f53cca28531f86162d761488b5d251934863778d2084431ca4110531d9a660fba98cc6a309514c561ea83d109021332989c7cd28d6105c1ff8b75040601d406c804ea617409c30888d5203d4b9e98592e720494c2e008900b001e3b1c1ff801120164c2c80d82a320520a6c1448217044a3a4c16e902d1ff2194c68c85410ada4084811931188621782985c0112016003c5ba8ec6a5cf003c00892e71d8d4c161d892fba03e184481352eb85460392973d51120154b8e02f80bf1cf54b7613692dca5bf4dc40ed52dd86d6092a962c16d26654b0602a8e2c9a2f1d5c68b52a9823e0122604c0ab181202b25bfc60916fd4a9600693d2a53f245c45484f2a53317442b7529787b2021c7e652838762027c2304ac7932a1f4c5634921806e00e4490526b8d7e166426c52658f0e4d62360c3450d81491e3c38daca3f729cc53089c1105a28da681cc7f037e26ec51a8a21105b0d744164cfd822233f46814dad88e6160c6d651e18f0e4c72359c8b50d6544ae88084b122550eae3c3835507563822327c59d0c9e1d92360c2ed0d820a928edc3610ee944a62ec850aa23712241d650f98d3a180c9da45e58e0e17942a4862f04f60822256c69d0c6a12b2866c6a30ad143262ff8012a183129c85dc4bf075935ee2188d7b084942ae240848f0155132e99d85490912132a853c4ff0759428e5a483ac9703029c5c04e378bfe38da83ec6a500250f9e1fb800f00360f9c21384db0a820f0c25584a29e7b047c0834f2f8bce12925c9c29127a11d8630683670ec10b261648b9307d93bae01783ef259631541d64edb8f5252d2769c1bb29393b1600182af28e132a62ae927d253a32a243dd28110f62f3a751c36306da056274acd4d06e20562749c0031d230c34a264e8ba65a034c743c48b0ccd3a0602f94349a17015c6854e7f82fe136c0874df187ce125c21348478a0212a42acc4a52596163c6f883ac86270c941408559108e0c4a73ec25f065a0e32077c2d101de046273cc13502cd39ce1b2879892af0ce44ab4e638e564cc266fc47f075903de35780f719bd37262ff88b98f6251ac6e48e4f0a56165c5d083ac90bf12c40088c1905220f0c682885f107222e41418e518dbe1ad2724c7070d364f0c2cc86ca9c8f14d4a9c4e4388821f3271dc38f07360922709c0551c2538de9fd873f080a2e4a42bc4bd10ad38d6136934b041138ae17082c1071e0a92714c02d05761be270dc8070745386620c804897c72f8c0714e0f82b635c40af4e0d80c205b468c8e5d1ae2056a4adc4a50a82256a700c39b07420a92412c3f703ea20926fdd1090522483a6fbc0c300f537ae96586409bd30dd40d14d8d8b5e36326afc5af1abd379e3fa81909bc309ec17183209bb71e241a9946285730b3c0ee82b89b0711ec6c146d388da1b4a416c5b7011e19fc9d942478ef220b41234dd985de0822147c131011e0d74147446f88de4baa22dc46f0cee04c4962845a9baf1dd49fe870282d3114c02b8168990339bc6408e429ba7179c2534dd18bfe4a6474982f127ea4fea6e7c52d075937361b1879893230ecc1d7899101c90e2672192cd1781046e3e387b30fb622ac1c4811a9b8717a4316862904da36c617883209b5f1a7c26484a485ff06b42c68ca705fd36b628e83b72649104e20993129b571c241d64da3861a476a6d0c39b071e1e043ae86989b371c341d64d9586a6064a6c7c5030945363636c87749b131afc3894d83810a096c05d4d8181d60b4408d46ad8a3e1ab26bbc1ab08e2021c6bb4d7f892e1694a084d778b6a32622ddc2f30a7a4b921fec5bb10d60ff26b8c367034d35be07f81a29adb165c6b3c4870759358629e82f30e25357e37287748da716b43694d598dda4fd26abc5b101e639da5e0c47d1781353e23d82d7267d23a64748f989a9b0ce41b283209a934a2c94d88fd050a126c35787229a8f17949fb4d458dca292a69fc29114cd34ce29c8c9f89020eb2388cd45075900b6016802f0bd60bc43888d470759324e6498c9f123d33468c08291227931de63b94451da932765228af10cea2bea63ccaed193a34a263bccd1056a3c5260eca7f03ba291252ecc1d12bd00b60168d328fe3092c05642e7864a0cc4556428f99020652016cc7705da0bcc147802d12ba1fc401c892f091e2972147c2f10bd6352414784910c590a3e17982ed05e231e414782e714b231dc1d083911a7d352617982ed05e2))) (q (q (ReplayFast.packedGroup 6 0x340c6b18e7c88b70b5457d8a57011e0d740dd879f0c420a347c5437d86c60c8412a81bb1b9a378451a879f065a35e431e8f8a82cb001c0588363057e039c190889b0376277c4ed89ef13a627042d289bf02ca34a41af867f136e37346f082791376278c492832d036202241be828b1f150f760038299015609320b2c9d313de11a412a8007037602c44df835f0cfe1dd448c87b311ae0594492808901763e2c1d5c1f51f39059613e8a4324b2278a0aec1bb266203dc36085f50df61b5400387150e6205941a68393057a0dac058815d0c96276c4f789d3138226fc2d787750cfe246446b83dd136e09641d589b91ae90f76311813113c505760168bc707ba4ce401486270c461e7c22d91db122e246448d886b11ae1ff42698a4515662bc423c815c89a7134c5258a3d0a2e11b404d44d389a604c4554445b978e2c7457d8a5715922cbc047845a87bb2f1c0d581bb0d820f7458e8ab115f629cc50a8a57064a0b5412c808f105a38249c9838d0fea21c43e58d95032a04cc07689b512fa16ec06b8029161e02d44a4804100e62b2446d8ae0905b35a43098d7887bb06ac0dd878723b6246c48887fd07ba099c047867f09a63e2c7ce8faf14b627e414681f10c7b0a2c9cb4267946e27c444f826704be294411e8a1689a7023c33f8d9506163eba1eeca9d14c2280c52282591c11059607b873103764cc4360802d0bea1bec36a8715057e039c0b283dd03562f1c269863d0f0e0d848ed891b12221ff40ca8083049a24848fd834b0642095444f882d153a3824501489f947638244f8463d956229cc4da8a1506a60c941a582d50c4208f45a085c08c432bec0d58b2f17a21fd40ca8083011e093452b44d387ba03dc998802d0e2a134c55889b506960c84139826d0b8328d42dcc20b14ad134e5e385f50df600b415f80e70daa00bc1b091db1232246c46b87fd032a020c9a8892106960c846f0825504f21e7c38387670c721a244a1808715e10f760dd933101ee1b0401686d5000e1c5432589db13de25fc4e989c106aa16bc1a58775064224441ee89b704e609b44dd820b137d0f7612a878706aa38240d883dd124a09f44f141658bea1bec998802d057e042407380f70e6206ec36086d5000e1c540b181ad09a605943c3889f0b5e16e4310864b06aa1dd448885c101c9188636a871506c2476c099891b153a1ff441681951476020c12645c181b2189c31089c1136e278c1338e088b731c5436a80e7113e16bc269889b000e2abc325832906aa1dd448a92d3175e059c2c58587139e4d144eb416581ee05944f744f38b8239da0b2c731156204cc1a985f50df64cc401682bf01ce2c742d881910fee4b4c3988ab106520592269c4d3163a27bc5588afb159216c41a9813307b2145c0c884f311521fe2269c5b9113e134c54c863d1395227e4ed8aa30c7b04cc55744d3800e145c269864b13a60d541ec929f0ee9134e28b8aaf23b604cc48b8a9d11520f6427940f7a66200b42fa86fb0daa00bc2f887150e761ce41b182bf01ce042429e84d319be03dc2de86330b72227c31e8ac5163227ac57b851707b24a7c8ed489f92fe268c2dc8c511326476c28b929e8b7b054c5b145b98b7216f231ec0f7005e17c42fa873926621bec016873b06c60afc084853d09a6337c36a87150b1a18cc31e85bd8b7a16bc2d98a93157118f699885f10bea1cec39c86fb06c600b415f81090a7a134c0178cdf0c66163419b81ad01ee1e1c07386d50e2a0f1c557836123b6245448d938b0ffa1d4c0ca812f063212bc1cd80830c7217ac0dd8d072856227c316882d010a082401f8936878f276c4e98ac7139503de01785f10bea1ce499886fb005a1cec1b182bf021214f42698cdf01ce1b5458e89ef16722bec2d881ab0f122b2c18c84af07360c8c19c833d146a29cc4da858d158e2b24243875f0cbe285416a81bf0c7a03dc58783c726fa136231ec63d0c422cba563c51707b211b45634acb8f1200bc66f8afb02a618cc1d689b5159211a42c6851707b22b1ea4c87b6955f2f1c1b08bda8f3f32743cf867f0cee2cba549cae913a62bec28b865494fb0c6453cc33d00fd290e0598485091e32e44e58ac9105a28f22eac1bb17a9134e2fa937d0be24cc401685f50e761ce437d836309a60afc08480070baa035c03f45d5a66217d437d802d0be21cec1b1873909a6001c52185d500fd290e0dd839b1c020c640a980e4947f147428b8afe89a712bc0a988cf09a517262c4858b136104ee2e4813b0266277a500c78d0f162caa41fc7770bb616bc4ed404f8d3a180c3ab86c9107e013c31a86030d3a1c34348936693fb0dcc1b2873a93db2cfc7cc49d986ce055c0d249d183ba19dc7ce445b87b2116a4d0c3630581266e1ba80b0933316b49b449959d623c0422a8ef8930305fc26d8c5d01e6257a490c9b5130e20b44cd45798b6e4ec43b944b98b6e36b2027c69d0eae43e430186c905da2d0c1d983b1068218e435387150e321c3441f865904ee188c31083210af20da41b3895706ca013c2848980809f12e426d810f009d12e64ec89ed13a2273428e83b70971013e0278a3f13fa2b2c53c86e503ba03cc815404f8b6206ac0278b0d1676491c56f404f8a2e16c40d587d3132a290c4cc8a0114fa0354038892103ba03cc0278ec6932b1e24239858910a24e2c3a6498193ba) (ReplayFast.packedGroup 6 0x1ff40dd82af21d203c41ac81ab0bd649fc73781c3002200348a88f05184e0f5499d84150c65070e02a87a119ee4a2c121823903860a1222dc0f306162a8a1aac3ef0a7618f20f8c5f5023217c43a1802f0bee001c35d933c83830fbc205863c823303bc5e380f70bea17c438a811903821cec0f88a95150e476c48b891b123a244499587fd14ea2f7c4c080d914b20c941b0878703560c2c737808306aa0b2c177934d272608e4133435581b2296429b80070376362406b8a8f02b2146416c907b05221c020f8c5f10bea07043a185410e76046425580ef01ee1c5416280e7118e04241728537058236241a6838f072607c41aa830b156228ec120823f0af10d563a281bb21d20c2c98f91870eae45f4119821f143907c65e381ab03762abc0c88b1d14ae2ac459b87f90fea1e2c28c932b115213c424d889d10720a0c19282d9272e1c0411b829121d1070607b8b7d05ee04640778bc7035603dc38a82c5152a2a1c3c3836123b6246c48e87fd031e260406c8a59038239bc10681f0865f035c0ad420d80aa138a0f8c083037643a4847828b051a0c5c9c982550472092451c41c1823203dc16280ef150e260406c8a590a6e06ec0e090e90522461c26484d722ea03d48a841c181de060407b82c5150e260454a8361178e06ac38a80590c264bbc11a82370381070e145828d23c10706162800703760a1c72d883324c207044fb82ef25ca084c01f81c301523e320e0c00703760b540e091e11f1a0cbc1968c110151063e5e382c5152a476c48d87fd06c240ac5578195025e020c11f81f1147104660778bc7035603dc0dd82a706b2043c1068b1d01e640ac6ce90170552063c1aa812f09a628d410c845b043a34349cb838d14e61fd466a8119047e065222dc1bb202e087c10c8d9d0e2a1a9c22d8b39066a502c3a744d3a056001c257839107260d9452b81dd047e28547b28ca12671116e0dd9017067e1d5c18c90630726087c9f3435585ee2c742558bc7200e0644a3b87f70ff241749c5932b06aa1a9c26986bf08b62cda269c5f50be21c5439c8b3902a6115c4da43558376405c2fa85f120d234349508b5d0a82302a0c7c00715620a04185818f14e508362558bc70bea17c40dd871523b6245448b92d326560d548159017155e08341548bdf0e762a8c3a2931f20d21afc555845b8a321c021aac4ab037603ac07982af12de43a406c8a6705220a348c384c909ae035ca179151134603d4619858b02cd083617b8bc723b6246c3fe89170fb624743c38359035606ec8159017155e0654154812f00b2020c11f801f023207c451b8d0d051a4e4c26b8219208e506410641f186ca38ec18c41198672036418c83651496230c4ac40ef81ee1c544ed89ef06aa0b144e2835b1abe245c3ed8119129e146c077411981ee27bc08c89d706aa188441689db0e2a0b144e2835b1abe247437287870a6e03644e081f1055e116c31e915e83e30b144e282cd037636648159017051a4e4c11b821903e226fc4dd89b705de39ca22dc9db058a271437281bb055e139c87484d30522132422d482d85ee276c38a82c5138a0d6c6af891b0dca1e1c2d78e31207631744a785370c7a469c27384df09a651dca1b865f213e46c42a0873108d2346c5c789ea8c43276c38a89ef01ee0d5416289c506b6357c48e86e50232275c3c385f5000e17c40dd873b0c96188462e894f01b2270419282cd050238c48a090f72726095410c81f1137626dc11e8dd9007e278c13489248c7b00bc5df4621800e192c16289c520760a0418589c1031f063c80343558232275c4f7878713b616bc07b85f5000e17c438a80e7118e043c08489bf054e0b9429b835f13421cec3a1864b1b1215044f386d90a32363448b891d265622a42788355228209048e343558376126c44e883905060b6419287011bde0a449c9823721d104664f789db01ee17d42f884ab094a0d5408c874313be125c2698b550589134e4ed810f138a1b948dc8479a2ea0abc82e435593de276c07b85f50be21c5439d89eb06aa00b44d0810f138a0d6c3728d5f122a245c9c587db08f21a9c35785d5138111e64d089c513d6145425585f50bd6116c368845712fe0354077894e86ab27ac25589db0bea17ac36489e70d521b641aa845b15aa043a22dd1cb230e0b1483482af13890d56084894f058a3174834411993b614544f780f7000e1c54398864b06aa116c4f386d91b1a245448b92d326561f6c35689c108f204244a782c518ba0b7c08c447981aa25fc194858719f1116e4f780070e62192c4ed80f7037600b423c86e508b6271223cc1bb0d82270400387310c9617d425584a513b603dc23c810f138a0a0481d91b918ba139c4a791a70f6216ea23cc0070e62192c0dd802d01ee116e16282c1118e04241c78393137e35843ab8233041626ea0b2c0d7021103de07b9331005a17d437d802f02ca0dac15f81090a7a34cc1d68483005a17ac3168baf04da4ce21eec515147e2ae21bec5870b06265a0b2c0f7000e0df49988165015200bc2428daa86fb03dc998802f2639059623380f682bb0fbc23340f783764cc407b86c1005a17d437d86d5005e001c2f88715113605743a1833f06c60c6415f812f01ce042429e83ad07ba02c40b291fb03562f1c5578afb14ae34a41ae808f03221fd43fe837d142a0b5422d823d146a)) (q (ReplayFast.packedGroup 6 0x1cac58c82678d9634ba11cc02d162e03c455180ef0bea17ac17282eb150e1be4533828101ee1cac58c86cb0d5640e408cd13f056a472a07bcaa313b6001c58881610282427c7fd82b520fd03c6077872d163203c408c826718ba25bc11c802d05d603da11cc0f101de1cb458c811904ce31744b786a70e6a17d4254802f0baa299c35786ab15fe2c5c29a84d90b761f3409ac43b0759046607889db01de0da439a8b11026a16ac3968b190afe1c5411c8b17005a0afc5438c5d06b225bc15b8a6706620b3408c42b7800e0ce406a84a0847303c44ed80ef06d21cd458881350b561cb458c857f0e2a0adc5438c5d06b20b4c4b7849902320cc419b8a6701aa268a08cc78903561d44481890f0fea4e4c0c98255010608e408c44998f1206ac17582ef14ce281c19887511206243c3fa93930326096412f80831496060c51342b78e5a2c643c4836903560b140c382bf05c61b544ab824b05960b945038a67149625bc198835d04b233941c04267858a061c377895701ef2c5c3558a6681e3276c07783690e6a2c4409a872d163203dc1338a870d4e03c415b4135825e04d418c833d13450ade1ac85ab0afe1c540c887f70ff24e2c45788410ea21d342b2837f29260ada133c0ef13b603dc54380f10e5a2c6439a8369000e40e41338a670baa0ce40168319162e056c35480db15fd099e81c901b0e5a2c6401782890d562c5c3e88deb0c3240c207bc73516221cb458c857f06d206ac2fa85eb0e2a0b140c382bf0dde255c12582cb162e299c3658a4b0d560cc41ae84df205103c61ac82a70e6a2c443968b190afe0da40d581bb0e2a03c407b82a904ce1264533833109be0a44271c6132029137e3c4875120ca243c12093931496095412544998baa00b41758b17005625ba133c5ab163215fc17b86a704ce299c19c8319025e064414287f710664e2c45792610ea2159419a841580ba084a133c6a716321e240d585f50bd60a2419886cb0ea200b4481890f0fea4e4c0ca8255046e020c08cc3211c76292a07bc5f520561be401687070376402c81485d51a7d03c62fa873509521cb458c82f703760ac4805902301e240a4148928d14ce20dc2ea929d005a12643548b1681e317d439a84a9204606ec805872d05ee00bc2f580f105121b4436585351bd65422078c285106e20cc94e926109324ca4255804f204903be07b80f104ce03bc58e82c50dc62a1a077c0ef04ce2c741b08119178e03dc2fa85f10e2a039c463810f0212292c17289a10e762a8c185820b0322289c3fe823d12362c5433a877686ab2ac436c8aaa84cf046407880f704ce0d54370841489a713a49a54415858a11e422b802d0bea2a5415882b309a629cc2ea86c3094a1052269c1bb20160a448148daf082b07c4612435581e203dc13382c508f2115c08c85f50be206ec39d86c106aa2a54558828114e50d5637080f084cf046407880ef178e03dc2fa85f103761c5407388c7021e042417289a105821cec1a6838f072610543ab823306aa134c26f86c104ce296a26fc4d303560a241338a3b143a095c19684df0bb6478448d82d50ffa27e471c9339007e24ca26fca3b052619d454e94291551099e3c381ab061606443fd87f50ffa1ecc48d877709be099c50b93390ebe00fc0148a3d125a098423d80bc89bf082c33f8675144250a451744d38b822ac21aac35509a61b642dc8ab089a72aac1058a52882b03dc087810905ca0b041c9834d1342231c073811901e203bc5e381ab037635847158415175e082426f87870db22aac5298a110616134a26fc1ab1562295c59b8a1506161e2c269c2591bce382220aca730db229ba08cc0f10c2a04621aaca350db228c208cc11901e203bc07b8355058a105423c81f108ad11e636c86df1529115e59b86e5151d105616285f520620aac2748981152a467c36c84a5151e036483c8d6086ab046407880f70bea17c40dd88c7021e042417289a105821cec1c7839306aa43bc22b8a570db2294c6b08757234208cc10f8a16823303c407b8119082a231c0848a4b06aa115e89a82412345105658e82c5150e1b6c15581f1162d0aae81882b5226907c61f785390c79070e35386bf0d86035c58c8a6713460b341988bb708ad063e091810882331854078c0ef178e03dc38a80f122820464087903b18ba063c07982ab12de2c748ed89172656070c31e8a2a8387144c29e8703162d063e07880f70232043c81d80ef150e26040c7909f28ee46e42738355234d063e07b80ef01e20464087903b031e2f1c38a8a9523b6245c9958a87130217d409781811f66070c4c6813515161cc41aa8a91234e163427384df0caa46e423486810cbd070e003833d01aa0c6452c839106ca2e1465092e4831f2a1c4c085f514ea0d548d384e7237251dc252909f0266035c4c6411981ee03c4162810906aa469c30c914081e303bc07b811903e203c45be82f70bea12945e38715058a063c54a8a871302476c48d87fd038639bc20a84e706aa08348af4415841a45d20e1cbc70e2a0b1454a91db122a4b4c5438a830bea12940e1943922e9070e02c82f7092e0a1c54588370e621f9454881490b0a22ca078c5f50232129407780f70bd60a9c0878479110a03cc15780f101ea45441ea8429275a45aa078c0ef178e1c5407b811903e20bdc153810f110a03cc58e91db1236) (ReplayFast.packedGroup 6 0x4cac486837913ce31f44e0437983220de41a989230ea10bfe2c2858915a10aae01780070ae2035c0ac416581de1cd4395810f06de042417282c10dde039c137827b01a2125465882ab05fe05944bf89b1035616c44d6878b08d213c445287b70b12170c4cb42ff8a32035c4d642ab81ce4b2c23482ab06520bfc2d8813306a606443fc88a909e613c217fc1ad08d2279c4f5878b0a321634a0885ad13a611fc241848508ce273c4f18925010618ec65242ab835a271c5558aad0b621e2c28c858d282109be07786d504de043c484810884df1b5413d92cb08d2034407785f5058a116c24a9477286e1294395873504de127427684eb09c2035c17f82ab212a271453a813313190bfe0dd8715056627145488a750f12263409982ff0a9e42b2137c6d50dce09ba26fc5eb0be211fc241866284df0b1400389c514ea09bc53f8d27090a28e449880a9010a2e2a137c9c506a6137c5c5808f04dd137e4e285b1000e020c855819514ee1fe428b83d9115213ba22dc6d504f64b2c2e280d084df021c51c893106e609bc124427b81a217d422d810f04f6137c1f78d0f0a7a1a0437c84e90c2e14322e2c61709d114362fa853d0df21a041f784e9110a17ac29b933b0bea1a040dd80230c32444490891d9234e0044157920714ee2a0c02e83b7092e4a22274cc2509d2457c273917489d313a4276915689bf09ec1d4c02f070f14ec1d6427b81de00bc13d83ef081637aa13dc45b0af2034424e810f04f60ea413d85ab09be03bc22d857901a2127408785c50a1a0e1c80f45c58b56137c22d80d1093a043c818838788be0e1a286c2b11a4e294c120906687531b7c450427b88b6257c2d58a8f05be034428d89c50b62137c53b85eb0c5e18a413d81ef01de15e424e810f0376143453f8d2714721e0c232835d0722020c104819500520ea43fc450d85be06ec1ec846d2062403c3da8291100a003432844df8b5603bc22d857901a21274087802f0e2a137c310872b0e6a0eb428985330826106c286895f151e2a0c5488a7505be0cac2c285c48a1b17d42f586c9184a18f463b86550cbe2c242868b0b0dbe07d435590550c9a411a32fc63d10b612c415890468cab40e415890688c43034422d849d0af2043c26f8c25110a34ac1588a8b08be188231ed05d056240d2310cc25005e06ec53f83ad0a66104c20d8a8301c6125c144901320ae41348208ecf083e004441245c184823d822dcc0070b7116ae01785ab075916e6125824d04de02aa2d5c02d0376162e29a870d17c515e601785538bea36ac37c44dfa86e23b432f449d930231744a7445b805e116c01682e305c20b941d685eb263618ba22dc0ef06de00bc2f582bf0582042437783ad0a76063e09280f78b3e18ba068c02f01a203dc0c783ac81ef03bc068810f06de042417282c10dde03dc24c845b267112662f5862f091a2eea22dc00704f209cc11cc5c300f907c630c8eb68387070c0f88f90838708fc97b4119800e126207bcbaf01a103c60e1824a81a3276c077802f0bea001c0788aa3047203dc3bd82bf150e1be408c80eb12de14f42dd8deb075a0344157828108b6299c06a815904cf422c308908281a3001c133913d01a2092c52582431f22126606380a881a344f400380d1038602a452582431f21099e4ed80eb12de001c133824b1496077411f8241140e326c7d74267800e03440e18a4b015208fc0f8c2411f5d070e0688007049a09b4855804a823308e407780f70ef60afc54389db01e22a8c1a981bb0232403480d90370482292c125883504da09bc1388a27140e24f458a821f043a0b3c337411981e22a8c18580f1154606ec2fa80f7047203bc3bd82bf0df22a1c1408a670d822c6419587890be21d040f889db06a606ac003871502320aa40e18159134640142c682411496092c12a8bca838706ac0dd8343054a0c8406d86a704aa2bfc2c28dda823315047fc901f204e51dc8119021093a0174225942281ef03c455180ef000e1c541628a8702322c5c07b872b0386099c18586bb0649099e38a80f102322c5c07780f70e56070c81d86172035070e5518b1906560b1454389db0bea17ac075896f1ac21a9c13381c315fe1b442c280d50ea2268c48681330ce1099e4ed82c5150e03ac4b78aa3000e0abc159828108b6423c53380d502b103de1628a871546276c0038b1102c203dc26f849882330b14543823901e22a8c4ed80ef000e099c08c872b1622058407b84df828250ca08cc6fd058a2a1c55185f50bd62c6426f8a670d960a04355811889bf2c644ed82c5150e03ac4b786fd154617d42f5800701b2128457f86c902b2268c354813328664272133c6fd047203c455189db01de001c24c872b09be099c2508159190e268a133cb190dfa17d42f5826714cd137e1628a871546276c003828114ce12840ac89a302660c92250c5f50bd606ec1a1883d054912661628a871546276c0038b1102c203dc0a083259ff20ac4803423993b603c45518353035617ac1c883a1059600b458b823912de0c9453382e105d2317450384a109320c9c1958a27163208f431544a184b2092c52544998a4e1e2c6334325847225bc0168b170f160e841c889db01e22a8c1a9832509320b1417186d5140e092c52582590aa51266144823912de00b458b80f1154603bc2fa85eb150e317437c828101ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c409b4589805a0dd41a583210bd6359413f44118bb200bc2f586bf24d61d9c5d084110872124a2a5c26f012e0cdc2fa86f9005a0dd41a58321005e152c11485858e0e1d9a2a5c0c9000e17d437c85d900fa10f438392f8866f17d404b83750be20cdc0b281f90a962d8c3a0454b805e17dc2a3c0d7267905962fa85f1029e059219bc3130bd6001c19b81ef0a8e359403d454783de17ac279c4870c5913be13989aa866f001c19b848f090e01ea19bc007066e13b623f865689d7380497643378bea09bc37c802d06261b5404b83370916030c132810b01ce0d745078a0713fe280c4fd89830f1a16b42e481ad158d0d760dd8279007e082219bc097000e0dd41ae80ad04ca042c08f8336817b02f4134825b14a10d76125824d106a3a0219bc5f504de1be40168313012e0dd400380ad1a620cdc19089ab04e64b1219bc02d0bd60e6c99c862c8627001c04b849109060dd41378271015a34c434b826505fe0c840b7848900f50bfe2fa8e2884e309c4125427b815a0992137ccf3012d05960a6874081e329ec56c8a9b01e2297a079ca7f15e22a7453080f18f1a03be1a7831281a307d41c4409ba34e139c8dc40978bd603bc068827b259609bc04b816501360b14450849d0b7600a408c84190c5a00fc69382ab01e5026e0b2802d012e09ec96580d101de1dec37780f105fe0cdc04d835d09c309b4125435d8556119a04dc5b90556026c4e98a4515e21e3412e835d126e021422dc5c11ea50d7653f8a4506ae06ac0dd80b304f232e410483210a2e00a401f832312d236041688e74813716e4155846903760d741fd848f04f208241908029007e0c8c22d808f147228f44ac8517013619b46c0445b938a26fc4f1894f06ae097433b81af05a24b421fdc3fb137e0224492435d9eb23d842258f5a866f09ec965809702ca03bc3bd86ef01e20bfc19b835d172d0fee047808712590d7604b816504f64b2c07786ef01e21dec17f85eb1ac90cde2f585bb1aca001c4d590ab090209341ae83fb08b60cdc019837b126e19dc4a143379d8e3b2c19b8ecc88b729744668f5287f706ec813901503ea3b421aec24d136e24a45078a0313e219dc0438f6085ff120c248848d0b7204642dd862305fe324c7638ecb1d9a3b4419bc44b18390bfe67e89528233124469a40f181de0594377877b012e09ec96580d1093a16ec01480f102320bfc022803f0c4603ce07989bf139624944f1846713a619dc1ec80891f9103ce0798a39151a29dc49880851b061f0c445833708ce29fa19bc6770da50bfe08c802908d20cdc15b82ff01e628e4546835d009629dc242851714fe026c1fd813086bb123c240893114fe021433b838885ff27144df81dd1356123c2408925192e274a15bc491091a012a0b2c09704f603bc2fa8165056e0bfc04b826f04f64b2c2ec80d1058a127424c82ef25ca00a4022803f06ba03cc53b8931078e120c94b8a7e878f17ac314435d86ba17ac4e289e713960b4c31484690906274c1bcc3d9104d0ade04b827b056e03ba19bc9f701e626da15bc2ab06e60ada17fc09704de09ec96588a1012e09ec07785f502cb1dec0b242b78bea1e0c12581870df10aae00380a9090a02c20b2c6f9057e0b8c24c409784de09ec965846901a203bc2fa85f10e2a039c087810906de0b9416086ef02ca12a404b874105560adc3c482ff13be2c9453481ab0b62146463e82d90d5623cc3ee88bd134e161406b8b0285ff11a400385a50afe0bfc19b85190a2a0d741bc90ab091e1fa412689450fea38e45294337835615fc2d287890b9e214c6bf87f326560de463e8a6501ae262c19b8e7886f315fc5848a6f0662035c73c89ac85ff279c4e08519066231f435588ea812f0dbc2f587150e5a34942e180070b72025c248828f847a01f204bc45b000e058423482ff091e025c28c8b2513ce2aac5298af315b62cac0a0841f0cee42e204bca01000e058414780070162025c4e789d313c624944df841f06a719dc0448fd485ff280400380b108b605841ae828f012e273c4e589d313c626fc2be841f0cee39c456340978356025c54e8acd02820d4c2be9284812f06ac17f8a3b1482050404b435d8a32145c56142ff83560d740478c99171a152c2a38fd0851f277c5768b21051e2932155c5d908d217d42f585f10e822ca459982b70b4a1e2c28c86cb055611fc24485b906f10aae4f581ab005e17ac56e857d1afe2c2c26c93150b722bdc3ea8a5482cb03bc087836f02120b9416086ef01ce09bc13d80d1005e001c38a872b0e6a059415583c705fe058c23bc1590ae10f1e27085d908d218cc23f8489091616e422d8a0106f211dc4eb89250b0a06c41e34477835613b423b8b0709d62bc2276cab7147a2acc49a858506ba35da23bc1ab08ee292452284eb8b0a2b1a23bc1ab06ba0a3c57289370b0a021464c437993d62bdc596828f14a90bfe270810f02120b9423482ff13d62c2c4d88b3315ba06ac2d8858309421e2c4298a7126561ab217fc4e1021e042417282ff06f216c422d89e712fe273c24184a113c6270431d847686f3043c08482e501ce11a40178379025e15c21c1c4810c510de62fa85eb0d92001c0dd837909424c0c03f437985fe0de40d5838313ce275c4e08c7d0d5223aa270c5190a2a2c2222dc5b10b5a274a1bcc78905fe173c42988bd0f72) (q (ReplayFast.packedGroup 6 0x55c04b854706260a3c0cd85211d0217d42f8865306421d7439d4521812e151c1898157051e051401783ad17ae11147408ba9267214822a3c5f5012e055c0cd828f0a1b065c15f85c481370abc04d4157828a00bc1d6809702ae099428680ff0bed14fe267804e8a1b1c540a2828f02ae025c13280e706ea042c16086d50dde14342a38585005e0eb42a584cf0a7d152e04b815704ca042c147837505821bbc0738715028a1b5428685470b0a0934353802f075a17d42f58533009e1b24a47872d0a95161601783ad0a26001c0dd8e01054a4c0c34c83231b420d0c5f186390a662fa4014858512de25dc4b4894b12ca17044bc4585822e00ac3ec8b33135a4e2c2c687528a8f055c147809706ea099408582c10dde051401783ad0bd606ec2a3858517c5151e04b815704ca042c147837505821bbc0a285f50bd6151c3648e630e5a34622a3c37505821bbc01783ad0bd61612286c157051e025c1ba826502160b043778145005e0eb42fa85eb199e051401783ad2636025c0ab826502160a3c1ba82c10dde00bc06e816502de0c843b38693078d055e0a2802f075a055c0d6c7092661055e0ab80970626051401783ad051e17d42f881bb19c217dc0d38d71069a0e3c1b8873b035a037c28686c7054914362a38096835b144c29d85370a1a2ae457f89a3163a2ba452581ad0b0e11b42d9867f24c917de2f582ff8216315429e818e82af025c1898145005e0eb414785f50be21b5417f81570e76338401783ad037609bc36087d085ff1b54003815f1c1e2684085853d04dd0a3e0a2802f05fe0e1c17f82ef051d16fe649892919f6254a17fc02d0bd60bfc04b839103f20b8c31782ff012e0e440fc82e10bed0bfe2df8145005e0bfc29983ac85ff188417085f5005a1be41c8809705fe037a310c5bf0bef0514017931b075916fe01685eb0b7e18ba2e4c7570d95171637c87828b831e2c4cc45bf812e0ba42a382e30bea00b437c83910f051616299862885ff1e0c189428f805a09fe2f5862e828b09fc2448491000e0a3c13f84910906051417f80968ac7001c03e44e185de1262257c1bb0cf10bfe2fa85f10e760d9c257427f828a025c2f581bb05fe00b413f848f09c21b04316835d04f2082406381710a8f0c4c06e44e1828a025c13f85f50be21cec39c80c313b112be2fa80070be21cec39c815713b2528c05683538736092a13fc097028a0bfc01685d90bea17ac2f881bb04fe13841a984af0cca1b043ab87130df60db415f80ff01b912be2fa85f10cc21cec39c836702ae12ba270c27f090e051417f802d0bd6001c1a9807908ae11e631685f50be21e64139873b06920c8222bc1bb071e36da1a9c48708fe051404b802f0bee17d400385f106260d4c05681a502e20d9c2a3874286a7025c2f581d30c5909fe04b814505fe00b42ec85f504fe1bec38984110bd6001c0dd807d00f60d1c1898233072609cc13581a50c5a1204056427f85fe00b404b85eb06da0afc07f827f06a612040248439898618b2208c5eb0be2541a1a9c097028a0db413f8835000e02b40d2807b062717d42f8814f029a1d0a13fc2ff005a025c1b682bf028a00bc2fb85f50bd6001c2f88667062609fc056819704960e6c97a873b0e861d9c35f933c84ff0c4c249809706da06940a282ff049a00b415f80ff0bea17c40dd862704fe0c84329873b0d820d2c06e4313a596119c04b82ff005a0db415f80ff090201242f585f10cce0b040a2802f0bea06ec0cb937d0c5a08241cd8b7885ff051404b85f50dea0bfc208826f06a60c4c22b84390f3d115e24083c68707029c12643138bd610e41c183128873074c5dd4313800e02b4189441186da529a189d2cb1fe2487c8c1823f148a113491b426f84de115c58b42ff8bd60cdc2fa81450dea025c5dd91dd021638640dd81d305fe069c1c88393041109be23c8b1d0db62a1a0e9c37109c1051604b826f0626074c37781451a6210445dd402b85be00aa208c5eb25ba0cdc17fc5eb000e0e0c056414584de074c3778313012e0dd40a28197057e0b8c5dd41458822025c0b2834b062609bc0e986ef06ea099417f8321028a09cc5dd41458822025c0b2834b06ea09bc13282ff03a605140a6814f28ee1bbc18985d9005e17ac2f881bb0ac6199c93c843909b22f8a2b1c24d005e1d9c353854b81ce001c2b14411882209bc0e986ef000e170c03d441184de074c377831306a717ac19bc48f0c51074e13785d90bea17ac0dd86f9066e1cac36084a903a60d4c247848b07a249ac0724353866e1cac0e985f5095206ec13786f90d820c4c208834906a51046003807886a7104407241d3866e1cac2fa84a9037609bc37c86c10e5a00b4189809706ea4b2c38a834b064209542a5824d1a62119c0978c7907ba1e340e98275082203cc69480770b0a16240d880f11852107c1a98a4b0a2a29222c4c931050224ca2c2ca67125e297c5328515036230a20e9c26f066e17d437c834b005e074c31c858483a71c5418983370e5a06ec2fa826f0df21b04016809706ea0d2c19082550e564b2c2a584671a6204bc254824d18f2162413c84110c4e0f7423481d281e724dc0d880f287bb119c5788a8d155229b41408d2883a71e3434788d311ae22b40e985c114c9074e2bd83dd0b8a06c42df81d31279171607985a71155170649d8aa11506) (ReplayFast.packedGroup 6 0x2dc09b80c500560324298802f1092176429581bb0d32081c0278be2826f00ac064852d0a6214bc2958119820a038a064c0b7005e0eb424784910192031c1c040f3a99618a2078c0070642194c2a5815e816f02dc015802f01e614c41d6810101e217ac00386290932120c1f681d30a1602b40ab40b7805600bc0798531075a11a408080f1012e17d400385f1037616ec014811902ca06b436082c90342068c65a8083181201ac1c783710e8611fc28787950e0e1d9c31c8d37096e02dc4a18589129224b421a86751c4e04da05bc0b7194a1f145608b0715b2220446044b7925e329453642c9837600ac079810101e214c40b281ad0d8216ec025802d005e17d42f585f10626039435f82050ca61d0c2b6850b059213620d6c76f035905961ba816504731bb428741ad8bea17c46f48cb50e7503ce01585f50be206ec0798239035a1b045e68546847303c4024810501e5059601783ad00d633cc28381a6820b17ac5fc8cf081e7038c27780f3062605941a580f1005600bc1c581050ece08e40168d58847317ac3488628820b00ac0b2838b01e21afc00382390bd608f431440f3805617d42f884b701c604141ba80f2820b00ac0b284ef0696038c29584b701e200bc2fa85f1034615943b38795049e1d0c08284d88acb00ac0b280e3071603c40d2806b0a5617ac003875709921afc284827f03a6500c056416589de05940714547851e1cea25bc367096d059601581650bea17c43ca87390e820dd425b44ef81e20124015802f0bd6001c0dd807b00f2117413b8659091208cc1d683990a5e130c317445d89de117221cc02d0871117602483818bd606ec1e3802d11190de624182f5875a14bc3174229805600bc2f585f10eae013c5a286650a56446a0a2c2af056231c2082c50519e503c6082802b028a04042f88007005e14b41d684870bea01ec03e834701e20c4ca5180e301e71e543a140f1800e00ac017852d075a121c03e845d045212342f885eb0cc618e403d834706f204140a2810108d2178c04b871506ea1cb4395832105ea03c40d281d3015903c61ba81010b0a04bc0cb81830f06141c63c83dd086a03c4079841f070110d612e826912590e0607880f30afa169c1c0843488bb001c015802f0a5a0eb4243807d00f60d1c2f181bb08ae08cc2a3816d03490e062b288ad10fd0de60a28007005e00ac2f1852d075a121c24681bb00f601f41a382ff08ae08cc2a381a529960c4a17fc02d005600bc2fa85f10822233c9fa8d5906ce06642828cca851f0dd4a6541ad83761b04016802b0ede06b46ac4105805600bc29683ad090e12342f185eb000e17c40dd828f05fe10443338e0126060e4408281a485ff0a3c015802f0a5a0eb424385e3000e06ec03e845717ca151c0d2428f805600bc29683ad090e001c68a4145805600bc29683ad090e178c0a28393034e151c2b141ad83761b0c360816501bd041608280ac82af17d42f881a104ca35c49ec4145805600bc29683ad0bc617d400385f1020a02b40d082651ae21d0c2b68409225104161b8824a812f00ac0178007020a33fc1b68187012e178c29683ad091e1fc204bc02b020a0b141b682bf05c61bc413f406b88ba0fb2015c145005e0eb449f8097051e051401783ad0af20bfc36a80e702ae144c2fa81ad06ea34c42e086f91ade01ac1bc8533099e15ec0158381158515ee0ab8097035a0dd42fa828f028a00bc1d6857905fe170437c8d6f096e17c42b88740896f0c64250c33d067203721c0c1bb07022f2406e43818696036c1908a6f04aa03046a7894486f3025c1ba81570bea0a3c0a2802f075a15e417f85c10df235bc36a80e70a2617ac0dd8be30d4e1b243958381164a2c242bd8b170b4a125c1bc438185be335c1c0406b812e0dd40ab85f5051e051401783ad0af20bfc2e086f91ade1b5407385130bd606ec4b7806b0a662f8c4b686a70d921cac4b985a5092e15ec1bcc4f1096e4c8c453406b86ea35bc4bb878b12de34c401783ad0a2617ac4b2827f0b8a0124035820506f22dc4314832105b225a46d0895d0b5a12844bc8ac70b1a252a1bcc9650052012404f896908da0de22e2c5eb19d917061ba853d0dde07e20d6c097051e051401783ad0af206b417fc5eb19c20bfa2c3c6c101c515e604b81571bd217d42f88cb50e86051401783ad127e15c2290ca7f147219fc54a450d832e11920abc0970a1a065c0a2815708ca14340a2802f214514360a2802f075a148429d850c8a4315e4286c50d028a00bc1d6828f0bea17c40dd80dd01be14d42678521054a17541c78345173d15e62868145005e0eb429b85a10a7a17ac07b4521851e17d4998877b057e1be2286c0970626055c0a2802f075a14341328b490a4114360a2802f075a15e429c809706260dd414785f50a1916160d885848af3025c189815707de14840cb809706ea0a3c15f81450af116160d7891e826f1e343448ca511ae24bc09b89328a4305142324157828a0a3c04b81570336065c15f85210af315e43c1454b86960592290c145005e0eb429085350a7a025c18980de8a8f001c13a826b015914862fa809702ae066c1478197057e1be444d9477028a00bc1d685130e2a151c13785210a96161441a879f243e28cc83345858bea17c411e82770ca61cea2a5c26f162e2a1c58e8ae905a60d6c2d98dd68a43))) (q (ReplayFast.packedGroup 6 0x19dc54e43478bea1e7c37b8f771f5e3e742168ff0867b001c04b80b1005617d42f881bb0dfa00b46ac873b0f3e1d147bb8faf1f163fbc18583aa81e704dc04b802b005e17ac067834901e60cf40168d5906ee18b413c8320867b00bc0158097019e0d241e340f3805e00ac09b8097019e0d242fa85eb0be20e3c19e834501e61cea19ec399005e00ac09b8097019e0d242fa85f1078e356439d87430f2a0d2c0724137800e02f40158137068e0cf43cf836914f90cf6003807f005e001c19e8319072201f42ea849107bb22241d643d7800e02c452289d312d203ac22d4347826e00ac01781bb068e0eb4295853109420c641c88be2868f12243cf83692996170a09bc347026e0fb40038097016200ac0178b4f019e122c1d6852b0a6201cc06f4381a1ca18648864367946e298404789c0868f04dc04b80bd00560d1c1c087310bd617c401787670cce1d1418c83910baa0e4c00383ed07a202c414782f700fa3a2c248838b0bea17ac0dd84a701c60d7408f862f0dfa0d9c1fd83aba51a0a44359882e8703001c09b85f1068e0c641c885d506d20e4c05e802b005e17d439c879501c601f429883ad092203341c04347817a001c53c4137817a0d1c19e813717ad0d1e015852d06320e441c985d5075635b4015852d000e02f4017834700f90eae0038097016202f4071813700fa123c4894165855e083205ec02b005e02f40b283498a5a0d1e24783ac85eb0ac415990268593271453f808f1471059605e8165019a01c4015802f075a14ac2d0428f9a52070c522416582ca0a3c261828b072209c2147c0bd02ca0934061802b005e17ac17a4165817a059405e8097005600bc15583ad0a5614c414741578a62055a147c07101bd05962f5932d02c90a2e2f582c9098504661f681f3023208f41fb82411f2508f61208f9482332b0433b8ab2817b00ac05e852b0a5e14c42968049023107ce1208eb0817b025c00381bb075607cc05e8235048602a4068c2411ef902f60f9802b051e08f42f5802f01a2178c31481bb069218b413982330eae09440168d59098600a431c83ad08fe11a436084470bea17c405e8e73049a1d0c04188f90a8212dc69b828b0c32437c1ee90d8851706ec88383dd21dd07ce1d5802b051e08f42f5802f01a2178c31481bb069218b413982330eae09440168d59119e0d342618049005218e400383ad08fe01ec23486c10dfa07bc3c88745042e025c1eb8347082202f4739824d010612dc69b828b05020a342c4866f155102f6528892d148210d40f992cd017910460038235048602a41fec2411f3d0f5e017802b075a11fc2f180970bea001c2f884110e860d94054846701ae0f5c0e189bf14a224b452b8a3d148229242db878d0a3a0ff2208c02f088e025c2a0873106ee08d412688f9082218648ce843980ba249a208d133226e49bc02e8b9d084d0eae015828f047a17ac01780d10bc618a40dd83490c5a09cc119875704a200b46ac8a970986012431c83ad119e1b0437e81ef0f22111c10b80970bea17c41d58083055623e425b8d37046a39cc3a185410822334421c8619234510e61488281256e48d2208c1bb222e43d41eec281256d0eae2238745012e00ac26d81bb049a0ddc398831708ce047c08983dd07560fee83b9101202a03d488f43dda13646b497491b487570d1c1b3d0d123e6491407a9064868f0a443a5935e81a30a3c1a4823d012e00bc00381bb0156093406783470f3e3e2c7ce8faf06ce115c11993a5074209cc1e982c11fe20ac44988a8d01a227da1b3c097000e02ac12680cf051e08f41a3879f1f5e06ec7c582170eae19847f7807b191605b47bb4347851e08f4015802f0bd60eb41a384930c52198422b94ca868f001c017802b051e0eb43968097015609340678349047a10642438367072237741a343678056130c5dd8d592996104422b4347881210641f981bb074200b411984990c724cd41ee8ca5125e32e42c48d288627176c3b989e70db62712147c02f000e06ec1d6828f09122fac03d8347060f1a44119428f805e0eb401585eb051e115c18381370b8600b4a658478860f0a3c22b802b000e06ec03d8347046609cc17f94cb17750bfe2fa85f10e7216f439d428f8bd617c41834137805614b409b41ad89f60eb20b2c439078d04de0178d6681e31a441d640cf87f6274c49b8085148903164e38933010a28ea05bc3ab1d7d025e06280f113b202dc015802f0bea001c2f881bb02ca0eb4247848b0922025c03f814f034234c43ca81010e76161c1e34097816e00bc0b283ad0916123c24880c5012e06840d2845705fe0f1a04bc0b7026e00ac0178165075a123c1f680cf01e2025c2fa856d0a1614240cc81ad0e560d2437b802d064106b60158165016e00bc1d6848f092217ac3b7828f0c510596078802b0a5614c40b2814f01bd059601580c501e200bc0d084f90ae104de05b80c516dd03c60628165016e0dd4015930f026e00bc0d6932d04fa212410380f0835b05940628265016e0dd4015802f0bd633cca6584ff066e0eb20b2c5f1026e00bc2fa874302ca0eb405b8491091e17ac0d68653059300b431441ad8bd6124424782790c59059609b8313018a00ac2f885f50e860d9c98781578a56037a09bc0c50bea17c40d28d3106ce1d0a064c84905d2038a062c02b019214b42f5852f0c52) (q (ReplayFast.packedGroup 6 0x25c09b8235005e0eb415580d1017a0504128825d08d224dc05c87cb11ba2acc10f934084a30fb411a82ab137628840478677169a17320a0c097026e00bc1d680f3017a08a400383590282124403e4141846a0aac00389e3145e0944578808f01a2514c0a04359846a0aaca398489090e122c5788a2f07da033c1a3c14101a10946242807c826f02f409b8a1701e6025c01783ad04520aac128848f091612442428a4114a229141f6863f05ff0bfc1a3921508a648021a3c455089a48ba17fc1bb02823e22128c2ab142e06ec2b19473090e291406783ed02823e2c7c2844b1f0505060a0821f1f8d050610f8b871fcd04de0798097005600bc2fa85eb000e17c4126826d04c2092c4fe8757075a42ac03580c7009202aca018822820b0c2c67b4103835606bc4a740f3820603cc17181050056094401785eb1b9e18ba082c10301e60b8c01582510931040e01580f31bc6041412880bd005e04dc1c9839b030e0b0408184ff075a05043b382ff01b905062f585f10d2a170c333413781e602f4015802f0bea17ac2f881bb026e0c841b1873b0e861d9c0a0834706860d641f6847f0906199a1acc7bb091a199a1a3c5d9017a00ac00381bb093e2f8c5e18cd28687176489482bd0a1105061d6838b02810cf62db8194826f03cc0158097005e17d400385f1071e0afc1608505026e0cfc1a584770e8504de079838f058200ac15f802f0a0a17d42f887390e760c542b84105805617d42f881bb1c020b847158957054a1bcc1a2873a81e702f4015802f000e06ec07985e3026e01f424283ad0a5614c408280e317c63804174934e820b00bc01580f30bc602f4003813700fa12141d685310eda14bc08280f3017a001c09b807d005600bc24283dc81430284126433786f200bc2f189aa84c306ec1368c2d0411082e11f90e483c326ec042892a83170eb427d845e826f00ac079802f0bc606ec23f83ad0a5614c45f18bf901c503ce05e8097005600bc2fa85eb000e17c40dd80f3049a16e4055838f07220d941b989fd0e861d9c09b83ad139205062988be2826f124474340f3817a025c079812f026e05040f08a17137e291451c892d06b216d423882610316064a0f0c141026e03cc0978007012e02c405e80d10626078418a820b095e29844e08a19125e16d412b8471064f444c0c5c18b0ff5082e00380b101a20c4c083833d14fe29642ea82e90cfa011c05b89f683c3001c05880d1062605640f0820b064e041c19e420b94b6082c50c4327868612ba0a0c13701e6001c04b80b1017a00ac017814102b20d241f6828f064e00bc1a481bb147228ec1408a3706862fe41524327805e0d241f681e103ce2d5a166c2411f75078650d820b14e905060038097016203cc09b812f062a0504165802d064e0b3425782e9020e0cdc19e89f714fe19f40f08f9c867b001c05881c308b60f5c157867d1f390cde00380970162041c19e80bd142e26fc5228a39066e294c4ac85b50f160874341433d83763df47bf80d114163d42193c007012e02c409b81bb117e0504016813701e6001c04b80b1017a0c4c50b89bf148a28e419b8a5318fe0cb42da878b05de1a0c4ac431383860a4418942cd800e025c05880bd146e29844e08a59143229bc06881ab06b216d412b878b22261fd410e9396828304dc079812f000e025c05880bd0baa194c13c827d02820b3418980d1052229b45308a5913a227d2068c1bb01a23e2a189c3fd1fdd0b3650b89bf148a28e451b89f114a206ac1ac85b5059a0cb45e887f5032505060dd8f7f038631fc51b4137812e03cc003813705ee1aea09bc0970592033c0798007016202f409b89bf148a28ec1ac8327066e0c4c0a082cb059a17541b34337817a285c12a825f04c6194c4f88a51040e4cb2193c097148a033c015802f08aa114c1a483ed2a1d0c4e50b833302da261a0a0c097137e16d40d5802b005e1c548f08a57255e1cb439a86ed069229545268a53147a1e242bf846d0a46212a09bc0970592033c07980bd005600bc1218357026e05044e989bb04ae0c4c4db81dd22ce11348ad834907d90c4e05e80971376033c38a82790ca60b2c01682ef05d2279c4a783670f1606bc293832d272e2e6c488932b062627bc957872d0daa31f44f541418486025c16480cf01e6001c05880bd0bd6023c5108141064e194c0168bbb040e0cdc06943278486033c0dd82791c02280c1b381dd037e43920a0c0970bd64cb413e8653005a081c3178a0300820774083896901d6409a09bc141138d03ce0038097016200ac01785eb037603cc09b80cf09224cb41a483ad0a5614bc298862f040e2f8a0a0c08f153904de0798137000e025c058802b005e0c9c0e18f6d137e28ec0a08a4d051e1e542b883ed091a1e3a193c137000e025c05880bd085a0cf41a38a17137e291451c85b506b206ac19381bb06163dac7b48d5d03260aa410c93fe868f0c2c1208f6a867b28ec33e8a9c81e704dc0038097016202f4079833d068e0eac1fd842d9eee3e741858a3b0823079c53a43ab800e025c05880bd0bd617c40dd8f7f1f5e070c7b683ab142e26fc0a0821f149a3eb4395866487f70eac1fd8a21041629121fdca0107f628bc1058a5087f719dc50b89bf14a628e41938263035616d41ac82d305020e343418a370ffa25640c980d50266261a1d5caa91476) (ReplayFast.packedGroup 6 0x14ac27e801116060b141db8a8b0c2e07ac8dc87ad213d070637e802b063e1c4455281c10d951cae0e1824d14990ad637e802b005e1cac2ba82b48e5b00ac39685770e561c4c30c87348e5700ac2bb831f212e1cac2a18aa48e6b1bbc015831f005e1c0c55286cb07da226c29689468e5b1bbc015831f0bea1c4425386fd056a1cb454e8aa50ac2107c84a8a9b052a0fb2396c5f50952129c295802b005e1b2c4a383ec8e271bbc015831f0c8e41fa15ac02b063e17d489b919d0e560f2c0899033058a46c415a8a748dfb1c44389872b0dde00ac18f86470df91cae3778311212d1c4e388802b063e2a9430c86ef226e158483f4711805600bc2ba4705805e17ac99d83d50a5a359a381c55b0ac24262380c6190d951bf630c907e8de71bbc015831f037641bc32390f08de30dac2dc46ef80563642358c171021119c635186b08cdb19c467b439780ae11341cb45e7885212ac21292db26dd15369fd873f09b6111c688440780ba0852201c3690f010f3630484c50a9a178c1e64401861e0a121f4c4810c810f3e26386ef079e101c20184c70a060f3c1ea840107d2179c86083ad0b2a19b2377c4c71e5e0f52373c24304823e5a370c4910159100e25d840317220f3236cc3ef0947128c24384030759128e2c885970945027604e94ae8d9f1dac99f43458ed60c3c99f41c5838a1d941a293ca8d971b2c185831123511b2e84a830d216d12fe25f8dd3097e4eea35ec4010d7a0f3235fc401079e1af623f94168d775164957943e8d6f2f7407246b38056392a0d9c02b0365170643e85c08d6314044ad81128d5f099407946ad8d46004a205d2cb08160fba17dc00d05f51aae30b90468d53185c7df466d81ca19b406f46959eea426489390868d27185c7f1443780aa10da347c61723711a26621868386220c348494677861a0592338c05500b23dd2337cfa5047e44ca336c2eb0d790e8e0fa83a28cd3359c1f6440b88160eb2333c32b18961c621efc3df0ccb1ea43b846619b0a4f1a123c67f048d0436295810c8cbf1a743ad86ca8caf09cc6d84167981a059a32ac1d703b2085c1448e928c9b43c4838911501ea404231fc861253a51f41a3463d823e037a31dc41b009918ce158830b041918864828431271d13be3518d8a87eb0a44277437f8d6a0d3c169c2d310290cc625983f507850b66310842b1c4a2144995938b06621c0c1bf82d90ea61ada198c6b50d620cc43a946218f121e2c35845f79be20edc3b845f1966236d42f8801f18d917c66368c69166236d402b8c6b188a00442f585e92686317c11f810518c1176e3ce87a910ee170643193cc8b7b04040d145a193e627c4005458d807e0bbc06985d925c91626175803a8b0f14b42854579872615e203cc0610d7500c603c807b042e00c22bfc061290515ee2298243256d15e613c8e7a8adb4b043e08053003a33722b2cf6b00b63e5a287c50f09f7008c27d450f8a1e3d4c00c8eac8a1f007c00e850e8a97008c00f8f5a8a8f14c43b645438a8646ec2b091aa8a8715742af91b28a4f090c221450f802a3b1a27dc01d002e3ac21a5c34b246513be10f8e930e91110e00e8442899747dc30791fc8973184c8f34103855e040a25bc6131e3512862148bfe893f017464144798c1a036414d812d26750b3623c82cd1f2511e611f8243229911de2189467078212ac1f992c688e3141c22bcbaf023e05c21e9c7070bfa0f4c317848d0839091e1af8246886b0e4c74a411b835e046a216d10f009d0456168811487fb133c36743d780aa3552189c31301a10a3e233828e864b0f5c19243fb801e23c21eec05b19510f5e07394328757016c9b1437980ba38b2036c60d00d90cf61b0833c86cf14d49354359a5320b521a8c5fd1c910d2602a9414868f00441e1432b8bfa4f0a17fc6a3108d0b562c88cde852b14cc6b6425d8e0e1a6c2fe86c9068a4f0a128c05d257101b61278441045e05ac16186251be601b2114c273283d01b60368c57031a36e431286688417004410f8807104249bc0e5821304220b5412c8291052a0d4442241e1802210c410f805d180e519c2a1885d10c6498445b880904260844324926f03960d4412c832b0ea20b54a05414189960f42081c2b322a103ce37d8b470ded02f6308908a8143028402440978206253c4b2896d177225f425c8966805700ac05e809701e608a429785eb0a5a176408cd52b0c5102e602c830b0e0a498a04bc0b9005600bc0f08141023202e407980bd012e00ac01785eb075a08a427985eb000e082c855862c841700bc1268a17148a2904528863f05fe0fb41a48562828302f401783ad092212242b14119805e0eb40038097046a082c0588141017202f42f58119091213ca08cc5eb000e01f4066848f09220fb41e88119169d082e05c802b005e07862f585e30e21050611f8137048603cc05e8097005e0eb41149179043e26ec0f0808f090a288209bc2430376082a05cc02f075a02f400380b9090a19aa05cc02f075a02f4015800701720d24243807c8173050404b8137046a00bc1d682ab01e602f411483ed04a202e417f863f068e08d4067808f0916273a05cc097017a03cc09b802f075a08a40a08251046a02e4067824309162b3431f823f22f102e604b80bd01e604dc01783ad045205041288235055602e42458acd0c7e3e6c1208fe68173)))) (q (q (ReplayFast.packedGroup 6 0xbc7448575094d03b6015831f01d228ec1b582f901da16e2074c013010600ac18f8007046a03a463d82f91562192c0c385130a6214bc1dd8aab05be044416280e7067a1e9c3fc411181d2004c11a800705f202c4155802f031503b6297802f0bc603b415f82e304fd03b6297802f0bc617ac27f94e90c5d03a611a801300560c7c01780e912c214c408881870b7a0eb41ba80ec830f00bc15583ac822300ac18f841081d300ac18f8a7506ae004c035802f0bea06ec08881af05a203a4083819d0f022ac43c38145075a03b42ba82b103ba2a944fc85a902fa141437b9073048208dc3bc891d27260c8c10e8657143905f6015817d0482495c2b090d282fb090491b414581ce01ac015831f005e144c27e84ff09f214ac297852d0ae61c145558a99154a1b6c0be8187028a42a48fe855f23d1061e85a92270abe48420a2c2d107ee05120bec11522a20fdc8af40e980560c7c53a806b005e001c07480eb055e0acc3258de915621bbc07683ad09ee19ec8c140ed80560c7c5588235005e15d45528ea9052619d454e8483155103a61ab806b0376079c7fc900b204e08ec07681bb201604440358291205203a437740ed85a206bc16e821d0c1e1982074c2890992038a043c007010e0eea062cc5d093a25ba009c24d0025021e55180ed0c95004e0098463018a004c24085eb08fe0f4424184850e2201ac015831f0bea119c04383cb02260b14074832514ea28e4340867e81f3184c0c340878dde031400984810bd611fc1e88483090a1c44015831f01d21a0c04340e98e2201ac015831f06162aa455280e9153503160628013090a120402484830bd606ec0d2839107262232062c01307b6170c015831f049a03e451d80c51ed609047bb40c5849a00ac18f80f90026031424282c881f317d4009802b0b860934164848108fe1a0c5c184db092a17ac1e886890cfe1c44088806b061a05f418186811ef654040088a4d137e290400f857d0ffe0abc07c4683805617ac1e886890cfe01ac5b5830d02fa1a047bd8011147a290400f861919820edc68286ca8d030c3411f8f7a8cff01ac01593168b8700ac18f806b0616004c3888aa5059212142418aa9090217ac23f83d11536170c074c9330056093451d80c5059a191c218856101d23e8a2e1c01307b706841ed81011dd6119a1dcc0d715410b2601783ad08c214c429d83ee8027004c035830b059200ac009806b061a3dec85f8453030d0b26015801300d60b241dc86ef061a170c7bd43b9805e00ac2ba82c915da004c03585f5094e12a41dc8f7b2122170e11f824d14890ee601580070e3a1c6c57d8af718f636e45b4828114c10b26009830b00d50596341867f0381023e015802f0bea15cc34083ac80271c44003802b063e0b243258a9d002600bc55283b90a6205941d6824d1476023c3be86ed0c8e107c2e18a9a8c8f1b9c7ea416580560c7c00382c90c9609340b243b9849a00ac18f85f509521bbc043ca3b0482021a164c1a100560c7c3888aa500260b246988ab1153a17d408080ff11362a8c37d8a7501f61b9437986470772492a379cf79089a42f2323c6470abe48b2164c5f503420404254401380560c7c00986f3049a0b2454e8a3b05261c445528ea9010f00ac18f823f010d1bce0158d31021231ec08342c9830e01ac015830b061a42fc8488f7b0482114c522418780d600ac185830d21a90596015831f153a28ec149808f010f3ddc7ea86471fe5004e015831f005e001c0b280870776004c2ba8aa4802700ac18f8a9d000e068432580131476023c2a08187059229d407586f30c8e3d6a164c02b063e2a7400381a10c9628ec04785f509520b1463d811305262e343238fd4830f2a7451d808f00563e8c1208ff280271504003802b063e0684325806b0bea17ac0dd8235030e29d407586f300b20b2480c902d1ece007c009810500224122379c06b20020c947a7844d02263ffa164c06b00560c7c2fa85eb0376016432390210a9640440828013002240fa043c16503421bcc37e82c9030e17d42a084a9094e14ac035802b005e0c2c18690bf1ef642441578a7f138a107c0438a7b1262122c1d642c98dfa15040d0806b00560c2c18690bf1ef64244157823f059229141628113089a1b2a37ec06b061601ac015830d20111bce0d086f317161c4457689df049a023c52646f3805600bc2ba86f2830f061c68346f382ca06840358aed12e6277c0758a8b058a061c0898d07149a023c1858b8c82cb0684377802b0aee01ac18f80070de62a9432581650dfa15842af90570cee3f4237ec6fd0aba3f940c0905e8dfb3f6c0c0905a82cb00ac18f8577154a1bbc03586fd201205947bd46fd8dfa3dd433b90028dfb156c80081651ee51bce377806b005617ac185830d02fa40247bd86e9002200343448ee511721c02377c02b0aee01ac18f8ea5154a0c2c98b4683963a0f6456440a18bd618bc0508260856b290452483b7147907065228a4b07b228f20d6c55f154901ae377802b063e17d439686fd056a1c440358b83035a191c84a41ad8bea129c295802b005e044c47c877d0386093452b8a4d0e3a28ea035c72d0e220ad437e86ef00560c7c0178703154a1b2c0e085e3035a01ac39541ad8dde0ad4381872d0e2200bc0e085e3157a1bf4015831f154a1b2c38986f30bd62d940d683ad0d06) (q (ReplayFast.packedGroup 6 0xb84047cce705810116299853b01c500f6015802f0bea03e42f1803d058a34cc673403d805e03e42f185f5007a34cc37c403d81f200bc2f1802b007a044429c877d04dd00f607c802f1a6600f4022802f01f2178c047811111da026c20d80ec822300bc64f80f8811f03e4240802f011e0eb420d80f8811f00f4547804501f2120401785e3002604bc015808f12be0eb429988ed150603b424e8297152a044453a811b15160d640a7837d131a0ca40b3411b8e3a125c92541118026053406f40ed837640ac80b81f51da9023e07c8481075100f607c8481005e0eb401780f90bc603b44fb8627022209bc4428a95008a2a3c29d808f12be12740d3809f014e24c451c825b0c4a2a3433a847d00790446240802b005e1904047877e81db011407c8481005e178c01580ed052e0eb4088888511da00bc04dc40b013613a2088c26f0dca189c50a40ed808a03e4240802f0bc600ac69983ad0a761274442826f0dbe1dfc508808f83760e441c9808e808b03e401785e3005617d40228b1d1a6603b2047c41b0411011601780f90bc61da40228d3304dd011601780f90bc6011450381110bea1da437d8481011e0e1c08d408f9622004c01580070376057c512830914ce0cec19f8a27163206fc38b9130808b044401780f90bc61da4047862704de046c29d8045284d046e58885f50ed21bec543802b02362a8c38e91cf23160abc835411b962216a42fa87690df62a1c1ad8013025e00ac0a680c51426276c8158191149609044c2408f8902004c015802f000e06ec0af8309011e0e6c104841b0759044601780f90bc61da42408d33075a09bc29d853301be17d43b486fb0026054c0a78aa3018a276c5ef903a81f300bc08d847f075a02ec08880f8823702ec07c801302da1bfa088c53d0252167a07cc27f017603e401785bb009612141d640f98bd604ea076c6f90ef902ee0dd80ed01f2044413c82090eda02ec0ae411181f203b402484c302174b1400940f981da0ba430d801281db17ac4d584830b5618ba063c5f50df6099406240bb805e17ac19b802f017614c41d6801302da11fc37f40bb805e02ec1d6848308fe1214024828b0ac502ee009852b17f500d651e8959006a24b2050c6111e01027617b8078811f00ac1c88399063501ae69183ac802701ac07c801280d7004c035830b0cfd021e00384830dc1004e009802b063e02845518087011e226c04e877d156202ec0588a75021e1b9445040bb80560c7c04e877d1562028455180bb06aa1b940168ce114e902ee04e802b0efa0284047889b063e2a7400980bb033a031c074c7212305031e55882930ce609c455440bb813a00ac3be831f011e2a74043906703460dc4149409d8daa00ac18f808f153a028400980830bea001c05d8ab10df61bd4058836d01d203fc1dd80c7013a4b741388933022227e2063c02b063e004c04780bb156202845518a9d0b5a020c0178007147602b4149835f0ef2246444786d31532123c29c83ac817700ac003878116f6266a047c0a1002600ac01785f5011e02ec37d8b7b0f020dd41558552817700ac18f80a11546023c53a877d15621b942d787870176004c041802f1a662a6428b80c7075a1c442348485090611fc552893315522a6c0d882690afa32ba063c02b063e29d404380a100d600bc2fa853d0a6a042c252832520d641742b981ac817700ac18f808f155602845518a750dbe004c05d810f014e28ec050802b063e17d43888b830dde05f455240bb80560c7c0508aa3011e29d436f80871109023e043802b063e0284551801300d6001c0dd808f014e027c1b680e9147624cc3c080ff04b62ac41dd878706be02ec16094e9005a0b844fc804715560d5452d8033039a0a3477840bb80560c7c0508aa3000e023c07480ff0776146c00980a714760db43c08ab106be16bc04f893304b6021c041802f0bea1b546738d33153211ec01a80bb0f86046c48888a50eea13c424a85450ae62a92047c08700560c7c0508aa30026020c2fa80070c9616c4047878115620d8419e87fd1236031c36a87791706184c37740c7a7ca0b12047c02b063e028455180070c9616c40438013010617d42f5834d071e0e441b7836b032a2ac451d82ab01521fd43fe891b018e0b14084808f06ba12a455280ed0a7604ee29e862e81db004c015802f11f21bbc07d817d0482139441f90c30ac248aa063cab10f0e2a8c2d881ab005600bc2fa81bb0daa339c3bc86751552188c9c289f9054a1d8c12c8a5b05ce36ca043c02b063e0284009806b0bea001c07380c7055e29d416280e9010e0b9467382bf0b760dac65040e9858a17d46f4836d0dea00b415f40b1800e1bc405840c78056028401785f50dde15d425440a180560c7c0748a3b002600bc2f580a1075a03b4248848f018e098431640ed80560c7c0768a9d01d228ec5bd8ab10026020c0038c09015624cc0ce81d3020209c44fc83bb02232aa40198673071103b601780a1075a11a4015831f01d228ec5bd8ab10f0e004c04180070bc61214241847f070615d454c893315522a6c3258aa5036209a42be83610b6e03b44b08caf24be1f0c3fa81930276263c28e83b881db06c429280350b9e073c5e040a180560c7c0748a3b0a6214bc29680a100560c7c0038531077603a451d8b7b156203b453a835b028a17d429786f70a56) (ReplayFast.packedGroup 6 0xe22016c097007a004c2f58007006a00b4316848f090e00dc12680ab033620d49ad4037800e00f404b85eb006a00b4316848f0932027c05d8033005e176401589f1015a0dec147806b0f3e00dc3be82391a42033c0638eac805b00d404f809704c200fc247802c807f00cc528802f007a004c097802b000e00fc49680ad034e1e044df80cf0f3e320452b4035813e02ec0198097007a001c2468491010e29140568035051e01ac3098994810f025c248803d0026001c1268271033602aa01bc02f007a001c13d879e806700cc04b8007046a00f40568087006d00ce11a802f012e00f401581c3011e027c05b806b0176031409b80d1091e00cc06781f51ae24614186808881a3027c017803d01a200b4067803f034d00b604b85eb092209e4314802d2671034604b85eb0c5a12442df4033805e025c01e848f019e069c01f8032818b02ec05b8b4e8177025c01e9452816f023c04f803d046a025c017802b0486116c05b879f04ca1df43c0839107260dbc99c80c50dda126205bc243011e025c2f5848d09120f4405b409f805e025c2ec92e50b761382047c0970026001c0dd809f0922122404782b6813f00dc2f58097083218a401e8e4f046a00bc2ec802b0092027c3cf8243047a1df43c082390e0e0e3c257831317b1027e01e8235038600bc0158b4f019e35c4044809f061a4612044c03d153a0224499409f847e2d3a035c02f00563afc7808f490cee3b42017c013012e00bc248848926b6025c0178491000e12245c48097005e09dc0dd8306806700cc494402f805e00de04b848f0bd606ec316862904f200b40668208805f00dc017809708d200f4009802b0b0a3214126879f021611742048419051e01ac5a780cf0066066449b8929125a252448f8943026209642d9835f05b6234c968891106461ddc18d82fd126500ce01e8033148a27c41bd8f25089a3cc2019c03d011225a45018033047e3c02035c013005e042c01f85df0c3500fe04b83910726386499c403780561e041ba80d0805f025c01b848b013e00f400380ab049a033c2ec802f0cd21224074806a806f00dc05d8097083200fa074c09f01a3004c015802f000e1df43c08403057a058408785050add00fe01e8097092600fc4d540bb800e02c604b801303760adc248808f8d2208a49ad4037813e004c015802f000e00dc04780b1017614142b7815b01aa388a05dc097091202c4248848d0bb2334c003803d01560fb4015824d0efa033c5a7803d07da093414785eb07a2148405b8a45056a17341588fbe816f00f41f6864701d207cc07c82cc816300ac0178dc701a1023e04f8013000e52dc047824d006e027c01e802b005e15bc40085050efa1e7c05880cf169d02c604b85eb091e0f1c01680f6811f025c01e80130186321201bc09f021e00dc04b848d091e001c85582e5005617d40dd80b11bb2189c1c9808e816300f444d824d019e02ec01580b1016e2eec690879e816300f4067809708d2004c09780070b4224a450189b7140e096c2d68326806f027c08780b1007a226c04b85eb000e06ec34b84910912376405583d11a0e033c05d80ff13e224b40e08a3d006e3ada07fc03d11360b3432380e9192a02dc0f980f988960fdc55940e9847a3f22058c09f021e0b9401e889b005602c412680e9057a1e043cf8b4f007a17ac06780f786ba18b2074c0f90025027e04b803d002600ac0cb80ff0332040444d811f02221a5c08b8297049a1e7c074809f23063fc490f823f038103a6126803d113603a4137862701ee520208bc02b0bea3a6a088c1010026066407f802b0bea3a6c0098199032e092408f81bb1bb200f4080889b01fe025c015829701ee04447d08f9d1f463e543b5879f15f612340b241118026065c07f8101023e06ec6ec8199049200ac14b80f7007a226c1c2811100aa460c780915b21ca09bc00681211ac20c846d782a102de45c407284e5282503de07b8111022e08fc52b8d451471045e0dd8f470b4644b2088c03d1136025c3cf85210486123452b8a451496070422986e5240d03de01e889b012e03dc3cf8521091a0a3c1588fcd0482070207bc1bb1d7e3fc47c58faf03ea0ac44fb409f807a226ca214097805e03dc04b809e81ef027c017838701ed03e64d0807881ef027c01785eb075a14f407b40d18026001c19740bb807a06ec7c580d11f0a3e0c2258a44813f004c0b6802f075a037c06e8533099e12f45fc8013005600bc00385d50ade057a04dd27b0f41025e09483ac80d71e7c5a7403d807a01ac05d403d807a00bc699406b807a14f401781bb012e01ac36080d5075a11fc26f81de812f00f429e802f01ae0eb400384ec80d7388c00940458c2245e201ec111008a026c026820700d600f404d840d0bb2004c286803d008a026c026806b0052144c07380130056001c08481070a5613fc27c8c7b29d226841a6816106b2038c009812f037638ac3538097022e1ed43eb8b3713ce1fd42db81908137026c07c8045007a4cb404f810704fe0b8c2e2409b80d61764022803d0026046c29884fd009204ec04d85c48277011413f411b80d61764022803d00260fbc0888bbd08c904460358045007a17ac0c740f9808a0f1a076cbb102c1026e171850d020d01ae022802f0bd601aa022c02f09020eb401e8013005e178c29d81090332315401585f5008a))) (q (ReplayFast.packedGroup 6 0x393c5f78b7285a3007ca778821056e4902047c08f24510a5e1478635003e53342fd92710762077c11f81050d1d0a3e1688329064e0a3c1aa82c1052e006495d8613081e3afa14bc7ad0c2610c47f3428f9f8e087c1478296864f3f0c7e98059043e0bec75c87b1064e1e944108c351f510c9e2a58507064d0b4619485fb0c6a0cbc48583b10d66077c1aa82d100324aec1f9840f1d6a3acc761885f1d810b462fd863503be0174168432f8bf618d47e183b10d66077c7d483371fae3f647db84b1114618fc41b4329865e0cf41948053003e1e9441082b729090cf6029801f0f4a0cf42ff835906b7308c25583d508521eb21acc821056e480219ec053003e1ea443e923d10d2485466d91d4865f014c00f87a125361e9441b835906b60cf4197435b8c6a17ec1d881df0d660d6c194c05306510d6e029801f0f424a6c00292770f4a20dc1ad92930e7a48ea1add18f180246ba1acd23d0aba014c00f87a910fa08fca4481051a710d5e3098fd486ab101495d4337866e0c9a19fc4ab09410cf6a028baa866f1a84074432f8c0a18d41d786b303be184c8d69237114648d2194c01f29750c9e30b8fd8864b0ec435943238c6a07fa189c3b1016d0c2630c919e860f43ec07a900e86071e94410830b25610bf620d81290ed90be6223856c85cf12ac24b86b685a31e9441082d12216184c7d742d19f66344c7f842c98c26185c8fa42c18c263eea15bc23f25810ad600c8eb683971f7c0e542b18c264752155d1a1043e0a5e6248fa68527185c8ec428f9d563f1a146d1a3243e18cc7e4428b8c2e484213fc4c9009d09ee35081d284e3005402b93b68477159c415418b803a176a0b3d2d9291100de01a803702ce096c11d818a84df32ec5e7423ba12208ec1334265861a49ea11dc23b0a99096e01b906d210200d40b393070316099c848801104b64234130c05d29f9096e02e90910ab600440a28ff929f2136ca62936b2752005c2078ed8831700dc8439307006e059c0c5826684931404a7c423b80ae07947b54167a60e1a8401b906d006a059c84080e92112422c308805d043e420c1638dc9012e3fe476c908d001a005c934829120fd059e01b930720da08ec24a80110d421c546d48da5006a01740b3908d0962031c84481d307620f7c8414167806a063c844875702ce10b43ac877b268d08ee01b906d0e2a36a46d29307006a421c0d9823b2112053c846423b8366063c84440b18882315a01bc0b1260e00d411d8613049241dc01b814c822f51ac2f387cc813f006439b4037806a0b1c6e48097013e43442a6805721363b7c1488037022d027e85090091dca027c86b42498d42184c074814d20ee432c6e4805d043e0bec76f41b1875e06c40e884d704ba193c38c423b81624c1c309814d036a430a11cc41727dd025e6e48405012d08862558cb082a717fc356411783ca3d3a058c0b1022d0516383869b047102c60a98145260e340401a823b016208842ad8619212a1b2c859823d852212c495040b18022184c05890d1200a426c148805d0e4d02c628387b121a23b7c84d81f5016108ee6808035029a1a6ca458707002208e4309909b29aa401211cc50719cd08a602e889926dd088630c90b682a74c1c0a2814d02a6062e35185011705051608b814503163402003c00725c1087600392de8353001c0d4420b800e38320ffc0071b2507ce003839c82a3001c0a841e5800e39720efc00726110776003926683a7001c98041cf800e51020e6c0072839070e00393888383001c9b941bb800e33620d8c0071d4d06b600393428357001c9794195800e4e52005c0070015064e00385f883174c1c0c580350c261c540c9818f2195064e74684b1219637046e280c7920a2184063418f843e04ea0c5c0070d4218d42fd8d930299061e0b7817d83ca07ac402416f802249b40f193d082cf013c25687952709059629493de82bb429c41d4145828a054e30990c2829f10c4063886124fa24146488cb7250212cc25a846d0b4e4b220a2c145029b186430990b0828b4c1c3508846827710c40088667095618849c38745026f0a243ac40f9843e03e2098c50500d612a208dc0070bfa0ecc98484c9198e1cbc38c41178c264292088c0070bfa0ecc98487070d421e5c28093850df21dec3948cbd057d042e010839681ff0f3c26388b90d7e2e449ac84bf075903e602e82fa81ef1af43c740e9800e224201ec5030079034608f876c819f136c41d40c780ba082a062c01f29dd02ee02e85da816f001ca6d40b1896200441488c031c35028e15184d70655027e1488036812f001c1d7869b0e0e3a9c2f2881307220b8c17486f70eb208843c0408f843e3122034c06925510226151832a810f0e649764033800e00ca035c007076613bc753873327090196003811f001620ec0238e2b00ca0372025c3f7068d00fe2ca8574807b1a7c2ac8d4a806f00340fa82af100900d66cb9084806717f46c9402d8a0e306c23880a3175d00ae14d81fe802710c43384007800e025c01985d9087a00ac01680970066121c245804b002606ec9628273046500ae019838f1c7600aa003c02d012e00cc243848b009600f400380ad03a602aa019c033007a00b404b8419019a124a019c007016200b2017c22900f900ae01e80970912122c019892d14a200b4014802f0056069c3c080cf0f3e) (q (ReplayFast.packedGroup 6 0x85c10f8c130d3a0ff46ff843d241505be00c816f0061061e30c8382826f04dc0f28186826f534c30c813705120a4430b81e51e4e3ca43ac875706f1061e30c8f1682fb0794062414f89624e1a09bc05d030d031e30c8031065e18640638387018a00c403181ab025e1c5472b8e5505fa02fc16c92c5087a085c905814f241e04ec14540c7818e0e1c02e80c50062018c0d58619061202fc16c92c50852085c0e3811f02de008c0be8137209e0a4443188cb2926414c23b9054861300c406282fd087a0b62063c0c7018a00c403181ab0611031e063838685b3018c0b68d5a818f1864062803100c606ac09787151c3e38740b682fd017e01ec21e91a105b2031c8d2437b89563a0a1aec60f233108f610b92c48063186401841c7817e23643b64031818a0794018413790121eac0e34031818a00c4074c3b303b900c693880c5032a186401b81370aba03a4006801100060df4062823d0616017c05f803102c6052405c87e103ce0f1211ec1e51e2d04de0748011018a18641bd40e986fa00dc09b838700b603a411e8619051a0c8c00c83551e4d03a601b838700b604dc1be869d1d561864146832300320d540748f2286470c2c158c7a5020a20dc6f241378c320e1c1be8037026e031211ec73d052205f209bceab0616157409b823d0562347c5d28d2d06b908f611e86130c2e2cc490e924d0646494a09bceab026e0d641d88ba5016e1eac68991ec826f1a7475586130c2e04dc1d88d1f174a074c79f8019261904de1c49215243e05f43ab813686bb016c8eb835d1e390e2602d8c230f5212ac43e804f19b654da1c3c619070603120e5c29103950e0e0f2923c86fb186406281e51a810b668d0818f05b10dee0f2819523a10de67918f272926063c794437787e6231496341418bfa105c0a0435d803252ea1abc6192a31031630c8033006e070c0628011006600dc197c61303764752062c0c500660b060e1803685031a9486440c58c3203141608281006600dc06281cf03763f12140c033006e0cbc062835702de0064011817d051206b430d83b11d6e047c7ac416f80ba05bc3d487a5051222744318807106e0dda062c619006600dc197837906ba08fc02a8061003e1ba40628c4919ee203410b821f05ee0a049e882a706f606ac78b903d23a6047c5e1883b1a3227245fd437b80aa027a191c6a106450de630986190376480a1bbc06102da0d7c71182f709560a1c71981e308521ae493743619a3201e41af854106e2126c2c484ab17f50d7e711947b1a310d76197823f00aa007c0628c4919ee20340b78281837e0a040f643598c2618648ea433f8a824ae219ece230c36110499b4337a4f251245a2432f8c3200cc01b81bb1a81031e25880c685b346842a791a685a310bc16c423b8c2e184c8e341ff86f2087c95e41f3a7d2227420f849a83e3258c72741c9803e307a047c6171d8500ce30c808f047600cc485800d00321a9407b81b30ad2072402d81f111c2503440388370c2e07cc7d28fbf0f26046c7de41f3801a1a942e083a31f5a3fac148811b1fd107c602d8f570bb63d7a0e4c08f047600cc7d48059013e185c1488fd902363f5a019c23b011e00cc00881c91d6e03dc75a41c98476023c00886a5039203dc3d885010d5107268648fb4806708ec04780331d6e3ae402d8eb90d4a03dc0d985691d6a3af428785da8067023c0f8823b0d4a04bc0ff81ab05a2103c72787b10366014422384f5034214041d682c5090a120c5b981ef040e0814a1d80331a8e1aec2a0842710e621f49478b5b03923d541488f6280671a941d98cc7099217f401981f30e5e1ccc12686d106ee0a8419041ff8d4a43247d38fc31f6a016c0ff8f5900461e942ed88371f8e1e4c13f8fca84770cbc11d808f0022003435290c9096d0cbe17c808f0c2606cc00f80530f3a498415b91bc81ef06cc2ff81b501ee131425d8dd121761a5ca14873e8477023c11d86190d4a43240088617065e1ec4280861323e90cbe35290c9056108ee17c823a860708fc76242f980a6007c181423b8c3208ec047812f065e0b440088e370366393c337902f05f2464a197c23b0022023c35290c923190b46281811f02e20aae2818bae8477023c352823b0ad2393c223823f0f7e184c81b423b83660aaa0ffc1f10d4a215c1d68419019a4aa20f8c6a50475023e047800d03fe07c475d80111f7237245e241f183fe023c00682d11d7207c4008800d06aa3ad2168c619011e07fc00882d1051a37247e142d19f6e347c7da42979b92105c1cf920e83ff186404781ff052e0034a6186131b92483214bc011097107fe30c81fe80d31f3420b8068851b1f3419f946a83ff023c14686a1001a00441688613065e0a5c31a85fb01d207fc8ea42d1801a00440978327066e48f46e48097174d0a36047800d002250ec2ae833d0c260a34168940708820a5a19ec011067a347c00680111e3e18cc3f6433d851a47642e3918c866f0cdc2209406866f390c790432f8aba0034008823f056e087c410843924fa111c3e484290652393ca038f1a865347543e68f24864f184c8ef42d1847e087c21c84470a9e487c7278f46852f47b479f8dc92429023e30c808e851f157461e408f811e0a3c7e282971fba533410f8fab06160bec5bb8ebb03de0c9a14bc3b103a61a84349408f851e0a5c168808e864f) (ReplayFast.packedGroup 6 0x3aca047c6a9001e023a1c4ceb1001e3e4a1a2c35d01fe022c0e78037068a0e5c7bf43458116004c0088fc10ac20d121c1cf7d00223e4a1aec08b0026059c26383a682cf059c75780111d69059e006800f1f01022e0b388d50116004c1ae8e370c2e0de6823800f1da90d760458e3700260926973901c8117059c46a8e370492022c00983098c2e46640078f148493022c71b801303433bd400791328117059c46a81a10026092471b8309001e022a184c6171e99092633b81a19c6e059c0d088d5038f004c8a9800f1e0d06860b388d5038e3c14009800f10de073c0d090a90aea0c7c3448181188d071e0098003056600f40e381cf1db1071e009800f039e42020b3c01302ce071c8068011001a40bc07f8ec8838f071c1bc800d0612185c124430980221aaa0e3d00b002200340e38ed701fe41220e3c00d002240740e3824981fe3b520e3c011001a407407f8ed1038e114c6c38036838f131c1e78e2317f62f8436c41b58c2644ba0b3c16706fa004c0b381b5001a071c07f8f14838f004c0b381b5001a03fc91841b586fa00440e3416780260c240b381b5225e114c0e78527006d06d600181cf006e06041878561007a1e8c1598453225905a6a3790da82cf004426580110006073c01b8181061e158401e87a30566114c8fa408b8c2e47f201ec181061e158462d40138026022c01e86a30ad206d47b041138c1a41f2045c05d007a022c0118112807b022c5fb8013807a09240b381690762061402b808b0f2e184c07b801282d300f412481670116007ca77880d07620614352805701ee18040ea838282cf09240d9835d02ce0924352808b00ae007c309816884930bfca5083d50116092402b801f02250756157872705120752124c3890116184c30b867724ad091614d934883ab007c0ea403d81160924018803d11bd06d6309808a807b022c1248031007a1e5c2718395006e015c00f803103021e7496b824507ae06d4880424580ae007c229824487af00c435281b300ae007c2ed861322490f46309925286f3185c80b4249807a09241bc403d807a0e2611d808a807b0f441bc808b29c600f404586e907110de617f94a106f20f561c4808a87a32fdc045431d863a2ff2009d0610026410a1c4c61711050e0e30991bd0bb64652089c6a30a02044c25285410b1e4ae422383eb295a251a1bcc08b0706185c5fa802306f10e0e157823a86f3015c30991c724a62e4c896435d8c2e022a17acfa3003a40b20b4d1f50bb6493a088c1ad006d019e03381d681fb20dc410830d04260a1410b80fc8117044404594a12035044604581111f2244f4089854102d10446a7b808b81162354088879701ee143c17a82cd229a0414840839506f10bd604588d50f2e143c0d986a500ba1ea43ce85db10fa4b5c8128f9b22f20e2412183d708a64ab48448093042e10a4059935a8223044417a94a11c6e407217ac08b05ea2354a50850e85eb044417a90cd205a3d4c18694dd204d0bd6045811106ba1ea443182f517fa20041f9844704a2150471f8d8e85eb40b47a9902b061a5184a6e82f486bb015c7058564831720042238df48223022c46a84fb02220bfc71b915302065182088c08b11aa13ec02e818b17e60442197c0570ac9062e04588d505fe039c287832f0566039c287818a865f462c1c19182831701741d293d0822345fca60946105660bfc8be408b81161e5c088901b011606cc07b86a500ba062c04580f70f2e06cc088835d04b61a941c4832f1f260e8c8a6432f80ba0cbc2ed4389a2f2385c7cd435d9c2212ac1979133252244ea088c08b036603dc3cb805d0222407481284310ce2153c815411180ba022c0d980f70d4a04440c5d0e321b6062c7be4111811606cc07b86a507aa096c1e8811106ba0e221e8c30b00ba06cc07b87970d4a0f441c485010f62143c3ce873d24c246047098f9e87ab022c0d9839506ba45f47d083a323050d762a7835c8713016c8a8917d07123e821e8c2b307a24f44141801d298220e42e08f9287a3183c66843cd8a46209a0c4c69b031101ae0359318848f16cc12343cb84da15e21e3c06110150f161c8843482631a8c09841c58b3a07121ddc2790b190ee631a8d16875312149414031837a00c20c4c60103110e8e02a8d6a820b0164082439d9e02183c78243979f1e3e347c5830f0ac21b3a1a2cfa51f763efc1a28f56871333d42e043798c1e45421aec60f22f10c7628184a3079d022ea50808a82cf06d4184408b86f2073c01b830b01163df48758b3d2015022e185805d063a143c3d88e4f0a02111c1ae902d1ea640ac2b0820f02ce022c3718c5a86bb00747d18fa126a637d218ec30b00ba1e743f0835d205a3d4c2b0831d02950d7639e835d1c2e0e241248f9e86bb46141ae8f9c87130e1c1c1860f23150e1e307902a87070c3402e89c328c20acc7d0437986f244f42b486a329e90df6a8290f686f3073c01b8f912036450c1aec31116790cbe7c8801d20350c2639f822d28e6118c24183cd1ba10736006835a805b00b40d541c786ba46520c3c20711c5031e30c8d408063031406381cd0061031e062803100c6001c063417d9c6e1b5a0b7c063000d04de30c950e818f186401880c700220cba063c0c5018e0df409b816f0c32184c0f291d482df03140c3816f02fa186402e8031013e0bec14482911bf6))))) (q (q (q (ReplayFast.packedGroup 6 0xe2201ec55b29364a049b794c508a211242c18515077a4c92009c065007a00b404b861300aa007c88b910100263bbc11f81eb0f3a1ea467b8c490c2e232443b886305ee085c896833708ee44920b4d287255901960329378812f025ca71406588b600b40da816906f20c3403241b580ae007c3d4887d036a156c685912721e901961bc82ab002500f61918c2b26f238dc016803d00ca007c0e4912b1845045e2ad811684df09bc959445d8ade346222dc0570c261534897415d975a2f0c0ae4413899a104c1d6444b80020e220a1c6190285110e2ae857a87c3015c1f0413f8616052409f828483a74b5c0e943e1889a00843d485f70cb901be00d83f71be20fec1f0806e84bb1c1c34f86c904ba164a1bdc37b24d110fe26380b0887b2fec33c8e22848f095c123425b8fc64a2c12d443988521d52043c23317ca021a21ac3a109d5072e17b81ca80a7014c3c2425ba5360c3c2af8e53050e096c0a5442d8b2e1112208c42911a1103e71185370c35103630f921680a30144005440b9b963f12150c2a11841064e1d9869f0bfa064a204c19702b1100e191910682bf15ac329815e87fb0a742e443ef8aba013c2558bff093610a444b93f916890fb61f08c1e87d700440068f1887bf017c553800a87b703942c7899087af30542b743d58b2201ea1e7c31b0672021a1d3c0bf008d083e2fe820e8393114c0e4439d802a53721cbc5950add0e261918c2a86fb24049974379995a44121aec43b17310d163c086f686471844627431d90ce21f443183e68613107408c43039bfe4f0468c42ff89160b5464242c98a820ac6282931883a7498443b81d28557156c2bd425b854e39fa107c70d023107ee030843f274107c602b801503d64f44a1088e51ca1044671b8111025e185c0f8801103f60064107855b276e016c0dd825a841f185c309803124ad07ee01683b1035a079477182f91d8507c61648111805a03fc0f28be703e204bc1d8811083e300b41ce411184e2157408841eb802a53ba0e9c05d1a16114c121861d1c2504be0dd802d000200dc0e98eed21c204bc000800f1c6e43fa097c001005a3bb400c812f0209074e01b81d3001a0c2c02d81eb00320ac20f5c001006e074c0f581e51f3107ae006830b0002020c17c801511d219b20e9c02d0002531a0e3c1bb006906861d88184825f090488f402d805a235401ec3b1022100b66e4802d007a3542067c2a7019d02069df8284807b00b40d0803d0102185c0e388d5005a04bc00087af0c99071e46a9118834300f40408011025e040c1858323031707ac0f492ee810300b4193803d810200f401687af259d00f601e80f5005a4082040c02d228d00f60168001284a48aa016cdc903ca00b2019c00109724522016c8d5000200cc040802d0a86347c00090f322723eac008801f00b607c2016c0810066347c0978001031643847c39123007a404c319802d2241062e02d8011031606842b0830f038e306c2838447252a377c43c87e3251623f40a4928d0fa61c8a0e3c30f0022016c00081c71f32396c7ae41c78ac2004402d8001167a408c00f81f0834300440008fe505f245da0c5c001031606843498f9883430c3c2b0801100b6000472784471bbe4ae443c801f251623f4a769174831700048bb8617249502060198d1f025e00048f58fb92322452430b91e9007a00b4820403d80b60abc01e40339a3e0684350805b00020ec43d88e4f03a6136c2838447031600cc8798f87223a404c8708431030200741578081084500ce000818b025e00cc008916f204627b467a93548343347c0d0800129d50686019800126c1062e8a4803121fd05de1d881c082bf05dc0af410380ba016401a40f783f6075a000c1e5000103160279164811f0c2ca6e400180020bfc967408b84f22fa2000c2ff000101963098013a202003c7774001811603dc00088d50116004c032808f00220df2047d0ed018a44ca032c0010116004c032808f0706073c01880371f1a171c7c5408f8026073c01b808f00220314166901d229a114c221408f811e09243199016811f023c30986332259023e872800388a6149a000c01300020e2404780128003022c3cb80130342071c0e7808b002600041248ffd0c660de2000c0010c2e0c0c85440018206000c000908122a20604185818a838f073c04580130f2e071c0d0c3090341071e0e3800f068a184c3198f46838f003c00180011e0a3b6497382b3030251b40c5d45118b620c42a087cf1d0a50da045c2ff0116140c3d8808b063a071c009808b0bae059c1ca8e0b041e3f040c58f6e841f003c76186170711071e04582ab063a235415580130116071c705839706ba424c337919b2896083a1aec35d16d90e5e009808b0556071c7058309001e0d741a2c6171dc5071e15580130116175c0d081c71c160d14007818b21010d162eb8ed903174d9493e818a85570aac1a2435d847e000c000830b25de0a9c955817f2896196a032c50307620192155c08b0a061ec2032c2ab107636bc8ee8064868b022c18e8013037600dc07f834502d305a4008800f1dd10d161a286332206003478f43458022003c3198ef082d343b40068f0881ff4fb40b4408b81fe2354045834500263ab40078e371ead03fe045834500260d747a8801101fe3d5a1a2ce37068a23540458013011e0e221cacfa5001e) (q (ReplayFast.packedGroup 6 0xb41d8800f0c263cfc21894311e8a221c15184dd0bda0cac47b84db029a4eb476f40b7834206ec3d2861326ca432a032c04f03ca013c0288065005a00f402e860102720b343099043055e051ca4890a502da0d2499a92ec80cb013c0288e0b11ee180401e805d0c2e42a45d281b50aba1f9c41c806480a3013c05b80d503ca0ec402886010a962354a69800f0f4a184c406905903aa3f5206ac03d064d02de02781e511ee50ea04ec85903ad013e09c8601013a1a7405288870546043406a86350eae013c1138bb3099e13544fe8623016e0724004807519be02b206ac09d0c32185c01e80d52a1506d695183c8829b080c978861a821b0274151810d0eae1d64390410d807a027406a88870406029410b86190526185c7e68f290213003c62440d5910e07f410182a30272180434e832b0e0e133c32f83210ef64e1437b8343061102760ef861924e207cc309921d0c02480c02e8421013a42c4828802301aa485414083a50e4d0356258813926220714948409d8c0207cc309921d2406108402e84b102721c840a6819701aa0a0408481b51e4a006404e8cf6821307042f78721007a07a40f393e9021a10a41138dfe81ab07042f7819700c61a8490e92152622150406a815b0212041c1a58da683e700f41ac41b58c02080ca4b8f3c821b1dec35082bd033a2a1437b810d09b20d9c2c7873881ab065c9ba815b062e03540da41df849a00f4233824f026e186439086350c02077c485805d003e08fc523840b08a6475490e84b105021ea40f94281801e5444792424f827200f409b86190c260d647e4921d241a4854258801f198a4c44948814d038b15040078d191e4a0c5c42c83fe832304e43008859069100f601e8281007a07140188190838b093c30c861303890a2e00f80191d85093e71b81370c32070c9388337029909061208fde8473017c21d8df6844b089442c8653033201e210dcbfb08f2388a0e8c3ab1992100201ec03d000217fc3568720836342c48d186c52441009e01380232a7903e600f80191d7101b600f82b4807b03e4036803c82df1864a9d4117a4c2511a07cc61901f238dc93840f9807a06440ca80b10956093c2028441076a070c01b8613065248847e48019001a014a01ec0f9037a00f410d40f99c6e064407c861902de486c9008117241505be0b7919f24260fd414b416f882e0e7c11c411780ba045a07cce370322185c30c80f902de4684791921b240206c4186801900ba103207cc21f01f207440d88429244e469c90393e1242103e614580f9233a48241fa920485173c9c78583f51e5501a61d78069001508e63e68429075e077410f82391f86482490282b70e8e4b0a11cc28d0581086e71b86192a6d05be30b86192431028e2ad9280807b00f40c88639014605ba0e2ce37234505be11c8e3702de0de430c861323fe483c8cf904d00ba1d1c18680fd055e49f49978855105e20cc10d88c5116a23eca4f8723297e190c2aa846e82df38dc11c828b0c320bfc0b780fb0d960df48ce9205038a412a1bec37d066e3ffc0e290b286fb469484a8bcf27ba23fa17fd31305fd08e611c8e37075e07745e243798c32484a15ac027056908e671b83af04720a2c30c81dd05ff18347e18fcb1d6e3e9c2ad805d0e8e0064186833701fa3a7c3d28f7109561954156c16d06924cd4072428b9c6e0ebc14581c10c32482485b833723510a2e30c8fce838b0abc1be8bce8287185c0a19110832338dc1c4409983ce4cba01ec083007a004a04ac619240900f601e8639014638dc04c80c70c2e0252051c4d7073e221c0e882a30c4e071436640958c32184c9068055047e0c3410a881f251619dc3068285086e0a2415681db042e487402a823f042a207c47e8819118a206c3de801f0e8e09bc38f86490c8a15442af877908ea246448d888f0ffa11640c880948133186471b9524807b186404c8e370516186404c8e37014608fc02a855b05fe185c893830d01fa399c732826f24fa4a7401e42ff8c32026471b95188147185c91340998272186411f80a305fe0de471b919f241e127c186826f103e150404c928b050a0a240308d1902da1d840ad4379a92a0bfe0518619047e01541bc854d0ab6045c17f9127061a03f4137927d253a398472f803c85ff4694785826f05ee0bfc3654379875e38dc8d48337035a42da1a4c1d703fa0f1a19bc60d1c0d08e6101823885ff020c01481fb08b9057e1cc815e841f176410742ab8d3a0ff2122c00120f108062ec82fe83f7174c0fd41eb80be356a0e4c6352a0d06d609c868c822306f408841398402091204bc5910add0196255813e802722fc009844b1cd9004e03283230026025c86f90dd0272436c01680ff1dce07ac00a8821198221f48728453255a0d2465b8429042e2d148714139880a0e7a04bc01321be004c19190dd21ce015404b90db096200b407f8ee7002a07ac9f48c2319822084214906d113a51d4181406580260c8c86e806521be43ac02a8dd50ab604e486c802d061a03fc773801503d61e847228cf70f52518441b88ff253621f4142872326de213421241398ab61a9c30481d109ae4364214830d084a04e443c928b11fa49ec99787250dca4f22032c01300ca437a04bc013064638dc86e40658026439c02a90eb064643742ad90e51a1621e494d854d26de12c486d40138026) (ReplayFast.packedGroup 6 0x3e4101816b017103e630c861720aa3f3433b9226817318dc05c40d980a2014c1d980678016080c03340b78766002c1588505016e05545d740d580f2186c0bf8c52816f0ac4051d4b1196101b60a6922680a3014c1d981dd0c02014c000803d00a20d6201fc0a3007d0146029800100da031a01fccc7007e0142036c0b70c32184c029800100da035402c93650f4a003c79240d580a6000485840b987661a8c76940b7839e014a051c3b3198e05440284099889a114c8ea409582c202061cb815880cb1e843ce830d264d014e02982a3014a013c11780650c2e02040c491b8810300f402780530546019430b861323ce0294117860b026e085c0c49249245a490c18680950862431c0ea8e9680cb014c30b8613009e0294117860b026e085c151803d031202048e791c1232a46c4218818b00ca427a040c04f014a08bc151818916ea186430b8217007a020404c80a3061a0534a97800f1e81028e7a69227001e07946248ff68133017430c8617014a08bc10b86a7009e06f401e91f123fa47642ad830d03be3a5c42a843303ce0aa447780b91c1642a2040d23f23c6481c79a81e5001e449c7ec40659c4605dc26a856e80a7180406a805300ca46dc30c920f005a079479d8fe1001e0be470590c480cb014c6f680d500ca014c0848137009e0264117808100c205dc5d6856e81030354084805300ca026416186170c26013c2bb831f21860a24186805d26ca15840e887e524fa0534215842f077a052c6fa8cef010216d406c85cb1769026630c830d026e013c04a809902ee150405181bb2415028e218887a813342bc01681e51dba003c34a40958c324d942b0927d029a4a04a44800f0862111c79b8e4f2415019602980d5235618648ff802d1e5a079400c800f1fa208fc082806480a7042406a8053012a026416182892a06156c1868285254220dc93e80a3077a053204cc099237e10c405186170c3221cc43e91cb234a49dc46a81e51e263ec4007939119d20fcc1809038813301742ad830d0c3205340078099016e05b4750926110ee084c21c80a2816f3b8401690b2813306d49b283bd24fa028a04ac55b012a08bc30c8613013237fc21485e081330b0c14484b10132013c01e80b7005a079484d84b10132017463194fd112e045c1ca40b7896206c204ac4b10132156c9888619234223547878019001e08a2029c0d50212014c1618289016e46bc1868285106649849598fd703ca025205bc2c30512013c2588d43026e0c349ce81e92541014e08480d50c32014c8d7920511aa07947998fd7001e449a029c619021203542588139233a23540f281c501f23ea40078053016e00d209cc0d50962042409b804f007a0c349ce803502ee15046a492a11d3e207c14487472566076c09c8fd28213013ca4a80d5009e07cc0848613239249541178d1d02d604dc21090d502da01846ff92c5085209e42f083210a82200a084c0d503e6013c30c8109239a494491288d503ca3d2c7fa8019001e4a4462482f90956085c86b82ad03ad042630c804f0212470c8d49311198a23540f285412142064468c816d00c23102084c619026e013c2108109042e07f4867921b11aa07941a441fda62215040bb9311096201746b980fa8213186402781fd243623540f28f4302123fb20fec04f262215040bb861901f623540f28ee502123dea0f9c04f26ad07a601a81d58a8205de0b6806118ca346209bc29f0456076a06ac1bd007a0354309813702ee0b0c144919503be479a0bbc1370c26035401e91e70c32017401e804f037a156c0ea828903be464c8cb918d03d205dc40b868911fe2f3a0f4c03d0c3246341d8804f1f4a09bc0d6868883ab184c01e81db042e46542ad86190c2e017418688550426079c157881f2936075422391f923ae306c82241df8ab601741868285289a20dc419927d24c223ec0519489093e1c8c2358237264104e6711861b02da017c09c8b7510b2066c976812309b2163c0ad41d5861a35220c5c3110ac23a5a0a6c05d061a062c186805d28c2079c67b4099861a156c9b78d49113a207c41c8099093d03e600f80f9005a3f0a09bc03d009e184c8fb404f8c02013c35280010766185c30c8613060a468c09b9215029a07747e4414d807a013c00091d50862487c11f81cf21624d9417c927d1d8a4a04164905080a31324975404f80a2013c6f64051809e01440a681e50c02184c46a8f1103aa068411d41d591aa184c0ef80a505460c9411d82170bda1d640ea85070e5e082c84d41df801e00640ef821703d20d2484d41e9a61a22748d68c632389077e8d691bd238a3ebc25888bb26fd07560078019261a312443e8fad19b63ea20e2c02d1e19053602780c6828f0c84329810d833601e2028c04f007a1fb2027c04f00a200b4300803d0c26479c0f289e51e72090400f800f020a430c05bc82906910196705803480a3013c028802d00ca02dc0a6810d0626051c02e80190c2e3b6c1e8410d816e05340f2802d038a043430b828b1c99071605b814d0032185c3098e4d249d0536007802d028f185c111410d8c2e3d0205bc1e5005a068408680b70c263cfc726801f1d7d02de02e81a10daa1c5400c81471c9a17c405b414780ba1e9441087a911ce218c44e84b1299e318c96a929127d2126c1fc85a50852150416883031b7504360d0805d03ca))) (q (ReplayFast.packedGroup 6 0x7fe004836b06da02a20fed52d22a907a6229915a831f0ecc1d8846711d2291a088d0df1986451a04dc20b1f26083c5ab809b1f460c4c0c7409b83aa3e647c8818f0c72082c7c98f970e2a156c5ab81ff03d200b40fe8e1500260e0c088869b00ba0c349c084ab01360514287418f9f223e6c10f81d51f32088c009820b1f263e5c08d818f1f46153c7d0422384163e4c7cb81d51f32089c1118f951f3a34ec25582a3065623d2113c05d1f2d088e1058f931f2e10c41fd8cb31d61087e1058f93041f3e5c0f48b56841738dc5ab41ff8d4e07a471b8f9283d32f9c5a981e91f4607547cc84b1076209ec69d8f9a83fb07a45a981d51f323e4415180a50586085c7cd830d2a5d07a60ea8f990ab612c498885e11f3610a40f48013058608bc14481d51f3237fc7c886c51ed507a61d88011035a07547cc832f29f901be1578283050e0a24037414d829a0622084cb7507fe0a2410b810883bf01741fd41d983a607560008b5683a7013c018801281ab006c06a41cb84ea4f3a0bec2eb05de07620a8c2e11d1d053e34d870706561d642a486f908320e2a0a0c17d1e2d04ee012801d1f2902b603180ac81c3450c647907e81ab00547ca40bd80220542044c0211981011680f8e37204202f480e8249203e0004811802d01123b1c06a90290962011481681a105860794815828903e23d4a06ac607260a0354655902c81ab017401681e50a1e0192044d01f204202f480e8001204640942188089205a156c022830d01c240a2044c089292640aa044c001204634ec25584b1011240a205ed01d203e0004811900b005a02f481680d5204a40840888431043e04ec0a79028817b407c76380bd204d046e1869530817b092418680bc81ab409c982827b070d02f61ce81e51ea501a600092fa808b407c0228e37203d0116124826120390106020802d008a01a48bc8eff001a0ec405e81ad211102f61d8830b073a07747cd4069858e0ec40d693ed043e141c05e81e500d2422c7ce801518dd01a610f8069002a3e4c7b592951f2d02f69f68ef71db24a5477d4045808200b402291791dfe409405e8e37229502f6000916f01ea422403080bd03ca3e6a05ec00122de03d48448017001a01543ce81d322c901160208e37008901be17b80d4808b01040168045076206b49f6821f037a00dc6468c6f002e4084814818f203901a6637812d1ed501169f68f011d8e0e8c0f28eb0808301a4020806f075e01148ad91591df2087c006814103ba3e52022c045008201a403783af035a046c050801b0179046e00680a080df01bc8ac93ed22b6087c0a08f95228a046c841819722aa04ec03c81cb22b905061c2812d80aa354a08dc21f27da01641858c8d28362ddc8ae82a703de0f4c62a8e6880df4fb403786a30142006c30881d480df4fb4050861122e245348b3805d00dd02f610f8c6f017901a603480410236456480f8ef9043e003400b8c6f0386420a08dc069008218448138f0103d200940068c6f0386422a034c04100d20ecc08d81dd16ad046e9f68083070a073c08d406980824fb40349159228a407c8ab8ef9043e03d400b908322aa01741bd929080d318448b89027229a3c045e980f507e212ac845918106562fec14e92e5025a083a020c04100d201040a0819516ad0506020814122b6456410f87cd0822543a0a0c04102a60154020861122e2409c0f484e722ce04f42268d09211615040a08d1919a22d620ead17922ce02ec8a6411b8446184484581e918dd01060de805f0082046c08f81cf0a0a1ac208dc11f023606b430d8bfb051212ac5ab846703aa456c8ac914522aa090c00881fe83ab0934a96805d089a291c166801111d20084332411b837a00dc0ef861122b245148ab81d522a9023e26485fd02360972020c041037a017c0e781df16a20074308808e83bf45e48b3914d03d204ec1054041837a017c0ef822700c206f402f8b57001617a40fe80cd01961a64020861b17f62f942168dfe80830eec020862c83fb05b403092c500f6085c21481fd22b62344a8741fd8c2230c48b3801107c1077e0ef8b3f003a07f2113d1710c22455a00ec021003a407a111c08f1f29082e8bc908b191a46020fec1f3011f456c8a290830022023a0f9c6111862409c07a908a83d3087c8bc41dfa2e2455c811908712aa3e6202fc05f023e0e9c3b681df24e6120422f41df84da077a02fc0bf05fa017c16c92c503ce49cc60a8cde83cf09ac0ef405f85fa017c93992e3182a0e3c1c983ad046611fc9bd405f80be077c13583cb1d024dec9ef817b083211120efc0bf00be092c1c78371046602ac60b937a83b744f43089134825f0004097916283af18448aa414f8522053a0eac4310022016c66d8cc50aba496c439915d1af612ac1bb416980ae00740b441d1986245120e2c60f230d06d60d8915b0c2a460a0d8c6112a290646a2e8fa28313031c309823b031246b401891c9000246d402e802d0ab63c4400c800d013e1a2c144854d0956465419594fd2389062e26c8bfa8313013c72c4155809e0e220a8c1dd0025052e00893e28273194c3a14117895a0da493c40f790b203dc125410980ba3a42036c61700d903e602f8c3881b3185c30c91d881730b7c1e640538642216407b405197464bfc722404f8c02186430980530002468c028804f00a600041d981dd01b2) (q (ReplayFast.packedGroup 6 0xd945534071801252da02fc55d2292455c8709139002200940824057817e0ecc2f983b1001217bc93980a9182a117c285847f05b208546f48cb50ae213a43a18ea51625011e1d880130136119c1268047002201b40c78a4700860f84026c24322b5010e3739166805f008c1d8802900ae00bc06580bf0136010c02681ef00be01b603681e922a901b622a844d22cd017e0098047002209341d884670136063c55a896b148e06bc292805f085211cc1db8ae700da186c06e8c2114c600dc038832105ae288c1a6811d0ca20cb412b8cd5051e380c1c6406d8012036c03f930317ca1a9c363863900f9017e56780730d0a0372023c24d0762119c04d83af228e0b3404c8a4680870ec401780bf08ce008c1d9809b0026032c066806d00ae0ebc01483f300be011c214807301ba037c14484ab0b2e111426c86390d4e0a8436186c706420d3403b81d10086097c03e8d39015a25ec59a89b3035e0b6c3c58333109d02b612683b3066a1f4c4c489af129a23a42ab8bf123dd01f64ce87d315f101de1d884670136004c1d78a230222330c04c405f842e01c406e80df051212ac02f4047805e03340368009015a01fa017c05700da0124023862500ee008c1d983af0bd200242f780290c4e032403d807d005e05b42cd88cf0cc613643ab857701710326023804900ae189414a807681730ecc08b8ea516462c9c4ba894104d211f416f81b680ef011c0248023076617cc2f4802917f6037c5f184190c4e1b2406480771c4215dc7528b23164e25d45828a2d1282098c23e80b881930ecc2f48009005e07242bb8ea515ae2c8c5938975160a250423a826901730b7c28f8ce280db01b420d804880db106c05f80230026015c2c583b10bb2117c1d785e9005201340f7811900da12ac267852b0172186c14493031bfe10a465f81d08173026c1d983b1006e05c43589305030225444ee89d513d2273426983d908da02e2036c24d0ba20ecc1d78bfb01be2f8c2b880730a7e3a945278ad7160a2afc1db82cc80af015c03682e90c7501b602b80e30a66061a02bcc37019201b402b40c987220ec400480bf24e6082c107876d015230542f1861b03f101b61d983af05da1c3c5b04057830e0fcc10380230766004c1d083af076217a40048047019a18ac34c806d00ae037407180710b3601cc26c8b450aee3a940df405787220e6418c803700460a7402b80df015b05ec1d6405787220ecc1d785f30bde13642c78599034a1d040a88ea500ad01b630d8bfb05120a7425584d9175a085c02fc7ef03a1015e04d9305033e241a011c05700460ebc1d8806d00be02b4939845f09020342056c0ad25ba047c1d340ad815a067479e40ad986e0024467815c80db015c036802280df0ecc1d88509021d01b61d983b1023e0e9c3b6806f0a5a142202bc05707620d5c02b83b102de004c056801100ae074c1d8861900d902b602b83af07620362037c83b23ba2eba02bc0230be6015c1c78391057a01bc1528f3d06ea4fc2037c02300ae0af41c781d30be601bc383875906560d440a786f907161a443b2406f80ae008c15e83b3075e17cc08f80e301ba391c5af405780ae074c01185f3015a01bc1a0832105761c2c1a2406f80ae01bc01140ad80ae074c011806f015a0c840a8829d030e069421e82951bfd02b608f83b3075e17cc0048399054205e45f1807f0b2e136438484ff244501be08f8c2106420aec385889480af081406593d500471864011805700de074c05682e505c6013420d806f015a0b9417182e10026011c06683b307624d7430d80dd0fd603ec03881be815b1c2c1d985f307621be4602850b0a6214ac064406f876617cc1d8806f041e1be428585870a8d01be17882f3074d015e30b83b111620ecc16283b10a22008c1d7806f0c32469c88891d9055e03d4544803700ae081c09383a680df0ecc1d88a1e804703b4056861701e6008c1d783b10c32469c888922723b2481c157801128c1015e1d88027076603cc50f83af0762139c8ec8fcd240e004402b94f10f3620dc3e7806e81e70ec445840ad815a00dc01883b3075e0ec40c48323043d02b60e980ad062e0432056c1d301e602fc1d883af119e052c0f380ac8297074c0a5847f05b1052e0e980f3119e0ebc1d88c15088a0b62079c0bf258903b61d783b10012052c10880ed002602fc93980a90336017c22f88cf178503b6108814b076617cc1d88009006203b405f80a903360afc3c080f281db084400480ed057e05b475140ed806208441d985f307620024357822302e60c8406580ed0012089c0ba83d4844f0ecc2b74173876600240b9815902b60cec04b807e84470ecc2f983b10d5e00c41088009012a0da40794211829608540e98210842b0ecc2f983b1001202fc97180a903fe37a40794211876615dc18f821504222a9a10ac3b10e0108461d983b1133d052e126823507660ebc1d88009017e052c108805f042a088c0cd80ab07ae4db2111c0bf119e4b1210ac36506a60c6a108c235029600c419180bf046a0ec48779107201e017415792ef05ee0854410823d042108561d883b322124a741b092c482970ecc1d783b1006e0624081830b042a20840a580310c32087e1839108829700dc1d983af076215dc18f8aa71de641d40a580fa837f29ac50681bf1459083e17282e3074d082e17582e9074d) (ReplayFast.packedGroup 6 0x18c030815b033600ac0cb83cf062a06540e78dff1d02029404e83210536020203ac54100c600ac027816d00ea37fc117822b010617442b5858f17f6388c93a886d05d60a2415181c10132065c17b8c73088e00bc014948910f24a2c47e808a810701d46ff8063015a030404181cf0ade0eb4207829b0ca6043442c407580c602b40608083039e164497e80750ade04dc68e8146815b020c031802b02da0184999807b045e164405a84448107018c01581cf02da01842e985d90472030c03d820108fe21b404184d90c364bc4443408382da4ccc0318061053621640cd83c5015d018e0e7816d00c2020c031933300f608ac04b817680c702b404180630b22122c0e1844502d60134a7d40ad8106073c6ff8077045605dc02680d30ba615ba045c2850159020e02681c302da018404185d10bb22b8c222822f02d6022c9624083817202fc1128082817f048414d861a8173070c0e7816d00c221b4707858f09b20a8c443861b05de4bb205ac06102da02d426683ad17f6048c10d40b5887601ec247818c815b44ec5e791428157073c68c858f0add02a62448630814f17a4317409d8ba2165c436409980ee01340e7816d00c201e4204819915c60c842e985d902420a740c54087886a021a042c08501350256962848b1bfd0216109882124fa01b421340819c464cdc30d407f888a01da03ec1a7005621b203bc16d00c201ec13a8dfe80c70184031817680e30a44142837f0505001e118915902f203942558df91bfa44d4003802909ae13248a29157005e046c0f04007984244d41189159042e05e4072853707361a9c64583f5210645840e7815f000e1362031c399071e216414f821c80bf05e431e8b9501c9014e0b680611d460afc17282e10c3500d60ee809a8053460401490e700a63c0c006803500fe026c1218015020a44fa029c02f00ee45cc308915d1a3e00d2024c1dd02da0f6c0384035a11a00d404d824d048601240d64035a11a018c03e4029805e01fc029803500be00048b9802922f606840e24029813602048a7800f24ba4234014843111a2085c041c601069102063088e3722b9017e02f809b00ff18440f2915c80fb06ac01a405f80be45cc03bc0010069017e1219189005e114ca4d913e80a73c0c30888d522b9011e5d2802e806b18448ae402f805e07f4023803522d254b48aa805f038d00d689b80532a5a45540f2803480e74fac946834f0dba0b4a037c0210135017e258802d1df6003c68292a70085015e00a804280a700b40fe404d801206b2017c02f22c5010e0f2809a806b3bec04d8015001e010c86f860b0546029402a821719820144637889d05ee0d7c01a40439df6026c02a81fd002a003c3ce92610f42330402190210376341401a84ab04b633ac062916c80870ec407a8042808f38dc8a34043835a00d2017d1670002075a015c00903b9002e004800a8047069c0ac40098bd2008c0158023009e0ecc1d8802f0086144427480090136119c1d8806d15d500261d8802f0766008c027804309d2144498580bf008e07fc544804d06e22774075897100fa30541b283730012117c855847f03d60b6406b857100ed01361d8802f0046013c93980570bb2117a021c047005e002402180bf009a02a40cd8214809b010c05f804703fe008c2f983b106e601f437d8203182a178c9ef4043849a008c02783b30136011c1d8800900861dec1ba836908ce01b403980951d4a2bba021c023009e011c02485ef013601541c9802f26160ebc2f983b108ce01b40c78043009a017c2738b671a1218448c281f30a8204e2024c09b0762119c1d8806d148d011e2f48053004500be2f4802300a600bc011804f00520d34037804703320db41ba84570136039c1d983b11c7a040428485130a5e01b457a8afd150225ac36d8114808f00bc1d983b1008e01fc0248023009e00bc03780811e7901de1d983af0be600242f7874300ee2a9c5828ad7157e0edc344408181360e3c07383b105320d8c036805f148e275457e8a9f009a18545ef407f805e01bc71e8bae8093008c027802f00de026c1d88049021e0dac23383b100fd01260178081024a14b4024408187660ec4284407f80da291c49c808513a901de3a181611d4901be05f819d03fe043c0378531020d00be03b80bf004617a4004802f01520674029402f876201dc03e8c15017e008c017807f03fe043c2f1820327bd01fe2f480f7004501f605f85e90046002493980ab06e2014e09b805280ef0ec423385e900460934027809b00da291c36a80e7037a00a4101809d140a0af412c81f715020ae4407407387660024040857680bf0ec489b9135089a44f41218a46808f0dbc023810f024a1422023c37506de041a017c3b100120dc41d480a7030619ac230402380460024017811f0252011c05f805700be111c0558371049609ac96281a280bf008c1d8807300be07f2039c023005e047c094804700ae02fc0418127001200a4055893906e2092c15f825504da2a0405a8a05059e20443e3405f8766008c017804702520ec460a805f05aa0b642b8405f87623054017811f004604a41d99305008e015c5c08235024e0ebc2f985ef00e200dc02d805f1bbe278443c887d0fc61eac039816302f2052417b80770e860dcc1f48e411b8501de18580e080e70ebc0f580f9135211fc2228133119e)))) (q (q (ReplayFast.packedGroup 6 0x9c04d409d800234f204cd14501223ed204bc007006d020e01580fe8103157404092e907c64ad2040c3e507d901c6026802f198a017c8ac40538002054c0054047808e1844029843103be3c02023c02b0c22011c218951122f1014e5a59178808f001c308809b037221f43d583ff042e44f461a908a8047020c8a98023076a00048bb804729c2462c0a28029005a014c87580ff00e1011e040804680db01b42e64095804e04ea049c2f9031102461068188811b39ac0c4408ba24e0622043c01901a9007600f801c810b013c017407181ce1b54163830122a6450c1f984b105223064601883711ca01c428c86b4810738dc011405391aa011c0f28190808f014c023915280a700b48a185ff03ca001c8488f07000245dc029800d00260cdc017404783ca026c0168f07001e00048bb8007212213440234081a05a0bd400b802b1e0d01fe0508ef880fb0164028407b8c3200ba03cc203294901de02e824308a604b40b48c0f0125018e0168ee7005a0ec47808d9f03ca3b64a3684430135016e8419155007e4564303805b0ac20c441618289226a0b749b2828524fa20cc213926111f6127c392944300da091a01fc03f061e44d201fc71500c6457401f915700ea20840528217082901d693e929d19b64f6c8a2406380b615841888bcf11fe49f494e8425085210c48a28c8927b6455a02fc05f005e001c8418049228a00a46318897113a498441c806321ba181c343913480c700bc00390830aba016c02491450052318c44b8877084e224c45a9277251e178421484b10c7237e41a3915b288601b41f98063089e3e540b283111df20fe4168406380ba498443b84070cfa109a02fd15522b644d424a80072106157418583ef0af60c7c2bb83df1f29012621f9157000e420c05884ab005e157424d8897075e012447d926122c20c44647940122b5014e1ad802e809b001c8414049a2b609ec0d8403ba6263c0201cc103250249f407e4023aa4e4582005c7210369001e01c800b000e02546ff93590045002e0e7800b000e37fc20780970047002c68c833902ed002e0318007012a37fc0118591075a103c005802b02da3a0437581c3088a00ec14a8535247100ee0318007012a37fc0118591075a05b40058e8100562fec29d853d1bb201d2005c1c3000e37fc0318023012a16441d6840f00c2111429f8e0100160f1a011c1bb0072070c0114039800e02546ff8e23081e165c1d640239a320c5c18a8007012a37fc0318023007210f434e81ad0bde388439c87190f0500e668c8317062a01840b6815b000e02546ff92c500c6165c01c8321054a09f41dc84448073001c1d083c7001206a2011c0231a320c5c18a806102da056c00380951bfe073c0158e81032e02740d683ad064220744ab85f30a26055c29982cb02560ba472384e9162628a44d28a0912e22aec2c083330071008e030816d02b6001c04a8dff00c6074c018802b1d02065c04e81ad075a207402985f31c8e050a003c007071e008c68c831702ed008e003816d00c2008c2e885d30b1e164471183c5007601340b6806110da094c571403b804608b40f28c148047018c003838f072608cc03f83170c6a01e41ba81c300461a746be402387220e3c03181cf054a0202003c00702da018401d821700460bdc19d831b03a60124214802f1d2e15047074049809200ec0b68061009a2b8a024c03b039e018c0b68061000e008c19d831b03a60bdc10b85d30bb2383c2a0808d0e6200bc74b842900f601dc248848f019a08cc3318e2f10da180c26c400780c600ec00981cf02da018402681bb009205fc03e839b07320cec5ca805f041234642078bed0a820eb40d685e90ade074c017809b000e01741c2844d084e21d43de8091016601ec24493450c5901f602680630076073c0b6806100fa4cd404183a102420bb414e823317f6070c5f684d90bb214cc0458ae28107018c026807d266a0a2401d821702da0a94190884300ee09dc04181fb0269020e0dd804d010610740d685e90c59020e21480630026174c03f81d3005e026c9f6805d00da26f4211407f839e020a03ec04d007605b40308e230c36103c5f68121075a0c840d6807704e609dc2f484f2809306ec01d821702da018403c815b05ee0cec18d854103a600bc02e808480770184024834100fa065c0a883210076072a03ec1c300c205b403e815b005601e41e7856b039e012403f802b0bb2030c436807b09b211fc14e803b015d01fe030816d00fa056c0158079079e15ac0318049266a0d0403f83ac80fb00ac0249335068207940b680870ba2174c04e807d00ee1334190841d035a0bb40534087839e00ac024933503ca05b4030808700fa0eb411c80c309b201ec36193450151021e04380630056012499a83410bb201fe03f88cf0a7e0bb421e853300e900e601c8c3a81171964318407f80c62f940e1807e810f073c0248341010715bc0bb40498056018c0b68e230c36012404192ed0b760e841cc82330c060aac18d80aa8107388c02484d5081e186c0b680610812065c090833b0636056c329807704020eb2024c083032e0122041c02b00c6073c0b680870106027419e4083838601840b6807b0186186c01585bb1c464bc420781e5083a01d605381ac80c705b4030806300ea056c0cd808310b20a6c30d8b3102f9020e03a8d1902da) (q (ReplayFast.packedGroup 5 0xd200dc01b001a10fc00083592289006e006809d000606cc00083b3017a007402e80e900420ac42a080b70036021c95c806d0c26029c91040218002002a00ec00d0002543a00dcef9029a3caa006c00d0002031ca914017805601ba006c6190036005c191800d076a011c017401b801a0fdc00d800f000600743d488630002002c11083c2802f005c00e801b001a004400180010f52218c0058221009500761d980550069005e00680110c22005c04d802100aa022443188e7001a00443d288370006039c000800b196204c4255802919a21ad41988072802f00ac050400d801a0654618400d8c32026c010801d002e0c8c000802f00aa01b400180010c22002c78082b1001a0cfa00ecc31098e51aa00bcc310c02000403440058c0201e2001c0050002009400b90dd005e01740228003003a1e9441b803922b2001c841830b28a2457c35185db228a18349b2403980020134161828918b1007600083b303ba0072001c0050002009400b90dd0766001c001805b0bba4582001c005004a00048419159002e43740178045007e45840899145001e3be4015809b0006456a00bc025000a00041d981bd002e02f48a28b7f0092001c0149159191a420a00bc025005e00140228001002e3be401580950136456c02e879b0f7a000c03b80612105005e012802f00ba00140228001281a20dc00b82b322be00e4011830d251a0a140148289048900e60128041076609ea00bc05d002e1ea4431887d281a20dc000946127d6458401486a516fe45149e6827f22b100960028045009e009401c808d012d00e601882af009e00041d980bd001a0504015803d0002368c04c402580020552002c619008a00e40028053004901a6356800a804b00a40128c310646381404b403b810600440094005805e001401d80478c2230c478080470212008a01dc611000a00ea01cc005008a00945bf802f00021844618800b1e0201ac26d84f700560754036803900220c8ca7f808e80731a7c05d810b04a245e41f985410a9213040784005808a009403d80390d4e2dfc34f805d0c3201a4002879b0f3a1e84308927710ca21dc8a683e7279a0fdc0c983c1078617c48bc8635083e12ac132802280d32dfc0078c2e8073011403d8069004a017401c87a5000a1e743d4883724ee1f84054805d009e000461883f707f60c741e18007083e12ac09f826681530174027860d01fa41f4011403980f60114034804f01521834308907d000e008c7548c89085200e2054c00f186101a6191861900520094006873d012d011603486190089029e02783b3017a0532022c00120a2184c0224027a1fa00c48f2401d803a) (ReplayFast.packedGroup 4 0xc016800b009e001c0f2803703a60c2c83a831f0aee00140b3823f0122328c0f18e3518e900160e9814d01263f02001c003009e0e24001800b06b2000c30c861300624884008814d2a1d000e006800b185e076c000801b001a000c0039087002e180402c830b000a51e403e4003801a00240018081005d002600d8601001e00340058007001200840f94009801200bc76c83dd26c90086300806700fd006e0ed8001005e0174006800b000e00dc00d80ff010600ec04d9149089a04f42ae8d09199a033c80e401b8002184400d40178002005c626400d8016451469e800721060c2c006802121b9003600080072106455c017800d00be00a48ac860b00ea4d92010c00122ae00bc003805f210645642ae8c3e803702048b8400d8002451403891568017002c0038037007a00bc000800b032a004c01e809b001a45c43088e3722ad00362ff8355051a0e140e6807e801718341ae8413099a4eea000c00d0001000e00382668003006c0008003242a456c0278189070200c491083f50c2e4874047921e80070004005809d00060ac400380a3013a000c15885410a0a0004a3b802101d200040ec81d30af60c2c8414021805e02140188402803b062483f401b8002002c00680010036013c8ad809d00060ac42a081b322c20c341d9801d0af6))) (q (q (ReplayFast.packedGroup 3 0x15c3d64013800600140068001001e002402e83b100c636fc9d183bf002a12c42bf8029275a2e9418582a30fce0b9a007c00f00c500260038003008600142188003001a0004016805d0762004c83f8ed90012422400a82890546181c0328029004612c40c281f1211d004e2188001005a36f401482a3014a085c00994ff1dfd004e218801518de0b0c89d4001800200b402e91391dfa001c00781e5210e026c18580150c020142006c00300170794009400985864222002c00b000a44cc0028003001600bc019914d000e4204185855d0af6010a002c00b0006013c00290fd004e00b41f5808b03ca3eda002c1890002) (ReplayFast.packedGroup 2 0x4a9404f82fb011633dc40682191d3a3a6407781ec8003000400183b1000e002400e805903ca00b404d8ef5254a208489e860f0486450407092c104f644ea004c007000a000400881bd00060794016809b005e00dc097855d061615ec1388f00800300bc0038003000a0034000800f001200b40098ef5003a)) (q (ReplayFast.packedGroup 1 0x1400580310012007c0034009800600140008613006200440f28fd5029a3fca003c23f031200440048105000e3b7a004c189003208fc082805503ea) (ReplayFast.packedGroup 0 0x600040168613009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42178 : (runProg 6 (evenMask 217) (s42178,get4 s42178 0) p42178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 60] [63] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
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
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h57 h67 h70 h73 h74 h83 h85 h89 h101 h111 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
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
  have good : Claims4 f s42178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,(R Z7299 u101 101),(R u1 Z3 1)⟩,⟨(R u116 Z1030 116),Z4280,(R Z7771 u101 101),(R u116 Z1030 116)⟩,⟨Z1845,Z5145,Z1845,Z1845⟩,⟨(R u116 (R u113 Z2552 113) 116),(R (R Z6418 u83 83) u101 101),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨(R u70 (R Z299 u66 66) 70),Z3672,(R Z7413 u83 83),(R u70 (R Z299 u66 66) 70)⟩,⟨Z1255,Z4484,Z1255,Z1255⟩,⟨(R u112 Z2061 112),Z5453,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2811 u53 53),(R Z6640 u119 119),(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z545,Z3872,(R Z7527 u119 119),Z545⟩,⟨Z1476,Z4652,Z1476,Z1476⟩,⟨Z2229,Z5795,Z2229,Z2229⟩,⟨Z3075,(R (R Z6814 u83 83) u119 119),Z3075,Z3075⟩⟩,⟨⟨Z735,Z4124,(R (R Z7627 u83 83) u119 119),Z735⟩,⟨(R u32 Z1633 32),Z4822,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2352 48),Z6237,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R (R Z3261 u111 111) u119 119),Z7085,(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3524,(R (R Z7324 u83 83) u101 101),(R u1 Z101 1)⟩,⟨(R u21 Z1104 21),Z4338,(R Z7793 u119 119),(R u21 Z1104 21)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5211,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 Z2671 116),(R (R Z6504 u89 89) u101 101),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z336,Z3710,(R Z7443 u89 89),Z336⟩,⟨(R u74 Z1352 74),Z4526,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2121,Z5534,Z2121,Z2121⟩,⟨(R u113 Z2930 113),Z6704,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u74 Z594 74),Z3976,Z7550,(R u74 Z594 74)⟩,⟨(R (R Z1518 u85 85) u89 89),Z4694,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2255 48),Z5836,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3128 u57 57),(R Z6848 u101 101),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R Z772 u111 111),Z4164,(R Z7700 u89 89),(R Z772 u111 111)⟩,⟨(R u96 Z1652 96),Z4904,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),Z6293,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3323,(R Z7105 u83 83),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z185,Z3575,Z7355,Z185⟩,⟨(R u21 Z1161 21),Z4386,(R Z7823 u119 119),(R u21 Z1161 21)⟩,⟨(R u70 Z1969 70),Z5260,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2754,Z6544,Z2754,Z2754⟩⟩,⟨⟨(R u70 Z382 70),Z3764,Z7469,(R u70 Z382 70)⟩,⟨(R (R Z1408 u83 83) u89 89),Z4574,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2168,Z5583,Z2168,Z2168⟩,⟨Z2985,Z6745,Z2985,Z2985⟩⟩,⟨⟨Z634,Z4032,(R (R Z7586 u83 83) u89 89),Z634⟩,⟨(R u96 Z1556 96),Z4736,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2295,Z5966,Z2295,Z2295⟩,⟨Z3156,Z6876,Z3156,Z3156⟩⟩,⟨⟨Z897,Z4202,(R Z7725 u89 89),Z897⟩,⟨(R (R Z1735 u33 33) u50 50),Z5059,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2461 48),(R Z6333 u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3388,Z7136,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3639,(R Z7388 u119 119),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u32 Z1215 32),Z4438,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2025 u101 101) u111 111),Z5293,(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨Z2780,Z6591,Z2780,Z2780⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3842,(R Z7494 u83 83),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1440 96),Z4618,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2199,Z5704,Z2199,Z2199⟩,⟨(R u51 Z3016 51),Z6790,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R Z670 u73 73),Z4078,(R Z7604 u83 83),(R Z670 u73 73)⟩,⟨(R u32 Z1582 32),Z4767,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2315,Z6114,Z2315,Z2315⟩,⟨Z3206,(R Z7064 u119 119),Z3206,Z3206⟩⟩,⟨⟨(R u51 Z943 51),Z4236,(R Z7745 u101 101),(R u51 Z943 51)⟩,⟨(R u51 Z1782 51),Z5091,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2485 112),(R Z6370 u101 101),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3445,Z7155,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3496,Z7306,(R u65 Z30 65)⟩,⟨(R Z1036 u83 83),Z4292,(R Z7775 u101 101),(R Z1036 u83 83)⟩,⟨(R u116 Z1850 116),Z5160,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2556 113),(R Z6430 u83 83),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z310,Z3679,(R Z7418 u83 83),Z310⟩,⟨Z1307,Z4492,Z1307,Z1307⟩,⟨(R u112 Z2070 112),Z5478,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2862 u52 52),(R Z6676 u119 119),(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3876,Z7532,(R (R Z560 u67 67) u73 73)⟩,⟨(R u21 Z1481 21),Z4662,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R Z2236 u111 111),Z5805,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u116 Z3086 116),(R Z6829 u89 89),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z739,Z4136,(R Z7631 u83 83),Z739⟩,⟨(R u32 Z1638 32),Z4851,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2362 48),(R Z6250 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7090,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z141,Z3533,(R Z7329 u83 83),Z141⟩,⟨(R u70 Z1137 70),Z4348,(R Z7798 u101 101),(R u70 Z1137 70)⟩,⟨Z1924,Z5227,Z1924,Z1924⟩,⟨(R u116 (R Z2675 u115 115) 116),(R (R Z6518 u89 89) u119 119),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨(R Z347 u67 67),Z3719,Z7451,(R Z347 u67 67)⟩,⟨Z1362,Z4538,Z1362,Z1362⟩,⟨(R Z2135 u73 73),Z5554,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2958,Z6710,Z2958,Z2958⟩⟩,⟨⟨(R u74 Z606 74),Z3986,Z7560,(R u74 Z606 74)⟩,⟨(R u32 Z1522 32),Z4702,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2266,Z5858,Z2266,Z2266⟩,⟨Z3133,Z6854,Z3133,Z3133⟩⟩,⟨⟨Z777,Z4172,(R Z7704 u89 89),Z777⟩,⟨(R u96 Z1656 96),Z4926,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2404 48),(R Z6299 u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3327,(R (R Z7120 u89 89) u101 101),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3613,Z7361,(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4394,(R Z7829 u119 119),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1981,Z5264,Z1981,Z1981⟩,⟨(R (R Z2759 u50 50) u53 53),Z6560,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z389,Z3816,Z7473,Z389⟩,⟨(R (R Z1412 u83 83) u89 89),Z4586,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u74 Z2172 74),Z5597,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2993,(R Z6768 u89 89),Z2993,Z2993⟩⟩,⟨⟨(R Z643 u9 9),Z4046,(R Z7590 u83 83),(R Z643 u9 9)⟩,⟨(R u96 Z1560 96),Z4746,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2303,(R Z5998 u101 101),Z2303,Z2303⟩,⟨Z3175,(R Z6880 u119 119),Z3175,Z3175⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4212,(R (R Z7729 u89 89) u119 119),(R (R Z907 u17 17) u50 50)⟩,⟨Z1750,Z5063,Z1750,Z1750⟩,⟨(R u48 Z2467 48),Z6340,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3395,(R Z7141 u119 119),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3653,Z7395,(R u70 Z277 70)⟩,⟨(R u32 Z1221 32),Z4450,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2030,Z5305,Z2030,Z2030⟩,⟨Z2784,Z6600,Z2784,Z2784⟩⟩,⟨⟨Z517,Z3854,(R Z7499 u83 83),Z517⟩,⟨(R u96 Z1450 96),Z4626,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2205,Z5720,Z2205,Z2205⟩,⟨Z3026,(R Z6795 u89 89),Z3026,Z3026⟩⟩,⟨⟨(R Z695 u6 6),Z4090,(R (R Z7609 u83 83) u101 101),(R Z695 u6 6)⟩,⟨(R u96 Z1602 96),Z4771,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2328,(R Z6119 u83 83),Z2328,Z2328⟩,⟨Z3211,Z7068,Z3211,Z3211⟩⟩,⟨⟨(R u51 Z955 51),Z4244,Z7752,(R u51 Z955 51)⟩,⟨Z1796,Z5110,Z1796,Z1796⟩,⟨(R u113 Z2509 113),(R Z6386 u119 119),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3451,Z7164,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3510,(R Z7312 u101 101),(R u1 Z45 1)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4302,Z7780,(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R u116 Z1856 116),Z5178,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u51 (R u49 Z2587 49) 51),(R (R Z6435 u83 83) u119 119),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z322,Z3688,(R Z7422 u83 83),Z322⟩,⟨Z1316,Z4506,Z1316,Z1316⟩,⟨(R u112 Z2076 112),Z5486,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u116 Z2878 116),Z6688,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z565,Z3880,Z7537,Z565⟩,⟨(R u21 Z1486 21),Z4674,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R Z2241 u111 111),Z5812,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u116 Z3098 116),(R (R Z6835 u89 89) u119 119),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z747,Z4148,(R Z7690 u89 89),Z747⟩,⟨(R u96 Z1644 96),Z4863,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),Z6274,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7096 u83 83) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z152,Z3555,(R Z7344 u89 89),Z152⟩,⟨(R u70 Z1141 70),Z4358,(R Z7809 u101 101),(R u70 Z1141 70)⟩,⟨Z1930,Z5234,Z1930,Z1930⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z6525 u89 89),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R Z352 u67 67),Z3741,(R Z7457 u119 119),(R Z352 u67 67)⟩,⟨Z1375,Z4550,Z1375,Z1375⟩,⟨Z2144,Z5561,Z2144,Z2144⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6735 u83 83),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z620,Z4002,Z7566,Z620⟩,⟨(R u32 Z1532 32),Z4720,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2275 112),Z5871,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3141,(R (R Z6859 u101 101) u119 119),Z3141,Z3141⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4182,(R (R Z7710 u89 89) u101 101),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4991,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2408 48),Z6313,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3334,(R Z7125 u89 89),Z3334,Z3334⟩⟩⟩,⟨⟨⟨Z194,Z3617,(R Z7366 u119 119),Z194⟩,⟨(R (R Z1199 u83 83) u119 119),Z4406,Z7847,(R (R Z1199 u83 83) u119 119)⟩,⟨Z1992,Z5272,Z1992,Z1992⟩,⟨Z2769,(R Z6569 u101 101),Z2769,Z2769⟩⟩,⟨⟨Z398,Z3825,(R Z7483 u119 119),Z398⟩,⟨(R u32 Z1419 32),Z4594,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2179,Z5659,Z2179,Z2179⟩,⟨Z2997,(R Z6775 u119 119),Z2997,Z2997⟩⟩,⟨⟨Z653,Z4056,(R Z7595 u83 83),Z653⟩,⟨(R u32 Z1574 32),Z4757,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2307,Z6018,Z2307,Z2307⟩,⟨Z3181,Z7054,Z3181,Z3181⟩⟩,⟨⟨Z927,Z4220,(R Z7733 u101 101),Z927⟩,⟨(R Z1761 u66 66),Z5067,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2477 112),Z6347,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3425,(R Z7145 u101 101),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3660,(R Z7403 u101 101),(R u70 Z287 70)⟩,⟨(R u96 Z1236 96),Z4462,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2039 48),Z5312,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u51 Z2794 51),(R (R Z6613 u101 101) u119 119),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z529,Z3862,(R (R Z7514 u89 89) u101 101),Z529⟩,⟨(R u96 Z1457 96),Z4634,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2212,Z5743,Z2212,Z2212⟩,⟨Z3035,Z6804,Z3035,Z3035⟩⟩,⟨⟨(R u74 Z704 74),Z4100,(R (R Z7614 u83 83) u119 119),(R u74 Z704 74)⟩,⟨(R u96 Z1606 96),Z4779,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2343 u101 101) u111 111),(R Z6138 u101 101),(R (R Z2343 u101 101) u111 111),(R (R Z2343 u101 101) u111 111)⟩,⟨Z3228,Z7073,Z3228,Z3228⟩⟩,⟨⟨Z990,Z4258,Z7761,Z990⟩,⟨(R (R Z1817 u67 67) u115 115),Z5137,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u113 Z2517 113),Z6398,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3456,(R Z7168 u119 119),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3517,Z7319,(R u1 Z91 1)⟩,⟨(R u21 Z1096 21),Z4318,Z7789,(R u21 Z1096 21)⟩,⟨(R u116 Z1863 116),Z5186,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6494 u89 89),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z329,Z3703,(R Z7437 u89 89),Z329⟩,⟨(R Z1333 u10 10),Z4514,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5505,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2890 u119 119),(R Z6697 u119 119),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R Z588 u10 10),Z3884,(R Z7544 u101 101),(R Z588 u10 10)⟩,⟨(R (R Z1513 u85 85) u89 89),Z4686,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2248 48),Z5816,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3109,(R Z6840 u101 101),Z3109,Z3109⟩⟩,⟨⟨Z762,Z4156,(R Z7695 u89 89),Z762⟩,⟨(R u96 Z1648 96),Z4879,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),Z6285,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3318,(R Z7100 u83 83),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z161,Z3561,(R Z7350 u89 89),Z161⟩,⟨(R u21 Z1151 21),Z4374,(R (R Z7814 u101 101) u119 119),(R u21 Z1151 21)⟩,⟨Z1962,Z5253,Z1962,Z1962⟩,⟨Z2734,Z6536,Z2734,Z2734⟩⟩,⟨⟨(R Z377 u6 6),Z3760,(R (R Z7464 u101 101) u119 119),(R Z377 u6 6)⟩,⟨Z1385,Z4566,Z1385,Z1385⟩,⟨(R Z2162 u10 10),Z5577,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2978,(R Z6740 u101 101),Z2978,Z2978⟩⟩,⟨⟨Z627,Z4020,(R (R Z7581 u83 83) u89 89),Z627⟩,⟨(R u96 Z1546 96),Z4730,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2285 112),Z5934,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3152,(R Z6865 u119 119),Z3152,Z3152⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4192,(R Z7716 u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1725,Z5055,Z1725,Z1725⟩,⟨(R u48 Z2456 48),Z6324,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3339,Z7130,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3632,(R (R Z7373 u101 101) u119 119),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1206 32),Z4422,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1998,Z5287,Z1998,Z1998⟩,⟨Z2776,Z6584,Z2776,Z2776⟩⟩,⟨⟨(R u74 Z501 74),Z3829,(R (R Z7490 u83 83) u89 89),(R u74 Z501 74)⟩,⟨(R u32 Z1426 32),Z4606,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2183,Z5686,Z2183,Z2183⟩,⟨Z3005,(R Z6780 u83 83),Z3005,Z3005⟩⟩,⟨⟨(R Z665 u73 73),Z4066,(R Z7600 u83 83),(R Z665 u73 73)⟩,⟨(R u32 Z1578 32),Z4762,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2311,Z6109,Z2311,Z2311⟩,⟨Z3190,Z7059,Z3190,Z3190⟩⟩,⟨⟨(R Z933 u66 66),Z4228,Z7739,(R Z933 u66 66)⟩,⟨Z1770,Z5071,Z1770,Z1770⟩,⟨(R u112 Z2481 112),Z6361,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3433,(R Z7150 u101 101),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z3666,Z7408,(R u70 (R Z294 u66 66) 70)⟩,⟨(R u96 Z1244 96),Z4476,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2047 48),Z5423,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u51 Z2804 51),(R Z6622 u101 101),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨(R Z536 u9 9),Z3868,(R Z7521 u89 89),(R Z536 u9 9)⟩,⟨(R u21 Z1471 21),Z4644,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2219,Z5749,Z2219,Z2219⟩,⟨(R Z3049 u115 115),(R Z6809 u83 83),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z4114,(R (R Z7623 u83 83) u119 119),(R u74 (R u70 Z714 70) 74)⟩,⟨(R u32 Z1627 32),Z4802,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2348,(R Z6155 u119 119),Z2348,Z2348⟩,⟨Z3236,Z7080,Z3236,Z3236⟩⟩,⟨⟨(R Z1014 u52 52),Z4270,Z7766,(R Z1014 u52 52)⟩,⟨Z1833,Z5141,Z1833,Z1833⟩,⟨(R (R u113 Z2521 113) u115 115),(R Z6413 u83 83),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3463,(R Z7294 u83 83),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,Z7300,(R u1 Z4 1)⟩,⟨(R u116 Z1031 116),Z4282,(R (R Z7772 u101 101) u119 119),(R u116 Z1031 116)⟩,⟨Z1846,Z5146,Z1846,Z1846⟩,⟨(R u113 Z2553 113),(R (R Z6419 u83 83) u101 101),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3674,(R Z7414 u83 83),Z300⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4486,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2064 112),Z5459,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2840,Z6644,Z2840,Z2840⟩⟩,⟨⟨Z548,Z3873,Z7529,Z548⟩,⟨(R u21 Z1477 21),Z4654,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2230,Z5801,Z2230,Z2230⟩,⟨(R Z3077 u52 52),(R Z6815 u83 83),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z736,Z4126,(R (R Z7628 u83 83) u119 119),Z736⟩,⟨(R u32 Z1634 32),Z4838,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2359 48),(R Z6242 u83 83),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R (R Z3262 u111 111) u119 119),Z7086,(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3525,(R Z7325 u83 83),(R u1 Z102 1)⟩,⟨(R Z1121 u6 6),Z4340,Z7794,(R Z1121 u6 6)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5217,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u116 Z2672 116),(R Z6508 u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z341,Z3715,Z7448,Z341⟩,⟨(R u74 Z1353 74),Z4530,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2131 u73 73),Z5537,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u113 Z2933 113),Z6705,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u74 Z595 74),Z3978,Z7551,(R u74 Z595 74)⟩,⟨Z1519,Z4696,Z1519,Z1519⟩,⟨(R u48 Z2259 48),Z5837,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3130 u53 53) u57 57),Z6851,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z773 u111 111),Z4166,(R (R Z7701 u89 89) u119 119),(R Z773 u111 111)⟩,⟨(R u96 Z1653 96),Z4910,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2399,Z6294,Z2399,Z2399⟩,⟨Z3324,(R Z7106 u83 83),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z186,Z3579,(R Z7358 u119 119),Z186⟩,⟨(R u21 Z1164 21),Z4388,Z7825,(R u21 Z1164 21)⟩,⟨(R u70 Z1970 70),Z5261,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R (R Z2755 u50 50) u53 53),Z6552,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u70 Z383 70),Z3787,(R Z7470 u119 119),(R u70 Z383 70)⟩,⟨(R Z1409 u89 89),Z4578,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u74 Z2169 74),Z5584,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2988,Z6746,Z2988,Z2988⟩⟩,⟨⟨Z638,Z4034,(R (R Z7587 u83 83) u89 89),Z638⟩,⟨(R u96 Z1557 96),Z4737,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2300,Z5970,Z2300,Z2300⟩,⟨Z3157,Z6877,Z3157,Z3157⟩⟩,⟨⟨Z900,Z4204,(R Z7726 u89 89),Z900⟩,⟨(R (R Z1736 u33 33) u50 50),Z5060,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2462 48),(R Z6334 u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3392,(R Z7137 u101 101),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3641,Z7390,(R u65 Z231 65)⟩,⟨(R u32 Z1216 32),Z4440,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2027 u101 101) u111 111) u119 119),Z5298,(R (R (R Z2027 u101 101) u111 111) u119 119),(R (R (R Z2027 u101 101) u111 111) u119 119)⟩,⟨Z2781,Z6592,Z2781,Z2781⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3847,(R Z7496 u83 83),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1444 96),Z4620,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2202,Z5706,Z2202,Z2202⟩,⟨(R u51 Z3017 51),Z6791,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z671,Z4080,(R (R Z7605 u83 83) u101 101),Z671⟩,⟨(R u96 Z1599 96),Z4768,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2318,Z6115,Z2318,Z2318⟩,⟨Z3207,Z7065,Z3207,Z3207⟩⟩,⟨⟨(R u51 Z945 51),Z4238,(R Z7746 u101 101),(R u51 Z945 51)⟩,⟨(R u51 Z1784 51),Z5097,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 (R Z2487 u111 111) 112),(R Z6372 u101 101),(R u112 (R Z2487 u111 111) 112),(R u112 (R Z2487 u111 111) 112)⟩,⟨Z3446,Z7156,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3500,(R Z7307 u83 83),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u21 Z1044 21),Z4294,Z7777,(R u21 Z1044 21)⟩,⟨(R u116 Z1852 116),Z5164,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2557 113),(R Z6432 u83 83),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z317,Z3680,(R (R Z7419 u83 83) u119 119),Z317⟩,⟨Z1309,Z4494,Z1309,Z1309⟩,⟨(R u112 Z2071 112),Z5479,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2864,Z6680,Z2864,Z2864⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3877,Z7534,(R (R Z562 u67 67) u73 73)⟩,⟨(R u21 Z1483 21),Z4666,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R Z2237 u111 111),Z5807,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u116 Z3087 116),(R Z6830 u89 89),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z740,Z4138,(R Z7632 u83 83),Z740⟩,⟨(R u32 Z1639 32),Z4854,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2363 48),(R Z6252 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7091 u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z146,Z3536,(R Z7330 u83 83),Z146⟩,⟨(R u70 Z1138 70),Z4350,(R (R Z7799 u101 101) u119 119),(R u70 Z1138 70)⟩,⟨Z1925,Z5230,Z1925,Z1925⟩,⟨(R u116 (R Z2676 u115 115) 116),(R (R Z6519 u89 89) u119 119),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨(R Z348 u67 67),Z3725,Z7452,(R Z348 u67 67)⟩,⟨Z1368,Z4542,Z1368,Z1368⟩,⟨Z2136,Z5555,Z2136,Z2136⟩,⟨Z2959,Z6712,Z2959,Z2959⟩⟩,⟨⟨(R u74 Z607 74),Z3990,(R Z7561 u119 119),(R u74 Z607 74)⟩,⟨(R u32 Z1523 32),Z4710,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2269 112),Z5864,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3134,Z6855,Z3134,Z3134⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4174,(R (R Z7705 u89 89) u101 101),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1657 96),Z4929,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2405 48),(R Z6306 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3328,(R Z7121 u89 89),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3614,(R Z7362 u101 101),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z4398,Z7832,(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z1989,Z5265,Z1989,Z1989⟩,⟨Z2763,Z6564,Z2763,Z2763⟩⟩,⟨⟨(R u70 Z391 70),Z3817,(R Z7479 u119 119),(R u70 Z391 70)⟩,⟨Z1413,Z4588,Z1413,Z1413⟩,⟨Z2176,Z5603,Z2176,Z2176⟩,⟨Z2994,Z6770,Z2994,Z2994⟩⟩,⟨⟨(R Z644 u9 9),Z4050,(R Z7592 u83 83),(R Z644 u9 9)⟩,⟨(R u96 Z1561 96),Z4751,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2304,Z6012,Z2304,Z2304⟩,⟨Z3176,Z6882,Z3176,Z3176⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4214,(R Z7730 u89 89),(R (R Z908 u17 17) u50 50)⟩,⟨Z1755,Z5064,Z1755,Z1755⟩,⟨(R u48 Z2468 48),Z6342,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3397,Z7142,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3654,Z7397,(R u70 Z281 70)⟩,⟨(R u96 Z1229 96),Z4452,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2032 48),Z5306,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2785,(R Z6602 u101 101),Z2785,Z2785⟩⟩,⟨⟨Z518,Z3859,(R Z7500 u83 83),Z518⟩,⟨(R u96 Z1451 96),Z4628,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2208,Z5724,Z2208,Z2208⟩,⟨Z3029,(R Z6798 u101 101),Z3029,Z3029⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z4092,(R (R Z7610 u83 83) u101 101),(R (R Z697 u6 6) u10 10)⟩,⟨(R u96 Z1603 96),Z4773,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2331,(R Z6120 u83 83),Z2331,Z2331⟩,⟨Z3222,(R Z7069 u83 83),Z3222,Z3222⟩⟩,⟨⟨(R u51 Z956 51),Z4246,Z7753,(R u51 Z956 51)⟩,⟨(R Z1812 u115 115),Z5122,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u113 Z2510 113),(R Z6388 u119 119),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3452,Z7165,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u6 6) u10 10),Z3512,Z7313,(R (R Z61 u6 6) u10 10)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4306,Z7781,(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R u116 Z1858 116),Z5183,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R (R Z6436 u83 83) u119 119),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z323,Z3697,(R Z7434 u89 89),Z323⟩,⟨Z1322,Z4508,Z1322,Z1322⟩,⟨Z2079,Z5487,Z2079,Z2079⟩,⟨(R u116 Z2879 116),(R Z6692 u119 119),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z574,Z3881,Z7538,Z574⟩,⟨Z1489,Z4676,Z1489,Z1489⟩,⟨Z2242,Z5813,Z2242,Z2242⟩,⟨Z3101,(R Z6836 u89 89),Z3101,Z3101⟩⟩,⟨⟨Z748,Z4150,(R Z7692 u89 89),Z748⟩,⟨(R u96 Z1645 96),Z4871,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),Z6276,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7097 u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z158,Z3557,(R (R Z7345 u89 89) u101 101),Z158⟩,⟨(R Z1143 u85 85),Z4362,(R Z7811 u101 101),(R Z1143 u85 85)⟩,⟨Z1932,Z5236,Z1932,Z1932⟩,⟨(R u116 Z2680 116),(R Z6528 u89 89),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z353,Z3756,Z7458,Z353⟩,⟨Z1376,Z4558,Z1376,Z1376⟩,⟨Z2150,Z5562,Z2150,Z2150⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6737 u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z621,Z4006,(R (R Z7578 u83 83) u89 89),Z621⟩,⟨(R u32 Z1533 32),Z4722,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2279 112),Z5872,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3145,(R Z6860 u101 101),Z3145,Z3145⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4184,(R (R Z7711 u89 89) u101 101),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5001,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2409 48),Z6314,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3335,(R Z7126 u89 89),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3618,Z7367,(R u1 Z205 1)⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z4410,(R Z7849 u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z1993,Z5280,Z1993,Z1993⟩,⟨Z2771,(R Z6572 u101 101),Z2771,Z2771⟩⟩,⟨⟨Z404,Z3826,(R Z7484 u119 119),Z404⟩,⟨(R u32 Z1420 32),Z4600,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2180 74),Z5662,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2998,Z6776,Z2998,Z2998⟩⟩,⟨⟨Z654,Z4058,(R Z7596 u83 83),Z654⟩,⟨(R u32 Z1575 32),Z4759,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2308,Z6022,Z2308,Z2308⟩,⟨Z3182,(R Z7055 u83 83),Z3182,Z3182⟩⟩,⟨⟨(R Z930 u66 66),Z4222,Z7736,(R Z930 u66 66)⟩,⟨(R Z1762 u66 66),Z5068,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2478 112),Z6348,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3427,(R Z7147 u101 101),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3661,Z7404,(R u70 Z288 70)⟩,⟨(R u96 Z1238 96),Z4466,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2041 48),Z5362,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2795,(R (R Z6614 u101 101) u119 119),Z2795,Z2795⟩⟩,⟨⟨Z531,Z3863,(R Z7515 u89 89),Z531⟩,⟨(R u96 Z1458 96),Z4638,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2214,Z5744,Z2214,Z2214⟩,⟨Z3044,Z6805,Z3044,Z3044⟩⟩,⟨⟨(R u70 Z705 70),Z4102,(R Z7615 u83 83),(R u70 Z705 70)⟩,⟨(R u96 Z1607 96),Z4780,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2344 u111 111),Z6152,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3233,(R Z7074 u101 101),Z3233,Z3233⟩⟩,⟨⟨Z991,Z4260,(R Z7763 u119 119),Z991⟩,⟨Z1818,Z5138,Z1818,Z1818⟩,⟨(R u113 Z2518 113),Z6400,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3458,(R Z7169 u119 119),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3519,(R (R Z7321 u83 83) u89 89),(R u1 Z92 1)⟩,⟨(R u21 Z1099 21),Z4322,Z7790,(R u21 Z1099 21)⟩,⟨(R u116 Z1864 116),Z5192,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R u51 Z2600 51) u52 52),(R Z6496 u89 89),(R (R u51 Z2600 51) u52 52),(R (R u51 Z2600 51) u52 52)⟩⟩,⟨⟨Z330,Z3704,(R (R Z7440 u89 89) u119 119),Z330⟩,⟨(R u74 Z1347 74),Z4518,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5508,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2921 113),(R Z6698 u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z590,Z3885,(R Z7545 u101 101),Z590⟩,⟨(R (R Z1514 u85 85) u89 89),Z4688,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2249 48),Z5819,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3115,(R Z6844 u119 119),Z3115,Z3115⟩⟩,⟨⟨Z764,Z4158,(R Z7696 u89 89),Z764⟩,⟨(R u96 Z1649 96),Z4900,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),Z6286,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3319,(R Z7102 u83 83),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z164,Z3564,(R Z7351 u89 89),Z164⟩,⟨(R u21 Z1152 21),Z4378,(R Z7815 u101 101),(R u21 Z1152 21)⟩,⟨(R u70 Z1963 70),Z5257,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2748,(R Z6538 u101 101),Z2748,Z2748⟩⟩,⟨⟨Z378,Z3761,(R Z7465 u101 101),Z378⟩,⟨Z1396,Z4568,Z1396,Z1396⟩,⟨Z2164,Z5579,Z2164,Z2164⟩,⟨Z2979,Z6741,Z2979,Z2979⟩⟩,⟨⟨Z628,Z4022,(R (R Z7583 u83 83) u89 89),Z628⟩,⟨(R u96 Z1547 96),Z4732,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2286 112),Z5943,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3153,Z6866,Z3153,Z3153⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4194,(R Z7717 u89 89),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1727,Z5056,Z1727,Z1727⟩,⟨(R u48 Z2457 48),Z6329,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3352,(R Z7133 u119 119),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3633,(R Z7376 u101 101),(R u1 Z212 1)⟩,⟨(R u32 Z1209 32),Z4426,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2002,Z5288,Z2002,Z2002⟩,⟨Z2777,(R Z6586 u119 119),Z2777,Z2777⟩⟩,⟨⟨(R u74 Z504 74),Z3830,(R Z7491 u83 83),(R u74 Z504 74)⟩,⟨(R u32 Z1430 32),Z4610,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2189,Z5692,Z2189,Z2189⟩,⟨Z3006,(R Z6785 u101 101),Z3006,Z3006⟩⟩,⟨⟨(R Z666 u73 73),Z4068,(R (R Z7601 u83 83) u119 119),(R Z666 u73 73)⟩,⟨(R u32 Z1579 32),Z4763,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2312,Z6110,Z2312,Z2312⟩,⟨Z3191,(R Z7060 u101 101),Z3191,Z3191⟩⟩,⟨⟨(R Z934 u66 66),Z4230,Z7740,(R Z934 u66 66)⟩,⟨Z1772,Z5072,Z1772,Z1772⟩,⟨(R u112 Z2482 112),Z6362,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3434,(R Z7151 u101 101),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z3668,Z7409,(R u70 (R Z295 u66 66) 70)⟩,⟨(R u96 Z1245 96),Z4478,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2048 48),Z5427,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u51 Z2805 51),(R Z6624 u101 101),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z537,Z3869,Z7522,Z537⟩,⟨Z1472,Z4646,Z1472,Z1472⟩,⟨Z2223,Z5760,Z2223,Z2223⟩,⟨(R Z3051 u115 115),(R (R Z6810 u83 83) u101 101),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z4116,(R Z7624 u83 83),(R u74 (R u70 Z715 70) 74)⟩,⟨(R u32 Z1628 32),Z4808,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2349 48),(R Z6156 u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3250,Z7081,Z3250,Z3250⟩⟩,⟨⟨Z1027,Z4274,Z7767,Z1027⟩,⟨(R Z1839 u52 52),Z5142,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z6414 u83 83),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3464,(R Z7296 u89 89),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3493,(R Z7303 u119 119),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u116 Z1034 116),Z4284,(R Z7773 u101 101),(R u116 Z1034 116)⟩,⟨(R u116 Z1847 116),Z5147,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2554 113),(R (R Z6420 u83 83) u101 101),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z308,Z3675,(R (R Z7415 u83 83) u101 101),Z308⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4488,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),Z5473,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2843,Z6650,Z2843,Z2843⟩⟩,⟨⟨Z557,Z3874,Z7530,Z557⟩,⟨Z1478,Z4656,Z1478,Z1478⟩,⟨Z2231,Z5803,Z2231,Z2231⟩,⟨(R Z3078 u52 52),(R Z6816 u83 83),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z737,Z4130,(R (R Z7629 u83 83) u119 119),Z737⟩,⟨(R u32 Z1636 32),Z4848,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2360 48),(R Z6243 u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3264,(R Z7087 u101 101),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3528,(R Z7327 u83 83),(R u1 Z103 1)⟩,⟨(R u70 Z1133 70),Z4342,Z7795,(R u70 Z1133 70)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5223,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u116 Z2673 116),(R Z6516 u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z342,Z3716,(R Z7449 u119 119),Z342⟩,⟨(R Z1355 u89 89),Z4534,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2133 u73 73),Z5538,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u113 Z2936 113),Z6707,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z600,Z3982,(R Z7557 u119 119),Z600⟩,⟨(R u32 Z1520 32),Z4698,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2260 48),Z5845,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6852 u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z774 u111 111),Z4168,(R Z7702 u89 89),(R Z774 u111 111)⟩,⟨(R u96 Z1654 96),Z4916,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2402 48),(R Z6297 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3325,(R Z7118 u89 89),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z187,Z3589,Z7359,Z187⟩,⟨Z1167,Z4390,(R Z7827 u119 119),Z1167⟩,⟨(R Z1971 u101 101),Z5262,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6554 u119 119),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z385,Z3810,Z7471,Z385⟩,⟨(R (R Z1410 u83 83) u89 89),Z4582,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2170,Z5585,Z2170,Z2170⟩,⟨Z2989,Z6765,Z2989,Z2989⟩⟩,⟨⟨(R Z639 u9 9),Z4038,(R Z7588 u83 83),(R Z639 u9 9)⟩,⟨(R u96 Z1558 96),Z4740,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2301,Z5974,Z2301,Z2301⟩,⟨Z3158,(R Z6878 u119 119),Z3158,Z3158⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4206,(R (R Z7727 u89 89) u119 119),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5061,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2465 48),(R Z6335 u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3393,Z7138,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3644,(R Z7392 u119 119),(R u70 Z275 70)⟩,⟨(R u32 Z1218 32),Z4442,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2028 u111 111) u119 119),Z5303,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨Z2782,Z6593,Z2782,Z2782⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3848,(R (R Z7497 u83 83) u119 119),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1445 96),Z4622,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2203,Z5707,Z2203,Z2203⟩,⟨Z3018,Z6792,Z3018,Z3018⟩⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z4082,(R (R Z7607 u83 83) u101 101),(R (R Z692 u6 6) u10 10)⟩,⟨(R u96 Z1600 96),Z4769,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2319,Z6116,Z2319,Z2319⟩,⟨Z3208,Z7066,Z3208,Z3208⟩⟩,⟨⟨(R u51 Z946 51),Z4240,(R Z7747 u101 101),(R u51 Z946 51)⟩,⟨(R u51 Z1785 51),Z5100,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u113 Z2507 113),Z6376,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3447,Z7157,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3505,(R Z7309 u89 89),(R u1 Z38 1)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4296,(R Z7778 u119 119),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1853,Z5167,Z1853,Z1853⟩,⟨(R u113 Z2558 113),(R (R Z6433 u83 83) u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z319,Z3683,(R Z7420 u83 83),Z319⟩,⟨Z1312,Z4498,Z1312,Z1312⟩,⟨(R u112 Z2073 112),Z5480,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2865 u52 52),Z6684,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R Z563 u67 67),Z3878,(R Z7535 u119 119),(R Z563 u67 67)⟩,⟨(R u21 Z1484 21),Z4668,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R Z2238 u111 111),Z5810,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u116 Z3092 116),(R (R Z6831 u89 89) u101 101),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z741,Z4142,(R Z7688 u89 89),Z741⟩,⟨(R u32 Z1642 32),Z4857,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),(R Z6262 u101 101),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7093,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z149,Z3543,(R Z7331 u83 83),Z149⟩,⟨Z1139,Z4352,(R Z7801 u101 101),Z1139⟩,⟨Z1927,Z5231,Z1927,Z1927⟩,⟨(R u116 (R Z2677 u115 115) 116),(R (R Z6520 u89 89) u119 119),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨(R Z349 u67 67),Z3733,(R Z7453 u101 101),(R Z349 u67 67)⟩,⟨Z1371,Z4546,Z1371,Z1371⟩,⟨Z2138,Z5557,Z2138,Z2138⟩,⟨Z2962,Z6732,Z2962,Z2962⟩⟩,⟨⟨Z616,Z3994,(R Z7562 u119 119),Z616⟩,⟨(R u32 Z1530 32),Z4714,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2273 112),Z5865,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3135,(R Z6856 u101 101),Z3135,Z3135⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4178,(R (R (R Z7708 u89 89) u101 101) u119 119),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1658 96),Z4932,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2406 48),(R Z6307 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3331,(R Z7123 u89 89),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3615,Z7363,(R (R Z191 u66 66) u67 67)⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z4402,(R Z7843 u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z1990,Z5266,Z1990,Z1990⟩,⟨Z2764,Z6566,Z2764,Z2764⟩⟩,⟨⟨(R u70 Z392 70),Z3823,Z7480,(R u70 Z392 70)⟩,⟨(R u32 Z1414 32),Z4590,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2177 74),Z5624,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2995,(R Z6771 u101 101),Z2995,Z2995⟩⟩,⟨⟨Z647,Z4052,(R (R Z7593 u83 83) u119 119),Z647⟩,⟨Z1572,Z4753,Z1572,Z1572⟩,⟨Z2305,(R Z6014 u119 119),Z2305,Z2305⟩,⟨Z3179,Z6883,Z3179,Z3179⟩⟩,⟨⟨Z920,Z4216,(R Z7731 u89 89),Z920⟩,⟨Z1759,Z5065,Z1759,Z1759⟩,⟨(R u48 Z2469 48),Z6345,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3399,Z7143,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3656,(R Z7398 u83 83),(R u70 Z282 70)⟩,⟨(R u96 Z1232 96),Z4454,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2035 48),Z5308,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2786,(R Z6604 u101 101),Z2786,Z2786⟩⟩,⟨⟨Z519,Z3860,(R Z7512 u89 89),Z519⟩,⟨(R u96 Z1452 96),Z4630,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2209,Z5727,Z2209,Z2209⟩,⟨Z3031,Z6799,Z3031,Z3031⟩⟩,⟨⟨(R u74 (R u70 Z702 70) 74),Z4094,(R (R Z7611 u83 83) u101 101),(R u74 (R u70 Z702 70) 74)⟩,⟨(R u96 Z1604 96),Z4775,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2340,Z6130,Z2340,Z2340⟩,⟨Z3225,(R Z7071 u89 89),Z3225,Z3225⟩⟩,⟨⟨(R Z957 u17 17),Z4248,(R Z7759 u119 119),(R Z957 u17 17)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5127,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u113 Z2515 113),Z6390,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3454,Z7166,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3514,(R Z7316 u119 119),(R u1 Z89 1)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4310,(R Z7787 u119 119),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1859,Z5184,Z1859,Z1859⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z6444 u83 83),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z326,Z3699,(R Z7435 u89 89),Z326⟩,⟨Z1325,Z4510,Z1325,Z1325⟩,⟨Z2083,Z5501,Z2083,Z2083⟩,⟨Z2882,(R Z6694 u119 119),Z2882,Z2882⟩⟩,⟨⟨(R Z586 u10 10),Z3882,(R Z7539 u101 101),(R Z586 u10 10)⟩,⟨Z1502,Z4678,Z1502,Z1502⟩,⟨(R u48 Z2243 48),Z5814,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3105,(R Z6837 u89 89),Z3105,Z3105⟩⟩,⟨⟨Z749,Z4152,(R (R Z7693 u89 89) u119 119),Z749⟩,⟨(R u96 Z1646 96),Z4875,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),(R Z6278 u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7098 u83 83),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z159,Z3559,(R Z7346 u89 89),Z159⟩,⟨Z1148,Z4366,(R (R Z7812 u101 101) u119 119),Z1148⟩,⟨(R Z1948 u6 6),Z5242,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u113 Z2712 113),(R Z6529 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z374 u6 6),Z3758,Z7459,(R Z374 u6 6)⟩,⟨Z1380,Z4560,Z1380,Z1380⟩,⟨Z2153,Z5564,Z2153,Z2153⟩,⟨(R (R Z2970 u50 50) u57 57),Z6738,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z622,Z4010,(R (R Z7579 u83 83) u89 89),Z622⟩,⟨(R u32 Z1534 32),Z4724,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2280 112),Z5882,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3147,(R Z6861 u101 101),Z3147,Z3147⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4186,(R (R Z7714 u89 89) u119 119),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1712,Z5007,Z1712,Z1712⟩,⟨(R u48 Z2410 48),(R Z6318 u101 101),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3337,Z7128,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3619,Z7368,(R u21 (R u1 Z206 1) 21)⟩,⟨Z1201,Z4414,(R Z7850 u119 119),Z1201⟩,⟨Z1996,Z5283,Z1996,Z1996⟩,⟨Z2774,Z6573,Z2774,Z2774⟩⟩,⟨⟨(R u74 Z497 74),Z3827,(R Z7485 u119 119),(R u74 Z497 74)⟩,⟨(R u32 Z1424 32),Z4602,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2181 74),Z5671,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2999,Z6777,Z2999,Z2999⟩⟩,⟨⟨Z659,Z4062,(R (R Z7597 u83 83) u101 101),Z659⟩,⟨(R u32 Z1576 32),Z4760,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2309,Z6026,Z2309,Z2309⟩,⟨Z3184,(R Z7057 u89 89),Z3184,Z3184⟩⟩,⟨⟨Z931,Z4224,(R Z7737 u119 119),Z931⟩,⟨(R Z1763 u66 66),Z5069,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2479 112),(R Z6349 u83 83),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3428,(R (R Z7148 u101 101) u119 119),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3663,Z7406,(R u70 Z289 70)⟩,⟨(R u96 Z1241 96),Z4470,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2044 48),Z5368,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2796,(R (R Z6616 u101 101) u119 119),Z2796,Z2796⟩⟩,⟨⟨Z532,Z3864,(R (R Z7518 u89 89) u119 119),Z532⟩,⟨Z1463,Z4640,Z1463,Z1463⟩,⟨Z2217,Z5745,Z2217,Z2217⟩,⟨(R Z3046 u115 115),(R (R Z6807 u83 83) u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u70 Z706 70),Z4104,(R Z7616 u83 83),(R u70 Z706 70)⟩,⟨(R u96 Z1608 96),Z4782,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R Z2345 u101 101) u111 111),(R Z6153 u119 119),(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,⟨Z3234,Z7075,Z3234,Z3234⟩⟩,⟨⟨Z992,Z4262,(R Z7764 u119 119),Z992⟩,⟨Z1820,Z5139,Z1820,Z1820⟩,⟨(R u113 Z2519 113),(R (R Z6408 u83 83) u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3460,Z7171,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3521,(R Z7322 u83 83),(R u1 Z99 1)⟩,⟨(R u21 Z1100 21),Z4326,(R Z7791 u119 119),(R u21 Z1100 21)⟩,⟨Z1866,Z5197,Z1866,Z1866⟩,⟨(R u116 Z2668 116),(R Z6497 u89 89),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z334,Z3706,(R Z7441 u89 89),Z334⟩,⟨(R u74 Z1349 74),Z4522,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5524,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2924 113),(R Z6699 u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z591 u10 10),Z3886,Z7547,(R Z591 u10 10)⟩,⟨(R Z1516 u85 85),Z4690,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2253 48),Z5832,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3121,Z6845,Z3121,Z3121⟩⟩,⟨⟨Z767,Z4160,(R (R Z7697 u89 89) u101 101),Z767⟩,⟨(R u96 Z1650 96),Z4902,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),Z6287,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3321,(R (R Z7103 u83 83) u119 119),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z165,Z3566,Z7353,Z165⟩,⟨(R u21 Z1159 21),Z4382,(R Z7816 u101 101),(R u21 Z1159 21)⟩,⟨(R u70 Z1966 70),Z5258,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2749,(R Z6540 u101 101),Z2749,Z2749⟩⟩,⟨⟨(R Z379 u6 6),Z3762,(R Z7466 u101 101),(R Z379 u6 6)⟩,⟨Z1405,Z4570,Z1405,Z1405⟩,⟨(R u74 Z2166 74),Z5580,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2983,Z6743,Z2983,Z2983⟩⟩,⟨⟨Z632,Z4026,(R (R (R Z7584 u83 83) u89 89) u119 119),Z632⟩,⟨(R u96 Z1548 96),Z4733,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2287 112),Z5951,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3154,Z6868,Z3154,Z3154⟩⟩,⟨⟨Z883,Z4196,(R (R Z7723 u89 89) u119 119),Z883⟩,⟨Z1730,Z5057,Z1730,Z1730⟩,⟨(R u48 Z2458 48),Z6330,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3384,Z7134,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3635,Z7381,(R u21 (R u1 Z213 1) 21)⟩,⟨(R u32 Z1210 32),Z4430,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2010,Z5290,Z2010,Z2010⟩,⟨Z2778,(R Z6588 u119 119),Z2778,Z2778⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3831,(R Z7492 u83 83),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1431 32),Z4614,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2193,Z5697,Z2193,Z2193⟩,⟨(R u51 Z3008 51),Z6786,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R Z667 u73 73),Z4070,(R Z7602 u83 83),(R Z667 u73 73)⟩,⟨(R u32 Z1580 32),Z4764,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2313,Z6111,Z2313,Z2313⟩,⟨Z3193,Z7061,Z3193,Z3193⟩⟩,⟨⟨Z941,Z4232,(R Z7741 u101 101),Z941⟩,⟨(R u51 Z1773 51),Z5077,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2483 112),Z6364,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3437,Z7153,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z3670,Z7410,(R u70 (R Z296 u66 66) 70)⟩,⟨(R u96 Z1247 96),Z4480,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2050 48),Z5429,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u51 Z2806 51),(R Z6628 u101 101),(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨(R Z538 u9 9),Z3870,(R Z7523 u101 101),(R Z538 u9 9)⟩,⟨Z1473,Z4648,Z1473,Z1473⟩,⟨Z2224,Z5792,Z2224,Z2224⟩,⟨Z3052,(R Z6811 u83 83),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z716 74),Z4118,(R Z7625 u83 83),(R u74 Z716 74)⟩,⟨(R u32 Z1630 32),Z4811,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2350 48),Z6168,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R (R Z3258 u111 111) u119 119),(R Z7082 u83 83),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨(R u116 Z1028 116),Z4276,Z7768,(R u116 Z1028 116)⟩,⟨Z1840,Z5143,Z1840,Z1840⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z6415 u83 83),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3465,Z7297,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3495,Z7305,(R u65 Z29 65)⟩,⟨(R u116 Z1035 116),Z4290,(R Z7774 u101 101),(R u116 Z1035 116)⟩,⟨Z1848,Z5152,Z1848,Z1848⟩,⟨(R u113 Z2555 113),(R Z6422 u83 83),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z309,Z3677,(R Z7416 u83 83),Z309⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4490,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),Z5477,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2844,(R Z6674 u119 119),Z2844,Z2844⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3875,(R Z7531 u101 101),(R (R Z559 u67 67) u73 73)⟩,⟨(R u21 Z1480 21),Z4658,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2235,Z5804,Z2235,Z2235⟩,⟨(R u116 Z3080 116),(R Z6817 u83 83),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z738,Z4134,(R Z7630 u83 83),Z738⟩,⟨(R u32 Z1637 32),Z4850,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2361 48),(R Z6244 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7088,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3531,(R (R Z7328 u83 83) u119 119),(R u1 Z104 1)⟩,⟨Z1134,Z4346,Z7796,Z1134⟩,⟨(R (R Z1897 u33 33) u53 53),Z5224,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u116 Z2674 116),(R (R Z6517 u89 89) u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z346,Z3718,Z7450,Z346⟩,⟨Z1360,Z4536,Z1360,Z1360⟩,⟨(R Z2134 u73 73),Z5541,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2946,Z6708,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z605 74),Z3984,Z7558,(R u74 Z605 74)⟩,⟨(R u32 Z1521 32),Z4700,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2261 48),Z5846,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3132,Z6853,Z3132,Z3132⟩⟩,⟨⟨(R Z775 u111 111),Z4170,(R Z7703 u89 89),(R Z775 u111 111)⟩,⟨(R u96 Z1655 96),Z4923,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2403 48),(R Z6298 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3326,(R Z7119 u89 89),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3591,Z7360,(R (R Z188 u66 66) u67 67)⟩,⟨Z1173,Z4392,(R Z7828 u119 119),Z1173⟩,⟨Z1977,Z5263,Z1977,Z1977⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6556 u119 119),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z386,Z3813,Z7472,Z386⟩,⟨(R Z1411 u83 83),Z4584,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u74 Z2171 74),Z5586,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2991,(R Z6766 u83 83),Z2991,Z2991⟩⟩,⟨⟨(R Z641 u9 9),Z4042,(R (R Z7589 u83 83) u101 101),(R Z641 u9 9)⟩,⟨(R u96 Z1559 96),Z4743,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2302,Z5990,Z2302,Z2302⟩,⟨Z3163,(R Z6879 u119 119),Z3163,Z3163⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4210,(R (R Z7728 u89 89) u119 119),(R (R Z906 u17 17) u50 50)⟩,⟨Z1749,Z5062,Z1749,Z1749⟩,⟨(R u48 Z2466 48),(R Z6336 u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3394,Z7140,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3651,(R Z7393 u119 119),(R u70 Z276 70)⟩,⟨(R u32 Z1219 32),Z4446,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2029 u101 101) u111 111) u119 119),Z5304,(R (R (R Z2029 u101 101) u111 111) u119 119),(R (R (R Z2029 u101 101) u111 111) u119 119)⟩,⟨Z2783,Z6595,Z2783,Z2783⟩⟩,⟨⟨Z512,Z3849,(R Z7498 u83 83),Z512⟩,⟨(R u96 Z1446 96),Z4624,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2204,Z5712,Z2204,Z2204⟩,⟨(R u51 Z3019 51),(R Z6793 u83 83),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R Z694 u10 10),Z4086,(R (R (R Z7608 u83 83) u101 101) u119 119),(R Z694 u10 10)⟩,⟨(R u96 Z1601 96),Z4770,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2327,(R Z6118 u83 83),Z2327,Z2327⟩,⟨Z3210,Z7067,Z3210,Z3210⟩⟩,⟨⟨(R u51 Z954 51),Z4242,(R Z7750 u119 119),(R u51 Z954 51)⟩,⟨(R Z1787 u33 33),Z5104,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2508 113),Z6384,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3449,(R Z7163 u119 119),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3508,Z7311,(R u1 Z39 1)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4298,Z7779,(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u116 Z1854 116),Z5173,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R (R Z6434 u83 83) u119 119),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z320,Z3684,(R Z7421 u83 83),Z320⟩,⟨Z1314,Z4502,Z1314,Z1314⟩,⟨(R u112 Z2074 112),Z5484,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2866 u52 52),Z6686,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3879,Z7536,(R (R Z564 u67 67) u73 73)⟩,⟨Z1485,Z4670,Z1485,Z1485⟩,⟨(R Z2240 u111 111),Z5811,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u116 Z3093 116),(R Z6834 u89 89),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z743,Z4146,(R (R Z7689 u89 89) u101 101),Z743⟩,⟨(R u96 Z1643 96),Z4858,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),Z6266,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7094,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z151,Z3553,(R Z7343 u89 89),Z151⟩,⟨(R u70 Z1140 70),Z4354,(R (R Z7808 u101 101) u119 119),(R u70 Z1140 70)⟩,⟨Z1929,Z5233,Z1929,Z1929⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z6524 u89 89),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨(R Z351 u67 67),Z3735,Z7454,(R Z351 u67 67)⟩,⟨Z1374,Z4548,Z1374,Z1374⟩,⟨Z2141,Z5558,Z2141,Z2141⟩,⟨Z2965,Z6734,Z2965,Z2965⟩⟩,⟨⟨Z618,Z3998,(R Z7563 u119 119),Z618⟩,⟨(R u32 Z1531 32),Z4718,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2274 112),Z5869,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3139,(R Z6858 u101 101),Z3139,Z3139⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4180,(R (R Z7709 u89 89) u101 101),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4971,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2407 48),Z6310,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3333,(R (R Z7124 u89 89) u119 119),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3616,Z7365,(R Z192 u67 67)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4404,(R Z7844 u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1991,Z5267,Z1991,Z1991⟩,⟨Z2768,Z6568,Z2768,Z2768⟩⟩,⟨⟨(R u70 Z395 70),Z3824,Z7482,(R u70 Z395 70)⟩,⟨(R u32 Z1418 32),Z4592,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2178 74),Z5658,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2996,Z6772,Z2996,Z2996⟩⟩,⟨⟨Z648,Z4054,(R Z7594 u83 83),Z648⟩,⟨(R u32 Z1573 32),Z4756,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2306,(R Z6016 u119 119),Z2306,Z2306⟩,⟨Z3180,Z7053,Z3180,Z3180⟩⟩,⟨⟨Z922,Z4218,(R Z7732 u89 89),Z922⟩,⟨(R Z1760 u66 66),Z5066,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u48 Z2471 48),Z6346,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3424,Z7144,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3658,(R Z7400 u89 89),(R u70 Z283 70)⟩,⟨(R u96 Z1235 96),Z4458,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2038 48),Z5309,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u51 Z2792 51),(R Z6612 u101 101),(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z522,Z3861,(R Z7513 u89 89),Z522⟩,⟨(R u96 Z1456 96),Z4632,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2211,Z5733,Z2211,Z2211⟩,⟨Z3032,(R Z6802 u119 119),Z3032,Z3032⟩⟩,⟨⟨(R u74 Z703 74),Z4098,(R Z7613 u83 83),(R u74 Z703 74)⟩,⟨(R u96 Z1605 96),Z4777,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R Z2342 u101 101) u111 111),Z6133,(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,⟨Z3226,Z7072,Z3226,Z3226⟩⟩,⟨⟨Z989,Z4250,Z7760,Z989⟩,⟨(R (R Z1815 u67 67) u115 115),Z5133,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u113 Z2516 113),Z6393,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3455,(R Z7167 u119 119),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3515,Z7318,(R u1 Z90 1)⟩,⟨Z1095,Z4314,Z7788,Z1095⟩,⟨(R u116 Z1860 116),Z5185,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6448 u83 83),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z328,Z3701,(R (R Z7436 u89 89) u101 101),Z328⟩,⟨(R Z1330 u10 10),Z4512,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2084,Z5504,Z2084,Z2084⟩,⟨(R u116 Z2885 116),(R Z6696 u119 119),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨(R Z587 u10 10),Z3883,(R (R Z7542 u101 101) u119 119),(R Z587 u10 10)⟩,⟨Z1508,Z4682,Z1508,Z1508⟩,⟨(R u48 Z2247 48),Z5815,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3108,Z6839,Z3108,Z3108⟩⟩,⟨⟨Z761,Z4154,(R Z7694 u89 89),Z761⟩,⟨(R u96 Z1647 96),Z4878,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),Z6282,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3317,(R (R Z7099 u83 83) u101 101),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z160,Z3560,(R (R Z7349 u89 89) u119 119),Z160⟩,⟨(R u21 Z1149 21),Z4370,(R (R Z7813 u101 101) u119 119),(R u21 Z1149 21)⟩,⟨(R Z1950 u6 6),Z5247,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R (R (R Z2731 u85 85) u101 101) u119 119),Z6534,(R (R (R Z2731 u85 85) u101 101) u119 119),(R (R (R Z2731 u85 85) u101 101) u119 119)⟩⟩,⟨⟨(R Z375 u6 6),Z3759,Z7460,(R Z375 u6 6)⟩,⟨Z1383,Z4562,Z1383,Z1383⟩,⟨(R Z2159 u10 10),Z5565,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6739,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z626,Z4018,(R (R (R Z7580 u83 83) u89 89) u101 101),Z626⟩,⟨(R u32 Z1535 32),Z4726,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2281 112),Z5895,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3151,Z6864,Z3151,Z3151⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4190,(R Z7715 u89 89),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1723,Z5028,Z1723,Z1723⟩,⟨(R u48 Z2411 48),Z6322,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3338,(R Z7129 u101 101),Z3338,Z3338⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3620,(R Z7370 u101 101),(R u1 Z207 1)⟩,⟨(R u32 Z1203 32),Z4418,(R Z7851 u119 119),(R u32 Z1203 32)⟩,⟨Z1997,Z5284,Z1997,Z1997⟩,⟨Z2775,Z6575,Z2775,Z2775⟩⟩,⟨⟨(R u74 Z498 74),Z3828,Z7487,(R u74 Z498 74)⟩,⟨(R u32 Z1425 32),Z4604,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2182 74),Z5679,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u51 Z3004 51),Z6778,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z660,Z4064,(R Z7598 u83 83),Z660⟩,⟨(R u32 Z1577 32),Z4761,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2310,Z6105,Z2310,Z2310⟩,⟨Z3189,Z7058,Z3189,Z3189⟩⟩,⟨⟨(R Z932 u66 66),Z4226,Z7738,(R Z932 u66 66)⟩,⟨Z1765,Z5070,Z1765,Z1765⟩,⟨(R u112 Z2480 112),(R Z6357 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3432,(R Z7149 u101 101),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3665,(R Z7407 u119 119),(R u70 Z293 70)⟩,⟨(R u96 Z1242 96),Z4474,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2045 48),Z5417,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2797,(R Z6620 u101 101),Z2797,Z2797⟩⟩,⟨⟨(R Z533 u9 9),Z3866,(R Z7520 u89 89),(R Z533 u9 9)⟩,⟨Z1466,Z4642,Z1466,Z1466⟩,⟨Z2218,Z5746,Z2218,Z2218⟩,⟨(R Z3047 u115 115),(R Z6808 u83 83),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z707,Z4110,(R Z7617 u83 83),Z707⟩,⟨Z1624,Z4783,Z1624,Z1624⟩,⟨(R (R Z2347 u101 101) u111 111),(R Z6154 u119 119),(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,⟨Z3235,(R Z7078 u119 119),Z3235,Z3235⟩⟩,⟨⟨(R Z1012 u52 52),Z4266,(R Z7765 u119 119),(R Z1012 u52 52)⟩,⟨Z1822,Z5140,Z1822,Z1822⟩,⟨(R u113 Z2520 113),(R Z6410 u83 83),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3462,Z7172,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3522,(R Z7323 u83 83),(R u1 Z100 1)⟩,⟨(R u21 Z1102 21),Z4334,(R Z7792 u119 119),(R u21 Z1102 21)⟩,⟨Z1873,Z5203,Z1873,Z1873⟩,⟨(R u116 Z2670 116),(R Z6499 u89 89),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z335,Z3708,(R Z7442 u89 89),Z335⟩,⟨(R u74 Z1350 74),Z4524,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2110,Z5531,Z2110,Z2110⟩,⟨(R u113 Z2927 113),(R Z6700 u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u74 Z593 74),Z3974,(R Z7548 u119 119),(R u74 Z593 74)⟩,⟨(R (R Z1517 u85 85) u89 89),Z4692,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2254 48),Z5833,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3127 u53 53) u57 57),Z6846,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z771,Z4162,(R Z7698 u89 89),Z771⟩,⟨(R u96 Z1651 96),Z4903,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),Z6288,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3322,(R Z7104 u83 83),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z184,Z3572,(R Z7354 u101 101),Z184⟩,⟨(R u21 Z1160 21),Z4384,(R Z7817 u101 101),(R u21 Z1160 21)⟩,⟨(R u70 Z1968 70),Z5259,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2750,Z6542,Z2750,Z2750⟩⟩,⟨⟨(R u70 Z380 70),Z3763,(R Z7467 u101 101),(R u70 Z380 70)⟩,⟨(R (R Z1407 u83 83) u89 89),Z4572,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2167,Z5582,Z2167,Z2167⟩,⟨Z2984,(R Z6744 u119 119),Z2984,Z2984⟩⟩,⟨⟨Z633,Z4030,(R (R Z7585 u83 83) u89 89),Z633⟩,⟨(R u96 Z1549 96),Z4734,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2292,Z5958,Z2292,Z2292⟩,⟨Z3155,(R Z6874 u119 119),Z3155,Z3155⟩⟩,⟨⟨Z894,Z4198,(R Z7724 u89 89),Z894⟩,⟨(R (R Z1733 u33 33) u50 50),Z5058,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2460 48),Z6332,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3385,Z7135,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3637,Z7382,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u32 Z1212 32),Z4434,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R Z2024 u101 101) u111 111) u119 119),Z5291,(R (R (R Z2024 u101 101) u111 111) u119 119),(R (R (R Z2024 u101 101) u111 111) u119 119)⟩,⟨Z2779,Z6589,Z2779,Z2779⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3832,(R (R Z7493 u83 83) u101 101),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1432 32),Z4616,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2198,Z5701,Z2198,Z2198⟩,⟨Z3009,(R Z6789 u119 119),Z3009,Z3009⟩⟩,⟨⟨(R Z669 u73 73),Z4074,(R Z7603 u83 83),(R Z669 u73 73)⟩,⟨(R u32 Z1581 32),Z4766,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2314,Z6113,Z2314,Z2314⟩,⟨Z3201,Z7063,Z3201,Z3201⟩⟩,⟨⟨Z942,Z4234,(R (R Z7744 u101 101) u119 119),Z942⟩,⟨(R u51 Z1775 51),Z5083,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2484 112),Z6368,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3439,(R Z7154 u119 119),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z3671,(R (R Z7412 u83 83) u89 89),(R u70 (R Z298 u66 66) 70)⟩,⟨Z1250,Z4482,Z1250,Z1250⟩,⟨(R u112 Z2058 112),Z5430,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2807,Z6636,Z2807,Z2807⟩⟩,⟨⟨Z544,Z3871,Z7524,Z544⟩,⟨(R u21 Z1474 21),Z4650,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2225,Z5794,Z2225,Z2225⟩,⟨(R Z3074 u52 52),(R Z6813 u83 83),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z724,Z4122,(R Z7626 u83 83),Z724⟩,⟨(R u32 Z1632 32),Z4814,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2351 48),Z6234,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3260 u111 111),(R Z7084 u89 89),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z1029,Z4278,(R Z7769 u101 101),Z1029⟩,⟨(R Z1843 u52 52),Z5144,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z6416 u83 83),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3467,Z7298,Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42178 ok42178)
