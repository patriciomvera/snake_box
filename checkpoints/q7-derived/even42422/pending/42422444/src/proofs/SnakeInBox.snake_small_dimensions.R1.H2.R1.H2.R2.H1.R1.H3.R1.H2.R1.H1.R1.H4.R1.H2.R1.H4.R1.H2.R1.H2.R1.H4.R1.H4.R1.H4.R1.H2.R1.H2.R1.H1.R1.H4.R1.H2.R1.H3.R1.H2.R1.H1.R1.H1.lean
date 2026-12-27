import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s33645 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3473761) (lf 1106053) (lf 1106053)) (node (lf 8560081976655523119240) (lf 8043681238323460374586) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8634058124478226456770) (lf 1044909887320178696) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8389533773) (lf 1126008766681628698) (lf 8389533773) (lf 8389533773))) (node (node (lf 95118293049483) (lf 6862891436130552741904) (lf 95118293049483) (lf 95118293049483)) (node (lf 1523892) (lf 9372063014101892137072) (lf 1523892) (lf 1523892)) (node (lf 14027432081) (lf 882782497342177292) (lf 14027432081) (lf 14027432081)) (node (lf 1144050661371592886) (lf 945847188998209574) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 14295670937) (lf 9371927859933582409756) (lf 14295670937) (lf 14295670937)) (node (lf 12685107373) (lf 107762944606230) (lf 12685107373) (lf 12685107373)) (node (lf 8120901705) (lf 78073110413326) (lf 8120901705) (lf 8120901705)) (lf 1056881)) (node (node (lf 270365) (lf 9298140890235679752232) (lf 270365) (lf 270365)) (node (lf 125907840311429) (lf 1044942876494856260) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967070935) (lf 891803990382395414) (lf 14967070935) (lf 14967070935)) (lf 3195179))) (node (node (node (lf 13221798021) (lf 3309933) (lf 13221798021) (lf 13221798021)) (node (lf 4094009381) (lf 7896125307828606435400) (lf 4094009381) (lf 4094009381)) (node (lf 121509793849485) (lf 7305793433487435923464) (lf 121509793849485) (lf 121509793849485)) (node (lf 139654084772014) (lf 7231871364596804927524) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 7527046286980976582788) (lf 8043618164838932889616) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 65424633159703) (lf 1157516372826439688) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410953392339) (lf 9224110704167666089996) (lf 120410953392339) (lf 120410953392339)) (node (lf 2056315) (lf 945863681672626244) (lf 2056315) (lf 2056315))) (node (node (lf 48929945346057) (lf 8043618172535514284062) (lf 48929945346057) (lf 48929945346057)) (node (lf 8523341855) (lf 141298384551962) (lf 8523341855) (lf 8523341855)) (node (lf 67626206978075) (lf 747675611254013966) (lf 67626206978075) (lf 67626206978075)) (lf 3293449)) (node (node (lf 125905424130181) (lf 8043618180232095678508) (lf 125905424130181) (lf 125905424130181)) (node (lf 118210990497927) (lf 141300801110090) (lf 118210990497927) (lf 118210990497927)) (node (lf 2105567) (lf 1044943972181000214) (lf 2105567) (lf 2105567)) (lf 3408193))) (node (node (node (lf 92918464454791) (lf 3375481) (lf 92918464454791) (lf 92918464454791)) (node (lf 11142112670088899641358) (lf 9372062992111659581512) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114912858300559) (lf 9076707886164538376200) (lf 114912858300559) (lf 114912858300559)) (node (lf 8255332435) (lf 8560181053094384680996) (lf 8255332435) (lf 8255332435))) (node (node (lf 113811198697607) (lf 9371765728147973521432) (lf 113811198697607) (lf 113811198697607)) (node (lf 8120639513) (lf 882794047046451212) (lf 8120639513) (lf 8120639513)) (node (lf 14295916741) (lf 9224263826554996965388) (lf 14295916741) (lf 14295916741)) (node (lf 140204578660539) (lf 1044943972986585158) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 6107389979) (lf 9372026940224896368670) (lf 6107389979) (lf 6107389979)) (node (lf 1564861) (lf 8657993754) (lf 1564861) (lf 1564861)) (node (lf 138003407855819) (lf 909805197839646734) (lf 138003407855819) (lf 138003407855819)) (lf 3375385)) (node (node (lf 100067236446375) (lf 9371909854331165917228) (lf 100067236446375) (lf 100067236446375)) (node (lf 99135754527527676485877828) (lf 630578716099051528) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15705342146) (lf 135247850012694) (lf 15705342146) (lf 15705342146)) (lf 3293511))) (node (node (node (lf 7379454317793767399558) (lf 3359103) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7583703081) (lf 9298140914424935563348) (lf 7583703081) (lf 7583703081)) (node (lf 5436465229) (lf 7748272099076415275020) (lf 5436465229) (lf 5436465229)) (node (lf 66528440377399) (lf 1125990074984333348) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 114908697059469) (lf 6863008536317934354460) (lf 114908697059469) (lf 114908697059469)) (node (lf 67624193450011) (lf 882794047180668942) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804250415303) (lf 747675606019391502) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153060609606779068) (lf 9224416987425234813010) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 52228882915343) (lf 8043618178033072422952) (lf 52228882915343) (lf 52228882915343)) (node (lf 1614019) (lf 141298250973220) (lf 1614019) (lf 1614019)) (node (lf 14832853197) (lf 111055640674326) (lf 14832853197) (lf 14832853197)) (lf 3178789)) (node (node (lf 92919941079177) (lf 9298140896832749518900) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 9076437670186895654920) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388457) (lf 1044926379994693658) (lf 132506789388457) (lf 132506789388457)) (lf 3293523)))) (node (node (node (node (lf 1597575) (lf 3162467) (lf 1597575) (lf 1597575)) (node (lf 3959808045) (lf 8043708259921224646714) (lf 3959808045) (lf 3959808045)) (node (lf 8634058124478159274122) (lf 6125057697579801018376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 200119438671948) (lf 1107996566926999578) (lf 200119438671948) (lf 200119438671948))) (node (node (lf 95118293082253) (lf 6862900443329807499280) (lf 95118293082253) (lf 95118293082253)) (node (lf 1387172460931514421) (lf 141300398063649) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1728595) (lf 1044912086343434252) (lf 1728595) (lf 1728595)) (node (lf 66528440393833) (lf 1125991174495961126) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 116558702772356) (lf 7379454321087469649950) (lf 116558702772356) (lf 116558702772356)) (node (lf 12685058205) (lf 141300800765974) (lf 12685058205) (lf 12685058205)) (node (lf 14564384969) (lf 7231862345302922264590) (lf 14564384969) (lf 14564384969)) (lf 2105585)) (node (node (lf 1319069) (lf 9298275998224501112872) (lf 1319069) (lf 1319069)) (node (lf 8412634141899923931268) (lf 1157560357318737988) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967038159) (lf 91267250044950) (lf 14967038159) (lf 14967038159)) (lf 3326251))) (node (node (node (lf 11208351879) (lf 3408241) (lf 11208351879) (lf 11208351879)) (node (lf 103915460010125) (lf 9371864833728054919240) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117504253868195217548) (lf 882780301540491272) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974385) (lf 8560036937906308562980) (lf 1974385) (lf 1974385))) (node (node (lf 43433863553039) (lf 9372080975723843518480) (lf 43433863553039) (lf 43433863553039)) (node (lf 135802102669479) (lf 1157540562082611208) (lf 135802102669479) (lf 135802102669479)) (node (lf 119861130453186) (lf 7748380185467472363532) (lf 119861130453186) (lf 119861130453186)) (node (lf 68727732068443) (lf 9076843027138708570180) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 12416393353) (lf 9371783745845017919518) (lf 12416393353) (lf 12416393353)) (node (lf 17114325179) (lf 141300398063642) (lf 17114325179) (lf 17114325179)) (node (lf 50033349713947) (lf 8560172033800502018062) (lf 50033349713947) (lf 50033349713947)) (lf 3293453)) (node (node (lf 1026915284316102788) (lf 7896125292435443646508) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 963880284776317062) (lf 1157552661676752978) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2105565) (lf 945866977925742614) (lf 2105565) (lf 2105565)) (lf 3522881))) (node (node (node (lf 110512261111943) (lf 3473785) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819226791) (lf 8855419052257054507084) (lf 12819226791) (lf 12819226791)) (node (lf 122609439695047) (lf 9224317867551502254088) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727329415253) (lf 7748542328248197529636) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7600842271574581174410) (lf 9372080980121890029592) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16711622839) (lf 141296640360460) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 9224281840953506480140) (lf 1761367) (lf 1761367)) (node (lf 1144052860663316666) (lf 8560235117180634153034) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10478020867438799962124) (lf 6862963506918730334248) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 2105535) (lf 137449758998554) (lf 2105535) (lf 2105535)) (node (lf 1126021967399051466) (lf 945833994858676238) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3490073)) (node (node (lf 1384489) (lf 9298239971626505338924) (lf 1384489) (lf 1384489)) (node (lf 119310502125765) (lf 7231754255613330292744) (lf 119310502125765) (lf 119310502125765)) (node (lf 127558718357668) (lf 882795691481792538) (lf 127558718357668) (lf 127558718357668)) (lf 3490121))) (node (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (node (lf 11879702673) (lf 9372081013107238862932) (lf 11879702673) (lf 11879702673)) (node (lf 5436448841) (lf 738667307118805004) (lf 5436448841) (lf 5436448841)) (node (lf 65428660084791) (lf 7748515307749944885286) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 114908697043081) (lf 8043618171436002656284) (lf 114908697043081) (lf 114908697043081)) (node (lf 16845889723) (lf 1044913185855119374) (lf 16845889723) (lf 16845889723)) (node (lf 135804653068487) (lf 945833992576483342) (lf 135804653068487) (lf 135804653068487)) (node (lf 14093889002893577273406) (lf 1108013059601760360) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 52231030431767) (lf 7896107275837910876200) (lf 52231030431767) (lf 52231030431767)) (node (lf 1613893) (lf 1157532867514368038) (lf 1613893) (lf 1613893)) (node (lf 16980353237) (lf 135247849275414) (lf 16980353237) (lf 16980353237)) (lf 3326245)) (node (node (lf 101716168335497) (lf 8855337975369133785142) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560226109437932765320) (lf 891787497707847688) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803273) (lf 891820483057057818) (lf 136905372803273) (lf 136905372803273)) (lf 3490133)))) (node (node (node (node (lf 1122437) (lf 3309923) (lf 1122437) (lf 1122437)) (node (lf 19998916652) (lf 9298140900131284402234) (lf 19998916652) (lf 19998916652)) (node (lf 42336231399437) (lf 7748371176069194350600) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175161551) (lf 1108000964973576218) (lf 16175161551) (lf 16175161551))) (node (node (lf 112710479093893) (lf 6346436645261274316816) (lf 112710479093893) (lf 112710479093893)) (node (lf 12685058213) (lf 1157502079175065608) (lf 12685058213) (lf 12685058213)) (node (lf 63228026200147) (lf 6125057699778824273932) (lf 63228026200147) (lf 63228026200147)) (node (lf 113643749955258445950812216) (lf 891820486144081988) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 2080579607) (lf 9297933719155262193694) (lf 2080579607) (lf 2080579607)) (node (lf 4228341815) (lf 141302814277654) (lf 4228341815) (lf 4228341815)) (node (lf 16711885013) (lf 8560027918612425900046) (lf 16711885013) (lf 16711885013)) (lf 3318163)) (node (node (lf 29140078370853) (lf 7527055302971760164908) (lf 29140078370853) (lf 29140078370853)) (node (lf 47834058006599) (lf 945864782056669254) (lf 47834058006599) (lf 47834058006599)) (node (lf 14966972575) (lf 909834881834975254) (lf 14966972575) (lf 14966972575)) (lf 3359031))) (node (node (node (lf 1122313) (lf 3539313) (lf 1122313) (lf 1122313)) (node (lf 103365905588364) (lf 8855401035659521736776) (lf 103365905588364) (lf 103365905588364)) (node (lf 990906280989720716) (lf 7748524298456525225992) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16175145137) (lf 7305793448880598712356) (lf 16175145137) (lf 16175145137))) (node (node (lf 96216999387275) (lf 6862900447727854010392) (lf 96216999387275) (lf 96216999387275)) (node (lf 1107989974287311014) (lf 1157562552315494408) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 64327672045637) (lf 7748515293456293724172) (lf 64327672045637) (lf 64327672045637)) (node (lf 69827243696187) (lf 9224480030123436720196) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 32437673631771) (lf 9371864810638310735902) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819226783) (lf 141300800765978) (lf 12819226783) (lf 12819226783)) (node (lf 104576584825608357357961242) (lf 7453376396575170412558) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293455)) (node (node (lf 30239724216359) (lf 9298077842039919706156) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964805) (lf 141302814376040) (lf 48933166964805) (lf 48933166964805)) (node (lf 1777825) (lf 1126010965704917014) (lf 1777825) (lf 1777825)) (lf 3227973))) (node (node (node (lf 92919001391241) (lf 3219847) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288719405) (lf 9372026965513663807564) (lf 3288719405) (lf 3288719405)) (node (lf 122609439694991) (lf 1107960283043627016) (lf 122609439694991) (lf 122609439694991)) (node (lf 66528305913909) (lf 9224281854147646013476) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9346855575561) (lf 8043492070646436053020) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416524441) (lf 141296773808142) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003847) (lf 1044912087149379596) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615733) (lf 1044946172009840714) (lf 8389615733) (lf 8389615733))) (node (node (lf 12684861581) (lf 8855211866882985787432) (lf 12684861581) (lf 12684861581)) (node (lf 2105533) (lf 1157532867380150308) (lf 2105533) (lf 2105533)) (node (lf 8389369947) (lf 9076842997451894620174) (lf 8389369947) (lf 8389369947)) (lf 3440925)) (node (node (lf 57727112241189) (lf 8043618181331607306286) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614601) (lf 639585915353808904) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129453998121) (lf 1044925280483049498) (lf 62129453998121) (lf 62129453998121)) (lf 3244363))) (node (node (node (lf 42333143965709) (lf 963877535123947578) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686381) (lf 9372081014206750490710) (lf 16174686381) (lf 16174686381)) (node (lf 5436416017) (lf 909804095509020684) (lf 5436416017) (lf 5436416017)) (node (lf 13798705064518622036022) (lf 7748524314949199642662) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 7674638256168252850312) (lf 9371783744745506291740) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124061) (lf 1157562552718147598) (lf 4094124061) (lf 4094124061)) (node (lf 1108004270019068102) (lf 1125977980355657742) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 17114816703)) (node (node (lf 86441664369572614550765582) (lf 8855355982071061905448) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 178125984563269) (lf 141298385190950) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376087639) (lf 891802890870751254) (lf 6376087639) (lf 6376087639)) (lf 3260711)) (node (node (lf 128104984289445) (lf 9371864823832450269238) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663051) (lf 74774575497224) (lf 1663051) (lf 1663051)) (node (lf 1117024664621449416) (lf 107759924707354) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3539287)))) (node (node (node (node (lf 11074117765) (lf 3309929) (lf 11074117765) (lf 11074117765)) (node (lf 3020201997) (lf 9298276008120105762874) (lf 3020201997) (lf 3020201997)) (node (lf 114912724082885) (lf 9224110701968642834440) (lf 114912724082885) (lf 114912724082885)) (node (lf 16174932143) (lf 1126027458379579418) (lf 16174932143) (lf 16174932143))) (node (node (lf 7526974222789667537028) (lf 7895981161854204739600) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12685058213) (lf 74769005494280) (lf 12685058213) (lf 12685058213)) (node (lf 6107619411) (lf 7748371178268217606156) (lf 6107619411) (lf 6107619411)) (node (lf 136905775456441) (lf 909834884653596740) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 47832447000599) (lf 9297978755151535980574) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309039) (lf 141304022384662) (lf 4228309039) (lf 4228309039)) (node (lf 16711884953) (lf 7231871352502177021966) (lf 16711884953) (lf 16711884953)) (lf 3482023)) (node (node (lf 1315079681447624741) (lf 9371765739143089799212) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 179226167279687) (lf 1157560357452955718) (lf 179226167279687) (lf 179226167279687)) (node (lf 106390194915959185433296928) (lf 1107993268392067094) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506491))) (node (node (node (lf 40134926082057) (lf 3162487) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719399) (lf 9371927884122838220872) (lf 3288719399) (lf 3288719399)) (node (lf 43435743043599) (lf 9224263824355973709832) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255348851) (lf 882795694703280164) (lf 8255348851) (lf 8255348851))) (node (node (lf 96217938927759) (lf 6862963498122637312024) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825639465) (lf 141296639623180) (lf 3825639465) (lf 3825639465)) (node (lf 119311307530437) (lf 9224254819355742208012) (lf 119311307530437) (lf 119311307530437)) (node (lf 13946297033705831219258) (lf 8560235114981610897478) (lf 13946297033705831219258) (lf 13946297033705831219258))) (node (node (lf 50031738724379) (lf 9150566932148176764958) (lf 50031738724379) (lf 50031738724379)) (node (lf 1056831) (lf 141301337702426) (lf 1056831) (lf 1056831)) (node (lf 138003542139083) (lf 9076689875064563744782) (lf 138003542139083) (lf 138003542139083)) (lf 3457297)) (node (node (lf 100617059377319) (lf 9298086849239174463532) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120437257) (lf 137447141703713) (lf 44535120437257) (lf 44535120437257)) (node (lf 2900082) (lf 1126015363751493654) (lf 2900082) (lf 2900082)) (lf 3162439))) (node (node (node (lf 6198790635083801870468) (lf 3391869) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288703017) (lf 9150666037728258162766) (lf 3288703017) (lf 3288703017)) (node (lf 13893165199) (lf 639588114645499916) (lf 13893165199) (lf 13893165199)) (node (lf 13724918087124272185396) (lf 9224317882944665042980) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 82209907429036952849072136) (lf 7527046286976412385308) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124059) (lf 738678859104550926) (lf 4094124059) (lf 4094124059)) (node (lf 103367511432038939215151126) (lf 1125976880844800012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566525) (lf 1126010965705261130) (lf 8389566525) (lf 8389566525))) (node (node (lf 17044242358287) (lf 8855256902879259574312) (lf 17044242358287) (lf 17044242358287)) (node (lf 1450145) (lf 1157540563961659428) (lf 1450145) (lf 1450145)) (node (lf 6241820701) (lf 90162369609750) (lf 6241820701) (lf 6241820701)) (lf 3359007)) (node (node (lf 89464347826477860678582280) (lf 9371765743541136310324) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035269) (lf 7453124191697502322696) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621357445551554600) (lf 882796790993436698) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3457359))) (node (node (node (lf 1207006484530167821) (lf 6346364587667236257808) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8855234388183685070992) (lf 9298276025712291807322) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948559) (lf 1107962482066112524) (lf 16174948559) (lf 16174948559)) (node (lf 136905775308983) (lf 8560199068592405823526) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 679963) (lf 8043744272225569259548) (lf 679963) (lf 679963)) (node (lf 4094009373) (lf 141298250317846) (lf 4094009373) (lf 4094009373)) (node (lf 8120901719) (lf 891790796242763790) (lf 8120901719) (lf 8120901719)) (lf 2105473)) (node (node (lf 999903581619609742) (lf 8855401018067335692328) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 112713432342661) (lf 891820487016497220) (lf 112713432342661) (lf 112713432342661)) (node (lf 6376054815) (lf 90167738400790) (lf 6376054815) (lf 6376054815)) (lf 3424553)) (node (node (lf 128104984289417) (lf 9298239977124063477814) (lf 128104984289417) (lf 128104984289417)) (node (lf 181425459019851) (lf 882780298318921736) (lf 181425459019851) (lf 181425459019851)) (node (lf 1117024664621220008) (lf 945864778902454298) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3318163))))) (node (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 8560118005452542083208) (lf 8043699252721969889338) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8043708269824413548682) (lf 74774575529992) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389533741) (lf 945866977925742618) (lf 8389533741) (lf 8389533741))) (node (node (lf 112710479093899) (lf 7526974222785304559632) (lf 112710479093899) (lf 112710479093899)) (node (lf 1523894) (lf 9372081028500401651824) (lf 1523894) (lf 1523894)) (node (lf 16174948553) (lf 891789696731136012) (lf 16174948553) (lf 16174948553)) (node (lf 136356019486902) (lf 1044926380800540710) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 14295670941) (lf 9372026939125384740892) (lf 14295670941) (lf 14295670941)) (node (lf 12685107357) (lf 108862456250390) (lf 12685107357) (lf 12685107357)) (node (lf 5973286937) (lf 1107963581577773070) (lf 5973286937) (lf 5973286937)) (lf 2105599)) (node (node (lf 270361) (lf 9371927866530652176424) (lf 270361) (lf 270361)) (node (lf 125908377182341) (lf 1157552660737228868) (lf 125908377182341) (lf 125908377182341)) (node (lf 14967070927) (lf 909818389160312854) (lf 14967070927) (lf 14967070927)) (lf 3244331))) (node (node (node (lf 9597689991) (lf 3342701) (lf 9597689991) (lf 9597689991)) (node (lf 3020201997) (lf 8855355999663247949896) (lf 3020201997) (lf 3020201997)) (node (lf 114912724033677) (lf 7453367386077380771848) (lf 114912724033677) (lf 114912724033677)) (node (lf 131957100495022) (lf 7305658340891777351716) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 1171471) (lf 9371864802941729341456) (lf 1171471) (lf 1171471)) (node (lf 11437512784544570728470) (lf 1157532865501102088) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 981902380739748034) (lf 7231871351402665394188) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 69827377979507) (lf 9076743947946906239044) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 10330573028833030774806) (lf 8855274911780210950174) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819325111) (lf 107756703195162) (lf 12819325111) (lf 12819325111)) (node (lf 52232909840411) (lf 7305793436785970806798) (lf 52232909840411) (lf 52232909840411)) (lf 3326217)) (node (node (lf 99517413499013) (lf 7527172396562072010796) (lf 99517413499013) (lf 99517413499013)) (node (lf 118211393151111) (lf 1157560357721391178) (lf 118211393151111) (lf 118211393151111)) (node (lf 1826977) (lf 108859436351510) (lf 1826977) (lf 1826977)) (lf 3440961))) (node (node (node (lf 110510650499207) (lf 3408249) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318524477583) (lf 9372081006510169096264) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448519) (lf 8560235080896750436360) (lf 14027448519) (lf 14027448519)) (node (lf 68727597867123) (lf 891802893958037540) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 6420178585566483398790) (lf 8043618169236979400728) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416639157) (lf 1157532865769537548) (lf 12416639157) (lf 12416639157)) (node (lf 14564368581) (lf 7748542315054057996300) (lf 14564368581) (lf 14564368581)) (node (lf 138004481663163) (lf 9224416980828165046342) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1286173) (lf 9298275992726942973982) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 17247928346) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675210) (lf 9076707889463073259534) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3408153)) (node (node (lf 95668787273862) (lf 9298140892434703007788) (lf 95668787273862) (lf 95668787273862)) (node (lf 99135754527527676485877768) (lf 630578716367486984) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 137447141703702) (lf 15638241477) (lf 15638241477)) (lf 3342663))) (node (node (node (lf 7379454317793767399556) (lf 3383707) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7583703057) (lf 9298239993616737894484) (lf 7583703057) (lf 7583703057)) (node (lf 5436465225) (lf 639588120685297676) (lf 5436465225) (lf 5436465225)) (node (lf 69827109511255) (lf 9224480012531250675748) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 97316511015049) (lf 9371765730346996776988) (lf 97316511015049) (lf 97316511015049)) (node (lf 8254873627) (lf 1157532865903755278) (lf 8254873627) (lf 8254873627)) (node (lf 122609976631495) (lf 882783596853772302) (lf 122609976631495) (lf 122609976631495)) (node (lf 140754468700348) (lf 1108000964973854802) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 52231030431771) (lf 9297996775047603634216) (lf 52231030431771) (lf 52231030431771)) (node (lf 1630403) (lf 1157560355171254308) (lf 1630403) (lf 1630403)) (node (lf 16980353243) (lf 115454224056342) (lf 16980353243) (lf 16980353243)) (lf 3195173)) (node (node (lf 128104447402149) (lf 9372026952319524274228) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035209) (lf 74768535699464) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899593) (lf 91267250044954) (lf 136904835899593) (lf 136904835899593)) (lf 3391829)))) (node (node (node (node (lf 1597579) (lf 3195235) (lf 1597579) (lf 1597579)) (node (lf 163831125229612) (lf 8043744288718243676218) (lf 163831125229612) (lf 163831125229612)) (node (lf 1679437) (lf 7231862342004387381256) (lf 1679437) (lf 1679437)) (node (lf 200119438671916) (lf 1126010965704917018) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 112710479126669) (lf 7526983229984559317008) (lf 112710479126669) (lf 112710479126669)) (node (lf 11363716799950966136868) (lf 141300800765985) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 50033618231379) (lf 76973598785548) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440393785) (lf 9224480013630762303526) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 116560313417880) (lf 7527046288075924013086) (lf 116560313417880) (lf 116560313417880)) (node (lf 16980091061) (lf 115459526115350) (lf 16980091061) (lf 16980091061)) (node (lf 16711885015) (lf 7305649321597894688782) (lf 16711885015) (lf 16711885015)) (lf 3187075)) (node (node (lf 1319065) (lf 9372062974519473537064) (lf 1319065) (lf 1319065)) (node (lf 8412670170696942895236) (lf 1157562556342026308) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114587351) (lf 1107976775717404694) (lf 17114587351) (lf 17114587351)) (lf 3457327))) (node (node (node (lf 13355835527) (lf 3457393) (lf 13355835527) (lf 13355835527)) (node (lf 846773498580074636) (lf 7896161336625625464904) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 936861435992506508) (lf 9076680864566774104072) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584161841) (lf 747687705881919524) (lf 7584161841) (lf 7584161841))) (node (node (lf 43433863667727) (lf 6862891440528599253016) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819292327) (lf 1157552656710696968) (lf 12819292327) (lf 12819292327)) (node (lf 1744981) (lf 8560036924712169029644) (lf 1744981) (lf 1744981)) (node (lf 68727732068411) (lf 9224416979728653418564) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 14563877001) (lf 7822338308443889827870) (lf 14563877001) (lf 14563877001)) (node (lf 12819292335) (lf 108862456250394) (lf 12819292335) (lf 12819292335)) (node (lf 67626072694811) (lf 882783600075374606) (lf 67626072694811) (lf 67626072694811)) (lf 3326221)) (node (node (lf 1026919682362613892) (lf 8043699245025388494892) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 963883583311200390) (lf 141301337981010) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1810593) (lf 1044946171204288534) (lf 1810593) (lf 1810593)) (lf 3547567))) (node (node (node (lf 92918464454789) (lf 3506553) (lf 92918464454789) (lf 92918464454789)) (node (lf 11745419407) (lf 9298140910026889052236) (lf 11745419407) (lf 11745419407)) (node (lf 13893198023) (lf 1044909888126124040) (lf 13893198023) (lf 13893198023)) (node (lf 64329148440629) (lf 8560199067492894195748) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 7600842271574581174406) (lf 6346391615862070296604) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416622761) (lf 1157560353560641548) (lf 12416622761) (lf 12416622761)) (node (lf 65426915254355) (lf 8560235083095773691916) (lf 65426915254355) (lf 65426915254355)) (node (lf 1135045110511911098) (lf 945866980207509578) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 10478164998020239958042) (lf 7527046293573482151976) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1548473) (lf 141304022384666) (lf 1548473) (lf 1548473)) (node (lf 1126020867820241098) (lf 9076743918260092289038) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3522841)) (node (node (lf 26940786663461) (lf 9372026947921477763116) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147973) (lf 7305541231908302716936) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 891802890870751258) (lf 1908841) (lf 1908841)) (lf 3539273))) (node (node (node (lf 111060205011083) (lf 963877534184423468) (lf 111060205011083) (lf 111060205011083)) (node (lf 16174686383) (lf 9150666042126304673878) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 747674506507763724) (lf 7583965261) (lf 7583965261)) (node (lf 69826975031351) (lf 8560172046994641551398) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 114910844559497) (lf 8855274910680699322396) (lf 114910844559497) (lf 114910844559497)) (node (lf 137451705696443) (lf 1157552657113350158) (lf 137451705696443) (lf 137451705696443)) (node (lf 9076798002144061571270) (lf 1044913185855029262) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14093889002893308837950) (lf 1126027458379677800) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 86441664234464075638292494) (lf 8043681228427855724584) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 46734412161093) (lf 1157536166049300518) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832803997) (lf 137447140966422) (lf 14832803997) (lf 14832803997)) (lf 3162407)) (node (node (lf 128105521160359) (lf 9150485880549023481910) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262138234951729288) (lf 909801896485765128) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803241) (lf 909834881834975258) (lf 136905372803241) (lf 136905372803241)) (lf 3539285)))) (node (node (node (node (lf 11074084997) (lf 3342691) (lf 11074084997) (lf 11074084997)) (node (lf 19998916654) (lf 9371927876426256826426) (lf 19998916654) (lf 19998916654)) (node (lf 6241755211) (lf 8560027915313891016712) (lf 6241755211) (lf 6241755211)) (node (lf 16175161519) (lf 1126015363751493658) (lf 16175161519) (lf 16175161519))) (node (node (lf 112711552835717) (lf 9297915697060171284496) (lf 112711552835717) (lf 112711552835717)) (node (lf 1548469) (lf 1157503178686709768) (lf 1548469) (lf 1548469)) (node (lf 6107603027) (lf 7231862344203410636812) (lf 6107603027) (lf 6107603027)) (node (lf 113643749955258445145505848) (lf 9076689904751377694788) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3691192343) (lf 8043564129339985739806) (lf 3691192343) (lf 3691192343)) (node (lf 4228341807) (lf 10805477398) (lf 4228341807) (lf 4228341807)) (node (lf 14564368537) (lf 738668411999256590) (lf 14564368537) (lf 14564368537)) (lf 3350935)) (node (node (lf 160531650773029) (lf 8043564137036567134252) (lf 160531650773029) (lf 160531650773029)) (node (lf 1468220762757857351) (lf 1157540566243360838) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778273) (lf 945863679390810134) (lf 778273) (lf 778273)) (lf 3359035))) (node (node (node (lf 22541666230281) (lf 3178869) (lf 22541666230281) (lf 22541666230281)) (node (lf 103365704188044) (lf 9150548940839411433544) (lf 103365704188044) (lf 103365704188044)) (node (lf 1695823) (lf 8560181037701221892104) (lf 1695823) (lf 1695823)) (node (lf 16174948529) (lf 7453367401470543560740) (lf 16174948529) (lf 16174948529))) (node (node (lf 113809185431691) (lf 8043492068447412797464) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825655861) (lf 88520081457164) (lf 3825655861) (lf 3825655861)) (node (lf 12544200349672429731908) (lf 8560172032700990390284) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 69827243499579) (lf 7748542346939895201862) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 50029859676187) (lf 8043708244528061857822) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325167) (lf 115454224113690) (lf 17114325167) (lf 17114325167)) (node (lf 104576584825608357357895706) (lf 7748524301755060109326) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3375377)) (node (node (lf 161631296618535) (lf 9371864818334892130348) (lf 161631296618535) (lf 161631296618535)) (node (lf 57729259987013) (lf 1157560359734657128) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105553) (lf 1044950569250865174) (lf 2105553) (lf 2105553)) (lf 3260741))) (node (node (node (lf 110511187435657) (lf 3244411) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288719401) (lf 9298276018015710412876) (lf 3288719401) (lf 3288719401)) (node (lf 13893197967) (lf 1125974681821544456) (lf 13893197967) (lf 13893197967)) (node (lf 68727329169461) (lf 8560235096289913225252) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44531361898505) (lf 9297870667660967264284) (lf 44531361898505) (lf 44531361898505)) (node (lf 16711622825) (lf 88520215707662) (lf 16711622825) (lf 16711622825)) (node (lf 47834326425623) (lf 9076842996352382992396) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727732084797) (lf 9076843030437243453514) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14832345229) (lf 9150359772062875484200) (lf 14832345229) (lf 14832345229)) (node (lf 1515697) (lf 891802896977936420) (lf 1515697) (lf 1515697)) (node (lf 6241869853) (lf 1107963581578510350) (lf 6241869853) (lf 6241869853)) (lf 3473693)) (node (node (lf 57727112241161) (lf 9298077843139431333934) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906183) (lf 6051171642093026263048) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500509225) (lf 90167738400794) (lf 66527500509225) (lf 66527500509225)) (lf 3260747))) (node (node (node (lf 42334217707533) (lf 1144026468625399884) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879653521) (lf 9150666044325327929434) (lf 11879653521) (lf 11879653521)) (node (lf 7583965201) (lf 945832893064855564) (lf 7583965201) (lf 7583965201)) (node (lf 13798732086116386258998) (lf 8560181054193896308774) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 7674638256168252833928) (lf 8043681221830785957916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107771) (lf 10804740118) (lf 8389107771) (lf 8389107771)) (node (lf 1108007568621101254) (lf 738668406630465550) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 17114783967)) (node (node (lf 104464343359630) (lf 9371864816135868874792) (lf 104464343359630) (lf 104464343359630)) (node (lf 178126521434181) (lf 1157560355305472038) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376087631) (lf 909817289648668694) (lf 6376087631) (lf 6376087631)) (lf 3309863)) (node (node (lf 101716168319113) (lf 9371900852629469298742) (lf 101716168319113) (lf 101716168319113)) (node (lf 50033081294923) (lf 1107960283042856968) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621449384) (lf 1107993268392067098) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3359067)))) (node (node (node (node (lf 13221601413) (lf 3342697) (lf 13221601413) (lf 13221601413)) (node (lf 368677) (lf 9372062984415078187066) (lf 368677) (lf 368677)) (node (lf 114912724082829) (lf 7231871349203642138632) (lf 114912724082829) (lf 114912724082829)) (node (lf 15772278959) (lf 135247850012698) (lf 15772278959) (lf 15772278959))) (node (node (lf 7527046280383705464964) (lf 8043555114444149587984) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499191) (lf 88519813054472) (lf 1499191) (lf 1499191)) (node (lf 7718232147) (lf 8560027917512914272268) (lf 7718232147) (lf 7718232147)) (node (lf 1153058410315186392) (lf 9076707919149887209540) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 5838921751) (lf 9371765731446508404766) (lf 5838921751) (lf 5838921751)) (node (lf 4228309023) (lf 90170758299674) (lf 4228309023) (lf 4228309023)) (node (lf 9150562459341049888920) (lf 7453232281387094294542) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3514795)) (node (node (lf 99517413531813) (lf 7379535393577343860780) (lf 99517413531813) (lf 99517413531813)) (node (lf 179226167328839) (lf 1157562556476244038) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827037) (lf 1126007667169984534) (lf 1827037) (lf 1827037)) (lf 3522875))) (node (node (node (lf 1188989886728896521) (lf 3211639) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3288719375) (lf 9298239987019668127816) (lf 3288719375) (lf 3288719375)) (node (lf 12322848423588720590862) (lf 7748542312855034740744) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 7852679251) (lf 9076680879959936892964) (lf 7852679251) (lf 7852679251))) (node (node (lf 113811198713999) (lf 7527046284777389129752) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639541) (lf 738678858970333196) (lf 8120639541) (lf 8120639541)) (node (lf 14564368595) (lf 7748524300655548481548) (lf 14564368595) (lf 14564368595)) (node (lf 13946306040905085960250) (lf 945864781184254022) (lf 13946306040905085960250) (lf 13946306040905085960250))) (node (node (lf 3959676955) (lf 9298140884738121613342) (lf 3959676955) (lf 3959676955)) (node (lf 499761) (lf 141302814277658) (lf 499761) (lf 499761)) (node (lf 122610245066955) (lf 9224263827654508593166) (lf 122610245066955) (lf 122610245066955)) (lf 3490065)) (node (node (lf 96218610196615) (lf 8043744281021662281772) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166948361) (lf 137447611514996) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925349) (lf 127551134302230) (lf 1925349) (lf 1925349)) (lf 3211591))) (node (node (node (lf 7379382255801213173892) (lf 3416479) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288702993) (lf 9372026966613175435342) (lf 3288702993) (lf 3288702993)) (node (lf 14966972559) (lf 6051171644292049518604) (lf 14966972559) (lf 14966972559)) (node (lf 13724936101522781667380) (lf 1044925281288912932) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 82209907429036952849055752) (lf 6715398554930970476572) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8254890043) (lf 738668412871671822) (lf 8254890043) (lf 8254890043)) (node (lf 103367511432038939215052822) (lf 9224479999337111142412) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672658288700) (lf 9224480033421971603530) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 34636696870935) (lf 9150404808059149271080) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105521) (lf 1044925284308811812) (lf 2105521) (lf 2105521)) (node (lf 8389369933) (lf 91262015455254) (lf 8389369933) (lf 8389369933)) (lf 3408159)) (node (node (lf 89464347826477860678565896) (lf 7527172400960118521908) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912455598217) (lf 7748272096877392019464) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621361843598065704) (lf 891803990382395418) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3162451))) (node (node (node (lf 86321394720907) (lf 7526956208386795044880) (lf 86321394720907) (lf 86321394720907)) (node (lf 12550856885) (lf 9372063002007264231514) (lf 12550856885) (lf 12550856885)) (node (lf 14027448465) (lf 1125976880844029964) (lf 14027448465) (lf 14027448465)) (node (lf 140204310192311) (lf 909818391979180070) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 150638596145174) (lf 8855419025868775440412) (lf 150638596145174) (lf 150638596145174)) (node (lf 8389107757) (lf 91262015512598) (lf 8389107757) (lf 8389107757)) (node (lf 5973401625) (lf 909805195020681230) (lf 5973401625) (lf 5973401625)) (lf 1056895)) (node (node (lf 999903581619609742) (lf 9150548923247225389096) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 125908377215173) (lf 1157533969039278148) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523604047) (lf 1107975676205760534) (lf 8523604047) (lf 8523604047)) (lf 3457321)) (node (node (lf 128105521160329) (lf 9372026953419035902006) (lf 128105521160329) (lf 128105521160329)) (node (lf 120410416455883) (lf 891787497707880456) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056427) (lf 1044943972181000218) (lf 2056427) (lf 2056427)) (lf 3375457))))) (node (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034123400) (lf 8855355991966666555450) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8634004080183119200394) (lf 1107960283042889736) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7583932461) (lf 1044946171204288538) (lf 7583932461) (lf 7583932461))) (node (node (lf 112711552835723) (lf 8043483056850111528976) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482805) (lf 9372081032898448162936) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 909804095509053452) (lf 14027399313) (lf 14027399313)) (node (lf 139654554370230) (lf 9076843010646034153510) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 14295670917) (lf 9372080982320913285148) (lf 14295670917) (lf 14295670917)) (node (lf 16980091067) (lf 141300532297750) (lf 16980091067) (lf 16980091067)) (node (lf 8120901657) (lf 1125977980355690510) (lf 8120901657) (lf 8120901657)) (lf 2105597)) (node (node (lf 270353) (lf 9298239969427482083368) (lf 270353) (lf 270353)) (node (lf 8412670172896167502018) (lf 107762944999492) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587355) (lf 945847186716147734) (lf 17114587355) (lf 17114587355)) (lf 3260715))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 4094009357) (lf 9150503904843137646664) (lf 4094009357) (lf 4094009357)) (node (lf 121509793800333) (lf 7748515291257270468616) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654084542638) (lf 7453232293481722200100) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 25840603766799) (lf 9298239956233342550032) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639143) (lf 1157533965012746248) (lf 12416639143) (lf 12416639143)) (node (lf 117661972979906) (lf 7305658327697637818380) (lf 117661972979906) (lf 117661972979906)) (node (lf 69827377979483) (lf 9224317900536851087428) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 84628054252200188107210760) (lf 9150422816960100646942) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325103) (lf 107762944606234) (lf 12819325103) (lf 12819325103)) (node (lf 67626341195803) (lf 7453367389375915655182) (lf 67626341195803) (lf 67626341195803)) (lf 3178765)) (node (node (lf 125906229502117) (lf 8043681230626878980140) (lf 125906229502117) (lf 125906229502117)) (node (lf 963883583378350274) (lf 1157562556744679498) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1810649) (lf 1107994367903711254) (lf 1810649) (lf 1810649)) (lf 3473729))) (node (node (node (lf 92919001325703) (lf 3424633) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879702695) (lf 9298113888429124780108) (lf 11879702695) (lf 11879702695)) (node (lf 114912858267791) (lf 945830696323792904) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528306159701) (lf 9076689887159191650340) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7600770206283894702214) (lf 9371864807339775852568) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416639145) (lf 1157533965281181708) (lf 12416639145) (lf 12416639145)) (node (lf 14832804037) (lf 8560199054298754662412) (lf 14832804037) (lf 14832804037)) (node (lf 1144052860663447770) (lf 1107994367904088134) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 33537051025421) (lf 9372080983420424912926) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564849) (lf 135247849332762) (lf 1564849) (lf 1564849)) (node (lf 999920078253867210) (lf 9224281842053018107918) (lf 999920078253867210) (lf 999920078253867210)) (lf 3424537)) (node (node (lf 100066833784966) (lf 9371927868729675431980) (lf 100066833784966) (lf 100066833784966)) (node (lf 99135754527527676485861384) (lf 6051162634893771505672) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 1126035154961088534) (lf 15638241445) (lf 15638241445)) (lf 3424585))) (node (node (node (lf 9597722763) (lf 3408255) (lf 9597722763) (lf 9597722763)) (node (lf 11879702701) (lf 9372026969911710318676) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 9224011624975863758860) (lf 7583965263) (lf 7583965263)) (node (lf 69827109511223) (lf 7305793449980110340134) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 114908697059465) (lf 7600896313666168111132) (lf 114908697059465) (lf 114908697059465)) (node (lf 11585104751533025091610) (lf 891801246435426318) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 135804653068499) (lf 891790796242731022) (lf 135804653068499) (lf 135804653068499)) (node (lf 2089087) (lf 1126015363751772242) (lf 2089087) (lf 2089087))) (node (node (lf 34636696838159) (lf 9371783751342576058408) (lf 34636696838159) (lf 34636696838159)) (node (lf 1663171) (lf 1125990077601628196) (lf 1663171) (lf 1663171)) (node (lf 14832853149) (lf 127550328356886) (lf 14832853149) (lf 14832853149)) (lf 3227941)) (node (node (lf 97318121824393) (lf 9372080995515052818484) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443769540) (lf 738665108095549448) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835899561) (lf 1107976775717404698) (lf 136904835899561) (lf 136904835899561)) (lf 3424597)))) (node (node (node (node (lf 106661890015364) (lf 3228003) (lf 106661890015364) (lf 106661890015364)) (node (lf 163831125229612) (lf 8855419042361449857082) (lf 163831125229612) (lf 163831125229612)) (node (lf 5436448843) (lf 7305649318299359805448) (lf 5436448843) (lf 5436448843)) (node (lf 200118633070636) (lf 1044950569250865178) (lf 200118633070636) (lf 200118633070636))) (node (node (lf 112711552868493) (lf 8043492064049366286352) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416622757) (lf 141302814277665) (lf 12416622757) (lf 12416622757)) (node (lf 63227757764691) (lf 1107962482066145292) (lf 63227757764691) (lf 63227757764691)) (node (lf 66528440295481) (lf 7748524331441874059332) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 116560313385092) (lf 7822194193255813709854) (lf 116560313385092) (lf 116560313385092)) (node (lf 12684992669) (lf 141301337702422) (lf 12684992669) (lf 12684992669)) (node (lf 14564384921) (lf 7453223274187839537166) (lf 14564384921) (lf 14564384921)) (lf 3219847)) (node (node (lf 1319057) (lf 9372080988917983051816) (lf 1319057) (lf 1319057)) (node (lf 8412670172895966150788) (lf 1157536168196784198) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14967038111) (lf 1125991174495322134) (lf 14967038111) (lf 14967038111)) (lf 3391797))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 103365905588388) (lf 8855392028460266979400) (lf 103365905588388) (lf 103365905588388)) (node (lf 990906280989769868) (lf 9224254817156718952456) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13577380161131920359472) (lf 9076545771971115532324) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1216014783430656015) (lf 7526974227183351070744) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16577454263) (lf 141296371925000) (lf 16577454263) (lf 16577454263)) (node (lf 64327135158341) (lf 9076545758776975998988) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727731871803) (lf 1107993268392460356) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 972878685320454280) (lf 9150503881753393463326) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819292319) (lf 141300532297754) (lf 12819292319) (lf 12819292319)) (node (lf 67626072629275) (lf 9076680867865308987406) (lf 67626072629275) (lf 67626072629275)) (lf 3211535)) (node (node (lf 1026919682631049348) (lf 8855355984270085161004) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1646665) (lf 1157560358258262098) (lf 1646665) (lf 1646665)) (node (lf 1777873) (lf 111058459639830) (lf 1777873) (lf 1777873)) (lf 3178821))) (node (node (node (lf 110510650499205) (lf 3539321) (lf 110510650499205) (lf 110510650499205)) (node (lf 12819226767) (lf 9150666036628746534988) (lf 12819226767) (lf 12819226767)) (node (lf 113813078204559) (lf 9076842994153359736840) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867093) (lf 909817292467552292) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7600842271574514024582) (lf 6862900449926877265948) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416622745) (lf 1157562552583929868) (lf 12416622745) (lf 12416622745)) (node (lf 52232641470535) (lf 945832895347048460) (lf 52232641470535) (lf 52232641470535)) (node (lf 1144052309766652090) (lf 9076743951245441122378) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 85837127663781805736280076) (lf 7822194198753371848744) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548465) (lf 1157516374705487908) (lf 1548465) (lf 1548465)) (node (lf 1126021967331868874) (lf 9224317870850037137422) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3375389)) (node (node (lf 31338833174565) (lf 9298276000423524368428) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 7748263089678137262088) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 909817289648668698) (lf 66528037642313) (lf 66528037642313)) (lf 3162443))) (node (node (node (lf 1155085) (lf 963877534318641198) (lf 1155085) (lf 1155085)) (node (lf 11879686313) (lf 9372026971011221946454) (lf 11879686313) (lf 11879686313)) (node (lf 5436448785) (lf 882782497342144524) (lf 5436448785) (lf 5436448785)) (node (lf 13798732086666477846614) (lf 882796794214907942) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 7674566190327676371080) (lf 9150422815860589019164) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094124085) (lf 141296774578190) (lf 4094124085) (lf 4094124085)) (node (lf 999917878962176198) (lf 78073110380558) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 17114816759) (lf 1126035154961088628) (lf 17114816759) (lf 17114816759))) (node (node (lf 86441664369572614550798358) (lf 9298059825442386935848) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1459212463857270853) (lf 1157540564095877158) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980353229) (lf 747687700647411734) (lf 16980353229) (lf 16980353229)) (lf 3211559)) (node (node (lf 128104447402121) (lf 9298059833138968330294) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769480) (lf 945830694041600008) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789159081) (lf 945863679390810138) (lf 132506789159081) (lf 132506789159081)) (lf 3359063)))) (node (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 9298239979323086733370) (lf 1417261) (lf 1417261)) (node (lf 5167996941) (lf 738665113464373256) (lf 5167996941) (lf 5167996941)) (node (lf 17114734799) (lf 127551134302234) (lf 17114734799) (lf 17114734799))) (node (node (lf 112711552966797) (lf 6862963493724590800912) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482917) (lf 88519813021704) (lf 1482917) (lf 1482917)) (node (lf 7718215763) (lf 7305649320498383061004) (lf 7718215763) (lf 7718215763)) (node (lf 113643749955257345633878072) (lf 9224263857341322543172) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 30238650343447) (lf 9297942726354516951070) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341791) (lf 17247928342) (lf 4228341791) (lf 4228341791)) (node (lf 16711885001) (lf 9076536752677232869390) (lf 16711885001) (lf 16711885001)) (lf 3416479)) (node (node (lf 160532187643941) (lf 8855220876281263800364) (lf 160532187643941) (lf 160532187643941)) (node (lf 1468220762757857351) (lf 1157552660871446598) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 761937) (lf 1044942872669356054) (lf 761937) (lf 761937)) (lf 3391803))) (node (node (node (lf 40133852274697) (lf 3277173) (lf 40133852274697) (lf 40133852274697)) (node (lf 846773498580074636) (lf 8855419050058031251528) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535523139655) (lf 891787500795248648) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011328954544) (lf 7748515306650433257508) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 96216999387271) (lf 9297870665461944008728) (lf 96216999387271) (lf 96216999387271)) (node (lf 3825655833) (lf 141296639590412) (lf 3825655833) (lf 3825655833)) (node (lf 12544308438262711230546) (lf 882782500563746828) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 13946306041455445950554) (lf 8560199086184591867974) (lf 13946306041455445950554) (lf 13946306041455445950554))) (node (node (lf 3959660571) (lf 9298086841542593069086) (lf 3959660571) (lf 3959660571)) (node (lf 516157) (lf 115459526115354) (lf 516157) (lf 516157)) (node (lf 121510733439179) (lf 8560181040999756775438) (lf 121510733439179) (lf 121510733439179)) (lf 3408145)) (node (node (lf 161631833489447) (lf 8043708252224643252268) (lf 161631833489447) (lf 161631833489447)) (node (lf 40136939708425) (lf 1157562558757945448) (lf 40136939708425) (lf 40136939708425)) (node (lf 1712289) (lf 115456506216470) (lf 1712289) (lf 1712289)) (lf 3293509))) (node (node (node (lf 110512261177481) (lf 3277179) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288719377) (lf 9372062994310682837068) (lf 3288719377) (lf 3288719377)) (node (lf 14966972615) (lf 9224479997138087886856) (lf 14966972615) (lf 14966972615)) (node (lf 13724936103172250681428) (lf 945846089486581796) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 44533509398537) (lf 9371657643955939688476) (lf 44533509398537) (lf 44533509398537)) (node (lf 16711622809) (lf 141296773840910) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003799) (lf 9224416948942327840780) (lf 65426781003799) (lf 65426781003799)) (node (lf 8389615709) (lf 9224416983027188301898) (lf 8389615709) (lf 8389615709))) (node (node (lf 14832607389) (lf 9297933724652820332584) (lf 14832607389) (lf 14832607389)) (node (lf 1515681) (lf 1157533966891794468) (lf 1515681) (lf 1515681)) (node (lf 6241820749) (lf 1125977980356427790) (lf 6241820749) (lf 6241820749)) (lf 3490077)) (node (node (lf 57727112224777) (lf 9372026949020989390894) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125705) (lf 7231763262812585050120) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621361844068098120) (lf 1107975676205760538) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3293515))) (node (node (node (lf 42334217805837) (lf 1144046259834699888) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686377) (lf 9298239996915272777818) (lf 16174686377) (lf 16174686377)) (node (lf 14027448525) (lf 1044912086343401484) (lf 14027448525) (lf 14027448525)) (node (lf 140204444672215) (lf 891803993469665318) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 221207) (lf 9371864809538799108124) (lf 221207) (lf 221207)) (node (lf 4094074925) (lf 17247191062) (lf 4094074925) (lf 4094074925)) (node (lf 1108007568553951430) (lf 747675606019424270) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17114783935)) (node (node (lf 122056529404046) (lf 9298113868637915480104) (lf 122056529404046) (lf 122056529404046)) (node (lf 178126521466949) (lf 1157562554328760358) (lf 178126521466949) (lf 178126521466949)) (node (lf 8523604059) (lf 945846087204503574) (lf 8523604059) (lf 8523604059)) (lf 3326247)) (node (node (lf 128105521160357) (lf 9371909859828724056118) (lf 128105521160357) (lf 128105521160357)) (node (lf 181424653697099) (lf 1125974681820774408) (lf 181424653697099) (lf 181424653697099)) (node (lf 1080992018976014504) (lf 1126007667169984538) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3391835)))) (node (node (node (node (lf 1351813) (lf 3178861) (lf 1351813) (lf 1351813)) (node (lf 499757) (lf 9372080998813587701818) (lf 499757) (lf 499757)) (node (lf 121509793849541) (lf 7748380183268449107976) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114456239) (lf 137447141703706) (lf 17114456239) (lf 17114456239))) (node (node (lf 7527046286980976582794) (lf 9297933711458680799248) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 65424767508519) (lf 74775447945224) (lf 65424767508519) (lf 65424767508519)) (node (lf 7718264915) (lf 738667312487628812) (lf 7718264915) (lf 7718264915)) (node (lf 1153058410315055288) (lf 9224281871739832057924) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 47832447049751) (lf 7600896314765679738910) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243487) (lf 141298250317850) (lf 4228243487) (lf 4228243487)) (node (lf 1794139) (lf 7748380186566983991310) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 125905692598437) (lf 7527109346167288709164) (lf 125905692598437) (lf 125905692598437)) (node (lf 118211393167559) (lf 1157540566511796298) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827033) (lf 909835981346619414) (lf 1827033) (lf 1827033)) (lf 3350935))) (node (node (node (lf 1188989886728962057) (lf 3252619) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 4228243495) (lf 9372026963314640552008) (lf 4228243495) (lf 4228243495)) (node (lf 114912858300615) (lf 8560199052099731406856) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255365235) (lf 9224254832549881741348) (lf 8255365235) (lf 8255365235))) (node (node (lf 113810124955787) (lf 8043555118842196099096) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825541145) (lf 1157515273583230988) (lf 3825541145) (lf 3825541145)) (node (lf 121510330785989) (lf 8560181039900245147660) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204578791643) (lf 9076743949046417866822) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 6107160603) (lf 9371927861033094037534) (lf 6107160603) (lf 6107160603)) (node (lf 466993) (lf 7784898586) (lf 466993) (lf 466993)) (node (lf 138003676356819) (lf 7748542316153569624078) (lf 138003676356819) (lf 138003676356819)) (lf 3522833)) (node (node (lf 100616656707719) (lf 8855401020266358947884) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 141304022384756) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876163) (lf 1108013059601661974) (lf 1876163) (lf 1876163)) (lf 3227975))) (node (node (node (lf 7379454313395251101828) (lf 3441021) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7583703085) (lf 9298276019115222040654) (lf 7583703085) (lf 7583703085)) (node (lf 8191291231262545068174) (lf 7231763265011608305676) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023543) (lf 9076843009546522525732) (lf 2023543) (lf 2023543))) (node (node (lf 79724190736521) (lf 6862972507520915324956) (lf 79724190736521) (lf 79724190736521)) (node (lf 67624059232283) (lf 1157515273717448718) (lf 67624059232283) (lf 67624059232283)) (node (lf 119311441748167) (lf 78067070582798) (lf 119311441748167) (lf 119311441748167)) (node (lf 140754468946140) (lf 1044950570056351826) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 52228882915351) (lf 9371765736944066543656) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105505) (lf 1157552658589745188) (lf 2105505) (lf 2105505)) (node (lf 8389369885) (lf 107756703137814) (lf 8389369885) (lf 8389369885)) (lf 3490079)) (node (node (lf 97318121824421) (lf 9371864822732938641460) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906181) (lf 8559928836122088685576) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803301) (lf 909818389160312858) (lf 136905372803301) (lf 136905372803301)) (lf 3227987))) (node (node (node (lf 95117487743115) (lf 5829873768000938803216) (lf 95117487743115) (lf 95117487743115)) (node (lf 12483739828) (lf 9372081016405773746266) (lf 12483739828) (lf 12483739828)) (node (lf 14027432137) (lf 738667307118837772) (lf 14027432137) (lf 14027432137)) (node (lf 139654621749462) (lf 9076707902657212792870) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 12147990681) (lf 9150566931048665137180) (lf 12147990681) (lf 12147990681)) (node (lf 8389107741) (lf 91270269943830) (lf 8389107741) (lf 8389107741)) (node (lf 5973385289) (lf 945833992576516110) (lf 5973385289) (lf 5973385289)) (lf 1056893)) (node (node (lf 1318945) (lf 8855419032465845207080) (lf 1318945) (lf 1318945)) (node (lf 125907571875973) (lf 1157536168062566468) (lf 125907571875973) (lf 125907571875973)) (node (lf 6375989279) (lf 1125990074983677974) (lf 6375989279) (lf 6375989279)) (lf 3522857)) (node (node (lf 6789194545579406164104) (lf 9372062982216054931510) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 113813212455051) (lf 909801896485797896) (lf 113813212455051) (lf 113813212455051)) (node (lf 1925323) (lf 108859436351514) (lf 1925323) (lf 1925323)) (lf 3408225))))) (node (node (node (node (node (lf 1138823) (lf 3539297) (lf 1138823) (lf 1138823)) (node (lf 8560118009301034107016) (lf 9298077849736501100602) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8634058123378647646346) (lf 1125974681820807176) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8389238829) (lf 111058459639834) (lf 8389238829) (lf 8389238829))) (node (node (lf 112709673787525) (lf 6346391609265000529936) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325524299813) (lf 10805583898) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948497) (lf 945832893064888332) (lf 16174948497) (lf 16174948497)) (node (lf 2039929) (lf 1107976775718043686) (lf 2039929) (lf 2039929))) (node (node (lf 98966516727940) (lf 6346436652957855711262) (lf 98966516727940) (lf 98966516727940)) (node (lf 12685058221) (lf 111061479538710) (lf 12685058221) (lf 12685058221)) (node (lf 14564384981) (lf 6125057700878335901710) (lf 14564384981) (lf 14564384981)) (lf 2105593)) (node (node (lf 1319071) (lf 9372026945722454507560) (lf 1319071) (lf 1319071)) (node (lf 7822338331541218279556) (lf 141300398456900) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967070879) (lf 1044926379994693654) (lf 14967070879) (lf 14967070879)) (lf 3309867))) (node (node (node (lf 13355786375) (lf 3375473) (lf 13355786375) (lf 13355786375)) (node (lf 97318390243469) (lf 9298077857433082495048) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989769924) (lf 8560172030501967134728) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 139653681889454) (lf 7748380198661611896868) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 43432789811215) (lf 9372026932528314974224) (lf 43432789811215) (lf 43432789811215)) (node (lf 16577405111) (lf 1157536164036034568) (lf 16577405111) (lf 16577405111)) (node (lf 119860996235458) (lf 7453232280287582666764) (lf 119860996235458) (lf 119860996235458)) (node (lf 69827377979451) (lf 1044942873474957380) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10330573028833030774792) (lf 9297996769550045495326) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325087) (lf 107760797122586) (lf 12819325087) (lf 12819325087)) (node (lf 67626072694859) (lf 7748515294555805351950) (lf 67626072694859) (lf 67626072694859)) (lf 3244301)) (node (node (lf 810742502202318980) (lf 7600977387255553949740) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 927851487757353094) (lf 1044950573076250706) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1810641) (lf 1126008766681628694) (lf 1810641) (lf 1810641)) (lf 3506497))) (node (node (node (lf 110511187370119) (lf 3449251) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879702671) (lf 8855401037858544992332) (lf 11879702671) (lf 11879702671)) (node (lf 14027448463) (lf 9076743914961557405704) (lf 14027448463) (lf 14027448463)) (node (lf 66528306159669) (lf 9224263839749136498724) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 7600842263877932630150) (lf 9372026936926361485336) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416639129) (lf 1157552656979132428) (lf 12416639129) (lf 12416639129)) (node (lf 990910679573217476) (lf 909804098328018956) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1144052860663447738) (lf 1126008766682005574) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 51129237069837) (lf 6420241649148895789096) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564833) (lf 135248588226586) (lf 1564833) (lf 1564833)) (node (lf 1126021967399051474) (lf 8560235084195285319694) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3473689)) (node (node (lf 100067236438150) (lf 9150666019036560490540) (lf 100067236438150) (lf 100067236438150)) (node (lf 114912455614661) (lf 6124949611188743929864) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 747687700647411738) (lf 15369543845) (lf 15369543845)) (lf 3457353))) (node (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 11879702697) (lf 9298276022413756923988) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 76967558955020) (lf 5436465169) (lf 5436465169)) (node (lf 66528440148023) (lf 7453367402570055188518) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 114910844559503) (lf 7896044218846057807900) (lf 114910844559503) (lf 114910844559503)) (node (lf 16845873339) (lf 1157536164438687758) (lf 16845873339) (lf 16845873339)) (node (lf 135804116164807) (lf 909805195020648462) (lf 135804116164807) (lf 135804116164807)) (node (lf 115457138711704186634616894) (lf 9224480037820018114642) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52228882882575) (lf 7527172394363048755240) (lf 52228882882575) (lf 52228882882575)) (node (lf 1728707) (lf 1157562554194542628) (lf 1728707) (lf 1728707)) (node (lf 14832804045) (lf 7784841238) (lf 14832804045) (lf 14832804045)) (lf 3309861)) (node (node (lf 128104984289447) (lf 8043618185729653817398) (lf 128104984289447) (lf 128104984289447)) (node (lf 7969930299079227113608) (lf 882780298318888968) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108474212521) (lf 1125991174495322138) (lf 128108474212521) (lf 128108474212521)) (lf 3473749)))) (node (node (node (node (lf 9463472261) (lf 3260771) (lf 9463472261) (lf 9463472261)) (node (lf 19998818348) (lf 9150566947541339553850) (lf 19998818348) (lf 19998818348)) (node (lf 5167996997) (lf 7453223270889304653832) (lf 5167996997) (lf 5167996997)) (node (lf 200119438377004) (lf 115456506216474) (lf 200119438377004) (lf 200119438377004))) (node (node (lf 95118293049477) (lf 9297870661063897497616) (lf 95118293049477) (lf 95118293049477)) (node (lf 1515701) (lf 141304022384673) (lf 1515701) (lf 1515701)) (node (lf 5839167571) (lf 1125976880844062732) (lf 5839167571) (lf 5839167571)) (node (lf 66528306077753) (lf 8560181070686570725444) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 116560313417860) (lf 9150359766565317345310) (lf 116560313417860) (lf 116560313417860)) (node (lf 16980091037) (lf 127554154201110) (lf 16980091037) (lf 16980091037)) (node (lf 14564368585) (lf 7748371179367729233934) (lf 14564368585) (lf 14564368585)) (lf 3252619)) (node (node (lf 1351717) (lf 6862972516317008347180) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 945864778902454305) (lf 1630279) (lf 1630279)) (node (lf 17114587343) (lf 891820483057057814) (lf 17114587343) (lf 17114587343)) (lf 3424565))) (node (node (node (lf 891803995215036551) (lf 3506545) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 96768634421388) (lf 9298113886230101524552) (lf 96768634421388) (lf 96768634421388)) (node (lf 990904631520952460) (lf 7453376393276635529224) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175145169) (lf 9224119724561060380708) (lf 16175145169) (lf 16175145169))) (node (node (lf 1216014783430770703) (lf 8043483061248158040088) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16577388711) (lf 1157560353292206088) (lf 16577388711) (lf 16577388711)) (node (lf 64327403610181) (lf 7305793435686459179020) (lf 64327403610181) (lf 64327403610181)) (node (lf 69827243696219) (lf 1126007667170377796) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 2080612379) (lf 9298077834343338311710) (lf 2080612379) (lf 2080612379)) (node (lf 17114325175) (lf 111061479538714) (lf 17114325175) (lf 17114325175)) (node (lf 104575551798932480008470554) (lf 9224254820455253835790) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3244303)) (node (node (lf 1368103) (lf 9150503889449974857772) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 1157562557281550418) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105561) (lf 1107996566926999574) (lf 2105561) (lf 2105561)) (lf 3195205))) (node (node (node (lf 110512261111941) (lf 3187075) (lf 110512261111941) (lf 110512261111941)) (node (lf 855780697969049742) (lf 9298239989218691383372) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14966972619) (lf 9224416946743304585224) (lf 14966972619) (lf 14966972619)) (node (lf 68727597867061) (lf 9076707901557701165092) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1187857) (lf 7526983236581629083676) (lf 1187857) (lf 1187857)) (node (lf 16711622837) (lf 88520215674894) (lf 16711622837) (lf 16711622837)) (node (lf 65427317907539) (lf 9224317869750525509644) (lf 65427317907539) (lf 65427317907539)) (node (lf 2072701) (lf 9224317903835385970762) (lf 2072701) (lf 2072701))) (node (node (lf 10478164998020239958028) (lf 8043555127638289121320) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1548449) (lf 882795697723179044) (lf 1548449) (lf 1548449)) (node (lf 6241869909) (lf 1044913186661007374) (lf 6241869909) (lf 6241869909)) (lf 3391773)) (node (node (lf 22542605918217) (lf 9372080991117006307372) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035271) (lf 9076428662987640897544) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642281) (lf 945846087204503578) (lf 66528037642281) (lf 66528037642281)) (lf 3195211))) (node (node (node (lf 24740957921293) (lf 1144021519950659638) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686289) (lf 9298276023513268551766) (lf 11879686289) (lf 11879686289)) (node (lf 7583965257) (lf 891789696731103244) (lf 7583965257) (lf 7583965257)) (node (lf 13798732086666477846582) (lf 9076680881059448520742) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 7674638256168252850316) (lf 9297996768450533867548) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094124077) (lf 1157560353694859278) (lf 4094124077) (lf 4094124077)) (node (lf 1108007568621101266) (lf 1107963581577740302) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 17114816735)) (node (node (lf 86441664369572614550798350) (lf 9371846801737359360040) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1459212463857270853) (lf 1157552658723962918) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832738461) (lf 882795691481792534) (lf 14832738461) (lf 14832738461)) (lf 3227943)) (node (node (lf 97318121808009) (lf 9371846809433940754486) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443753096) (lf 1044909887320145928) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835670185) (lf 1044942872669356058) (lf 136904835670185) (lf 136904835670185)) (lf 3424599)))) (node (node (node (node (lf 1155205) (lf 3211625) (lf 1155205) (lf 1155205)) (node (lf 401453) (lf 9372026955618059157562) (lf 401453) (lf 401453)) (node (lf 5167947789) (lf 9076536749378697986056) (lf 5167947789) (lf 5167947789)) (node (lf 17114734767) (lf 1108013059601661978) (lf 17114734767) (lf 17114734767))) (node (node (lf 6346382602072256233604) (lf 7527046280379342618640) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416622757) (lf 141296371154952) (lf 12416622757) (lf 12416622757)) (node (lf 63228026216531) (lf 7453223273088327909388) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905775456473) (lf 7748542345840383574084) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 47830836387863) (lf 6863008537417445982238) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341883) (lf 141303753916438) (lf 8523341883) (lf 8523341883)) (node (lf 14564270233) (lf 9224110705267177717774) (lf 14564270233) (lf 14564270233)) (lf 3449251)) (node (node (lf 160532187676709) (lf 8855247897879028072492) (lf 160532187676709) (lf 160532187676709)) (node (lf 179225630408775) (lf 141300532674630) (lf 179225630408775) (lf 179225630408775)) (node (lf 729169) (lf 107759924707350) (lf 729169) (lf 729169)) (lf 3473723))) (node (node (node (lf 40134926016521) (lf 3342709) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 9298140907827865796680) (lf 1433647) (lf 1433647)) (node (lf 52232104534087) (lf 9076689871766028861448) (lf 52232104534087) (lf 52232104534087)) (node (lf 7986913395) (lf 8560172045895129923620) (lf 7986913395) (lf 7986913395))) (node (node (lf 113809185431687) (lf 6346436649659320827928) (lf 113809185431687) (lf 113809185431687)) (node (lf 8120639543) (lf 88520081489932) (lf 8120639543) (lf 8120639543)) (node (lf 12544308438262711230532) (lf 9076680866765797359628) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 13946306041455445950522) (lf 909835984165224518) (lf 13946306041455445950522) (lf 13946306041455445950522))) (node (node (lf 6107144219) (lf 8855419026968287068190) (lf 6107144219) (lf 6107144219)) (node (lf 516153) (lf 115457378631706) (lf 516153) (lf 516153)) (node (lf 138003542139091) (lf 891790799330131982) (lf 138003542139091) (lf 138003542139091)) (lf 3440913)) (node (node (lf 161631833538599) (lf 8855364991469339918380) (lf 161631833538599) (lf 161631833538599)) (node (lf 57729259986953) (lf 141303753916532) (lf 57729259986953) (lf 57729259986953)) (node (lf 9445732885817342951584) (lf 1108000964973576214) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3342661))) (node (node (node (lf 110512261243017) (lf 3375485) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703087) (lf 9372081008709192351820) (lf 7583703087) (lf 7583703087)) (node (lf 122609439662223) (lf 639588114377064460) (lf 122609439662223) (lf 122609439662223)) (node (lf 13724936103172250681396) (lf 9076743930354720194596) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 82209907429036952849072140) (lf 6346436651858344083484) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1531963) (lf 738668406630522894) (lf 1531963) (lf 1531963)) (node (lf 65426780905495) (lf 1107962482066882572) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389615677) (lf 1107996566927343690) (lf 8389615677) (lf 8389615677))) (node (node (lf 990895282853224588) (lf 7379517376979811090472) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105529) (lf 1157536165915082788) (lf 2105529) (lf 2105529)) (node (lf 8389369941) (lf 9224480000436622770190) (lf 8389369941) (lf 8389369941)) (lf 3522845)) (node (node (lf 89462576903014139050622984) (lf 9372080992216517935150) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128106595147913) (lf 7305550239107557474312) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621361844068098088) (lf 1125990074983677978) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3342667))) (node (node (node (lf 1207006484530069517) (lf 1144052856904466556) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16174686353) (lf 9372026973210245202010) (lf 16174686353) (lf 16174686353)) (node (lf 14027448521) (lf 76973598752780) (lf 14027448521) (lf 14027448521)) (node (lf 140204444672183) (lf 9076689888258703278118) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 679959) (lf 8043708243428550230044) (lf 679959) (lf 679959)) (node (lf 8389107765) (lf 90170758299670) (lf 8389107765) (lf 8389107765)) (node (lf 5973401685) (lf 882783596853805070) (lf 5973401685) (lf 5973401685)) (lf 9445881521099733975230)) (node (node (lf 122058542678175) (lf 8043744278822639026216) (lf 122058542678175) (lf 122058542678175)) (node (lf 117111747322053) (lf 891820483057057825) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087583) (lf 1044925280483049494) (lf 6376087583) (lf 6376087583)) (lf 3408169)) (node (node (lf 128104447385737) (lf 9150666024534118629430) (lf 128104447385737) (lf 128104447385737)) (node (lf 181425459003467) (lf 738665108095582216) (lf 181425459003467) (lf 181425459003467)) (node (lf 1117020815994978472) (lf 909835981346619418) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3539291)))) (node (node (node (node (lf 1613957) (lf 3244397) (lf 1613957) (lf 1613957)) (node (lf 368653) (lf 7600977402648716738632) (lf 368653) (lf 368653)) (node (lf 112713566560397) (lf 9076545756577952743432) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654084772046) (lf 1126035154961088538) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 7527046286980775231620) (lf 9371765723749927010320) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65425170161703) (lf 1157515273314795528) (lf 65425170161703) (lf 65425170161703)) (node (lf 12470512453668972429395) (lf 9076536751577721241612) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1153058409375531192) (lf 8560235113882099269700) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1253401) (lf 7896044219945569435678) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 91270269943834) (lf 8523341871) (lf 8523341871)) (node (lf 51133398278219) (lf 8560036925811680657422) (lf 51133398278219) (lf 51133398278219)) (lf 3211529)) (node (node (lf 125906229469349) (lf 7600896322462261133356) (lf 125906229469349) (lf 125906229469349)) (node (lf 113812943986823) (lf 1157552661139882058) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827025) (lf 945864778902454294) (lf 1827025) (lf 1827025)) (lf 3375425))) (node (node (node (lf 84122371432583) (lf 3277175) (lf 84122371432583) (lf 84122371432583)) (node (lf 3154436111) (lf 9298276015816687157320) (lf 3154436111) (lf 3154436111)) (node (lf 14027448523) (lf 909801899304763400) (lf 14027448523) (lf 14027448523)) (node (lf 7986896979) (lf 7748524313849688014884) (lf 7986896979) (lf 7986896979))) (node (node (lf 113811198697611) (lf 8855211858086892765208) (lf 113811198697611) (lf 113811198697611)) (node (lf 8120639529) (lf 1157516373094875148) (lf 8120639529) (lf 8120639529)) (node (lf 14832804051) (lf 891789699818504204) (lf 14832804051) (lf 14832804051)) (node (lf 140204578791611) (lf 9224317901636362715206) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 50031738740763) (lf 9298239963929923944478) (lf 50031738740763) (lf 50031738740763)) (node (lf 96718788214909369626001440) (lf 10805477402) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356811) (lf 8560199055398266290190) (lf 138003676356811) (lf 138003676356811)) (lf 3358995)) (node (node (lf 100617059360903) (lf 9298122878036193493036) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 1157562559697469558) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925315) (lf 1126027458379579414) (lf 1925315) (lf 1925315)) (lf 3260743))) (node (node (node (lf 7379454317793297612932) (lf 3506557) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288670225) (lf 9372081009808703979598) (lf 3288670225) (lf 3288670225)) (node (lf 1712209) (lf 7305550241306580729868) (lf 1712209) (lf 1712209)) (node (lf 69827109511283) (lf 1107975676206415908) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 97316511015053) (lf 8043564128240474112028) (lf 97316511015053) (lf 97316511015053)) (node (lf 8254906427) (lf 1157516373229092878) (lf 8254906427) (lf 8254906427)) (node (lf 135804250415315) (lf 738668406630432782) (lf 135804250415315) (lf 135804250415315)) (node (lf 140754468946108) (lf 9076843034835289964626) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 34636696870927) (lf 7379535391378320605224) (lf 34636696870927) (lf 34636696870927)) (node (lf 9445588753034933305504) (lf 90170758955044) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853205) (lf 108856348983318) (lf 14832853205) (lf 14832853205)) (lf 3522847)) (node (node (lf 101716168335525) (lf 8855419039062914973748) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502109321) (lf 639585921662042120) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789388489) (lf 945847186716147738) (lf 132506789388489) (lf 132506789388489)) (lf 3277139))) (node (node (node (lf 112709673787531) (lf 6346382602065745772560) (lf 112709673787531) (lf 112709673787531)) (node (lf 1491124) (lf 9298276037806919712880) (lf 1491124) (lf 1491124)) (node (lf 16174948557) (lf 747674506507796492) (lf 16174948557) (lf 16174948557)) (node (lf 139654621749430) (lf 8560235097389424853030) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 14295474329) (lf 9298140883638609985564) (lf 14295474329) (lf 14295474329)) (node (lf 12685107381) (lf 91268122460182) (lf 12685107381) (lf 12685107381)) (node (lf 8120901717) (lf 1044913185855062030) (lf 8120901717) (lf 8120901717)) (lf 1056889)) (node (node (lf 270367) (lf 9150566937645734903848) (lf 270367) (lf 270367)) (node (lf 125908377247941) (lf 1157540566109143108) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523603999) (lf 882796790993436694) (lf 8523603999) (lf 8523603999)) (lf 3162411)) (node (node (lf 8560118009301034123428) (lf 9372080996614564446262) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 120410416439435) (lf 945830694041632776) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 1107994367903711258) (lf 16846250187) (lf 16846250187)) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p33645 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c38289ff204a1c1c4fe86f906d20ddc4f9864d09fe155c80985cb0d2a210c38a87e3096d404e382870313fe0de438489fb1f6200c4301899910de16cc2d7835b06ae0d441f68205005a40841184fb18e061c1c4fe870913f61c144ff835b06ae404c2e585cf12ba3ec410386031332066c4ec864f15593ec6381870913f61c144ff90110e061c244fd870713fa404c2e7895d00aa227c02b88c1009e012480b90150b6616a41ae8351203e10c41bb90271f622664037815711c5409e382870313fe1c1c4fe89f30c9a2b2280fc7030e1227ec239870713fa14140c1886f00da036c39b87390e2e1c643a287a5100204940b488e3010600320b4c7050e0627fc37c85a106ba0d242ae82fd0b320cfc0b481771235404e381870913f61c144ff85b30b52180c300899913e2409480f9013086201b40468095113e238c0c282630aba0bf480787350e2a1d3c0a750258e061c1c4fe85af06ae0b0480b90239f422302810c0850019407e381870713fa27cc38289ff0c9a2ab4381870713fa27cc27f870513fe193437c8695108a1c5c39b870913f618044f88603133216cc2d49015201e10c41f08bb0a01f01b4046889f030a403a80ec39920370dcc80ccf270f71405e15f82c112ba015c460501584c2098c4ae8055113d404e381870913f61c144ff8377202318044f8500f88e6036a42cc85b10b1403677e8210a01716cc1ae835b011a03ca7e0c64d09fe155c34a84b51f82210a804c375200f1edc3b48196a00b3d540da50038ece1ed63fc87b49f631c0c38389fd0e1227ec2e689ef0b9e257402b8fb102191d2e38e874aa0030124027800c9fff0dc43d6c5b90f5a3ff642788089ff71c1c381867c9e7b104479e4f718b6616bc00d800f07dd1dd63ba8f7107313fe61ad8349005a00ac1274ff78e121c0c2dd861e9feb1c0c2c785b69fe715940ab4ff18bd61a7a7f7c26d033607f21d5c36307553f6e23e8fda9fdb3f240a74fcf8b421c0c7e74fd188ee00347e8836107cd3fae1a485a102f13fa62e1838c9f8716647e184b690c3166437388610ff53f9e3c6828a9fcb0624181832306bd3f8e2e281aa9fc309941184fdb86ee0f9a7e9c36108ee160c7ed8fd30b6e0fec287838c8c6b1c242418634958706ec0fe4ac195822b0c1af4fdf8b42168c1af4fdd8e1218d27edc55f0ac20e327ecc3fb08b93f5e3d0833e9df716e477d820e9fa711dc7e985b69fab0d841c547998eaa0b9438d87989fa70f2422e4fd186c60e7c0064fcf88ba17f43104fcd8e3a201a7e5c71710893f262cc874f10b61ff27e3c1bb049d3f160c4856f012a055a7e1c7fd1f83216c3f148038e36200c2cc4fbf8b3a11727dec39f005d218643188609f7739642948e509f73081401683ec9f6f2d445a7835e9f6b170c1c54fb385d20aac14145ef8bde1a7a7d8c26d060e066c1154b6596ca2d9c1af478f83163e842d7835e8ea3053c1458751108e1e3a7d7c5c7084d3eb62b686e29f571bc43104fa9805a00327a9c1071f4e3d4a7c9c3611f253e9e2898fa09f4b0a540834f3b87ea3cec1084fa38316145c0964fa1831604b20b9c187064e05ca3b6c5b90eda06ca397c83d0e5d3e7e2e385c09f3b1bb4342479390c61e4a7cdc5fb0b813e661b183a48dd71bec3754f9790b61d3a7cac7010c5a0cfc415882d0f493e4e26084a69f2320f44294f8f8b321fcc43187fa9f1b0d841e583a49f17218c3f64f898c163e1e3bf881d909e2072584cf3b07ed1c2e3bf870b103a183a406c6390b711f561ad83510042006c11a4711835e1c24382870306b60d242fd86c50d8e147416b861f0c4210cc11b824f08a61c4440647c18ff21f02388c2130f0e1c443ea83f9161120367bc8b308f072034387c70f0f053e1611b82129f0708fc1094f81852a06aa7bfc02301893df60d98f7b832a3d567a7876a94d701947aa47898e121c1c53547138e261e227bcc3f91e76084a7bbcf2d072d3dd638987749ee71dd41cd8f718e261f0a396c8510e593dbe21c8f429edb1c2438385f10be60eb40e4839703661f043fc877293ef1c2438385d10ba627da535c5d10ba629aa7b5c0151e313d0e7a185b88fa320f43e847698e261da27b4c21b1ecf065c7b2cf4f0efd1f6e79387da820b04140064f638392175a3f0c7f90fc13d862dc880f0fbf20943ef4f5f879617c27aec5b90edb1db4428880a9eb7132433e4f5983a206527abcbb7095a2e227aac01b00193d4e00e810e9ea310547a54f4f909e1d82392c84f0e493d3600f84c1021d3d2e79a83f69df33be43e84f49808603c27a3c0dd00463d1603280c69e8720447a0cf3907f13cfe2078f3d87ee3ca679483709e771e1c79cc7f90fa93cde20783f69e6b1f542dc871110213cce032802b00193cc61fc8f2f87363cb678687ce9e570fdc1ba8f298f9a3c9e42787ac9e4b1c1c38184e70cf93c8e03280dd018d3c865988b0981ea2c22386c7810e1a1db40d94f1f854206d278ec00f0b7e3c6e0328f198046003278bc06500193c5620783749e27086c0cb4f118b720e6c787c80b1e1b21443dd47838f060842785c5b91df6084a784c83d0f053c1e3c186371e0b1c3c781c80d0b713c0610f841513553bfe276867c9dfb16e477dc7831df320f44064ef78f023bd6428876c9de70abc33f4ef188de09842e8862c9ddf0d6c1ab81b903fd) (ReplayFast.packedGroup 6 0xd2403e8085114e069423680db04aa097c4ea8987049e078411650358e121c0c23881810e6a16bc1ab80db006200d47d088c69f93060409985771f920532819c5b30b521d3c0a7806d086140c61608691205f049c425902d900a1d22815c3b3171213445bf49ef80d227ba7dcc5d11f7140a63848703049618820a7c2fd029d28a6384870308d6118452d486f945221bc5bd83b71705402e2f880490be53f9e38487031fce17348054fe78e121c0c7f38a3ca04f055c08450258e8a211c3ff50238956042238cc7190e7140862d785a106ba0d5c1a48fa1004605ea80fc71d0fed405e4318758a02b02cc006501381020032808c01f07193fa600f8fe892bb049c4ae814e9077214441d4a51853619ca514c86f077a28a24fdc7090e0a1c0c4fd8a511505403e033800ca017174c4c350039712103c5d14fe78b9e25ba7dcc03715553be638287030e0e2a143848a830b6616bc1f78a430b9a00d45554aa589e62a8e38387050e062a143338a7094ab1c14381870915060d6c1a8823514a318144e749fb8e121c0c4fd4a29876a2e524fec7090e0e17e43818a81118e261c51e85d300722aaa4fdc60113e7181c4e549dd8e121c1c2d985af07ce17c2144c64f05ee0a2434a878d10b6210a4d9c3e1071125ce1ba8931a0060652462c7090e0e07b42f9473d8e3a1cf20d2c1a511823be2451c00f00190696381870514ae1c2452881a513f521ce1c987519e1e16e20d2c8a3034a1c1c3818a550e1229443a889730b9e21cc3828a57118a24c43688f9b17691e0e36385b905ae1e0a498c7071146069438487510be5231645181a50e0e1c0c52a870914a21d444b985cf0be62ec2451c7070e0629543848a510ea225cc2e789f300321c1452b89dd0356193c2e28bb08ea3063c381870714aa1c1452b870914a21be43a88a290a02173430189b30336277432782f705761a547f388428ea31c0c3828a570e12294455187030ea2015c462805511461c1c52a870514ae193c7dc47518e061c1c52a870514ae1c245288aa50ea123d62d9835d06b6028404f806501e11d464f9801900da063c383870314aa1c1452b85b306ba0d6c49888a301e201944fe88f5013e157417e819b13ba0aec0c0875093fb27cc381870514ae1c24528808913f524c6381870514ae1c2452889fd0e121c0c528847304c606144f9806d031e1c1c52a870514ae1be44ee82f705760a2c3c687150e6a1e8406b833f01461c0c1ae8feb1262057c5a14fe78e2a3f9a7dcc7070e06295428282bb0e0a295c17b870914a211cc131818513e601b40c786f90b420d741a4828b0f1a1c5439a87430f42035c091833f014605940bd89309f6314140934fa98b6616bc1ad835700923ee278cc02d04093be6381870914a21c144fd8a56954b193c551c9dd13fb066c4fdc603136527d62e287090e0e078c2f949f386a20d6c381870914a21c1452b8603046226ca4f8c5b91df20fd24f7c029001927661b88999a006064a4aec74f10b61d0a471c7191055068e1ad835111c6068c007823491c70d6c1a8800d1182066c02e807d046123061ad83510459227e38487070be6015c2f8486f954a2a8c1d98aaa8fc720b43e347cb803200323d2c021096f0054103416986b60d5c0ff820500263c6207fc7090e0a1c0c4ff89fb13321c0c38489fb0e0a27fc80887030e0e27f407f88c10582060c25b89ef0a021c244fd846f0fc61f2c04a808d11c6227c131900f0e6e1ce438b87190e8a1e94400816902491f2e3f187030e0e27f438289ff10de193c4ec80ff11820b0438489fb096e27bc2e6850108de16cc2d4835b06a210c411a8369031e066c1e2895d0f9609840ed891b8e3a1df2437c7030e0e27f407f88c105821c244fd84b713de1734280846f0e0a27fc37c85b30b521a54300884913e21c643e387e3078a246c1b484308fc71c0c07f88c1096e27bc01880352016227a07fc86f0e061c244fd870713fa12dc4f785cd0a021c144ff86f906b60d444f989f5020203fc4ec88e305ee0aec34a87e3108608d438a818f1fcd27d643787030e0e27f438289ff0c9e04044ec49f38e061c244fd8705133227fa48dc06d0e061c244fd870713fa12dc4f785cd0a0211bc37c82c10d2a211438b87e303061cdc4718089113e098c06d47e380da1c0c38489fb0e0e27f425b89ef0b9a140438289ff0fc6180444f808d13e121be381870913f61c1c4fe84b713de173438289ff10de27cc326891b13ea1f544ccc603133127d67da8bb092371c1438189ff0e0e27f44f9870913f612dc4f785cd10de16cc2d785a906ae18044f884270862019c0368603133202340498095113e238c48d82bf05822574460800d008a3e8225bc7030e1227ec38289ff20221c0c38489fb096e25747d880310e0a27fc2d783570c062664805889f0066408a27cc017001912de7d880310e061c1c4fe870913f61c144ff886f0b6616bc2d483570c0640944cc900b113e12dc213843107de0f9c033806d012602542e588e309f21f8c32789d91f523fba27cc7030e0e27f443784f913ea0e8400647e38e0a1c0c4ff82fd0aba1c244fd847304c6061438389fd0df20d743f1491b8e0a1c0c4ff82fd0aba1c244fd847304c6061438389fd0df20d7432684ff0fc71a5442188450e2a1c5c3a787370ffe053406b859902c2028c7f5891a896f)) (q (ReplayFast.packedGroup 6 0x231c3c88b42829f053c3818709069216841ae8177022225021c5c35106b608ac1d0433b81ea053e04a8ab50e061c2404a835106b6053c11a89cb04462be2145c5c70715075e118842d0741053e0c7814f0e2a1e3438287030e122a0c17e87071502075c14a89e284b301a400641d78c9e0aec145414f8e061c240c0870715021d0c0a788c70a0a0b04091414f8f222c5204ac7090e06075c3828a83029e005c04a8875001a09640a1810684b71c1c3818ef2829f0cec00b80950e061c1c3848a8103ae231c1608505030601b43828a8310ea0a543d1800d00ca11c409387430e8a1c5438b874f0e6e053c481808100f6020c4e588a7034a096c23680da88e31c2438185b306ba0d6c1ab8031040e03c44c38033114d0cee00b833b012a1c0c38387091502075c46382c10a0a01b43828a8310ea16cc2d485cb13ea1e8c00680670e36299408184711206170c17e88c1084e210c01888f48e371c14381870915061c1c54086f90b5216843268fc116862e8424485290a8a29da238c7070e120cec2f888c508e20f2c38185b306b60d7400b809510ea003403280f1114e1e8c38d89411502075c46382c10a0a060c036870515061be42d785a90206131c48182fd029e1d3c38a87430246045c536839d0942296c53b84671f9111c638187090b660d6c1ae8017012a21d4006806501e2229c03387a30e3625043838a8103ae231c282818300da1c1454186f90b4211c422e8a5b0afa029c2cc8aed0ffa193438a903514c9211611680a08ef71d1c416877a9087060c4ae47a38e0a1c0c3848a830aba155c481810314c902ee2d9835d06b602ec078471b812a1c2438188750d2b156c27c45e78f460cfa2adc35d00ca3faa19dc0950e121c0c43a8017001a1c24381835d06b60d24032833b049e3fac4ea8941014a229c03f807d074327ec0d2433b8e0a1c0c3848a830b5216841a8834900ca019c56f871105d615245788a170d5a29da17dc5c30be1058638487030b663f3c312415f8e121c1c381835b06ae17c42dd85c51586188207fc35b06923f1a04ac7030e0e1c2454081d7118e0b04282806d0e0a2a0c43a835706a2025419d82fd05ee0bec48189e31396040c7e28089034a229c2368289006200d40198a3d130e3ea47f78fe90bce00b44ee40958e061c1c3848a8103ae231c160850500da1c1454186f906ba03fc2ca855d0aae156c4818a65034a040c04a808b13c6272c453864f04b6057c7f5894102c21a542e58289006a00cc51e8fa9130d0a260c1812701b61d14423873682c3060c422884b0e2e1c6c39b87a30e92035c19f81650245057e38287030e122a0c3838a810206278c32788c70b5e00ac0118fdb147a00d455640ff8e061c1c3848a8103ae231c16085050df2057c0158023005205842e582890d26197407f903885131c0c38387091502075c46382c10a0a060c036870515061be42d785a106ba0d24421884b0e2a1c6c3a78749029e048c48181771282045c53684ed09123f041448a650206278a0b0c5b30b5e0d6c1ab820507da27f207fc7090e0616bc2d08357069213cc1588a6d023203fa0afc7030e0e1c2454081d7118e14140c1806d0df216cc2d785a90b420d741a4817b128205840af9039022e29b41d0845d09da296c57a84a1098229dc21381a507e628a45738fed13f6029c4818089114d2bd638287030e122a0c3838a8114ca19345a1815915d9057e38187090b420d241ae817b12821c1c54081d7118e0b0428281830e0a2a0c37c903b083e4084536811715a2048c3a187450e2a1c5c81987a3120602540458af51396229c0af825b067d1fa638d87e8a04316842d787030e12075c463834906ba05ec4a083a109e6197427680070e0e2a041608505030601b43828a8310ea1be42d99039022a03fc81084a7207a3f3c0df802f0062049c81887430c9e40da81ec7030e1221d42fe840887431c2438185b306ba0d6c1d180270742296c0788a3d114e00d40538a92a0771c0c38485a106920d740bd8941000e075c46388750e0e0d6c1ab9039022e29b481d8403080a40842dd8027005a0e844fe85f1040940ee00387030e1221d41d190210bfa101a81cc7030e0e1c2454081d7118e0b04282818300da1c145418b1502461934327874314ca40de4f18715206b040c3a7814f1205408638187090b420d241ae817b12821c145418707150216bc27684a114ca19345a18aed02b22c520b0c7030e1216841a4835d02f625043828a830e0e2a042d785770afa15e453b8a5b14da0e8c27684a114ca19345a1816115d927ce2e285f088e31c0c38485b306b60d7407888a70b5e1684233847108da296c51e81a508ba107c1f347918e0a1c0c3848a830e0e2a04326864f14ca04044f1478f90c61e420ebc35b06ae0d441a4878f001e1c2438188750e0e2a040eb800d008a011c81080230bf23f9c4a087a196221dde575873582b22cea0ebc35d0e0a1c0c3848a830b420d24032817b1282075c12cc903010602044f981a483af05fc032803100da1c14381870915061c1c54086f906b60d242ae82fd029e1d3c38a87770f421cd44e59035130e0afc12c833f063a0c6c18a89d501fe285c12781af04f6075c0c889e2a06b1c0c384805700a228f4453825b20691cd638287030e122a0c2ae817f00da053c3a787150e6a0194018835b06a2) (ReplayFast.packedGroup 6 0x254454838b0b9e263402b88c905821414144804d80da1c1438185b30b520134218890500e2295a1c5c7030e0a22a40c28081011a0984018818f0e0e2a1404a86f90c5a20ac418882d0f561d1c3be808f131a015c46482c11f61023e15f81da810300c4020838f0e0a1c0c3838a85012a1be4521846f0b9a14041e187c9100a20bc04088a904c618b2040c35d0b660d6c0778043012a1c143818707150a290c2e6801d007e21dc006855b1621010e384870713e5010604087030e0a16cc1ad835d008203c445487090e0e023c3f285c30be21c2438187050b660d6c1ae804101e222a404787e50102170c383846b0be6172c021809508e6098c54286f90b5e16840b0862d037220ac4ff882d056e0e2c4248fdb14d213fc349865d154911ae04087030e0a16cc1ad835d008203c445487e50b861c243838357029307f42f9408f8b660d6c02085af0692023c1f689f50123093c0b0408f80861c0c38285b306b60d7402080f111521c1c5428095148617340478aeb15560344563408f8102171c3bb408180861c0c38285b300821c2438385af07ce020452189f310dd02062d987050e0616a42188a5514ad010e01f87050e0621dc02186951289010e01f87050e0621dc00b900f0e0a1c0c021890500da02542d9835b06ba010407888a908e6098c38485a90b42117452f8149026604c453e8a1d0a921b0c30f404f883e019c04c4043807e1c14381887700860034048808f118d010e3818705012a020404188a7139d010638287030e0e2a1404a8031008217342e78a43131a098402b8055119222a4160850508e60a243818705012a1c1c54280410b9a290c2e7898d00aa22a402b804f0b6616bc2e583e50086076603687050e060134482879100e2273c52b819b06ee0432026c35d0b520d440ab404380da025438187050e0e2a1402085cd1486173c4c680551152015c02785b30b5e172c1f2835d0b520d44813806d0e0a1c0c1ad835106ee11aa020c7050e061c1c542804311aa010c130804107c202343818705009a22a40c2803103b2201439d80db0b2e20c43d5877d0e921c1c5428595131a015c7d888c88b2f025437c862c8b2b01b438287030b6616a41ad835103b6063c218846b846a295c03989ce83b3010c0468261012a1be43fe407d857e0762026c043007e1c14381887706ba16cc1ad804d00fa03ba046c0310e0a1c0c3838a85012a0d742d9835b0b2e1654239846b1152295c077805500a60234045806d131a23244e78905057e0be44214261812a1c14381826104c6263402a88a880871c143818a4300620d742d0834902f6251402188c911ea240458848f58e061c14021803f10ee1c2438385f903da004402d800d0b660d6c1ae80ef0e121c0c2d0834900ce1e8622e824f0c49010e38287030b420d241ae817b128a1c2438380410bf207b40fb80511152010c0afcadd0e0a1c0c460821b139d010e382870306b60d24052824f13ad010638287030b420d241ae817b0f42251201fc7050e061c1c54280950df20d742d785a10692010c521846f0b9a14040af8031004e05ec4a28041172a2c4448088c9007e0114454898d04c60afc316882b105a212447a8692920305fc38287030e0e2a1428080950b9a1be42d785a10582045c53884f30cba40bc34940418e0a1c0c2d0834906ba057c0bd894502fe009c01880950e0e2a140218a430b9a11bc38486f9008217e4454804504c6232431687050e061c1c54282c10a0202542e6846f0df216bc2d0882b105e20b440288490e8e1f243498125078623d632e84d711e9057e04a87050e061c1c5428043148617341ae85b30b5e0d6c1ab80f1115204b44648035155603fe384870702be17e2021c7090b6603fc1cf8043127a3f3a021c0ff073e02543818705008622a42398263030a1c1c54286f906ba16bc2d0834900620124023817b131a23244a285cf057e1414316882b105a21243a38693024a1974480493d8e121c1c2d985af06b60d241f683e70b863f1c2f944658e061c2431240ff8e0a1c0c52f8465008622a4384835d0b5e16841ab8349025a05ec4648945014e2a4c019862501fe2632232c09508ca1c0c38280431152098c0c28707150a1be41ae85a1069200c4024817b131a25142e780a70c5a0364494c82f1207201439d404386ba16cc1ad8f4880831c24383835d0b660d6c0788043008217e206bc26308e6035a480c11711eb13cc53847778e0e1c242f8455b8e0a1c0c2ad80650eee251203ec00d00fa01fc463c8c7139d23c62948a7c91ab0afc160898d00ae2322463c7050e060254453c60514ad21d64ff86818d021d1242ec01100191d6638487070b66168422e839f0be105260c280a70afa035c399873910c620b43ac875302de0cd40a447fd905e18b23f2c0950e0a1c0c2d985af06b60d5c10383ed131a3ee452147a384362d723c8c0950e0a1c0c301806f12091e361b18015079a0e223aac5a908611d16382870315461d14538474f900a1d523a2c119162d1c5e38b890111e204fc46a47178e2e24a40998a128e8708dc312471d8e3a1d7a39bc3cd00b91c6e04a87070e06286c2e789648e2f04e4098893c8e2b0b8c108414f879a016a04ac5a9012a0d441ae87030e12053c0ab890288e32cc420a8ab888db217438b87e509690cee00f800c829f1c0c384833b029e))) (q (q (ReplayFast.packedGroup 6 0x1ac638487070d6227dc4f485cf13d51ac6384870712b2256c2e689568d2b3d740da468b8d4e1a947bc46818e0e1c0c7f3898a8c5b10cc1fc45979ee606da2cac5cd12f5156e7ae81b68a47204c2dc44ff901616e226dc4c9073512ce53f89850ba628ea238c6b30d5a00e2237c6b10d5600e20afc15f071111ae158828288cb1c140d28a070d4a280a1f5c40f16510fa631e8f02867b087c55f42fb882a087c15d40fd87e216a41a880fd0b6610b438487050b420d24175854907d20cf417d83c3140a180c50343c387e211c429682be85f71c2438282fa867b0fa42d983f10b5210b438282090786274c353833c87d30fc42d485a10a921c141f48471057e14b417c43e987e216a42d085490b6610b41ae833c87870fc423882e3057d0f061d9837087172c24109435d933a1acc4d5433d87e216a42d085490b6610b45668b4b1e02087c4ce813f12150bee506860314210be64d086a713850afe20a8acc85772c2410842b79496292430189aa80c716e4787839680c3018c0008060825304a40864289890e09dc078426187d216b41f5425d88ea3f62112c47d0ac216da110c7010c590766137823083af00542e189b282f7166c2cf842c82cf14242c484770b6d05960b68531203e1d7a096c01d1fc503fe16085050b32409409140e38046038c0f7805c807f0a540d64039807200fc38287030b6616bc096802300560f9c52180ff10dd04b60968017007e0194382870310ee0032096c35b06a204b411883a0825b16cc3aa8039807e007c01c806500d203f62d985a906b60d440eb40398e0a1c0c43b80390019023e3ba81b480730d741ab803f0b5e008c0968029007201342e187090e0e16841ad8349011e0ac42f98ffb03fa13b414a84c10219023e381870506ba0d5c01f85af004604b44648039009a1c1c4ff86810e0e1c0c2d785a10cfe13ca01cc7050e061c1c5428877012a16cc2d780fd011e00e42e685cf1486263480083ec8073023c07e87050e0621dc00f800d007e1c14381835d0b6616bc1ad8357004600a455583ed040a04b4521898d007223220afc00d00460fb2047c0fd007e028c38287030e0e2a1404a835d0b6616bc2d4835100ca055c4828181011e17342e78a43131a0fb402a803104c2015c45488c908e60b0428280d90e7220b43a38126811f1c1438185a9007e01941a8835d02ae000c1ad8ac702be13040878295011e2d720afc03f00d22e7c59d87050e0616a42d08ba90a8a23c20a3c42d070d03f61b4803f0e0a1c0c3838a8510ee025437c835d0b5216841a8838f0056057c521846f0b9a14041e08a8d0f8a1f1c423882d0ffe1f9c07e8a6b001a2b1c0348b3b02ae2e7c48281470b32148c53e8545091213042598a6881fb005401080fc82bf0f343818705007e00ac07e802110ee0d742d4835114d6055c1ab82951ea503f601f87050e061c1c5428877012a0d6c1ab8351040e26342e78b5d14d62b1c047c22b0432273a026c7090e0e010e1e582fa808326641b9403f807e010c0af403f80820d742d78357007e01341eb812d0e0a1c0c46487030e0a16cc1ad835d008200fc02683d701e222a42d08357069205ec4a280a5014e275c52f839d14e23fec08b8745152e27fc01982b103722632040c0170219013601f804300821c143818707150a02541ae85a106b60d5c1a4804d0b9e2634103805500ae22a4464817b128a029405389d714be3bbc1ce8874809b1c14381835d0b420d240bd8b110e6a251201fc041071e1c143818707150a0254521846f0b9a140402683c30f8e20b43a38081151a00fc46482c1024d00fe3818705007e279404a8707150a290c2e6804d01022a34237850100820e3c1e187c5108e1ffc37c835d0b420d2408080fd02f62c445348905128a059c2ac8598807f013404a87050e061c1c5428a430b9a0204555804300222a345d88b5d08de1404020838f07861f2440287a7007e21dc37c835d0b6616841ad834905760a1c006817b1622156c4a2816501de0cfc13188a881031c1c3848041007e1c143818877075217e404a8a4308de2a14280838f0b9a0f0c3e3882d0e8e1f24402882f0f4e212c1ae85af0b420d5c1a4817b128a05fc04084e7011e2ab40968aaf11921a2c093408f8e0a1c0c2d0834906ba05ec4a2817f008600fc3838a8510ee025437c8357002207b400688c10562273c4ff825d056e0c6c19f89fb044a0be41108a57120a020c55e40818e0a1c0c3838a85012a1be42d785a109de1974349833d0c590136382870314860d742d985af06b60d5c01880f1115200d409688c88087010c38187050b660d6c1ae808101e222a40c28041071e16bc2d08357069204b40bd88c9128a00d40198a43131a01341ce8a5f08ca029c568811513fe02360dc824e809b1c143818707150a14141608357069229c408b8579162a048c3a088630fda136c32e868915462c444ff89f50561010e04087050e061c1c542835d0b5e0d5c09688c90a0a0b0404a87030e0a16cc1ad835d010203c4454847304c600743838a85023e0a2402185cb0b9a173c77c8a4303b22632021c7030e0a16cc1ad835d010203c445480411556010c1e5804c8103063c38287030e0e2a1404a803101020984046805500a6263446485cf057e023c0c185050ef6049a046c08100820f34046826100621c143818707150a) (ReplayFast.packedGroup 6 0x20ec4038a5115461a36338829b038a07242ed85d7075a181442383a68b2719cc33886fb062e1a3417287930f2a262c43285930dd12a962eb86030cad2a0e13a8fdc94a3084410782d7046e29424fdca7309a213544fd8d7094cb17ec1078237038e070c14d81c9151a1a2472149fb899229cc7818f090b723ce427f883b100e0ea41d583ad0866110c22a83f907ea14a42458aa5042a181430385d50bb21a2433181c913f6070c30e861914ca2a0c287856916be16da552c211041e0b5c11b81c7103e0a6c372866f15471a246e94a7390123d3c7818f090b723ce427f883b1e1a086c108820f05ae08dc5408a7314a229c4014802515262a5e2fd839b086610e431386e50cda1a245ef4a9381ee2fa2538cf031e12086c107823710123d3c5384a51805a207c0e386e514a129ce4048f4f04363c0c784820f046e29ca546c66f150b175c372897894e713542688a8114e629c40128be8950307540c94a7d8536071a534ca69043613fc78188091e1a3c247a7820f046e29cc53b80f91bf629c40148a7b873610e467f4a7789a213546d04a73805a29c60e181c9032529b61e6838694633c247a78a3094d714743654a6981ee35da52fc24b0385296e1d383ad06e1272e10783f50c1a08dc4e54a57838e071411b81c9041e29567b281929493083c3068a43846e18a43114a4189560e1a51ec7670f0e28c251ac40f14673ca41fa4a318326083c0e48237038528a61428215035928763448a1789fe20ec3384a0781f2281607b8d5a8c5718ac10b860c9407171c1c649ff8cda27f62ea86e50c52187a4fbc5c700420e32431c48b07ed216e10f84150c1d214634486550c021752427c0f91b8d211e21983f4907b10e41cc8f2d07e920d61fa83ad08160e22419c41507e920b6372866c904b0b5c141479d84220b5c3ce481f8bf625ec313851d0c59205e10d88059e063c2410887c70f570b5c3d547f985860ac23d5c28505011e761408285032d060e21c839a82ff14744e7416582fe05920a3c361028d03fe0c180fe825300440944737802a1cda349c7071fe117be38385ee83031bfc349414d830205320a5c18102951b9e37d86e68dd31bec37446918dfe1a4206dc18501b5049e0c181268247060c09141258306049236dc6fd0db51e6e3d5879a8eaf1eac3ab475d900a1d72395c79d0e551c8e3ce87228e531fe439447218ff21c823ecc82d0fb11e2e416878a8fdf211c3f747f590b61fd23cac85b0f2903ee43180fa8fe7218c3f94815904a20d2408c83d103d1c9e41e8726900f214440b471f90a21c7a400c84f10651ffe42788148b7320442dc4599900e16623fdc8010b311e9e3ff85988e7f1fec2cc433f8f4e0cfa07dc73f01f527ce38487030c3d27ae1b08a6a82d705fc0b5416d82fe05b20b7c17f02dd03660c280d882e305fc0b8425d8b060972027c01b009d0a2e010828a93d30c047f040e38026038a06bc18501ad27961b0901093c70d847f449dd83123fca4ebc2cb1fdd27561b08fb493a71c147d640f3831a03ca076c18d01d903c60c680f087130d841c440ef831a03ba0abc18902ad10161b2840482ef061c0bb438786c20e1a1c6c361071912961b384a489470d9c25147018e023bc21c2c36107090ea61b183a8874f0d8c1d344a786ce129a200c365080110261b2840888070d94201440786ca101a371c7050dc51a7e383869e8d3b1c1c34e469b8e0e1a6a0bac18702e905e60c381788def1c0c37b46e18e0a1b8236fc7050dbd1b7638286dc8513063414441d786c2075a1d2c3630c460e9431483ad0ba91de64238778939f1b3c36549cb8c5210cc31147a9867e16647e687a8936707444ccc21b12ad263607c82e48f3f0cfc17287930f3d262e3cf833e930f0cfc3d587a8930b11644c1c02b075525f603280dd013525ee2fd86cc92f318a4310496983a206d24b2c4d10a4e3cc24aec40f06e1256e2558372918b23144ee49599e1a1d8a4abc7610325202640485b8927b3cd41fc851d127a12a61b384a892830f9400a83ec927b13247884905a0320e62480cf2d07f123d607a8b4a91e316bc2d084ec91ab07445b248c9a0360e5a463d01906e122a620583f4914f1c1c38185af0b423bfa43bc3b306d9165e38387030cfe19f414d84c90b2d1cc63fc87308d63135c1cd46818d621a0243ac29504fd215634486708d631ac42ca485383a606d2421c7050e061504362483f904a20fa415c82510a91ac633586b09027074c047480d90262032407c0270019202e012800c8ffb07243b6473997361ce45df47ed972a2ecc2688ba88e8f1c1c3a347e786a20d2438882ea8f933bf47c147478e8e25fc2e6896a8b2b1c1c2ca87c88fcb086c1084789881e3d2a39cc4d1175d165638387390f1216523e4c7391466173c4b447c7832e1d862dc8ffd0ec11f163838703012a29ec2e789828f771c24382809514ea1a9c5064791909e1d840c9477d9dea1eba3bdc7ad06e91dde42887bb07351dd659d8b9f0ebf14b41fc46bb8d761d5678288528e93074c55847478e121c1c51a8a730ba625f20ccc1d103311d063a0874917311d063a387408e932e4c26a8b048e8f134426b8b0c8e731c2439c474588661d0a259c7090e0e1c142594741975a134c58b473b8f820e6a39cc9790f1228c2340c7070e0602547f386810ba2290239ac80f0b71)) (q (ReplayFast.packedGroup 6 0x1ed477a83f70a3a0a7c0158737103f129c25583748e6f343c8138d74853f103c52d4165a0f6205c0b2802b053e34242ad8d6e853f205c83d81650e6e13fc77a85fb053d1cde27f8ef5004e00ac7ed82a1036a06dc0e9823f17a50a7e7f4802b1f92409c6884165948213fc41d8ef520921a842fd873702ca0eac6b784c9054206dc339823710c9059627f8ef51e061f44784872f0866407c1fa83f9047e3e0c20981b7015e0a7c150813f0aee059239bcf030fa23c2440885fb1e5e1c4427f8ef51fd21cdc1fa83f7086614741d383ab07920f1c1e684e3103e2b644ff8377094d2b666348bc50542214a4ffc01b108a1c0240fc71116b6326c84084250b6d1cde78187d10bf63fa478488111e5e1c4427f8ef50e5e102c840881f074e10cc4ff823f0eda06dc05681c903a60a84067873717c927fe1d3845915b2316c00d87e8903f3c0c3e88f09102217ec7978fe90816420427f883b100e0eb41e6904f075613244ff8689103e18142ec81d31829207e2fd84ff1076201c78187d11e12084410782d7046e207c37286230c5219cc0d885d8a09f10cc1ce904ea1031c445ad8c9b00361c02520d0491c6a29040158d0f1aea156e11f855a948341242fd8f0309fe1f44403883b14820fd421983a707560eb41e584c91ca627fc3448e549483412420584151932006c520907f8b860f2c1c44a41a092105464c801b0816202440084ff100e3c0c7848e531caa1a2483f86050c0e175432a83ad148141fe107823f20fb27ac687507b902e20ba52dcff10b7210cc3da8a5a905f35b407a8dc68fd30e9c22a8387074e12f425c84430b6d1c0626084a5094e0e1c26e83c720c5194e25a87e9105d0bde2078f030b7220243e888110f6a3d3c1fb860f0c1a0dc41ba81970326153c17b86530e0141e610882d7050141de26b8ab4a0eb10e47b7906d073541ce26484a4a0e310cc1cd906f87f241b6264904ca0d70b4c34e506986ce3e6a3f1c7e30ff5419e28484f2a0cb007c1c450638a6e14f42db42d1890e18cc02e805b05a207fa422c359069e06240c68844a0c31424252505f8c52182a82ec53720b712fc25348a9886622a41c45059850a09f282bc01b071141562b484a6a0a712f425350519cd208fc693504f87f2413628e84a88f371fdc3cd82e49ea73c0c2dc87d10f6a3d4a825c49306e9412607c88171fc51cee2dc84390e7529f653e8ab48d1b00b4344868ca08f1f041cc504581ee337a821c0f71ae14106122903f83ce070a518cf031462202281ec72b0f6d40ee389820ea0730f1c1d3503787960e9a81ac1cf032540ce00a89d4a06311d41c44f2d84363cb2817c0f71add409e11f9025854206da2adc2a10ab53ee67818f091f72084a810c6270a121bbc277501f886611647f88d08a0230eb425589d4956b3c3441d8ab50735400611f81b68fb30a7c14e87a8887710ec3ec87fa9ffb0f2c1d44ff38ea20e627f8c40f13e13fbe2fd8fe89fdb1eb44ae4feb8bea17c416988298a161a72380c7010db621644144ae795ce0a027f4c3610b86170202fc01100bd3f9e07c8fe381ee35627edc02b004e337c5f2823f03a61db27ecc21b0f393f36781823f1e12083a7e4c02b004e35dc6758bef047e3f1e0e7876c9f8b0ecc1cc4fc18bf60d8c2e485c09f73156c7dac2d71f630a6c1414fad85ae09f27d4c40f1ea70dd424983f69e930c2c3714f2f843e1054796cef11e5314741fb4f1184363c3e11f820e9e0b037402e4eff876e0e62778c2110c1e0b5c4e74b0587ea2a8e2198a77874e0eb44ae4a298042171c10a8aa3039206a22c9ca771e063c242dc8f3909fe20ec4038f0d0b2617ec51480f9157208dc125820f160a3c043448ef11bfa3bfc68083b3081e20f2780c671108e0a6c0e481c49dff3a440c18d2a9df317ec778c3611f3d2c167818f090bf613fc41d8ab9046e083c2dc80f915be3ce440384890cba0d8c34686891f3e37c42078b0507e92a8e205860507120eb42ec4a298b723ce43da84d1154628a477883f70a52122c1ba8de89de3103c7774a2989a217ec40488011e06204478485b91e7213fc40385c700423bc43448a0307ee0fd424584330cb228a45244a038042171c2058a03071212ac1d688509de303e46fe4eef81f237a25afc1e1034d2bd63448658954713242dc8f39075610cc5514a7b88723cbc1fa4a778b2617ec57a8a7709fe3c3441d8ab901f2092c53d8dfa96530b9c1404b179d1e37ec20785291e952bd656f85fb091219741b185b91e722bd258ac43313e12c3628c810c95eb2bd4582c43316092c2607b8d64960b17ec1d583a70a1218d42778af98dde187a57ac3f507f2103c2948f9f1bdd2b9e38982d704212b7e12281dd03852b0e212838c954712641fc4a85881e12b41b64a7381a201da534c21b15011bee21c86b08b2729a42c98029005a13fc7868a730df603e4532ccf30306372a4fdca850cd91bee26884d51ae1164e5348a731e063c242dc8f3909fe20ec40385fb13f603e437d8a65042e087455c82370426164c14d81c503922a8c423c66d0bae1b943148605108e187a2c9c0f90d42164a55cc1c703860a6c33986e50c4e1884541c479150529964fd8a731e063c2427f883b100e3c342fd820f14ca08dc0e3839b05362ad6219867310cb1b9431346fb94d216e44fd80f914e63c0c7848f3909fe) (q (ReplayFast.packedGroup 6 0x2ae426b8d6e95773c547184a658bf613fc41d85b90f823c0c3e884a7094a147426483f71572103c1258e3120ea3422524c0f51b9521166e5873781ea35c21bdc2d109820dea1bec68915190dee0b282d10bf60bdc0508fe909fe20ec2dc84a7094a14742648ab904961f0453280f51ae23dbc66f40a185a20bdc78185b90fa21ed41bd837d1e5a1cdc2558f1501411cde2538fb10a3a3cda1bec2d106ce17ec2e085c906f70b441b385fb0b823c0c78487d110223cbc17b837d097a12e41bf838306f6407c1d388450e6d0df661085fb094e14741fb83f9081610cc4f983a71e0a0df4422c8451575028679685fb1fd22d3c5a884bf0976292204ec0a1000602727d8cb4f16a23c1625384a509ba418a610c4432071292683185b709c612a217bc21b05a20d9c0b286a10cba17ec2e08c210b863c14014802d05ee3c0c3e88a4920ee12a428e83f91b1e10e467b8ab581ea338a524c21b1e063c24107823704220b5c27f85fb0cba129452484c91f622ad2524c5fb04360fc425284a70a3a14f427985ad08ba363c20783f70f9a1f5c40e8713149141de2fd84a10a0e13cc2cd86ef060b1b3436283050dc5419e0dc85f89b1f37a407a8d8ea09f1bbc27950498c3217e280fc51d09420fe421983aa9feb0b2434e4f2d88860f3c1d34c218bf6059410d82d10d4219747828001005200b401282f71e0616e44048f090fa220443e08f4f1e5a102c7fa901f14d2308483a8bd4a03f34a483a8e8e9feb13047b1c4a7094a0e1c29e90669e0b29c40b24bc58a3a129a53bc4c109491fa62198443073a0fe41f7851d0a1e128a39bc4430bf61fa47fa87050d890b460b290490e6e0b4471a8f030b723fc478487d110221f043da84331e5e2f1464c8a771c7e10e4687824b1e463044780c3b512b9326e1d9895c9153373c397c0f51ae90b462fd90491caa3c0c2dc8f090fa220443e08f2f1932006c5e2872f1ca622a471f82d1087241f2168c5c305a122a62e183cb11520e9a397c5b90f822f14344872e978b00a40168d0f1c7e1bec6ba472f89fe20ec4038f030fa23c243978a8d046e092c109820f1a1e3c0426485d51c7e10e47b780af027e373a2eac3ab075210cc1d683f50c0a175254bc43905a11cde39b821b0d420bdc528cd93146303d46f647378bf6086c39b8f030b7213fc4048f090f82201c41d8f4f0422083c16b823714622a5c7f48a50952f17ec3448a69151a00a40128bed09ae2a5a546c1c3038e072414d8a8c94a317ec1418db3053641da518c5fb1fd2086c4048f4f1dba29a4622802514611cde2fd821b1fd21cdc528851d16a63ae43448f0309fe202478487d1100e3d3c10783f914d208dc2198c310c4600943148f63038529462fd8fe90e6e086c5a98eb914a220240128f4f14d230c25a9c02d14e11c3e387876494a317ec3448f0309fe3c2441d8211041e0b5c11b86cd038e2906372829b0cdd207e40f8e0c906b00542058386903f03d46d9473784363aec76e802d1e0613fc4048f090fa220ec7a78a5114d2132462283cd07510b4641a839682cb059478187d105a2103c1fb851d0b721ed440f416585a229040b28817209238fc2fd85b91fe21ed427f8737054235d239bcfdb07222572168ca4109fe059440b873705a238c42fd8d6f0542135c7ed4aa580ca13e2168ca4102ca205c16885fb09fe201c77a85b90f823c0c3e88fe9154a41d45a982a119be008c6bb8d7917ca1a241db81d30bb52d4e2fd883b1dea06dc7ed82370992135c254851d07f210cc31386e50cde35dc3448d78954b390455282a11ae12a960da81b703a608fc60680231a150b46520881705a22d4a428c51d08160fda168c5fb0e223c0c78487d110223cbc404880109fe201c2dc87c120ea0b4462d8851154a3fa464d4aa5900e2f1414d828304fe0b5c1428aa519392f1655d85fb0e223bd40da8fdb0392074c2648bc5094a12a400a805d09720394831485195760eb41cc84c9094a12a425584b90a3a418c64e83f707b2214464d42d18b721f0483a8809100213fc4038f031e123fbc80f82d105360a0c13f89eb05ae0a146898aa58422084c34481b115490b462fd85b90f8241d478187d11e0a13fc7f7901f00361c444048801100e3bd40db81b51fb608dc0e984c9094a12a425584b90a3a0fdc1fc840b08660e44422862310a2418c1688c149fb73bd47ed81b6a03f27ac6884f058bf60d9c1d68399099212941bd85c096a729040b288171e063c243e888111e5e325427f8ef516a63fbc720801b1ae20a840da81b70392074c11f8c0d1e0a342a5a9c5fb09fe3bd47f48e4116a61c4432e8d71054206d40db81d3046e08fc6068d0b07be0f6c791906308b63f2627984a88e6f290427f8ef50b721f0478188110fa23c240b28817209238d471f8f2f1932407c7e4873718220edc7f78e528e6f008c39b4f2f8bf63cba80fc817148205948248e3f1e063c2439789eb1b9e343c11f84391ede3e0c09f80ae9fb708dc55a4fc98732135c6ba4a4182ca205c8248e271c4629047108b5b881e2b6678185b90fa21ed452dc3f70a3a207a520d0491c4e16e452087c1000241d468380231ada302426b8399075a0edc26089d51c5129062fd90491c4e3c0c2dc8f090fa220443e08f2f192227ac83a8d0693ff13241cc4165902e412483d8165081e3c0c2dc84ff0fa2) (ReplayFast.packedGroup 6 0x92c5bc49cb8b721ed434687c11d1a0e4481d84390496349a346cc9b1d710dee27f883b100e16e43da8f030fa20dec3468ea120f631121bdc5b90f6a0dec74f43bb89fe20ec40385b90f6a3c0c3e88e7f1cd2103c7f8843307760f0473843bb8bf60eac74084c90775211e77c81f1000a028478185b91e121f4440887b5041e084c797821505ae211c00c801319962f3483d8cb0908f202440084ff107617ec0d38285108e2b7c0e181c50496092414d82c313962ce43728a6b0cde1a247508d491d7610e47f84b398d9a1b1c2b18f4894d71b9430e867309920eaa4e5ce9f174e2ea4207835f1e960c2c53548479cfe3a047348689081e195c0bf8f4a8d1b1a3434484c90ba91ff659c8b3506bd1f662fd82491f5507c60f88593800a3ee20f8c00503e202847818f09041e085400e85c5007d10ee3448656874b1ff41d243bb8d12211a1dcc47f1fb90e960d482151df50876124801d035606a4146821c85ef10542078ca2843b0c1c7f0835f0b5616d40c4818d084e026400585c083eb0a4459441f18b26281a002c3a505ee10ec11b821d07723fbc2fd80a10b8a3c0c27f8f090fa2204477a800503ea3f6c15081f083eb17142fd800509ae07c60f883ba800b00142e041f1839207d40f881b505361c4414182e905ce2c2c1af43bb8bf606a410a89cb081e364a1dcc0a1105a17141dc8d1d077639a47f88f030b7210cc78487d110221ed47978ca91e463c0460e43bb814220b42e283b91a3a3c0c78487d110223cbc4f58ca8877310e47f88e6900423c0c2dc87d10f822a5a10ec5fb014208dc41685c517222e3c738823f047234cc7f78e8d081e3fc478185b909fe10cc78487d110221ed477a862307ee272c7978629042a087465d860900323c8c2a881a9186207244ae83bb077206d42b987d8962f20fc3b8443b814208dc17b882d0bf6171478185b909fe3c243e888110f8220ec7f7843b09a203e458b8239203e3f6c1cd83ad08c60a6c219843713e6188c31386310dca1bc433686870dfe14042fb81f703ea2ddc20783b507ee272c54c851f043a1f625bbcb2506be0b9c1414b178b7203e43da8f030fa23ea46ec443b874a0bdc7f78f030fa216e407c87b51f5237a217bc3a5046e028421d8ef91e0616e478487d110221f043da8f2f0bf62c5c7c78b77047e0bdc2198b79206610cc2fd895d1962037e7a280e101be3f7431142f79fe20bda5bbcf8f16ee0e4627f883b100e16e43e08ab9038607240f0839120773fc461283b7072d3e3e74f8f8f1fe210e46a34b1789fe201c2dc87b5046e3ae465d8e8d1fe210cc58b81c30c4607240f0862918620ef42ec503387660edc6588f2318493e3e2dc87b51d3e332c64d8ff108663c8a79bcf8f0a610e4621983910c463bc631485d899373a7c7808c4296f3351c64d8d2696ef16e43da8e69193639fa58bce71047e34cc791907b1861218e14d81b4899f085410844cb88720fd221dcef10b26281c11f82371e0616e478487d110221f047978f37087603e42658399073610cc26783b3076e32047918bf8899f32246f78f23076a3002265c5b90f6a2c5c6418de91fe210cc791907b17f510ee78187d109a2132c2678b1710c614a41fb83f90826103c2068b7716f210ea431c5b90f6a3c0c3e88c831bd23fc443183bd08663c8c5fd4863881e218c1b64f378b721f0478187d11de2164c503823f1e6e13441cc80f919fe0ecc67b4f3799f2348c2948f369de3164c50380a10042171c1b0823f0bf63c0c2dc8f090fa220443e087e101f23cbc819907d20760a2c1c484ab08163bc424f503b875a407c81d507d89a240ee4f58c82a0673c0c78487d1102202842dc80f90f8200842e385fb20660e2420583f71de314747788215007d40ce1d6901f19f140861508672a03f13441cc4ef99df20282501c5fb06c217021d2ca0307492d3e23c83a694072d3c050482d83c6070a1d2d033046e028432e85fb09fe201c41d907d035e08fc501902120a2351c6a48ff10d1210cc1d28627099220b2501c809100213fc40385c70042407c20583892076188c22c8d471406352283ec4ff1076201c2dc87b51e0620442fd908120fa103c7f88433074e0eac3118627075a132431486e506da19b455c86090c9a3a02840c0a10bf60d8c7cf507d9cd23a7c1be8ea0a0f70ef44ae50778fa20fda819c593140e08fc11b865d2066408483b840f1fe23c0c2dc84330fa21ed41d383f7075a14a41b684ad1a0141de07c8cf6a06702842fd901f0042171c20583892076188c22c84ff101203e44038801206540ee01085c70c6a09d413881a8a06733fc5018d00a04317ec22c83a720420eaa80fc0210b8e3c0c78487d110220fd44e58433042a0e9c31181a91f6309d431a4f6380323c5a5a7c5c515452aee10f807695470d8c7cd4a7d9996087c5394a65a0761f5a1bdcaa31fe10bde3588d9285a30f8481941658ad21b8a050c2f705a2059432e80a1000200a401680250b721f043da837b108a41d46848f0117a50dee78187d10982129c4288f62814302840b282d10bf60bdc1bd85b909fe1f043da8a65169e147425384a90956132455d90751e2a34241258a7c969f0d9c2fd85c10b721f0478187d107ee0fe420784331c6241d4684824b038617843114a658bf613fc41d85b90f6a1f0453284ab157641d478a8d090496))))) (q (q (q (ReplayFast.packedGroup 6 0x1aa48108a7920f619f284ac40b081e425484bc7a50711425625b8639170d12de2918f030e261f4425b90938e121c0c107874507f142462198624a11b2004404419b833608b255cc5cd0d420eb42e587070e0a16cc2d49091173e2df421383bd154e009c1d4908d14a60dac533907b14f21aa439a881515714246846908f0b9a0eb42e589890e6a205414584ab157319545d047a586b60d5c3d2428b86c22ae4145508f8c722e82846c6d11741422e5b887111779421e3828703210d3bce31c8ef2a11307440d950878d8a1b1c28e82d71ef126261d687070e0a12cc2e885cd131142160f081a8a1073c945d450819e4e1dfa83ec1b90cfd25062d985af128141ee2d485a10942150a40dcf75103541d60cb9071853640ee142827e94cb1514362498194ca0fd24b1c68917411c6e4b1871b08e21f12451c0271145258e38487070e0a260423886a5142a28642e7896293031c143dd903b0b9e26043538960a0771c1c3828a790d4e283a810c639204140ce2058a32a04318f45db500784b63f6e384870306b60d2412784530c3d27fe383870313fe19f25d6c6370c76229c5d64fb983c221ba7d8c6890cd93eae80383709f531c24381844b0c3d1e1641587849de71c1c381863d1de62eda7cfc46f0425215631b88549f1f18ec256849e9eef009c1d44f45804e2172797cf1d15e13c8e7918bbf1e4a2ebc31d8bbc9e4718dc5de4a5594aa0842741c1930ece3a0c3b24f179e720fda780c8e30ea51eb63d683729df33be43394b1181ee2c42337c66f1df320fc39a4e839e723c241fc84b788e20842145c5b30b520d6c1ab828b096e051a740cba9095a2ec273ac02d03f939ce1798f3a9ce340140c94e6d89fe201c2ed486384fe3bd44314e699eee0fd2732c7230f85347e01489ea9a3b147416b86c89a3307845c74ca98d461a947a14c9b9e12084a5cfcb9f171a0ecc5be4bc59e12190c7814ba797362e2c1d98bb48d5f1a8c78146a98d521abc01c4b9186b60d5c1a8834916ba3edc1d98b54971f00940e149578432255a0b4c02902d1231e1d988c6955740641cb48c7918e0e5a550cb8f155607445504b8f839e07545b74b85834a1a941fb430982ae0c240864b818ad60c0c0ab4b798abe15225bbc02107112c3e1af82a503d60712571c02d038d2b8628785071f312ae600d8fd4951b20447814a6b95c22b8c2db45d78d12175a52dc26901e527ee268839a90b3162c27747d996222c3c1af468d98fe019467a45d590b23f5a2c9c4ab1789128e1fb813900f10eee10f900c86f70a54140421d8992037e25584a4800b00141b380a10bf6037c0b2c5c50b81037e06f800502ca3c0c78482131f720b5c27f883b0b721ed478188110fa217ec10e840f07ee147436686cb0dca1b3c30484a9094e1324255866d0b9a0db210ec0a10bf60b5c27f883b077607d4141828105862ce438186f10b261a247368b8515be0d7a0cfc4ab094505960b280df1f71059606f80050bf602840cf840f1e063c243e8821307ee0b5c28e86cb03ea05920d8c4270139067e00283bb014217ec06f8e6b15be3c0c7848213033e092437887d90c4e11e47ee419f97062e0416b81f5043a0a0206fc0050142037c00e819e82cb059425341a188660e6a0cfcf030fa216e43da87e906ce17ec0cf823f1e061f4478488111e5e13fc41d85b90f8208dc1dd800d034206c40328caf196a1a241bd85938dca19b433784c9053612a41bec6c1050506c62fd8d2303620dee838862683631b941bd8ce2834317ec0cf823f09fe20ec4038f030fa23c2411b83bb034234ac344859305ae08442ea84c913f606c433841a18bf611643138623074e1bbc37881770c6a09dc065419f9e061f4478488111e5e16e43da8237077617ec1b380a1033e0064009837d038606842e0437d994641ec5e3419f89fe20ec2dc87b51e061f4411b85fb033e103c7f883f70866147431384a9094e1b9426484ab157219b41b68689075a0ecc1d38e74833f02841b3800d03ea0eec78187d11e12204479784ff1076201c11b85fb033e0df456f81c3151a077c7d9868915820194695437d9946019468c419f877613fc41d88070b721f0411b85fb20ea1a340cf837d1d211a3605085fb1e061f4427f883b07761a34520cdd9139703d46bf45938b262904141419fa0ea399206fc00501be028400e83bb047e3c0c78487d110223cbc2dc87b5033e1fa62078a5a833f0d9c6598f171a51037e00280a10bf60eec11b87e91e063c243e888111e5e13fc41d83670b82037c0e18ab9033e132414084a90a3a1b041fc84330c4d037e7358e7319563fc421c843301be347a3f4c4ff107616e43da8f0310221f443468e6b1d06103c7f884330c4e188c1d583a70dca18a426483ad0c1219b4326836c8d1b070c55c81e10d1a13243f483a8908f16ac213468d8c463ec41d345938bf6189c31086cd0d8e110c29b8fdd069a1b8a1ddc0a106ce17ec7cf439182ee03321bdc4d720410876146835e83e30c1c132835e800b164c2fd81f1000a02841f88ef906f617141c8904103c608721c8c5c51cd23fc478185b908663c243e888110f6a083c7978215195200640d481f7183a25741d683b5074e39c210ec9f5043a20b21bdcef90bf607c400280a1108e072478185b91e121ed410783bb03c20dec34689cb1fe241ec61883910872) (ReplayFast.packedGroup 6 0x187c11b85fb177a11bc354838a83371c243818f0313e23c243e884331f0a187c2fd8bbc82d30a2c0d185cb0e0e16cc2d785a9084e0f940b484c903362e1c20781a5144a198c7fd8bb6833716cc2d484270b5e172c1f287070e06066c2e983930c6e19f480143938e0a1c0c78187831e12147410882d708e21b2450a4169834616cc2d484270b5e172c1f2828b0cbe0d9c0b4819b081e2dec2e985bf0725174e38487050ba516fe31c85c10bf628521c9c4ff0f063c341f9839283371c24383870506b60d445118a27144a16fc32785cf1346066c4ed416986ce16bc2d985cb07ca1c24383835b06a22e5c5c3840f144628942df883d0b9e268c5768967045a08c403281690f95197e2d785b30b960f942d0865f170e103c2768a208cbf2eb427f85b91e1a1ed41cc8b93150a2dea30dc40f0b7d174e3028607147516fe38487051446180c51345998c0a1eea2bdc5fb210e140611b86208337066c4b3428b8a022e8c145863717410a2e0d1828b086614045d185cb0e0e1c141ad835109fe1cd4403881513e617ec5d28ba10da21a2451f86570bb6250414281c9035608b45ab821b139914061458433171a068c4ff87090e0e1c0c3e18f750cfe0a6c12d8b6b0e8606da145c1a305150efe32f866310e50a2e5c685b30b420a2c22e816113e608dc2fd8397174a1ef47868f091f3e13fa145c28b174a0e5c786908f09fd0a2e2fd90290a01068e0d19069034617ec38287030b52168453241a38af6068c14583ad0b9616cc2d48ba717360efc1b083b7156200541c4842d17362e9438487070e0a16cc2d085c11e3a11740b08af1046e10e44c08a590c0629722bdc3ad05162a8c1df8ba50af610cc79189f08af71c243818598877f2e942058a1520ae0afa18fc02d0751068e0d185bf0b9a02542bd857505160eb42e586f906b60d5c2e98a8f1e462dd41df8205156226242a8831e877f2e9401383bf162a0e9a2e9c5010ba63c943888b210a522db22e9c71116e61a2484545018e222daa1dfc40b0f1a285218fc5231eea14042e983bf10061db40da8867063e1b9a206c3210dd108ee1ad835706a20d2410d8b64834716fc1d6802d074e0d8c30d85bf005a070c0d183ad074e10cc14585cb0e121c0c31085fb174a3c8c55883bd13e22e2c205909683471d1c1d685cd0b7e0d8c01681a3074e10cc04a857b0aea140414587090e0a1c0c37c835b06ae0d441a4822d1182004402d88f101ba18842fd8ba5151e2d94578821b1392265445f8551063e08ec16086e910ce21a44018987081a39ca478c35b0b66405407746e78cca1b9a460c3ad0b7e0d8c01683a70c37186c2e048a58436087c55e4747875a17342df8363005a0ea40d1857b0a3a0a2c3a383630b822304384870506b60d5c1a883490bf62d945de821b1392193c4cb47478b5e168408084a704b613ba0d1c1e1002606a40d181aa8b7f1c0c3a387050af614742df47478e8e172c14583ad0e0e1c0c2d985a9174a2e9c5cd8361076e2ac400a8389081610b42e0867d099229ec797474785161d1c5df868917791d1e382857b0a3a1c0c2dfc5fb0d8915ee2e68095051615ec32f85bf0e8e2efc5cc83b314062e223a3c5bf0b9617342e9828b075a1c1c38185b30b5219f426488a511e22e9c5cd8385076e41ec5588747212e102c2168a7b15e2258e01189ea91e341a4478495180264212478c7030e0e19f42df88f0914b1c0c383867d0cfe0eb45d28b9f070a229c3848705094225c45d0864f14e916fe2bd8363051617042fd8f228b330e9c7fc86248af7173404a8501075a172c38487050df216cc2d785a90b420d6c1ab8351069216fc2598735101216e43ef881d1e721824305840b08d2425c5448217043e2544207841315820fe4219857b0b321cf44b1886f16f600c47b780db14d60374452496386b60d5c4ef49518b960eb4259840b212e1c243828a75173e2df41de836b154e298c01383a9099212844e38b9c8b7f0a2c2e985cd075a172c4b1840b0c0e254450a85bf1f351e0e29185b90e263ce484945bf8e0a1c0c2df8782942b2e942078b8a92c73d2c4b149df874e009c78c496385162e942e683ad0b6616a44b18427070a2e8425587070e061a243278ba30cfe19f42648971173a3d8424f49718e121c1438184a10d9209ec4ef49638ba617341d685cb0e1225c439a90970fbe2e7c5be83bd154e009c1d484c9138e2e7479289631745271e7c78ba085170a2c04a8a150d4a1a8c36889c714350e162d985a91faa0e1400d842c94373d2c5d049c7942a1b4414583ad0e121c1c20586071516271c50d87d507112a2e2e583ad0516102c50a86070ba6254455c4a899512103c54543eb87d62cc24a8c70907121f5484b8950957328543688a1b9742103c5c34a158e0a1c2414586a106a20d2450d82eb1429286e382870905161a842d485a108e2152453a4a1986a20d24175428b95720a2c2e68603096e1a84383870306a20d2423786a305d6286a145cab90b9a0eb42e587070e0a16cc2d48989212a08543028a53084e0a2c2d985a90e0a1c1c52984270f4a286481090998a463c0c38987d11f0b1c2438183f507ee10cc2388f850c49286635087070e0a1c0c1ad83570cfa19fc83d8a7908e2286413d825b035a07fa84ac7070e0a1a842e587030b6616a484a8a530c1e109c408828b1e06)) (q (ReplayFast.packedGroup 6 0x1f41f5823b142a083c3c3874116963ce41fc85291f262eba1f5c7030b761c2430f84330c4208dc17782b7163a2d0c10d83a58c7212da177c52d05c63de215bc5bb0e061c2430f84330c4208dc84385c70b8a1d0415b807d0b761c0c384861f0866188411b9087142a1d04382840f074a2e1c345863905de29d430284b685df01f429683ea856f16ec38187090c3e10cc3108237210e1c1c37c898107ea069410a87cd0fae2074389821305de0c5c3a38a8f176a2ef431582b70aea1ba443489870d1e12cc526474785ae11c4232474180fa16a42d0854888cb1c140d28a4b0d4e1192364c60505f10ade3848705056d1abe3e886ae8d471a8c4f8464f86b60d5c1a88349082a103c56045d18436173e20789d88a03003c4be44eb83260fd479c8766899b190c32788091e9e0652259c7070e0a294c30189ae877f2af40ea8a90842f27ac563419d9f961e9a082c35b06ae009c73a407d8b76140403e835106b608b42e385c5033a16bc08285b30b423ea41f288a709d61d042ca8b1081770dd4205809e812b17440c9407d8b763ea408288a70e82140403e81050b761c243818621114e2e6431f82370e0a3c0c39a8f090fbe083c109821b05ae2d5436385c717362dec5cb84711f1d01f62dd87090e06188403e8501020a1c242d985af0b52229c04a80bb09a2086c3018b630b8e17141f284c71eae1fb48158a2c817702542d085af020a229c275807d0a021c242d985a9043e086c3018607148e02ec5658b63083e17141f28b89098e3d5c5d983b3145502ee38485bb0a021c0c31f84ff1e1a068430f40958b4216bc08285bb114e13ac11b807d0a021c24381861f08a610cc05d84d109a61334577820f0f023c2439680af077e085c04a43bf8a021c0c3008217034a0fec4e284971e05085e28083210dd6219c3ae80f902d902ee38185bb0e12187c11b85010e0a26f44e0860113520fec36289bb0d4a2efc31f8efa80fb1c1403e81050b5e168445384eb0e8226fa03ec1050b761c2438387050e0616cc2d785a901760efc2e385c517060f942638e81145e188410b8a6714c60ebc1da886f1fb608840f081af106225d448d807c877f16ec38487030f46170c31085bb046e16a42d78105098e140438487050e060d6c1ab83510692086c5b08fb70c3e18ec2568a630c0a29141fd86c514c208ec2388f0a817716f42dd87090e0612cc30f862108663f6c1df88a500ce173c20f801b0136202c05d45cf8b9616cc2d783e50b9e086c5c845cf80721c1c3828703147e173c4b681b90cfe1d1c4f643bf8b763f6c2e58501020a16cc2d785a90b8e131c1f283bf0b963ee44c443bf80721c1c3828703147e28bc1df85cf1eae41f44b644b38b761c2438186210b9616f42dd8fdb0d9222940338749037e06e4259894100191d2638287070e1229fc01c87030cfe27e43a3c6650dcf086c5b146c98b961c2438285b30b5e171c1f28a3b1f7212ca2dfcf0d072d140608285bb1f522e4c38187090c3e188411b843317562eb477d821b16b2171c2e28b7f1752018e1d9806287ff204430643a5812a180401c4393846e2e3a145c1cf011d04167fb828b07fe16ec42185bd0b5e16841a883490726028c175844b02c23f6c2808281050613cc0df810509490a2e2dd828b1fee16bc2d0840700d212a42258161200e13ca145cff70b761c242d9828b074a0e4c05190071f9d1406384870304b63f6c31043939fee0e4c7fb845301ea2b521d2c28b0b423fdc1fd85af1f910e4e2298ad08233247c48b811911610a2e2dd8fa88337019c20f840482d3065c3bb876282bf068c2e587090e0616cc2d7828b02d2066c1c9801b0a0216fc312861f046e17ec1d2840b0712057c1f686c915e210e41cb87b90f7a1ffc784820f145208ea364c7090e0618941ad8349049e18e4364843900c51b2625b82150436421456e43a58e061c2430f85fb0c4a08dc1d2865f0ba62bc232fc4391cd10e9638187090c3e17ec31282370e0e092c2e98b75074a18dc5df8ffb0cfe132414d8f1d0e92023a1d2c35b06ae0d441a483a511aa1db22dfc501072605a414581a30b9616cc2d0843308ba057c2058e6882bf019400d83610b6616bc0af450182d20e4c00d819b0516172c2d985af0b4216fc205838907da197c219845d00ca140406e8b9b013618e410a84b68cbf1c24381861f0bf62e6c31c84ff096e201c10d8a2916a916fe0cd828b0e121c0c2df861f0bf62e6c31c90988b7f066c145843307ea1f442808b9b0c723c0a280c7090e0615ea1c9c19b02d20a2c0d187090e0616cc2d4842d0b7e10cc32f8ac50726105410f85fb0a02260232fce690e121c0c20a865f0af62b322dfc7090e06189430f82370bf616fc15f865f8c7213fc25b8807145222922dfc5bf159a174e31c8f031e963c2423882128b7f0d6c1a882310e0e16fc10f89af178a083a2dfc35b06a208c4382821f13610e4e1ad835104621c145628b9b043e105436889b083370a2c0d1819b0b9616cc2d7839307da25041458169081610545648b970e0a1c0c2df8f0309fe3c243e88f0d152e2bb403280dd0136085425b8211212634745de45bf8b6616842df896308b916fe384870306b60d24312861f0bf62ef47798963049d0e4e0b4828b0346066c20584150712006c564419b83362e5c1c984331cd10e4e38487030c4a) (ReplayFast.packedGroup 6 0xd6c1a487a080ab0d441ad822d012206bc03e815f1e421c2438385b30b520d5c05180bf01fa17cc2f8805503fa00c41f084270a02193c4528991112e26b412b8473044224a406c40fd817e01f40af87090e061e8c848807d02be02f45da8f21096e11bc0608f3a817f02f4048807d02be3c8411b80bf01fa2e543d18bb5096e165c81040fd80fa1c2438385f31eda07245aa8b9b04363a0a05fc237017a01f40af8f21017e1e8c5da80c1041e12dc3c386a91e2d02fe05e80910b5216843f3854906a20d6c1168091035e3c8403e87090e0e1c1437c85b30b520d5c2f985f100aa07f444f83e1084e140432788a5112e22ec4d581a5133a26bc4d889ad030a119c1318505058215cc2a8831705e61ea205ec7110121015603e87090e0e0d6c1ab85f30be201540fe40919e421c243818091086615ec05e81610e0e1c2403e81490be607242d985a101221174219803f1e422dd44fa88c516ce27ac15f84ea817b058403e81490b661684048845d007e0d6c1a886a1017a27d4462822d13d616cc2d4842d0d423c8438285a106a20d24175854907420d741e182f8817b01f43848707029217c42f985b30b42024422e803f1e4216bc1ad8351020a07dc1f3836113d600840068231017a02fc07e416180fa1c2438381490be217cc2d985a10122117401f8f210b5e058419e8105003201940fb8fd082c301f44fa88c513d622920a4c09100fa057c5b7807d02be16cc2d0845d1e422e54219835b06ae0d441a480c107ea1f3c786825b17661ac43ec40c1807e3c842078415042e2e0a048c07d02be02445b780c10476052403e815f1e4216cc2d785a906b60d4421383e51706103c4d38981143e08c411b886f1e8e05820a4c23b018200fc79087090e0a16cc2d4835b06a2052411689b9136e18044d38981085a08dc4f58160847701f40af8b951e421c2438184390c4a092c5754149818201f40af8b95007e3c841ad8351004208ec8428d19046208dc4f58aeb167610e40a4423b804201f40af8b95007e3c842d985af0b520fb41c4840b085a27ac5758161087206fe11b8980818301f40af8b95007e3c8410a87a3043e2b1c00c9085018227ac5758161167610e411b814985de27cc2fd8bb4818316cc2d783ed00fa057c79085a9084e2e0c437861a812300fc790807d0e121c1c2d985af0be617c4060810503ee0f9c048833d13d618aa048c0c106920d6c04880c11e42052420a8abf0e0e1c2403e85f3020a07dc2d985f10b5e0f9c01f89ea8293030438487030e863c8410787871e720fdc4f985fb16ea14b4590410580fa1c2438385f1075a17cc0e4835b06ae2d340fe821b07c2173c5b440c180fa1c2438385f30e0627d431289f30bf608dc12581b9020a08ec10d8f2101820bbc58e410586a20d6c1168f21020a1c243828981136e18044dc41059e4200fc52b80c196aa10e456e404989ae0a84047403f807e0304013804906a20d6c116800100fa0d5c08282051f010416060802b1ff201f4384870309990306024803f1e4201f40af8105029208dc06089f30bf6085410787811dea1c1c381835b06ae0d441a481bf16de1f640db829b054219fc5d941bf842a083c3c08ef500fa1c2438385f3039206cc0df8b74873f13041c64149820a01f40af803f042a3c8438487030292188431285fb016e0e7c3de83a317360e945cb43a380fa1c2438383a30be20eb41cb43a38e0e1c0c1ad835706a20d243ec86b107363d6c5d9439f86b60d4401f8231042a3c84000800700fa3c243e8821121260fd416b8471081628541c6809902060a020dfc3a516e10526384870321210416315804986a20d6c01f822d042a3c8403e85b30b5e00b4012802913ea057c5ca83ed15d610e40b082371302102c2078b77170500fe000807d007e01240168149020a06a20a4c07d009200b40af803f037e1c2438387a30be604160dd8160809300fc0df807d0e121c1c381835b06ae0d241278105099215d402485f30f46057c7fd82b10dce1a041cf8624809301f4384870706b60d5c0fe804903fd04162ba803f037e01f43848707020a057c0a4900b0f45012602485f0820b0d6c1a4824f0e121c0c0138105029218941d18fbd0b2915d601f835b0692093c000807d0e121c0c1ab81a90aea00fc315c35b0692024201fc1bf000201f4014802b0046057c01f814980fa1c24383835b06ae05243d141bf80fa000401f81be8aeb009c10284cd8eb218920dfc07d0e121c1c2668575037e2b740168ff9004e04145a68a9f0be608fc5ae81d3128d15d603e87090e0e0d6c1ab80290056008c0af81fd0be62d72266c07d0e121c1c382835b06ae15d4014802b0046057c0fe85f3154225544a984cd176115d603e87090e0e16cc2d785a106b60d5c1a481bf005a3fe401381051f4205e407885f3154222dc4838891128e02940888ad0837f3c8403e87090e0e1c0c1ad835706a20d240af8161046e093c0dd81bf041e17cc3ec867f0f022bac5ca8bb31e1a1bea259c07d15450fae31e85b8856f284409888fe80fb0adc03e8f20856f16ec38487030c4208dc30f843300fa16cc2d49087056e102c7d7898107ea08ec3eb8713042611c42378f4a856f16ec38187090c3e10cc3108237210e0adc1f5898107ea08ec3eb871304261d043a343eb856e16ec38187090c3e10cc3108237210e))) (q (q (ReplayFast.packedGroup 6 0xdc2380c3bd06e11bee25484a70a0e13ca37cc6d10d6d1b9e01683a68d93004c0f086a28d5f00a412581c68d53159c1a8446f853211ba351c1a9060e06aa347c1e3035200040e2442f805a0eaa215c42f0b4e10aa345c01316bd1a0633f86850a161a7a33cc3b506e116a62d485da8ccf1504254465783da2e3a328c5090449193e20e83c906a118ae196858d02f1186e1368301069118060f185f68bdf0e7422e45d3831a062c012801303c201622e7c01d0312062c7d245b7802e04222d9c01f021116be0c4818b021116a63e088188b43141c2ccc58906a1165e376867c8b2b18843138a83038515ee2a084068aeb103c1fa45459dea3c341cc86670369140633c8ff489d70c1c266c301050112de16985ee85670c441598fd68967162c197867b0ded11c60e985db103606d2237c151002e041a232c5190d3d0fa62de85f28787150425343bf8b4e16942cd8007000200a401684ed074a0e8c2b2856b094d0e962b08567094d0e8e04f809904de03c21d0c5a502a612fc0878109059a3e821cfc5fd00ce108420242a983d60aa40e2403980722c3a0f8c03903e10e1601c870086bf00e4782435d8072418a112c0390449059e01c816686b700e47e9435780723f921a8c0390b6d0d2601c835e867b00fc0a64317881610cc20242f9a11a195a15fc2b7127501f609988ee807300e41b2807d04b717f42e0423b8e1e065a0d2c93106e5015621983968073069401c8055163106fe21981be842f15fc1908860834b00e402a88f4834712842a24055896601520c2c0a7014a26020b0c0dd00b5057e42f80918e9e052a026c14d01ae00fe38c875280733c840b0840f007e00e42d985a900aa024402684270d421c142d0835b06a208b40af89b104361b9c7928543030a2d620b0c03f0e0e1c2403e80910be60d6c2f8805507ae0d5c01c81fd009a058201fc7070e1201f404885f306b617c402a83d706ae00e40fe804d007e18f40d18a7116a1057e04880391e42103c368807d0e121c1c2f883ad0be607245b0821b13b100e604889f502be00e40d1c0911e4218f403e87090e0e17c4060c3ad1fd900e631e87070e1201f404885f3039217c402a804d0e0a1c0c5c38b690da200e427f876d1dea08dc0da86250cd61994060415f812227d42d985a900aa0134213807d0e121c1c2f883d70be61a8479087050b5e16840af8b89170e3c943688543098e2dfc2938a4b14ea29e453086050ca2270c4eb89e082bf3c8404885cb00aa013403e87090e0e17c42f981c9075a16cc2d48427081e057c2d985a900aa0244026842700fa1c2438385f107ae1a8479087050b422abc5568f250da2150c55481858a4e292a0afc40f12ba1ebc3d8871f0fa200f401d8b850e121c1c3828a4f14a60b04282847304c6060411088e3109103f60e981b281830e74537409181223c84060851d0d5211c403e81a30d423c0c27f8f090fa2201c1088a190e3607242ec86051f09030635085a90b42152479087050b6616a4060842701fa0fdc0d286af149503f60608f2101fa103c5bf864102be1e0c16b859882c3096c5c440fd8d423c8450c87bb00aa3c943029021096d030602a80fd01823c94810816105ae057a0b0c35b01fa102c0b0835104621c143dd86c90741058603e80fd0816030400d839e81fb1a841a8834901fa0bac23240fd812205840c286a106a20d241bb80fd05d61c6a0c2c07d03463c8402a803f0e0a0e9c51b84330d4503f6790805500fa0d6c1ab80fd0709058603e809103463c8402a870306b60d5c3e28a3901fb0f347a58ef30409030602a807d08161e340488f21082a03042558385071a00847b887a50faa0efc452894e8183030407e815f0c722eaa0afc0bd1e0503f61ad835706a20d2417187fc81833c8402a803f0c823d8424f84c9075602fe2198f42817b3e4478482110c0e1ae2048cf2100aa00fc03e80c108660eac26480fd02be0584048840b082a2b1c00d838d095613045d480bd093e1f747c880be812303f4790809107ed058632090832041057e07e803f00aa030421983a7075a3c8479f8b8281fb03042198f2107e61c243818bb10c4a08dc2e940c18eea024679087d3105602445d486410a4e02f405fc6b90da22ec205ec2e3167502463e880551e4a030202ac07d0e121c1c381815f017a01545ca8bb5012208dc3128433017e1f3c3e88f0d0736132433e80c187d22eca05fc709012208dc381807d02be015431284331e4202fc06083f48123024403e815f00aa02f45da816100fa057c02a80bd176a084c07e846f1e69058638387030f021c4c77a81b7053619fc5d981498c7a148a07ecf2100fa057c02a80bd176a02fc0608f8480ab02f40488f2100fa1c2438385a90b4217cc2f881c9075a1f9c2a48055046e03f40d987730f820e642648ffb029212a439c4149a0421db2082c2e3042503f63828b9b165a0b8c2968a1104261eec3c386011e2d01563848703212203f479080bd017e015403e87090e0e17c41d685b30b5e17cc0fb83e7007e2e6c1cb87bd0fa20fd44f582be81fb3c8404880bd00fa1c2438385f1075a16a42d0854901fa1ef43f387050e060414171852d142632a45084105872e2cb207ecf21017a02fc02a807d0e121c1c2f885b30b5e17cc0fb83e7007e1f441fa83f913d60f0a05fc091035e1c2438185b30b42) (ReplayFast.packedGroup 6 0x5f409987170afe1ba443388691006261c2338255141218644e84133831a22840c3892102fa185c30a89d1141209542be84670f5104c62bf840c82470d3c2d586e281ff062c06a88c30232283c093818911d206344508187124205f41a785ab0266098c28282c105fa03fc0b1815d067e40b409140ff85fa157423982630a0a0b043d4815b01fd046609380d50316230c0c488e9031a22840c3892100fa16c41aa817d069e16ac08c82bd056a25844f385eb024a283438b84730dc61a7425b82b70cba28042ae8503042d049e06a8187124206241a785ab0dfa04ca08cc0d5027e04e4093818b118606240c688a1030e24842d8835502fa0d3c2d58359067e179c48181190ef22804098896100661b8c34f82b70b9617a40ed8a0d031e11cc30180db134201b411a413181aa04fc09c8127026104fe0c3892103120c8418d8717024a279a09cc18901aa23a40c38921069e16ac17e81338dc60ada098c18b1186063445085b102fa0cfc08c84b71401046681685030231049e0c688a104be098c4b085eb141904962d886771fe9046601a812681ab04d40c381890276234203ec5a3068e1a8415f86f7026219dc33a807d05c6061c2d5834f0d421b844908a111416279c08e86d1162501f635085a3068e1bdc32e85ab069e1b840c3817d03161484295852502720a8c03e86fd01aa04cc16e8119123e13ec08ac7a70fde136206ac6fd030e06340be8189119a220447088e7022a0ad418d84fb09b21fc47c586d70e96262c39f80d5024904e60c38189027104c615f85ab069e1a843708187031204c40c08139827e04e435688d283031a842d183470dee19740c68189066e06040ce82dd02662204239846711d61854472419d8546141416085ab069e1a84370807d0dfa1494290818d02fa06242da8359033a200c2e5884b1fba1a4436987a905c204cc440826311d50b860c681871112098c49141818b560d3c35086e100fa0a8c2d183470dee19741708180866f061c0c48925026623b203ec187031201f2170c18d03120b74099831d11022374239861711d50b760c68187111211cc23389230c2a2472151c1870312062c45581331161060619b83390a4a14840be85051006212c15141318d42168c1a382bf0dee19742d5834f0dc206340c3817d0b6a0d640c581811fba1a940988921114228444618a0f141a1bf417e82c10a0a098c2bc874b130e056c0914131831a061c0be82dd05c21a9c09889391276223430e89368d4b06340be8189031623a447f88fd110a22bc47d82dd05c2187637e82c10a0a098c4c38579909a0a8e368869083031a842d18347057e1bdc32e85ab069e1b840c381890b961a9416e82e10daa060447e813112710606353865d031a05f40c486ff058214140c08841109221343c788e3130e22cc0ce8913026215f42bc815d110a23dc47c82a304aa187433d88da922706340c3888d09ea095449b8617122522ce0c68187116604c444684f508ce24dc30a8932916706340c4888509ea119c47d861511ed1b562d5834f0d421b840c3818911661b5447f48b38262157449d46a7830e06240c588b3026222ba0cec6ff058214140ce81808d4b06340c3817d0312062c49088a1142223a44618a0f0dfa157416085050302212442588e309ea283430a8a090afa119c40145eb8b6a0d642f58fdc857f061c0c487170b560d3c35086e1057e1a940c38921031204bc47442bf830e062435986a7057d1a960c381890d4a01f603e89268d272cbc20a8ab68b5f0abc13f82af0bf61bb44a0867f1f3a0b3c4aa89470d8a0ba43498581059e142c0e281c1000200b412284ed069212842d749558bf61bb4157894705d2250434981c1048a0d242d58f488d270abc376867f1f3a142c34f85fb128e0ba44a086af0bca1a4c0f385c10c3e0d247ef836506c616d422e4947855e0a0a4a0c2e70f760c2c13e493190de337a48dc3b31fe5245e167869e920f0eac32883a691eb0ea423b83aa91e3406c1ca48ef880e11d420448d585220a02462c015070d23062b0842c917f0f347bb48b78956043a453c01b158522962ff83048b4311d41d284a90b42129a44fc5fd081121ce17482ad050521be0078f1a90c300ac062485f8796170c2fa48438446064a41ec18d0312006404c48318dda187a3aec4ad0eba3e3a416c18d030e3dfa40dc45301911ff60c681870056113406247ed9eaa064a3f3c3b50fbb073c4ec47db96560ed454d47d9952a073c57b47d5801217023e9c6d10c721f2e546860e8f8b0bf436d47bb85ce1b1a3acc2cb058607120d1c3bd0d120dcc3ac85da825b0a5409640cb8abe16040d140c98192001c06547a587ae009c1d3467384fe08ce17f8282845f08bc1a682328c570d4c1a582c30462069a27ac26308e60882278c4f50b3a13c20bcc83b0ce505ce0bc8173050505e6196862b02f2161c25447a38a1e141c1d447a1805a152c2a485830f07138c1d547778d0a19fc270869e8eeb089c11483488ebb1f6c1b947598f6a20623a9c069089a10123a7c3ab0c4618942fd84b28e9318d45a78fdc8e8f00a452f47438bfa114c20247418a161a6a39cc1e1002600942e2882d035625440e2832b058607c238dc5c703551c462c286c10ded14be39f87f30a5d163e2c7832f0ded1c2630f87078c4e1c161358fdc8ca3160432847038822)) (q (ReplayFast.packedGroup 6 0xd1a1aac02707ae0ea21a3c40f1e2a1ec43e88f2909510cfe07b8cec867b139c25243398efa0dca19bc21b15ce148a19ac7350a461dec40a87690cb6181c0cb431b881e3d4a18ac4931e950b8616e8d0c85bf03dc67542dd881e1dea160c5270f110afe83b87b0857b1da478942b7843608ea15ac18b0312042a159c5bb0c3e177433f42a3876a073c0d2425f88420d4211ac28105ae080410bc5230e261f92101c0f519d1080666f80f519e5076e7d08fa3037f14347cc41bb81f203dc66e419d820e3e9c087418587360c5c1ba4181854e09fa0bec0f719e105be17682b282db0f1c327416b802e0e820b1c6370875058631b8af482bb007c1c2415b858a18aa0a7c00f02c105362ae87c4827f080c1a98200827317ec41841338bfe15ea093c5c50d1d049610f820e8247171430041218a22245a08ec5d30e71046616a8464822f142c28040db86521c4206bc5450bb5034e1de8372814f0d8c2e040a58eb209fa049c54d0b36152a048c4d70731023612b8220810b099c195808c80fb019c203404f8dda1b32026c4e7095100d6229889e806701f401a8033006f0d3c1ac8036807f1e4c1724033809a01b4019807d031202442d885a3031a062c43c8895113621fc18a8577007e154c178814d0d421d3480b87f302da14c408b8489113225ec37684ee809b00cc03e818d069e16d42d58359156e08c410f804d085a1a4c44b404d831201f40198359069e08c455b821f031a225444d803f0d4221fc1788553012215dc18a83f10f3614ca01fc18d069e16ac3708b490d5a2272019c07d012206340c58033007e2cbc0278003000e019c034804d156e2b4c54d821f082e0294053805b164a083c1d6814f0f0216fc595404f881617f4203404d80ce01a455b80d115a500fe205818d03120d3c1ac83f10d26027401bc5cf045900ce03e8033006b086c2e78b1a806701f40c38091031a16d42d5812300662cbc216818500da2b4c03280351536008c41681bf018500d60c28ad3031a061c01a83f70f9e1f5c7868ef50e26083c11b8119018600ac0148af316562c7c1cb839b006e04740da4035807e061454385770c1e18342a88034807f20844118f390e260fd408c820e806b05f40c4818b08e6035c3998719202e1fec0b5816f02420cd418a804d115500ce091818900fa0244543818d02fa0d3c1ac83f1006608c40368085009e2c9401a8a9b007e15dc0498ad3014a034c10787870efe1ed440e837506e2412c307855709fa14ba049c3f1014604e43fe8b2b0cf21ec47848811041a183c306813301ae1cf43fb403f80fa062401a8a9b031a0d641a780330462013c5928123010a01b404980910b6216d401f8ad30ffa2cac3ed83e70cf223cc3d888110c1e18342ae804d05e2280201fc1890316029410787870f6a408c1ba4035831201f41ac834f006608c4091808500da024c1168091068e00c42e98b1f007e2b4c12780a51e1e1dfc40e860f0c1a098c23980db006a237c4e882f30aba0cf201ac07d06b20d3c0198231045a174c58f81230126021401f8ad31e1e1dfc40e860f006201b40488125006900fe0c4818d009e16c42da818b0ffa008c0b0805903ee0f9201acb1f03120d641a38ad3049e02947c188dd0efe154c40e860f0c1a0bf41318473029a00fc06d403386ca048c03e80910b6a16ac1ac8347027e2adc218815d024e00d40198ad3014a0344053898f1536267c0ad824e806708443c08ef5031622e41b280690272263c0b18a9b006606cc0c08948806b062c45c801506f22a6c01a899a82bb04fc55b818b117a057409c820f0f023bd40ce801506f22a6c01a89a4833b01a44c9818b117a0d940b18a9b006606cc4a78181963e06ec006416380d2114c416415d86ca0d641a38ad3014a03440538993153626d4127801502b70ff4405413f831a06240338017012d049e0488577062a0fc403e812715a605bc3ad87f5026604e4385820e827306340c38237103504ce2a886ad0a65049e03e8091014a083c3bf881d0c1e049635681250bfe2d22092c9cf1691048e03e818901220d3c1ac8123046223644d5899d0aa615dc18a82f1024a049c35085330fee1d5c0a54127869e16ac3708b490d5a26c2092c18502de1d6c7cb814a824706340c4834f06b20274116883d00ca019c5698185165d03fe2938f4a8123048c04840d59e02052a048c0d500fa2d2409c818700fa2d242d5834f0dc2049c07f8a871276249c2a986b305e2251409282df030e0634447826302fa024419f41258316061c45a82b5058224640928942823308dc0c6818708660462093c07d030e06341a785ab024e1b845a4813302b624ec493888f0d66251430b8615027e046448a415b824e01f45a481398da22cfa099c923126e1ab449f412792f604e40c3834f0b56049c099813f830e18540918934827301f4093897b086606340c381390c2e03245698123111e02a448a41198192046209cc5ab069e061c099c6e3127d049e36780d481ff06240c380ff0246234a08cc0a915a503fe0c3818911a2233403e86cf0d5a2d2406ac5fb0d9501f606a814100f9035603e81870312035409b88cc81ab04f403ec1870312035449080ff141a01f4190831d0e2e185c4e8407d831203544748187124203fc5068123056e0bf42ae818b1186046450785050582049c0c688a100fa) (q (ReplayFast.packedGroup 6 0x606146818091c30abc34247f985061fe414048df8da2374a46ec4f109de14241d3432d865a0a0a2c8c0c30b22031a46dc27701dd234e195826b06910e8e22a8af88133026423d80b7074523462cb8f9b1f3a0b242e1869e8b33141c2cc45e78bf6179a466c55f0a0e16041a848bd917a3f52461c41107ed1ad629386b4917b0e3432884a69173161425448b58206027a354cfd50712141c354428b876a0a2a2e9c4770ba5016e283805a8fef0d943fb41e1804a0782210c5ff084122ce31b8fb08ff700a43fd4297803a0a5a0a7c023029d10ee2fe843a9163003c06e802300b90f4e1b2802b04b106fe28b81be844b0f4c11248af86c63cca455c0670a99228e01687fb0e8e1d2613a874891431df406948978862100a44ac44b074d22360e88e709113112c1d54885886610021f3c4830a120f9a2eec1ed0bb922061b18f4490f33e842d2815683ef07dc00981aa90d30d944f74867889a260a424c21b109121661d981d1011d213633883ad10971a1c2fb4849881e0aea420c48507dd06a60f181a8907b104410c82ba906f387c31f87f290631fd431f8dc490372074305410b82ae042a401c5ff0811174e2d3859f08fa151c20141e18ba60782375c6eb02e21c7638e88688d933b3c31e8ecc83c31b2468c81e112a207140d5826506561d641a447fd88b21e923fdc45904961d3c35742e18bfe0b822a6c5fd0a991fde2ff85c08feb36dc31e8db88fe7384431e8e128fe338fc2e28eb88fdf37542e28e16812b105c1118094800b18dc00247ed875a256a3f5c6b30c0221623f2cf870c191f6e3ab86b88f8f086c1074757881e1f1222bc7570fd5111622b844506a11f163da8f3916091ea610782370c451e9e22a83aa8f370ffc1ba43078c7e0012170c3070a7e14e417045258a4a0d52183c409060e101a1eac4e107aa0ea2373c32b049d0fee20483fb080905560aa810a87f70fec3738651085d1e3e164869e8f070c9c0bb4779887224040c146358272180431986348eb707b43a347558c5204e23a6cd790b8a36ea3a5cdd30b8a385239fce4d0b8a3b4239ec6ed0d8d1ce639487668e6701547a34719843e084238bd03d00f116462c8817689b710cc26d47119d42170c76e470b9b2e171c6bc470798d2171c63646ff83a2210a37ecdd30b8e37c2374c1d10fda4222369c6d310111b863aa85028dbb09c47ee46d79a22171c69446d5882e0f0205ec2e30179081610281a68da73c9c1e046a7876a1a9a35cc21b14790a5e0f98297034d1ace2dd87088d4f2aac33c468f8386071c1628206812b16e478188090f6a20447a7809506e1198e786805487ff0ffc3d84095812a1832300c5bb0dda1c1c09c455389a60e6a198c33102ed08d615281c6830b34ac31d8d268267166c2d284ec807308d40c28039026506c62c18b7880730da414985c9005a16f400b800d00ce06c401c82ab0aa506c61ac85ab0b6a06240c6807b0361154e01687590aa500e601681c50506079c30a80388afb0eb421986e68a4b00b43d281ed171e071408b857c826706140998234870b07440e78bdc8267149409984ab094e14741c2868f0c0116de31785f8870b129426e84e3094e16ec03385350d4e1a9417081890b6d0b86033825f06a210f42024133850a0b84292828500ce04cc3538385089616ec202840b12e6073c19a8bde870b0cd469042e1870a0cd41704525850a198c29246a78b7a228a224c409080a16042b08546860f112412f407b860e08b202dc007002e1434284810900f6016a352c2cd0a651a4e07a8bd08a6714347d041a5877a07540d240978312063404b42bd855e07020c2c2350a66061415e868f0956129c28e86008d23065c30788110ec90af625584a70a3a150434782bc8cb7341407a8cf08a071b4435c42bd9a2633cc68b86d10e6a20ac17186b8830b08d429981851a1634dc2818ae5050a16ec03384211a761b4432d82bd106d061629982350d22061414283350709061611a82851a2616ec0c28d1510122004300865b0a3a1b3c36885e71a2d1a462998235050a198c099464f850a0cd2099cd1300ce2024793880106ea196c20586d10266345a299c2350c9e14cc347c2850cc7086c3e3464f846a0a143278663066a3522331c0f7050a0cd4676464f8b7a343c68580f712622f4c1da87ac81d303a404d415382a6027a315c5ad09e5097e20d825e8c3b11243c14617876a0e6230ac323064a2b8a301c4dd0f461292300c7891a1917ae1da8fec8bd314b47a54599881223bc2cc45e78dda1b122eec025038905d62c38174877f00941df45bf802e12fc0a9810e8b43062c0c481068afb0e74824431f89ba0f4c18f457b860202722bcc237038115de2b186dc8aa741041a445518dda19fa2a6c44b0812241c202454b855e09fa2a2ccf501ea3382299cd13095a343a298c0f519bd14be1da83728a4b411468745218abe159c203450583a21402281c2dd1a61140615081b5162e215226cc5bb09b10ad625582b489f7137425244d987a6177c1a885850c3d12de07a8ce488cf147403e44658f6a3ce43f4443b80ce10fc20d8404881b0ed480e418585c2019c20681848843150409985a10811103626486670952345c28e86d10e6a205441586550cc61ad20c2c5b90b761f043da818487eb157c1a843a18d0e165a1c2c2dd1a810de6273834781be) (ReplayFast.packedGroup 6 0x43a387c6ed0bf61882375c5ff0e1d02ae2bf80ab0dd523de17486cd065e0a0a134c027079a0e9a077c26901dd23b619986f68807100420185bb00060e32469c44b0bfa062425e84b903160d44003861c85a7170c4a78f5f10be000416988291ff915c6191837c81b313d449480d886d713f41b58fc284ef09dc47b43dd87ba2752245c21b043e31f208ac48b0ae204522bdc56708fa0d4228cc3030af50b5628c82d50d39233633a882881b311cc06c48cb8436087c64a48bd89ca12a217fc2ff064a0d2207fc64101fd22ee32085271e8522b6359838c91571a9408447a7805a3cb418f835109c61e9a441c4b906a121fe2dd8fea90fb087c42d887b8d5a0842430c63f0ea2407a423c1b71dee083a41ec47b10ad145628a847706a120de31b8f0a905b162c30f47f38b12162c31347d9843626023bac50f20c11d0e22183508e7309c4311470f8a72101a131ce990a5237c206cc26301b11aa600f84c1006510be21788f50b060d42353c5830abe12e4222835106b640c22c6cc9b0f61161e2c3858d095107a60f281e9069119462c584f2809f17ec02743d988ea0f641c441b1894a06c4254461b87ae009c02e4615906e19043f94033806612922f1c477090604e22e7c43b0a720d422dac28304fe185417f83488347074c0d14033806622f22d9c0330d5116c601989248b5700cc4694599806616622d1c03311d9168601988cc844b00cc11243fb80660fea222c03308890b8601982e0884300cc210425f8066097a26cc03309b1154e01988aa8a9b00cc2a6450380661dd21fac0330ca10df6019861a82db00cc0b641f1806607c20aec03302b90d7e019835e86bb00cc1ae41678066059a1adc03306b50d460198350869300cc1a4434f96720a02164c0330abe0d4447685830d0a19f47cc82c90bc61a7a0c6c0330756160c47a84a50c060fd20c5c033031210142048377119a3e620c3c033031240dc7c68007030d06261e38419080a001c1d34187919a102201ac0690069054e39c8a7280e7005412c40598ea2154a01bc6390a0500ce03985b300b200cc01b85b10b4616d42d58431002e054a02cc847006700cc02c898682232384157837c80eb07244214073931200ca02cc18d031201640398951156d01ce019803700e6105c088807480e701cc1a740758312062c456818d031622ec037887a80e706340c3818900e6233c037888a80e706340c3818900ea01cc43e442980d21d0a1acc01104b10d3e0c681870312242c4658071110d0ad610c870f108508ae21982371ef1025e7b38f0e80b303d4019c2b504562acc00b8285031a06240c58097000e019c5798b07006e02742058109095603e458585b31602173c57b89731e56072428e805900661f6413d899084770b5c11d422b8b421a9c5678af301f22c2c2d9822b00d21a9c56782b5050a2bcc07c8b0b0b6608ac229818d030e20b406480c5152a08dc01488eb15f908ae5808af3031e01b40c38189069e16d42d58359160e10a42088861107a233c037822b121520f65838af3027604f441e4861831a061c0c48883025e222a353c5cf10c21a9c57b82b5050a065c3b3872900ee21fc5798933082e2c0243fc6a7126e263c5798af7044621fa4c8c1c515f921fe0c681870312221c097887e931f01b41a78359045524de0c4818b003a0422353c1890316034454a801102121a9c2e7886184462bda353c0d10d4e1304580841710c124ce260893290c32a5400889370b411a9e58580f915e516862e78af6856b264458082b5131e105c55942b58d4e2b3c15a89911602263c55985a106ea004400e87b1152a2bdc393821914e51a9e4c88993160206340c385a10006000400880c5152a10cc353841108a62c1a353c6a710c22c0a4c9c98f1565264600f85a0931f005c2d0498981ee03d459a498781ea2c924c1c1cf032925f60008fd492f7086444649758f7e20fc42a497184361f2a49dc93b1f05259e10c823a92c31f3c3eb8ef512bb1c4c4add0011f6a3e0a04bc037012d255677e8714835317140d44951806e02722d9c189031613042d9494f879627524a4c415128f087c3e941c183c607024a2c68908e1250e20582ba92833c3c49dcef7200121860c6818708b2218249cc23f0dd124de0c4818b0b42042414284ab2011211e2da8846926703e4585493185d60a0212cc36504b1249e11f81b2912b00b444a4925898613141a841f78b8a07da12cc02304b1248e19482ea92430a3413f491f8b8617da48ec58909dd24662888b0c865b0ecc80e4327864e0cb2119c2af0466152a489c4a9094e141c2c484f2920f0abc48049038b02129a36fc6df0dc614dc82a41bd800206f40d34901838a099c0e348ff805a09140e182750e9d23f6166827e8a27143428984a491f719fc47088f98a16245a42bc27301e51e5633d82b0861b1e54172403f807e215a0ecc32305610226186808903b12176011885c91ef09a431248db890e236a137c26f04e6069a299c2c70a65054e033809706a2097c0a9404983a60edc02448f3854e0a3c13f47e58fca083a390c7210f6a00f41b9811f09560432477c107021a15ac0ab48ed8abe16141a848eb839e3df2474c24503ce0702473c0eb03f20f8c03048e599fa34f42968d4c8a5714ac6eb8dcf0a4e3732295cfbb0a5a14ac724471b80421c6a2ccc5210b31)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x298e47c867e94c32ca413f8a5f854a0d2252ec2830d960a0418582c3069128de228835083f307e41a44a2b879213741d44a1d899222fc60749f38da224422c8c41f085114361398590829f1694286814f028d135626a89c8884b10941c349ef8b76189c3f9867b11b91fae1d383ab0a1227bc46e85e30fd527be2cf87ea8c6b1b6c22c8634915722ac08749e78a6a0d42390c1d3077a1c824eac02d1421035e1db81d3100e035a2d1c50f0b4517be2b0817b0a9115c62c485ee885f157c3d1842e835b27cc140412d803a171414a837b025a09fc2b881ac939f007c26089d490ef0ecc43b821d073113de0ea8194822b13dc08a48d186c223424e4c637143926a622589ee91f70b144e4480b855e23ea04cc0070131057e17e815e8d6b00744f3442f805a10ba2e7c53f0b9d0c8632086b482e30c840b8479f8c76273a077c01501dd0f662e183d884b70d9412d43a38bf60e8a0f0c01303c115c616285708db7116451545d58ac2202a2bdc50f0af50f5601383d489b30f3c26c433b8d06162c33f42b9876e074c4d48efe850f0d8419d425384361d9c3c38193032e084410782b904a60a1c189879e8a3f103c10d8f2b1e2a147c3d887b71e1220443b48211041e183c0c981970626094c17986db057217522bfc2232069022e0458430890f086c51b40c5888e121c062447988f2189a0b8c57f02e1295e284848506a120b62c4882c818b031422d8a568a9f13841a8431188ea188a08ac54f022905be188816e82bf05342ae815e890f121c30f4a5986ba12a252bc44706a107c619281f094a715842c08350949f36dc526c0f51c2111b62ab846c9497155461381d11835291e2738f9887d7411c1f54a458fae1c4c3e68f4f1fb128462a582af142128fe3768922947b160427985a50a9122ae45584a49477003c4574a398bfe15042004a37843e316a517c069005615324f2c9e520ca11dc2d849258692140c0d38925145b099c387448f8692140c0f781a686d70dac1b38d850c7636221b5c3671b0a0d846bf83631b020d946c18afb15fe16e43e087b5145a124c256848f1e863d2c1cc843706d528b61b08d7f06ca3c546c14a2b80560e9a18ec59f0bfa0c7206ec02300ca03742c849d38f6e1da43d78ef5116f06d4392d07103291c3611f870d1e1d15b601681c285a70f2c2e185f10d2e14441694331818a0cc406341438e4a3c9c03c8375028622da187c01f070e15b47a4830f13a5071e01281c6889f151c200431d889e1c22055c31d015528a613a81fe8aab302c71b81d31c4111a604887c107d50dae234855506d5289e10d8c96944b167c2d684ec944717fc2004a2188320d424fac9f506f5287e2fb8a1b84ea07f250cc6411011285620085a10755284e13f8a118eb20a0a44bc53b0b3e166c2548589112d062621e81888eb324040e3875905fd283e2e186a8941b0a4c59441ab8b8a00740d54a0b80d21082504c4a9094e280627189ff897a0d424fcc01f0b8e27d614a89f3835609fa4f7c5fd1112001c7cc857b08090ff625284e3094e001c30183fd0a6a0f1c1a849ed85421a524c8c3b313223f124d7c441080924761d4891d074d1d0e01683958b8626ba0cfc3b5072a0fe4264851d033e0dca373c4550e8509ae2fd81390c4e09ac37349e7852a0dec006827f0b7a06aa4f0c28104fe0b5c14d893a93bf05440ce49d993b223d414a828104fe0674191830306ae27240d381c3044e3f824edc6390b71276614a854a93af09242ca832f038d06f628181bc8d37246434d49d18766407a4e4c2b103ba0d2246ac9cf1dca18f4771433391ea0ccc46a824506920bfc18089c9037200740d349cf8c8218fc77649cd939a3abc3208ea0939b18e431d8ea4939323d446a824505fe09fa4e3c0f51b21271607a80f91b2500167088e0f000a380a490c0f501f2367a46ac33311ea091446a834891eb0a9449045838b5a3efa058c1ed01610ff60038003070e0ff41d3430d89ce0632176c3ab11ea160c2af87a306a105be176830d02dd11b623686da85c3019c170480b8b0611d41a8478d8b8600541aa82d10f1a1e9428385670b120f641a846a78796170c27383a91f3200044a786a709510df6033842083570c8c0d681ab058a0df2077c5c703c102c65c7802506c20f8400a81d700ba120403fc80b016201fc07749c38c6e0282127c341069a093a4e0c6370b7126fe20b821f0c1d26f621c83968dc318e437049bb8b76101420483b90ac2187c06d86f30d82151a4d7cffd206e0f2c2c489ae9373129c252853509be0d424dbc26703fa0d0c12749b58c6e1a2473649b18dda17ec09c87090c660ee24d7c01f07123f5423a85b0935b15bc08449a99cca00f24d3c617203219e24d2c4170ef5268e2a08f92934340140ca499f805a357a4cec41704461a424cdc623132f23b430f4995932616e249ec4391279264e3e087b50732264626480df06e5197e207865e931f105c1118faa862f1f043da8397062e0dc2085c71f1e1a0edc0858396931310e44f84987848a0d2219ec4c1067906360c684a892e736bc2738d9c92a30ecc48283c086130c240844937876e411a499c3b3120a1b52085c0a900750206040810a84bb160c000825d070e11dc22e84a50a6a059a2ccc4a90b32129a494c4150fa51d167868ef507361d140db492584ea0b141a4430f861e) (ReplayFast.packedGroup 6 0x201c27d860581ea377a2d9cd8517da36cc1de87010f5e15de77a880709f703f45218376889f1df438043fd8316112c2fe86230c3e20b447642258676129a037c06f01db08942258ae101da001c44f853b094226a2112c18b089617f4112859f07fa0e9c52380070c9a10121fec59f0316112c2fe84830c46187c25284e711d9089611284a6867714ec4f342258a7614d4112406f889617f419d84010316101400388890b02113c2af806700de36e46c98c731ac6061c13489f7043e0b8c6d98bed0c0a35d219dc06f089617f419d88891f32001c23e8d93113e061c0b685850e110cee037818b12fa112c2fe8a2f1b7233a46c98189030e066c3038db30e1231cc44a83a70b1616cc6c28007004e171c44f833b17da04fc6da857701a2074c3688892844b13ec1a840ed889617f41d3888909c612842bd840080df112c2fe806f01da06241128007113e101429d853502da0d4426e8f98844b234c1fe854c81db062c22585fd01da1014200800700ce14ec29a83a71112142427387170906266a076c18b089617f407688891f32001c23e889f0a7608942bd8675937205d60ba870881db062c22585fd09ce138c26e80ed074e001c44f8a530c9b11fc4cd40ed89c60fd42bd84a680df112c03780ed113e001c1d388891462181e0c3816d0b160c720bac8ed0dee188c1a283b882b311fc21840ed80de15840c585470b0a0c740c38a3080df28c422585fd0802062c20280071112160422785630abe15942d388dd145e05d4033897d030e09a445689f701da19d4117806f18922f6c5ff8bcd188a056410f89f280df01bc6a68cfd1a8e121c68782e30c0b075452a406f845e01bc0ac8e13190e383c24580d10da22272037c6070c0a222c49588cf125e24b4037864d1999181e486890f1222221c32680d1199918163028607126a223c49f80a90e0a245238bc3510862160420044ef8e2e0dc20dfc83b100e1a244fe88b28317112c0c585fd080a001c1d384010a7214fc444850906a228e42f184ee831706fc147818a8a4303d46c9418b942a062c17084e112fa299c0df8521145e00b41be841f11d62944527c0f701f23572475c37d15a6293c14282950fee23ac01c86371a9123ae47580f51c1e377c571c6370ab523ae5f68d851aea08fc4754ad381ee2b4c31f80f91ab62f8c14a8d591f8e08fc66e4ad381f235a250ac44b12fa062c533806710060b842ce802d087617f47cc82250e1226c4235c6f10d8211aa4d6c1cf0aa90dde0e985d88317112c0df852103b625f41bb80070316200c29c830883b70b340ed43778a4206fc225897d11120ddc35289ad0611154e10d8faa8a43112c01387a50aa60e9c444850908fa0f341bb83c30a4226c427745218b3610c20dfcb29037d0dde1d3837715a5062e2258ae10bfa062a0dfc97d089617f40df8ae1142a062e0038421031614842634a1592fa06fc22585fd074e2b8c0c4837714292b8e4be81bf08962b841708889074e17f45698a390802285429f85e311b92b761078ad5843e086c6494ad3874e11f42b3843092fb000c000854c837f112c2fe810d021e06fc170815713ba15bc200482d889617f441685851112001c44f418788960f2c2e1818712fa40da568c5fd1fd11ce67f087390461061e2fe844b030d077e3c3877f0e52207403bc07701b218320eec1dd03be0d22567c3cb0db52b3607a8db895970ecc18b46918436103c3488acb050a2b9c4114acb881e183a564c37520121ec41428f0920f12b1e21c8cf6958b16ec59c4ac38b760ba41418281065e2ce2560c4d103052afe31b863f1d412af631b88d48f07161c3c14ab985620bfc1414ab7859607e2559c1d10d29261e07a8c728cdf23ec0d3458f804a261c50982ab14de195c555829314260abc0e181c905360a0459482d70b1e2acc64f8ca10cde3272559c1c3156307245564aaf8c7218f466b4aad843629524c3caab130e31a407a8c7c930f086c11b898705020b5c1068245004a284c15787130556261c5308aad18f2052463d4aad804a284c4c382af0556298407a8c8d0292323a4c3c02514260a941558293130d2aae68c82950d1627a414049d9803a2762531c28304fe1b04531442f805a10ba4bac9751f891c96392896888f7009c1e883a708f6004402e4aa9901222de2918f4f1eea22da553c53b0a6a220c2524155852612fc0aa4aa189ee2a7e4ac8efe953707541db85a91dfd25e60128a10822308cc25088e10222248a337c5bb151a19bc3ff86e512f2175a54ac6ed16f11b162dd830b0d892a461a484bf11ce0d42547c0f518d52a3631c880895170a6c7384a5d83a229cc4e989918f86264236fc21b12d23bdc108434186820d3417385fb14b90c2e36f830b16512a2602785e705ce1b7a2c7c58f19110eae25983aa8b1f03d463a43ab8b1e0eaa543c63d14d52a162648a838a3a1de253fc003052a04341408b81020d29e610c879c94eb003c5334a739eea1da445b4a718f6e1fa2341c01b08460e1a276c6c112450b2e16282cb04fd0cee24080ec80ff00942d6836107be0054462805d00fe070a0f5c5bb03d61a64341833b0bee1424276450d868a1432537c1e9171d23f616388fc94d73d748004a6786ca403a532c4c10b91240607a8dce860b16ec18246018b8618042d688d08cdf1a2431b866e814b00b448080a50b69)) (q (ReplayFast.packedGroup 6 0x12942dd83f10a222de40d8859f0de61c221c1cdd10b86372407683791b9904ae2e18dd106d21bf4095863b063a13046e7412b8b8637441b486fd1ab204ac00a838317ee0edc39e412b8b8637442a683ad076e2fdc225837f0255112e2e18dd10a9a0edc5fb807319e6112c00383ad1ab20e1c07b8dcf0972101a2a6cd5906d21bf42dd873d06fe03dc6e784b9097a1534679844b000e101a459c43309f51cf62e983990f82276c6eb83c3083b03dc6e7431d8dfa18ec0908dcf17ee1cf4252412b85a2007c1b483871faa102c20e8419083e1bf4184812b063a0d422e9c4c909a612946e7431d863a1bbc24587d31bad0f7e1ef85d28e7b0be4459444b94ce0e362458fcc85f3132417c838d000e008c21084a719e62a0c6e642f99b920b4400a84c91bae0be426f84e508961bf425389db0f820e641d688c514a6108c2d985ee85f337240198dd71baa18f46e884c90dfa237c34482f920e227221c6cdc9002a1324253851d0a820e346e685bb06161de467989eb18fa105417d8f4b05ae1cf42484121824222ce7f18dce824304846e384910b5e375c3acc6391ba504860908dcb076e12443ac84c91dfe1ee43e187ff1eea0ddc07e8629046e374c31c870f1bad1d6625284910b96374c31c8dd70a231bb42cb85110f1d048624885cb07f6139c0268dc7094a0bb40158cf31ba618e46eb89e10242165a330c7c31eea1ee43ff81d310a619842ed44919baa18dc6e9448d990221bc5fc436d8eb209fa15fc4910732123424b82bf06d912463dc87bd1e4e1f441b6849107ed0ce60da83b30671020e2b7808302ad079e1a481e7056122b67a78a8c888b137422248839ee606d2251c415043e064c3b38a550e523ce4251482d8bca23e23c7c67d0f1e1a1221ec7c71eca29a21e3c82d20fd06261e3843d0312219c44148a7983a310c0e88c10913b26e429d84a686570cac3124167803e29dc2608167070d220e2dd83888883110451b41db803e130453b8387079a007c44184c109c60e1c1e3839d14120d442b281da90cf00041d34831889a20c443345538a6a414a25ec4bd06760d442a984a8880f17f42028407087e0cea3d1c3c9004e1e8c462488389720f241c380010c0503ce2b38882809709cc2408087009603ca193c0c9064e05da44ac4b90675223e6a686d11a9120b60008ffc8807141c4ff422589ba138c2d98225111e16ec201422589ba10f450082248807138c26e85b308060f1c41690388807138c26e85b314020cec201488f83120cec2004889843e086c64c48858036299a418c06900560cc452b83a6829f00542848507029d20a62608828905b00041c44829802a0f342a78387074a051a3a4c3510e921d742e183ec8ebb006c25e84248e9312f445346f584361c32326c6330c45181e16788288a9f0f1c01388c508ea40e2274c4e90a9d0e361c683f51fa9174e1ed835087230cc40798a5b068a0e422d9c41d1441155628e88848aa716042c484008a9b01a44d74547a0a60d4222bc4570295138620580fe8897005401944498fae29c2217c4a5085e12a21fdc04d09ce10bc252439f9eea25721b7ca4b0aaa26b40ea8e6a83171224320883081db112c2fe80ed00ce227c1cf806f0912062c22485471f32221c26c80a681db01bc1b780ed149e112c44f800711120e9c2fe8607080109a632080f71b3503b61b7806f089603b41348a4e830f03dc6ae416d81ea366a076c18b00de122407685810a8e157c2b2897d0896076a076c44b0bfa22240768007030e1014443841d089617f40c4818702da0d447cc84e10c99076e08781db02110dbe037818b07f60dbc249c0f71ad50dbe0c585fd089601bc244836901da11241fd8007074e0eb4264836f0eba11f607b8d6686df0fec225818b0bfa01bc244836901da112400383a7075a1474200840b01ee124c1b78f27151a359a1fdc0f900dd03b603784890316112c2fe88891f32001c2e9889f080a1584218406f889617f4037836907f6227c200800700ce0e9c444847d0a1203b42b3871681db0d9422583fb113e17f42008007074e11f4444806700de03b41b4818b0aa6153421887090b3616ca2a9c06f01da112c1fd889f00ce17f42008007074e11f41d6840b06d225f421888a90ade154c142810e87fb17b43a443fb87fa062c1fd80ed000e22242c085470b4e112c2fe83650b82171435985b3896619cc41643fd83160fec03780ed000e222422583a7075a019c2fe85b30c52187c1fe84b30dea0a0c33982ea8b6716cc4478219112516ce64c85b3043e0ffa449c41707fd223e6678ccd190e1b4410d8f890e2920b61d3850911ba170444584b3105a187a445c28304fe28fc48b867e905b0a9c2d589ee8b67105c64c43fb889617f4202856101da0d941fd85b309b217022d9c5fd0896062c2248f988a9b17f41b2816487ff0ffc1b843fb889617f41fd80ed145e16cc73f8d470a9a1e1c41648878b0a0c72416c23f0f8e3e0c729870585ae0dea2a6c06f01da15340138c43145e351c2fe844b080a102c39487b506e20eb47cc85810c9a138412f8a7c8c9b062c22585fd07fa11fc0ba45b38bfa112c07683fb0a9a009c28e818b145e16cc6248bdb183a08fc3268ef509fe1c0631c8c448c9b06dc14d8c45104a1b822d9c06f0bfa112c07683fb0a9a009c202840b0b660ef438087af1dea) (ReplayFast.packedGroup 6 0x1b8452c8e0a810b01046fb8bfd039e04ac0da87730f6a021470283b7128a381a042c021008237dc70184a5095614bc02f40218042021415780b28043381c01081611c09008608b810d1bd600842e3808503c606a438d86a30c0e17cc138808501660aac52f410d9c0e382408b8169010a13240208df7021a04744ba8e04821b381c1b48e09022e05a404284c9008237dc5fe83b50c2e40743df84ab107e215400e810d1c0a17140f185f307ce048a08bc085099201046fb8dcd022e38140e08337154207c219bc2850a9507c64bc8bfc8383045c7028e0702c313240b489c91c11045e04280b3055e37340208df71c1202cc0428e03054a05840f68657016237ac70381170c6e07042fc85ab05260cda0e0c4c9075a1dd480e84f30956240a0b0ce031c122ff4703805f099205820b4c29b016709fc14a80b2824f07040f88126816709fc1428283010a13240208df71b9a0db46f5816901650db66e6828304fe0a1404284c9008237dc0598dcd1c0e380c141827f050a19cc04284c9008237dc2ee8a1317fa0ed40b08e0909be13941b685bb131e32141df83510702248c17583250c5e18821c0c5af01090db6509800105060d9c2e082b3058712ac80e42b3894e22ac36181918aca15220b0c0411bee18dc3a88616816738145508bfd004a0db2042c0b3010a38146ee84c91c0605846e681911bd6068e2e386a8832301046fb81a3006638240c083b3011e072414a837b10ea069c1918503126632120b0ce03099237740428e05016600cc70484df008237dc0e8885912d2023c6f5876b075a0edc7a78bfd09823e4c4628a5310861a0c64240339c0601046fb81911b9a068c703897510aa37ac41c85c7100200cc0d684ab050a05820d1c01300422ff46f583bd102506464b48771107e215470340b3810a38140208df71bba1324701829b04fe06446f581a30b8e23e41598e0906ce02cc2e042b3825637720d1ce0303463824042829b1bba09fc2648e05008237dc0c88deb11f2381c141867f1f260a2e16b851d0d821b8470541a3899202147028ddd1b9a381c2828d6083230a147e287b91e9e3d6414a8dcc810b02146f58169941e380a042c12d099237741618e091c06137c27281a31b9a381c0208df7010a12ac0658a891c1618e436882b3066a13fc4048aa90cf60642042ce03058638242648ddd1c0e373426f84e5034601046fb828b17fa129c0b48117054e0ab433d80850c72382c2fd830b06ba1eec0fc831c810b0ab41538e03094e01046fb828b17fa00441c085a70c5e0c742a481390e1e111c04243819c06129c0208df706a2159408784ff05261d143188348863b0f8c2db41a39c06373470380411bee377414d827f0ce60a140d18bfd02d2129c2558101056618e4705887315221a642a842b38c9e09fa0b4ce0305060b5c13f82851b9a381c0208df706ce14743708e0b0dda3e6c1598433043605a216ac05d004633ea161c2c31b99043616a860702190b0e6ee8e070c6e19740208df70992380c095828b17fa0b0c255850701960cd4142827f058e382c25986d109fe202455481918e8a20740c8905e858f41a432886c48587380c253865d008228f470184a70cba377470384c920d22b0c16382b1058604a2163ce0320d22b0c50686370cba01046fb827f05060a3c06d834909fe18c43a241a38c2e25644c1412b85423582059c673050619fc35f89228083380c020842f025601066ee8e03016637ac0208a7709ce38246b082a10992068c70240b39c0602cc016818d016604ae0208e0309ce3824264802d1c0a284c14d81a281a707d41a440b38082380c6ee80b301a50486450885281a7381425284a909560bb4013802b17fa33ec11f80d2816702cc70184e71c1204ac70340b39b9a02cc09040d381a61df407e40b39c0602cc1fd8e090c6e381a059ce03008238146ee81d10166129425484ab05da009c5fe83bd01a606943d78e07100e191c2ed40b39ac202cc7034155888a0e9a090cdcd02aa04820d1c9c91c0d05565a98dcc8243010470289b31bb902ce26484e70a0a3822020ce030082017e5078dea8083380c0208ddd005a284c15282ab085e138c18f90411e5a0d2429283510a660552020c041025a3732020ce0300be3824273804d06aa12945fe84ab0abe073c25d86e7148e0eb410d804080bf35840d782a100be2ff40e7821b1ce1017e7038ddd1ac20a8431b865d004e00443d283d70242017c14289a10392186c0598a6b19f5017e13f828106460ac416282c700bd04ae6ee865d06c6007414a837b04fe0c8c15881ab06960b141638e05034e043408388ef0956404c0d1802717f904861b1880e80ab0fc42e58dd30b920da402a863b092218e46e78dd715120c74065851080ab374c02a8c7d091610543e983811bad015627f8f0d0b9617241f8801b00aa33cc21c898903063dbc1cb840b099214741d684a9070e373c295851109a2375202ac5cb0b9216f44f5886f00522fdc6e383b700aa04ac6e685bd0b761bcc4378bf7024215de1db857709fd1bce2e585c906d2374c63e848b082a1f4c6eb83810c76124418e8dcf0dda180425086c487033d2c3e580a10a3a1b3c2f38dd48257172c21485c902560e044348dc68cbf04845fb43d1804e0d4437383d1074d15361d9865e8897139c0268383089603b46e6444b8b96))) (q (q (ReplayFast.packedGroup 6 0x138427b81491eea3c7c31f84ff107628643ff876d046e35946b38d5f0bae1a244b284d10c5219b4282c4330dca189227bc1d11611138670e8e011c32134427043eb82c609f40108041017e03ec244809307d6007c27b81490a4e1da428283cd004e1742282c13f1806300434481d1032a25fc142869a89ef301c70e8e19117e1324270c5051ad50fae0b1827d017e03ec018813f039e1224049863f0042124c0a4852702d21da414d864f032909f607d863f02c602fc020802109ee09f424985270e6a1f7c24f8bfb003e0faa24fc4e103ad0fae31f84d107d6404424f427d8c7e073c249814902d21da40ca8285053618fc39a87df0a4e09f416b86bb0cd6127c25580ff0816278a27bc78d09ee149607b8be289ef18fc059431983b6130445f80270a9e180c2718a530a8d03ee0b18041017e03ec27b82f5853a0b4e26085b71f250a760ed84c11f260e9425284e30a9109460e4884a81f7170c169863d141e383c0a4873510121da47ba8815103a1b4407d8bff07c20b440eb84ab0816195430486870c5217c207dc1cf1e3e2cdc59981cf1f8e05a481a819506320a7412882f501f6262a27ec5b91e7219941fb42d38b861aa470941639fc6058a0d4c85f00860b4c8354163817e373c0d48dd11bae18f46e986890e6a205446f81630caa0a14255827f094a0a6c29241a99b9e283c02040bf817e06a427e84371c2d19464468607853608ea27ec1a9017e008405086371c2a10de0e8841384360fce545823a878b0edc4da43a98542223219cc31d1c2106a67f78040817f00840d48dd48083008419c83a91be637d46e48dd9017e19446fa85271be618f45918b270b96286439a8f4f0fbe01045fc86071bd225942688861086e10d424f84fd01fe0f1420987e2808318f402040bf875237cc6ec8339004237246f680bf1bd237646f68dc906ce37cc6fa863d029213fc3898f0d0cb2147425484c907360fcc332c21b10f61f2a32cc63d0b723ce40a487691ede33dc246c21b07ee40d420a848c817f37d405f86519bde07440a48f751e3e357205fcdf50c7a357415080bf0a3a12a426e84e302d22fe482d83d0817f35741508df50c7a00840b48bf9017e1e921d4c3390752122430a80210582124a2e8c5d1074d193e142827d05ae1aec332866b12fe1d044bb464788221f12303c7a50ba310cc45d4041808205a21d4c0210752384416a8dd48b6f28f425244f79c1a384c0e881491eea13da265c40f099516ae4b48c008b473374633886f17c5149626489c889ef3c7c6b143a986720ea2222cdcb19e6103c437867917ed0f9e707840f04361f4a1f1c6370c7a38721d4c02107520b5430a8e13077f086c34887890d5a40321d4cdcf1bae18f45ad438188222b621b6c9c31bc507b667e81ed0ecd0ce60e081f983f20c7218ac40f0a3e125418a431d81ee35a20ecc0f71abd0706350802103822d145a381d91ba90706010831d03810cde4e18e0e866b12445ad431d804206a405086371c1e0b56207821b148a2b242c983f682ab00ac0aa83a8856f103c0e889d307810a8e23289c0847709fc141828504750a2e16b8aac83f709fc141828505ae0ada0fcc02103e318fc05041ed80561d5a0eccdf31c22386c23282528383270c6f841a9892202820b4c1cf0d2905860e785d08257134430b4123802e22ba086c9f906f504060e785230d2a1da414d903b09ed03be3b0857e81d7170c48f8a1b0be1008601080f71ac102ce0e784ff10123bd47a7805f836a010683889828067161435e8b78804300cc075805f1c06381c01084a9094a0dec25d828b0f1d00ce02f80b31c1200cc6ee80ef1c1201046fb8d6109ae380c0758e0500421294255832d1bd500ce0208df71ac2135c0758e05054200ca059ce030042129425584a917fa0404088810d053637740758e05024202ca080ce0901d6381c31b80411bee2ff470283b71ac21d4404840eb825a017a042c01d13e9017e02f8dcd004201046fb8e03094a12a4255810d1bba044414d80851c0a074426083391bd502167018021094a02cc02f8e030042044415382ad0536381c04284a5095204346ee84bb02020a1414082d70246382c52c83e301d5048e0108e030952047628e86e081d728340fc8e030042129425d801114b228341a480eb12760b52080ce030042129425d805f1c0e021425584a902020eb41f185a306e6296433e87b31c161a1c40a86390cb10406701802100be044414d8dcd094a12a40868ddd1c0e26840e484bb010a004415382ad023a18e47058a59141a0d2447380eb0202017401189e119f5047670180211b9a129470384ab0669044625484a50d0a161454a40859c06017c01084a5095204346e6808517f904361578111050502167018021094a12ac0208df71bba02cc0e7852f05461ebc142886280bf017c6e680211c06129404280b3898237aa042ce091c06008425284ab008237dc0598e0507660212059ce09021a2ff40f680b2821b04346f58e03004229da086c0411bee380c01084a509560ed4042d01d09ae358202fcdcd1c12377401080411bee380c25284ab00be38140e884c11bd604ac19c405f9b9a380c02f8e091bba0214095810d039207ec4d08285022f09fc0ec8280821b382404280b39c12381c31b80211c0612a428e84a509560cd414284bb04fe0a047fa82d7063a) (ReplayFast.packedGroup 6 0x248c1a288e10cfe01ec0998a250a161a9421380f1098e026c18442a9857204aa0aac041025600cc07b899f142104ae0208155030e00cc010812b0639090e0148243207d04ae31f85b90f822b0409580f7055227446b242a981ee06ec3ad8be282ab010415481d9008205540c342dd805a1b6c3fd83fd0e8d05560208033005a00840aa863f053d0ace506834885533f8c020c041056637b40198dcf0552383401082dd1bf20abc2d78239076613fc78689bd0d5e33f216ec1ff1b9d0aa601082af0bba2ffc1548df9076a0abc207821b20763eaa154c2af005a0aa448385b485670b7415980411b9200cc157823305062094175832515620af2159c2dd00820acc0198207855e28441198283004a0bac1a18345064a081c15e42b385ba00cc02083fb088a372c019836700420abc508823302220a0c2ee80010052248c26484e505d62fdc679867f064a0ed421c82bd0bca170447884ab05650b7602082b98b5e00ca0e0c71308910106010804103820ae47088ded0c2a384c0a48713081e13f215cc1c100820ae46f98df5058305243b487131fb10ae6222804083ff00b43ed41b3863e00b47d98a13054a3cb4820835d02df0d041a44155805a1f6c6f940418082373a080c351079e0552020cdc9066a0082019c033140a010207dc211006f1e1401b404181f600cc0808de71b8e01046f186d10c723c0c40885230e26377c10d87c70422182c11b82d70c521aa426084a5050616ec33d862081f700cc502803301f6377a080c10100662812080c0330082377c07d8ddf067a376c010887309823e4c4798a0d094a147429e85370692132426f877902ee0d4467a80e7048e111c06440fb8066371c2228dd880ab3bd478686ed0bf606d40d9829b046e3e7426d8626806700cc1f380fb00820084080816f00aa07fc7f181d108c61a5414d82830ce623cc491868083ff118c1b08dfb1c32149c7a18f4b087233fc20a83ea80ab280c584843700aa372a0b7c0fb020200cc01083cd004e0e9c21988bb0926040401380fb079a0e9c02088bf07ce05bc4798a29145a07fa0b7c3d5079a11ec27484c5118a0c3c2ea85e68203010401983e700423f8c15c816f08c613fc77a8101180e16ac293829b11e60a0c16086808203118c080416f8d420b7454e8a99180618ec0b742dd85ba02ca15ccc011c2a18ec0594191803e13047c984a5115613940c8400d802a0032145c4e7009a129425c847d16f1044e273838280670f9c07d804100660be408984371c19044e1f3804101f60a2c089849f0571138631c8d00893f074424f829b036a1dac10d86df1e9e1eac0cc449f822219cc26f888a88fb16143c742b99c3238546fd863909fe3c342608f93094a132427283990a920eb41d288c482270a2c1f3849f03a2044c6038c0302372a3431c88b68227086c0e881011ce20bb423e811302360ae2257c6390201127e70c8e151802112e31c80b2851701041f380fb05160084185821b151217ec37683830a3a14f429b86c701960f7c16b894311890e0e28884a4851701041f3828b06162a242fd86ed0d8e0b5c36f829b14c60442145c30b1802073c2fd86ed05161b1a17cc04101f60f9c01982f91c1a383c0e883831c2608e478186951f220a6c47982830eee0b5c37286f8870738340e883830dea33f217cc4e7009a129425c878f0b0a14445bc40339b9e37446ac80331b96374c2258dd70c7213fc78682f8891b41b40c142f986d2130425285d305f23bfc5fb444b86c2008402a8f9a80670d84273844b009a12942e0803309721e3a1f3c3e701f63fbc2318fe3004202cc249849f0a49118e320863b1c390f9e07d83e71fde00845078e13047220242918f4f0e26118a23ecd6b0c72359a231c21b09fa40d420581d717fd0f9e5078dce85830b5c37286ba81f70f9c0c383e701f60084249864105810f9e1f380fb1bda0d9c0108dc91bea118c31c8df088c7086c0598f0317f23c2427e8f0f082a33dc4378c8087d721bc64443e7804203ec1f58dcf07ce384a1f5c0fb00820fac222c2d500410fae01083791bae0d9c3ac8dcb1fe21e244048f0308723c9c40e8f09088a21f463e43c19e9e3d62176ce010c7237f211cce130c72383a0f6c4e7095212940d88b7905da291c570859f004e0fba07dc0fb03da061a0b7c1d104362024781876d0d2a3d3c7848239033205bc10843838c6a2a8a18ac5c91f350b7631d847c83db03ec7f180210d42058c59e8b410629058e256863b05b903ee020802101f6058c6f68dcf03da37e470681d1081e0ecc1e088c70f5e10cc4038ef1027107b670681d10042086c0c9870d03d90db611b870e82c703ec2e4906881f71a8401080fb1bda373c5998b371c1e103c12987b51e723c541b8857507ee12bc25884630ae63cda07dc041004203ec0b19069004216ec16a8de9043600841b3830b0dda2a24363851d05ae08443c3877f1e723d3c1fc848d158d09f60e783b5016629cc4c987b70ece14bc325819482c7058c02040bf843608fc05f87c682c7013429b830d0056139c3768f9d0b2e09ac34b86e681f7172c6e4906907061bb42dd840f06ce0c2c36286c70a3a0b5c1fb82fb0f9a258463e8f27088902fe7b29034808302fc07d80bf0082008417a836d1bc903ee5028dde817f02fc07d804105ea0ce207dc0bf01f6058c010827d07d6)) (q (ReplayFast.packedGroup 6 0x3bc03383390bfe021c20f801b033601f437584330a7e061c0dd825f00e6279426189eb0b860e1c04c80b7075a145c0a8809b072e020410a87b9050a3d3c81a81991801061e2c885ff083e01f429f801b0336019c375833505c237ec6fe81d10876173c2d88387075a142428a8597136a37fa043c0ef067206ec04381870146019c036836501ee082c2d1408781de06ec12f83390bfe03dc0438d5e83770f540dd40ef81de0ce47f1441d873e148a077c41d00d20d9419c885d091603bc5e18c8b206a18ec3b040ef81ee2f8c6b3863b01dd107620e80f70672319a20ec21906b606ea19cc48907290b8619c82e0881b03b464a4409876a0c5a1cac03d01f21cba103c7730f0e256a01ec03d00ce108401e839501f2081c07a84090b22364a204c36510de03d4033820b17d9097e03385ff081a1014204853f04bd103603384510882097c37543e78ece1dcc392439581f200f407a837d04360e521d0c3a10bb50e267888ce2807b00f41f3838900d206bc1b2801f141a2174169842908a600d420c853f13ba16c4084810f059a3e8c7ea846b0d650f9e01e83e701f2081c5058cb1141601a41b2820b10ba2f32201c3b5206a0c5c3b343e7807a01a41038365141603e41f3885d0806309474f82190dfe07ac446876309920a6c06b8f9d1d45100e2ff820b18861bfc565876687cf282c1ac83e7184a073c1fec21907e50f9e2e58069014617fc10582190852114c01a840b0a7210c431781df0f51082e2ff81cf076a0c5c02fc7670ee6017a01ec20b007a0f541f38c5d01f2268c63043e7843203e455a86511346351a1eac21b06b50f3e07a8d94871317fc7f4432d8832159c196420b807a17fc07c820b07123fa46938bd518ba15046958a891a5a18dc0774389807a03e41058ab503ae1064168856701ea0cb467442c795120b1a105c0f90bfe3fa401e80f518da082c1a08d92841708fc2e585ff06ca08647cd83890a82082a1c4c7111d463c1c56e432d8a82199c201858b11490c7610d8fcc823f310c15c8bcc807b0c7410380f901ea00f42438bd1076a0e243ee841718c100f6103831d01f217fc08f803d06822f3410c835a823f081c2ff832d007b073c1da8a730f861edc1cb837306e210cc255840b080a288c0018539141a0c244ee811f021e00f4142871f0ec6260a1c4c66707861324255840c865b081c18e80f9071e0d947cd832d0a82199c1e186c50a0e413a196cbcd188e311410c8388863b081c07c831d079e15042ff84a9094e03d426484ab065a31d4675821904150f3e07a8ce91b66222449c43c99a8e1bfc630431d81f20c741a0888901ea0e56674835b8c0e25021a0c54115110c7607c82070bfe03d418e8ce90a82199c21083c311ee141c0018007095641a436280330dde0d0455b835a863b081c1c783950a820c721cac0f501f222246db8db5071318dc7e6435b868a0eb42bd88c9086628e21a2c05d11b617e2103c0f9040d0ce600d841f0792130c1c34087889a1d4c033802b0b3a021a19bc01714cd0cd600d841f033601f42e1835b07110c962768624810f22bc0438330863b12a4253850709e6166c37788a4840f081c07682ff81ea367a103c5ff040e3fa407683c309560df450588cb05fe317c691841715910bfe1be88cb05f315042ff820b847e0c2c36582d704161e043bf8ef51e9e41d48004207886e081a169c42908a626c2167c1d10de90ae610c8938840f03b475c87f714ca0f0a0f5c1d1076e2a84838808e814b2ffc0528cfc83d320247a78a68838f379431b8de282ab08642088ac8814b21bc643407f9a0618dc680404187c6386c31c8e1e80671a747fa82cf04fd00160f48021038e0014019804101ee35ac6af82af117610e43578cdc808307a40e380a5000a0104019807f03d6383411c82af0a461da43898a690f8e05545ff41eb855e3fa40f582af11d2086c141827f05ae0bfc52a81c9057907a600289d50065071e15c8004814b001402080331ab216bc20e807f941e081a03ac29b142d0016002807f014a122430a831d004201040198fe303b216e429187c10ed22b0407b8cdd005227ac63380750e8d029603f8005008202941698e10814b01fc0108005008200cc1f180a505a637e42dc85230f821da46b184d7030633f401489eb0e8e01d464340a580fe001402082d31b9d01fe002804100fe0a7419c407f806601040e384890e86001401683e31fc60a1c052829b03d20f3445f807f123907a658485230ed229a460184d517c5071e00280410066071c01683e303d107e630880a683d3007c14e83951c26383c706821b0da21a243e587350a46102c40a87690caa29a42558a6d17fd071e020829d1b9d055611b81c680ff16942d687a300b610b2002c1f9008200cc010800502aa01fc19b8e1080ff0be42488a0f03d2385c10d84c100fe129460284c9061d07a650786371c2a359c10d84d7061e300c03fcfb309823e4c50684a50a7a07a403f84f2861f2a7c54042f99f663fbc0508dd51c2e3c0c2918f090ed21f1c5348a0d046e29bc60242a98b863e6a0aac005004237fc05086371bf900160198041005a04ac0024133984228041af412b805a020e00f84c102ba0a1c5068319010622aa078cd691aca27246b34041855205541c780410256122401982af142209fc1418673000e0004012802905d6) (q (ReplayFast.packedGroup 6 0xb5c10987870f6a0dcc1e7439d805a0fec50983ab085e13740fcc033014e0e740dc861920cd06e61ce856d037217840fc41b990fe1882053c02d074e06e42ef85ed014e184c0e141b9805a1d3c30f81b90b7617ca1d1c6371cc10b8607a8d6c84fb03d46c341eb8c76397a0dfc00f007a029602a8d74801f0294007413399963a7c4b18c42814b00f402ac0f50009003e0df836702660294006803d000a09f40e88491001e0b84506905d09823e4c00f84a50a7a13240f583a317e2086c4e1805517e50e8e43783df18ee051c1c389c3088e26c463c42e194ba0d9c636886f17ce365c0f582e109920e0c6cc400f86ce31c44378beb03d6003c26487b5094a12ac260852f1b2109f61b38dab04fa31d4437816117dd09f6051821904760e8c79c827c856f29141fb41bf82660d7c052800d007a36a46d981d107fa31cc03282b71b2610b40b08bec826706fc22080a5001a1264015849f09220b5423d86db130a11643ba84e3026631b44208065066111ee51d847b18d9127e01586db130a1dd409982d51b29126601e8005001a0d9c0528da103a2128c0b0849888830034220802b014a11643f58aa288830d7c6cf41bf893e06fc006803d1b3a086c374888d046e0a6c14187830db6261422c905d0192138c52b41bf86be003401e8eb3088200344c284c90db60eb422c85fb06be00f40918cc30dfe1d8c0df8eca89ab1dcc40c84fa896f33144378c3c893f029401e8daa893331bc4378be8892718ec31f8dc089230864328448b9e0620247848f4f14f107c60f88da488f70f3436d44798a520012080c4e3020111ae07b8be688a303dc5f544458c7630fa1c6c4ff1e863c3424c839a8273125424e8f2a814b3fbc09c80a5007a001400680f5138e0e3410d8be70747073c1f9438d81ea0d9c2e580a3006221bc522821b18da09f620a81df07ee0504108423b8f0e1d9c53c4151826a01e209cc13905aa029209cc0a5027200f400280f502a22fac13e8dac81bf1f043da80df0c2d017e0e7805e82a300f4002800d014a03d41b385cb014600c4437822f0856283482e8c7102ae086c20b88d903be04d410840a582a204e41af80a5184a05860e78412814b0d7c01e8005014a03d45f683b502c1054601e800506be148401e8005001a0d7c05280f51b6a1a444e186cf1b6e179c1f3851d071a31ca09cc00d02a204e4015818d09ba138c796905d06a104e60a8800d0056261422c86db1546177c1d1813911b9054611d815106be00f417f8004886f050c3bf415582aa164c1c6423b807a001421b80f5043608ec14d8e71039e2faa220c98512e636a20a2c14508d910de01e8005001a1ff408f442d86c23daa1f3ca0d07cd100e26884d31b310f9e479887301ba091c1a4439581ea36ba1c6c8c30f9a1f5c7a7871314f10d7e01e835b81f20012111ccb10c7632d2006c03d001a00120b8cf690f8d04c68138ef71e2100360d7800d07aa0d6c1118031072a04fc098413d8d122a6a098c13101ea338c67584c120e607aa098c1cf00620e3c1b483b504c204c40b98908826303d4350813b027a257c4b586c112de04c438e817081bf132406f852e844700f400683d506b60d7c1c6905d07ce03d46758bd119c6003c2608f931e72147429e822307ed0f9e07a8a5d19d50e361af8a0f07190d6e1ea800d06b612dc1ca80f519da0f9c0598ce30c6e0cf467743e799da33ac0e783bd136a044c6774395801a00f41ea8fef06be0e3607a82d519c50d6e1ea835b0d250d7e07a8ce686b7003482e83d5030e12da19cc3a70eba1b9a19ac6371a710be626c8a4682bb13040ae842306bd0b8631b80b2858f17ec12fc6ed08f21c3a111c3df1069082e1678daa8407103c53d84c9068d06ee07a8da0830f009c301818d09c60f420a9cac50501054616a8d8e823f03d46ce4055809e0b5c02a8781042103be3c68eba816f0d847cd88d10b061802057cf41040d013e37685fb009e02b636385630dc501be31d8e98801b03e40068202801f07441f3400d801a00f407c80a5087208fc10387311e7202bc09e83f8801b03e4101803d01f2003403782ff014a1bd411f80f50392073c5f6800f0f4a186c21980cf015a1cb43c087cf042605041fc406f847e03d46d981d100dd029607a8da880df278484482851ef5003601e806f01f200346998d3d18c202945ed8027079a1e346a381d110861d9c1d38f39086620ca052cc61039e128a006c0f900de00f40528fef001a0b3c665400d86c203bc20a80b700d6047c013800c81df0ae476440a599763fbc15c8eb8813306bc0e788a680fb18fc31d8d5280df271449080f901ea31cc07a80f919d200f407c80f51b52104405b8bed00d6220201ec07d06fa01f4505806f007a33cc01e807d0a822a24248838c810f03d46bb406f80fa01bc1c780ee80df01bc01e873680fb00f403e83951b9d00f60438a0b010e00f403e80991bda02942c88c86814b17fc10c8fe90ca2383204cc03d00fa021c03480a306ca02645178df90416029204cc36500d217fc10c8a2f1bf2100c42e8bfe810f02641be803d00fa021a037c07d00dd021e10d8086816f088c0a9857e813300f403e8099071e02dc077c5410952129c28382c6816f321c10c80868133026405b806f19f102de05b806f190502de10c82f8813301bc6fc408786b633f203ec3391fc6) (ReplayFast.packedGroup 6 0x4ac1d580a7005a284c14d842f099200cc286401181da00420b4cd7b01ea3752026c3cf1bad004601980110099048672885251ae5013602a8d72802300cc1458d2519ce05bc6a284eb1a3604840088d4309ce013425283550abe2f6410d90350ece1ed426c4011854218f434a816909fe07245ec883b004e0f5c1aa84c90ce21a1c2fb803900220d12090c03309d6346c6a28ce71a7e14546a184e7061a129401384ab17b2069409044eb806600b4508842f1426350c264829b0966029c69f89c91a8105be019828b02de0032145c03309ee144427585370a7214bc002838f047e03d44b98db105164204082452f806614ba29cce9b1cce139c1aa80bf184514de27b8536834b41c40d24537800a07b41ca44eb8a2200cc27b8033000a13ac31e831d0a5f145c00245258c7a156a28bc0f51b05145615081d10c7a1a52288c033005a284428880551b5d144601984f7005a284c21784b3014e0a6c264850d80aa142e6d589c91b5913de00284bd02df00b45098fb3054a3f043d390410a6e05ba275c0f51b6112f607a84439ae607e46c1400d9a360034686420b9b06082c6b9432b85061fe4259832a871305240168aab13b10ce60fa8085052a4174561827f02ae11940ad88fb033a3f845c782b085f314b4177c2e30dc10a8e17187c8838f41742608f93094a22ac18484dd13ba0d2c7d0411b88660bba03fc027079a28ac19c403380fe00cc08d83f1038e044c1bc82f8838f01fc019811b19de071c83485c719da0a8c671407f82360e24089803320d2171c22180f500fd119614a801d0cde09fa221c5b901ea1ed479c87e919ed059627b8d570c72354a089c3630bf605940894033823600cc14a89e08713046c1f881c7025a07b21bcc6a703d90b2675686391d61071e08d8033035e052614a837b04fe0c8c158834b05d5046e019811b03f20fc40a4805519bd052608d9069006607e40a4811309d610b46bd89c30e15052608d90690066172c0a4906909ce01340e384a5088612ec164414987e200140fc80f51af6270c3a6411b823605241f881ec8293046c1bc86a7085a05246b7437982361a9c1868027006610b40a4838917ce1dfc0e7821b0f2105261bc811b897a00cc232811b1a2a344c68b8cdf1a2205241508f751392214c264851117a5046e25e803308ca142c6a98d5702363542285c4bd0066142c27b80b3085a0c645e844f78c6e13da285c4bd0066119416a8d2b19c634a431b82a11565119625e80f30a16344c68b84651a11142e25e83f101e60b5402a8ce2851706c4145450981ea35ea25ec4bd0066142c28485250a12145428645098a120b3c788821b0efe3d3c81a83191899142e01985170a16149672f8e630a4318e420e450b8066145c285450d8a1a3982285c50b0542148431b8a6a8a432a1c7304517806612f428b85208237074408d4521859e0b547544517897a00cc284c5090a2b18dc20e4511804e0632284c5090a1b0e7c0a44509859e3baa25ec03301e612f4284850b9af235bc2328d7c8a1303cc2758e3915c638ea275c39f0891119623289da81e706a40798fe90796000430883a6836711040d944bd806610b416a8d971b3218dc18e44418c6e12f2216c3f100a90be61bc8ce2838f013427384a50abe0be2079c1a9129e03cc317842c81e706a431780f28367371431c8dc08067071c0168a13054a0aac0d9836300663e6c04185c901a72b7c0694033838e00b450982a5055613ac22083f1038e00b450983fb053610bc2648033000a03d417a84ec8883071c0168a13054a0aac22084eb95be0d2414884eb0d162762220c3f1038e00b4509829b085e13241fd8033000a103c07a844103fe35ea27bc63d1aa909161a4824514dd13b66cc89c91b2d11064e48441097b18f46e141c7836612f408981c7097a0fc41b18f9b09ee03d427644f7800a171c6ec44ed9b1635fc6c485c71385071e5ad849f038e18dc26dc0f51b111366252828b09761b9a25ec1b307e207b425e83f105ea290225ec49916b503ae0758de6893f379407a8d8a851712943f68f9883db0a2c0f6449989223a1c31e8e88892318e431b8e8a88f738bc31e8e2c88ef056c158444190123c9c4f8857d06e106ce09685cb006606cc2e580331fde11041cec0f5073a35b2220c3f100090b1625c84bc84d71bb41354099831e02620f3c2c503cd099e133850c85931684164423988c608e2216c4b91401053e2d6814e87fb3ecc530408b8ade022a0c5c18b0fe90f1e32e8abc863f11dc2b84189883206220fcc18f001d03162d680c48203137408040f39ffa3e341e3800108aa03cc4a740eb81ea3632053c02d14260c7c1fd81f9085d00ce05380331c5203ac52281db10a23e4a075c0a7006638a416a8e6a8067029c1f8803300aa35b2019c3f1014e001401981b11f1a0e72019c4dd09ce0b544e5878d079600cc07582cb123d0e7616a89ca856f0bdc15b41b9948a0fe2053c3f1000a0e74043842f005a284c1e783fb0756029c21982ef046e06e2053c02d14260fec1d5842f09ba00cc05343cf81ea35f21cec3f1000a0e7421683cf086629143af43cf87e20014016839d074e0ff41e683ce885b03d46df43cf83fe0f3a1fec02d14260a9415588ff06920e9c1f88005073a0fec347823705ea0eb41ce842f09ba0fc41f785a70f42129c25582930502))))) (q (q (q (ReplayFast.packedGroup 6 0x96c82284290b2203dc20587071afa251c6bc413b822a107208ece6305c6375208ac03d00c718ec3208e6080b30164031882e81fb0cec03ac4bb1139018e08e8063115205a407e80ab00e903f60b4841c81570ecc053407586ca08946844063823a17f409f8075182238d41db80ab00c620242918433022902ae01e815480eb098401e85fd01fa04ec0c380750852114c20580ab02e715dc60541158ffe3dd427d40ab8b721f043da887680eb34240b98adb15ae345c5e983b31236018c36987ad01ea0b8c0e9807508c2045478586bb015624220c3ccf31b9210a420586d2827703f420e40a7814e246a07ec13b0cbe00f42fe853100d200d421484530816061c1db818d1c7a044c18b829b01fa0a0a0c6c639031903f63b9881910a603f41bb829b046e18a43398324831b0edc2fe8e39062e135209dc0a302e6197c130803d0276061e60c8639182904ee1db81d302ba04ec484411d8bfa05a40c3811d1b9e063401e82a31cb1047601e80731e06148c784839f19e6345c38a82e3023a019c243411d80e6344c08e8598830f05a4454803d0bfa10740c380350852114c29d8419112a19d20c3c03d0bfa345c5e983b71a262a342dc85230ffe1f040c3418d80e6343a0c3cf7502df22cc1cb4169807a013431c81a51ba505767c18ef7124d055672c86391ca904c607c80208203102c3e940d78c72390a053c21d0f59021e07a8dd280eb035c27f4059810e3742008c0591ad9003e008802b061a0044015800f13d605bc18c81db1f26029c2f7403385ae1c62007c00f002200ac0c6810109c6061c00787fd0021003e0ae8033002200ac007844d0c3a04c4418400f80ea00cc0aa8169001e31047278ed31dae12bc76d400f8022048c03a800f02aa05a4105800482ab003c03a80110246228c0aa403380220d8c019822580d221720b4c1f90a120012019c075001e004451d803302aa00140b48395041703d46e08c791b8a18e41c0416980ea07e40b441559c5a32b40aa80ed1cf9003e03a8e3b1d5a003c615820b03f2112c758420b80ea00444518e6e801f01d47568e3b1d52004451d8033196e39bc00786ff115a3ac20f6c2e3056903ce1d680f282bb004401583631ec605741c44075802200ac1b180751ec60e24008802b06c601d47b1815d803a0ce2041c52d05c60bea03ac083002200ac0c6810109c601d40c340d38c7a3aba041c083035e01d4008812308b21b6c0768985075a1dd41f784850906132427185a71f820cac0ae81af06de07b4069863d12ae02cc5e441ed9c6e35bc2808e38810701d4008802b010606342718101030f1164098c5a7002200ac09184bf20b60e442b280031155020e03a80110056028c1b18131010600cc6048e211c5211ec6b683bd0f5a12ac25284a709c6061c71285351061061e1c080f519221a3427c40838262020c002803305c104c6076813082bb152416b8783094e032425582370b1a0dca098c13100aa00cc16a8d828263004401580551b2a35fc2178a1309920a6c276407580221ff403a40d39b363aac65c82a112f5025602a8d6e80eb02540188011014604c40ae818701a601d40e3c63d074501d610f8417134a3c0c2dc84ab0e4e3c2440887b5094a2aec108860d06e2132416b80d90506173403a40d3802200ac10c841705aa2014564863d0956129425384dd09c6071c034844d01a60cea0e3ced5075236c20c3c083000a061c31b81f9034b03d46bc4187835e028425e415d826202540088a3b02ba061c71e863d15aa3c0c78480ed03131c5400241878432061c31e8804830f366c1d48eaa82bb020c0fc8e33138638e2098c095002228ec018802b071e04c40ae8187194218f4206829f192d061e00882d5030e18f431b8cd8830f0d8c4cc81d101da12da0aec08303f2001407a8c68826331b46598c93054207440fc86950c7a32e204ac0110ffa04c401980ed002228ec6538e251cce39e404a86371cf504c60088a3b00661b6c1d6818720b614740ae8f3d0261057615b8e2082630b546484113889e214a079c5231eea0a8478f8251142d039621880d381ca0cc2061c83d0185029e00f815d038d020e0088069089a15044014033914600460768033002201fc6734011802204b405380d3010607b40198edb073e203476b40a781a6029c0088033022636ba069c083035e004432e81490066020c32e81af20d22b0c3fc82d7014e36b411f8836814f00cc03f40838066029c04180d303da39f2069c0a700660fec03f8dae8107029c0088033022617ec73e802d13ae020a053c0110cba029c0a48033005a10bc50984c9053601fc28540a7806600445518ac30042145c041c02d11ea034a03fc0f500410046008816f002203cc019807f1a1a004469f8083001a346c6a2837903a2350c31e89ed19cd020e03f8011005a020c275407f802205bc03f80110066029c19e8e4e814f004405380f38796273a053c0a700fe00440198e4b01e6394431e8e4d1ae60a8434a89c903a62872079c033014e06bc095407f802205bc05381f9002200cc1bc80f303f23b6c76b86390166310403f882881e7029c0fc801106f203cc05381af006604c410540a7802205bc0538033000a062419e8e7c831305bc0168a11072905be0c48225154e12a2053c0a7053a0042053c0a7006604ae02a8442814f1974008802d1426) (ReplayFast.packedGroup 6 0x6cc40b41f1804a015407a809103e2387c70d8639102d07c61f18816805b0b8c01641ed801e12a43f986fa83b318dc49e41c5941e23e20e1c63d127905e60fd8025001e05e46d281c31b3a07141608da6838b270c6d141c3801e36940488441102d062e15782830b5e08cc2a5825b05d628fc12488e10cfe20b415e4179804a05e40fd800f038505e601281790582003c0ca8ec682f319740b1c055012317ec007854107860df433389a30df6244c283859b0b3e1c5a016c63d042d00960e28025051233a2012c1fb02f207140b18091005a00940fd8ecc804b10e414e81ed004a311a0b1c02d038a05e4048828902c636a421c865d03163fc20b1c2890cba07140bc8162805b07140f881d9038a07c40bc809103fe00b45088ecc83e30714129809103e2083475f863d077d094e129820d83e219740e281791d661b245a941f182f20714106825303e10a260bc805484a707fc048420d8cba3acc09e8b52838b0d6c0bcc179038a08340fd8db6841b07ec0bc8a4d038b02440bc81c5041a19740638816841b08340ca8db4841b135c07a832b166e2ccc3508bff0c2e1f041298e0e83b307ec75e41c581da05e46cf817901da0a8a0cbc6391b6905e60bc8091032e03e407b81fb1ad1065e2fe84d10c7e065c25689c10ef61f043f0840b13f615547c7419781ee03e46b3417981da0762048c09114a20244527413d9d9a18dc765410b8516163c12d40b185ae085a048c0b1012225e4085832b00aa04f2085c28b02160cac06382e118e5042e145832b018e03d41708c86812307ec04840f18e023122048c179016203c40858bdb1a9a352c31e821b0a4626642dc84ff0ed21c4c0e481d50f8220ec0cb8d47050a170c674809105363eb4106410b82f202c4078810b027b062c40b410b82f202c4078810b027a0012085c179071e13c405880f1149a17f426b83c70a4616e438987c10d6210cc0cd821b045e083c11b80a90c460a2444c40f18b5e17ec7f4810b17b6352c6748d4901e2351a085c1c517da042c6d941c581ea38340858bfe827b03d40c58da91b7214b47b740f189ae04f2058c179062e25e41ad80b1004a0a2c195879f01e203e41708c8c81e31e7c268880901ee03e47a7821b032607240e2829b01e10cae01281e483d3086c0f4849b061d0c5e18b835a864b2fac0858daa862f0c5c0fdc2af03f50c6620f8466862f2b4407b84930a461da407c8be314d23592186c5fd113e10144438175883205d211ac439071907967d98a0d14260a94122417982f208d40f242a381ea37e211ac1d902f300b4508823502f20c3415180ed000a0b8c10b431580aa36a2186cdb901da015211ac0ed06b505e60bc85af046a03dc249881682f303b42d781791d76065475e417982f2205a183ceef1d19076607c81d885871bb416184a685ff1edc4c842e7982e270c60a42e18a46266438981c90726049216ec219144d083610d8999041a07242bc42c38bce15a418240fb8a5a0b8c07d42b3887603f607e8598853b10e41da8a3482a31ca40a8410b83aa29a421e810b0ec509ee2dd86a884db144c7d0424388661d543f2418d8952063425340dd90561ada052c2dd01ba029402585af046b001407a816382c636da104ce57138639520f8c9c31d75079617f8df8832b18dc40b41639b6a270c6d440dd814a03740148a110096058a0bcc63f0c763b120b1c0f703e2367206ec0a5053a00a450884f1009617ec3a386af049605e40ca8163058603720b1c5c90b82079426984031b82058c6d741e590da0794136821b10d507961fe807b04f621ac104887081bb00a45088d1f049608d43a3824303ca0372121cfb30565065605287470d5e00a45088fb3141a079a0bcc6af053617ec12580290c7e13440bc85950dca3be20bcc74703921abc14d85fb005228447d9824303ce0ff417382851672065437281790ec503762dc848b0f8203746698eff179d0b0e31d80f71b810ad610d860e853b029402585af00520a720f5c63f03d507b62ba8f390d71037626884d318f1029615a804b000a0294014824b0d5e1d1c0e482350556037456681ed130d0ade175826786060672052c2b50096029206ec065002e037413383490526277a15ac04b06b50a8e31c88d4838703d46ff409189ae213404840c7878e235431c8ee6809721a40348453049610a401480c70096070a14fc6371c850a7607b8d73060e35ea145c02514e9094610f8c968323064417a42258c72393210ec6571aed082e1cf80af0f8612320cfc7c30fae1edc0cf41db876a26520d2c2e317ed063626482c2830f03d46e44173941e01620b7c63b1c9905a654686d11035055672c813f81ee35f2040c51309760a3c040405980b22112053d0431c7d016602c80a70277392407b8d72814f392c09d8e330766029c1b38e4d0c720c54728413b827616e43e0813f1c9e130400f8f93094a1604264839907360eb42198387136215842a4413f9c4a392c72684c1094a13244e482a11ae504ee09d8e4f11e613047c984a51c9a137c31c869f1ca2154482e8a0d06ba013c2f1868304f6055c7a6413b8c6e393208ac3b702dd016608a884f00b1045602c813f022a17f41b285b9027605546888e3700d221742048c1282ab04542dc85fd02aa17f41b28d0900d2114c42e817282ab0ecc18b8069208904fe09d8369007a)) (q (ReplayFast.packedGroup 6 0x10c08e821b0a460c743b48f75070a40d40da8bd105422f8208ec13f023a0c740598bd8823b04fc4d98043071e00dc16f4043835e007c4a784c509862b3c02180dd86860d2c1478930808741fc3c68165023a0f6423f8f8d0086217c46680dd0c4905963c683cb0b8606a434e8a1e810f007c04341558a4e0fda09fc10d02aa04fc0068e551cb216442148c990816251a09fc155001a04fc2c88429081603dc6bc894718d1058e31c86411ca905560aa80050a5603e41778e54817b3c0c05e8f4a82a71a54370829b1f5902061a580808243003c3a44115801e1bea077c03d0009037600389b6818f003c48940c58f3e031a045c481011502de0528e268023028c00840a5814a001a01cc5a7018900de00688f307e208fc10d8f1102e21e1c3bf82851e723d3c40e828104fe40d40c982d7039200e405b803700aa36ca01bc52701ee00dc6dd40cb81ee2fba05bc01f016e102c83f81d7152630c205bc2b507ee1b4429380ef188900e601c8ee1007703dc6df4039803e00e431486310fca0d5c20581d7033900e62e1885f0bea0f8461c400d800e00ec6838039007a003468981211a1e0d9c4e18d150dda3e6c161851d016e34242e4840f07ee1f5c506871310e623cc0a9834905ae18c41b68212816f00ec0908d0f0072003c2fd8d13000e341c01e800d138634541b38f9b0586147405b80cb09be0d7412f85e3049e1a0c0278c5b05ae0bea01cc03b1a2e00ec68986390da22a3440e81151a1a037468489bf18b600e42fe87d5066d037601d81211a1e34342fe80dc822b00ec6898639022a342420785e919e5045601d8d130c7213fc7868ef5100e00ec0908d0f000e341c0078d0b098209ec50784a51f263444264851d022a0e647a58bd3075a20d2090d045007700ec7f380071c4e06fc0904037806e3e0a08ec6e709d23e32057c1251f0e26fa008c03b000e048400880af1c4e00f44b0811c815f001c4278121000e059421c81730c76058c05787c3092e060a0b9c439007a11e47a14165824200f400380f708850046090803b000e00440df8e26802304842fd838f000e0594715863b1fd2016421c801082cb001c090817302ca07ac11a4165800e048401e8173071e02dc0b284c90c76060c0b187c282e70d841c782a900b1059601e838f016e132439d41218076001c09080630a460e7c4274163873e38aa090ce271caa148472c411d9c6a132c72440878b620f741a8403b801e00ec043404d86ce17f42e0804d113a16b420c8406809b12e41bf8406807700ec2fe83f1009a03760078007023900ee01d8007009a003c01281728077001c026803b000e0134712800f1c5624f431c8e2f016e2a14544403b801e037401d8fef004a016201dc0dd004a00ea08ecfe900b1037606e8e24822303d40ca410b9eea0bfa079c4d701e611a2026c04d001e021e2448a4903290136003804d105e009401e812a809b001c085800f00b220bc1cf8523009a18e42e58e4d04b6021c3a6410b887200947178e211fe218e471540dd804a24f471686371c5500ee0908e4e804b10e4105400782f2001c01d802502160abc2a585af0506345c16b8d13141e18e4368880b0e6a1b9406e410b800e009401d8d150216268c68989c31a19042e003802519e6003c6858d150076337c1b48d170c7a0b8c08885fd04b63fa436b846907760edc0858bd28223001c0128d1719e6343429686e11a25001e0038178820b18e41dd40078076009408280071af635640888d730bfa268c6be81b31af20b8c1dd86e1063231a2088c489032a07646bc4007807604140078025000e2922082c2af0a9608cc0c58110800f00ec012842d000e17ec7f489a3065639347258e4f181e03464e084d7126d001e03f85fd019e3c0c78480071cc6375408e8e5f020a06e437040078bfa3fa406785b90f82135c07a86b11ba6374421989c9061a0a6c0038a12819f071c73186391cbd00ee012820102ca009401d8195004a0594480803b004a033a01dc0250076061c6b7403b804a00ec0b280d11aea35ec6ac81631ae602446be863d05c6076c4ca8f0b17ca0ecc11b821c82c7070c6be9069127a18dc2a6874c81a3009401d80d102c6015407a819e837308dc28e81ec833f37546eb84d70c7a246c29181db1ba21c4c5fb8657051608dc0928c7c81a300940b28900807700941008165004a00ec06881959aea003c6b840d1807605940128901019f003c524403b855e059401281951aea35bc50889790506062c003800117ca0b5c6b983b50872067c39187130426084411b8215057a072401d80cf01a231a4819809a832b10b40c5807e82f300940b28d75004a24020b2cfe7004b07ec012402d8c7234da012c02d02f200940f88165032a07c40168179004a003c6718ce519de33c431e848b03b6315c1458bd0832b07c40168179004a02440b2cce305aa339a016c17903e233bc66e816519ce06540168cf0832b270c6764165804a268c0128179001e17f40b2819500ce10ec0cd8885083e1664162825c832b121c78188091e123d3c53c8c590e2a31920bcc1fb02f104461418a3f0222071433f4179804a07c40bc81b90492065410642499b5e0b546cc420d9b2e0b546d641b9812207fa0bcc1f1004a05e410682f5041a41a47f7832b0492147419284390371092600786fb0dde1b12106c9a303ff) (ReplayFast.packedGroup 6 0x35c29e84df046e05a6163835082cf0ecc08586610cd2185a0aac411076625448368f3c82a721bc6a0408f9d92023c766414f8a820df4333842120ba021414a88f714fe0c1413f88fd0f29042e085885280d71bc4035410f80d2114c169810e80a70dec174829504fe283406c80530461051e479848e827f0dec16b829504fe0a6c00e85230d2a1c4c0e484cf034d04ce0e4808e821f26ec1a982b081b3007423b40d784862602047c3b30dda023c14d8f9d0cfe132434385a91f89023e0da808f0ed613243ff83a0815b1bb416386270b0611742c4878e80d702b4366405384e21c3a01bc1af006e07e402986a90b8e283c007801f098212947c9806b00b2003428e84c904f6027406582e701ae0a7c72240d781ae18dc05e8e5a81af02f472e40cb9f2614f482e84c1094a268c007801f06c221bc1ef8146817b3bfc1db87b90f7a1f0c3ff87d11eea18b427d409d89be0d7422385e313620e1a035c03703f2014c35485c71f2614f428e84c1094a1324507905d04f6003c00f81af00b2148c27f8f431e963dd478688070866102c1c383ad07be0e6472084fb1819014e01b810d06be06fa023c5230e261c6416b85fb1e06204420a8f4b02fe216a021c70f058e1b7201dc4c9110500de01b81a3006e13041b084a7094a16040998047007621bc0b58548807700dc0998191006e130400f84a7026612942c080470a92159408782930d5217bc1c383ad0b4e00142e182f5029e132428e800f035e00ec02c804300a6015e06b8e4680a713241cc888b0f7a19ec3e8862d0d65010e27f8f0d073202f4723403b803e00dc26081330d52129c02385ef070e12942c085490aca04240298057021e0a141d6814f0b860bd4479869f000a132428e827b001e00ec021806b01fe259c171807181ea369a035c3990f721ef43e18f4f0ffe3c243e88f7514f20fe4219821b01b21c5466a4043845e032c16e81d1129a254c46b8891129619140388cc680773c0c0218f0905ba1c5401d4047826600dc35485c3098212942538581001e011c04e877500d60fb42d3854880d700dc26084a7094a04cc023806b013b16043ae854880d7011c01b86a90266130425285c3094e160413d801f07b60c7c1fa83df0aca16fc084829300a6027411686dd04ca188a023c133006e06bc0358133006e130425284a70b020bd42a485a7008d04ce01b81330aa609ec0a94133806e154c26084a5094e160400f8309027e144c19d85b302663e8c1c34147870e051c0bd862a80873fcc0214153883e059c0cd413f86960c240ab82cd021d01ae007802f00d60a1a023c4c1003e12947c984df09ca23041a883870aca01ac0848047050d04ce1ed8419070d03fe6608639197d010e40483c1008503660e8908914861762065ced10c723b5204cc0f500b5021e75f86391d7501ce07a823880b7065c6dc40439ea232f201dc48b199100de086803b006e010c09f805b00e6021c04c8179059e059204cc31d155207446a3408780e6021c320863b1dd60b3c6aa408780e60c7455481d105bd016e043821b00b6190431d8ec71dd6314c18784d31b85016e10d85230ed240d455481d1019500ee568803780b600dc021813f06c200ec04c817903a21bd40b2886f01b208e204cc21b00620da4291831d0e262aa40e88ee11dba351c07f8929026500ee1b0803b0c8218ec76c8eeb03a21bd46aa886f19b2128c231403b84360d84291831d0e262aa40e881cb039a026407f87c7042e08f401d40ff9daa1c54010403b84360d8401d871511760b6c07f8435082a0fac6a78ae91f2a05a204ccec11d6a3b0c69a892910de32f202dc037008604fc02d80878132104a02dc05b010e190431d8c5303d23baa043c21b1012148c7a78f75206a054c61e80b1010d054e10d88091e9e40d439a882b0a461c4c7ba87c7042e08dc16b80871896313c0b486d1117618a42828320810f25a40cc829b20b1016e02d805d8c8218ec763405b843620247a79035186630e46178c3503a2016c0cc403782aa075c16884c502a605ec043848107c204fc00f80370046017400281c901f2036606c81710946333431c8cce81b3085c4ab82e3199d00de0aa81d705a213140a9817b010e120422f8543081604fc01b80d9101220740b940d9845e075c20580310b96086c18e8523042e25c4404871305e62074107860d047a023406c882711361e4c356898c82ab054c09f8155043605845e68c45189224a461d4155823a086c2918769206a1144291871301ee2fd427e84151781054e09f836102a621bc0aa803783ae102c2e185cb0086007c062817d02ca05c41cf87c30fae2a5c01b417d8c8218ec6e18ec71db235542698a7a82ab075c2058809103a05540b9c31d111e0ad20aac1d70816202440e831d056a05546a086d11a8905562dc8f3902aa05f20a9c35b02a6058407841719d9e18e476541539012148c7a78713043640d40c48c48808703b4021405b8a4e0a140a9404380b604fc021835b043605c41e686db02e605e40e8870d02c905e676e86391dc105ce4048fcd1e9e0f220b8c09907e5047631d864101ee370a02dc11d003e22bc09f804300b6026437a899902cb352431c8d4c823b047402dc881079a009c00f8c21074e22fc22a805b0b6210941e8411d803e22bc021813f0436047431d86411dd624e46aa411d827e))) (q (q (ReplayFast.packedGroup 6 0x4fc08e813f004201cc02d4043852a0074140887511e60ab415b4031803a0d341a5829904520812012c2e30a5a0aea010c1af010a16ec010814f0042021400e818f052a09fc14d808f0062010c01288af06b2014c3f8806f0225014e09f8085052a09fc14d85c5003a18ec029806f1d810096021801d027e02142e2829513c2023c13f829b06f60ba4506802500de01f2021c01d00420a5413f8a0d11de056c030801d027e008414a89e10062023c1bd82d7008618ec630841701b1010e0768d368063023c09f80850b8a00841bd82e905ae0a5413f8a0d035e00c44f08043021e01f614a801d00fa2f6c6a4848f0c6e23cc6a5407d852a007431d807d028e2f7a021c5c5003a23bc0ad804300c30d64024c8790339010e012804318c21b548408718808718ec19f4031811e007409f80850b8a008414a827f05360dec17481af00de278408780259a8e18ec6a74021804a02142de813f003a01240078021052a2834561803113c2010c437848f1a6e060419a4043852a04fc4f08a0d003a042c5eb8637186e23cc1a48503048e05c2018c01d010a1714012804300920a5413f829b001e01bc0dd8dfa804301240078043004a021400e8295141a0dec561827f11de0b5c0ad8349006201840f781a7042a00840e082108043047c0104061801e30bc5e58533209a0bea018c0850086012414a827f0536007450688ef006201bc299834701790126012801d006e012414a8a0d06f60ba406b80530226123c14b88fd03e604a4083856b0112131c2878060822730c44f088af17b5014e09f8085052a09fc14d837b05d228342de801d0c76042c437848f052e23cc10a8052821730d44f088af17bd035e00e813f010a1714012804300920a5413f829b031e01bc06b8eb913c222bc6a340d78c7604c2029c94100f901260218085027e007414a837b04fe0b5c14d804900de035c207801d052a28341bd82e9027e09fc0ad834905ae06bc029810b0c7603e4601410b979a036610f84370e31035e00e813f010a010c14a827f05360dec16b804900de2834174815b069206bc06b805383de069c4f4805281af111461d406f90a61c843b940498b8a063c024840f027a18ec668874b0a520bea024cec90c761cfa021c025010a171409f801d006e01240078e910c6e0a54506837b15863a4c4798143069223bc28980428093009409f801d006e2afc14a8a0d06f60ba4037804901ae18ec75181471849035e14a801d1d5a051c6144049806e04fc042829504fe0a6c1bd82d70b8a012400e885302e61dbc31d8f091d223e0c457818480df00dc09f806f06f60b5c11181730c76098c17d408f827e02140c781730c7603e437e406f80de3a5a024ce8f1d4e003c31d8e9e804b021409f801d011e012406c811302660ecc14a837b141a2b0c13f82d70536042c012811902a604dc24780d7052d054e14a827f05360dec16b80851586283400e81af08ca1e0c158821511fa211c1088107046e1e040448663019104de5ef863717c104ce04285c5027e063c08c81330c6e1d2c07a8dba82671fbc07a8dbc823302140898a0d15860a5409b827e81b3012404780850b7a04fc06c8119026618dc0b38295187e27840a9413382320364024808f010a16f414a8ac304fe0a6c08589e1026631044378d4282670a5400e88f30265046605e808481b30124042808f017a0ecc00e829504fe056c5068ac3069241740ab837b05ae0a5400e819d03de069c06bc2150422264c3c340bd8b8a01fc6d54049811e02142e285bd031e00dc05e8e991d4e009469580d7028621bc756870b009230a206bc08f006e021405e829504fe2b0c2e28e9920ba06bc65a80d701b102f609f8637011e0a5413f829b010a0c2c5618a0d0232044c05e838f0b8a16f401b8025028634b443788fb185609841db81d308e2190c4b64143852a09fc0428ac3141a04de00e88f312490466089808f017a417404285c5003a063c01b8ea9052a2834561802511e61b5c1a4850300ca09bc04d8faf08ea26c2089c0850b8a023c5068ac3003a0a5413f815b069223bc289837b035e0364021c27f02b63e840f78043034d02f682e80850b8a00dc74d8295141a2b0c47989e1069234941618383048e14f426f8168811f021409f80bd011e046409b8143052a09fc14d83b30b7a103c2a68113057e35244378c44828702142e2813f003a3b7414a8a0d06f618fc20782bf04fe0ba477483b5054e123c62541378232023c05e8085027e050c1d9840f057e3334707821f1e7a04dc27741438b8a063c76e813181f21d2a08cc08f02623b2a047c0bd010a17142de813f035e18ec31b808f02323b7c14a837b081e153413f82e91a960a6c0898c4710de036208cc13f0c7602f408c80850b8a207c00e829511e621cc099c5030266069a08cc085017a023c207813f0b8a18ec09e801d12a2132414a8a0d11de04642cb413d803a332c14a837b043e050c16b877f0421023e09f86370c7602f404285c5003a04f40478295141a0dec479887303920d240d38227008727a402140bd810a17142de85bb027e063c01b829506f60b5c0b9863b04c63a6475382fb13c232d4695870b10de134c05e4173806e04fc042837b05d20a545068abf0b8a007475188f313c20d240c28247008605c63878275034d02f605e8c2881af087c20a82c30706) (ReplayFast.packedGroup 6 0x30940e789cd12ad009600880ed004a00840068011005a048c0188021001a1b6c1d6803b192e105c7ff403b8062008400680c10db500c60108031001e0142018c021081e003436d83ad06e21ec43e8849d07ed00b60128021006e40ba012c0110042003436d83ad001e392401b8e350246008464c87031e7a1ec4784881110fa06fc72c4011804a205c0088021108900960088025005a07e402e8086805b00840534025802200940fc8088804b0044010848900ae0444077402388ae12d2008c025102e00940088023005a008401e823901f20262017c1650c82043a016c0310076008401e802f040e00b2017c021007a00bc0d980f5008100be3da80310076005c19b8067004200f40d7802f005a27841428097042a018444e84ab020602ea01dc067004200f41b2885d009e017c01d404f81be00ea018c031004200f41ea802d805a03d4676863919e100ee03880f5180618e46034031804200f41b2836900d22174018823b012a00ea018c06906ca2174010803d06d2037c04a8030805b138468240258042004401e83650046003403485fd006a1474012885d0b72102460a8c19034a1b82012c021001a01a401e836506d200b4067885d01fa0252008c011004a205c0fc807f1b5a18e46d840258046004401288168067104409c402583f20094320863b092a2eec5dc851e804b07e401282d502ca103c02c402583f200cc1b4802105aa086c20784130fce07240e8804f02f2009443788b11e3a0eb47d583ff14660a14314843304fe0fa433b861e804b028c215822f012608e44d580250282333c0ef821080b308fc21c87d8809f03c4320863b18a500ce16a80c4802300cc0108023002204ec010800d063617ac608804f008e32641f380a11cad013e2958788802300cc01180211e0620442dc8f390f6a1ca4008800d035e0d9c0ed87e900b2303c2e5886f192e094420b80768067008c019802100a200b4207804e80a305bc724404f941a01ac02781eb0411013e010802d141a17ec00686ed11e60d24123870f0c4e18c421981bf1cd218ec1d98e5a8067008c01081af006604ac028403386ce00840068347081e1124264871300de001407a8a0d134e013c019886f17c9013e6bd86371af100ce027803318d101be010800501ea35f431c8d7880a30894728404d80ce03f2011c023006e008400683d5004200340fc806f102d008e0118037009a0144183407b845a01ec266405194a2018c03980b105060a6c028805280e707e4134406383f209a407b848b18d9014e059846a80a313fc34a8f0d1dea07240db88b1046e0eb4399404d804200dc0118e35004240ba016c16300c63962011c023005a0144010803d009a205c010803d1c7238f4073803480a300b40118ad1004200f42fe803508a610a429d8174805b008c01b802d03f2205c026c2c900a6034a016c0211c7638cc71c89c306ce00b44378072805b008471e8e3b1c7218dc7188c0b005a38dc2dc85230f823dd46b782a109ae1ac481280f31df210cc11b85bb10c900ee06c80fe806300c401d402380a2013405c806906ce21bc44b8023006a114c214853501c902e60288069017203f62fe82b281cf14741778dc881730144026809591e601a444b8021035e17f401a8453085203f429a85ad09023e84082822f06620c9c0fe8001049a039c184404d80d20132028c02100a207e404a83670bf63e6c7f786ed0586016c1c184a109be02741ae80030002111c163803901720cc2039c0211c6638e471e8c9315aa24a2028c051006e0d9c4378021000a01cc0108e331c720be471e4073902e05840394051806e008400280510252008465c8ad512a90146028811f010605b2094c129102e38f2094c48b004238cc4a48e38823f32d431c8cb881cf12ec25f835101ce0d24149828117020672073c2470c66039c13c411d88721f0c3eb906f03050466146815b04fd01ae17485fb00d5044e7648edd12523b82087c63b1aa9042e2e381ac820b17f401a842908a6091c2b081590c4503fe5578cd881d3111c03e40d98c7218dc66d405b80b622f206bc72b0e2602f603c81350e31023e17183ba81130bb407a8da70c72368a03ec24704ee0322028c0511d3901ce6148639185901c65fa863917e1014e31b82c880a318e474c404585d20a0c19785fb069d00ee629863d18a100c631b863918a900b60e983c4804300c4029837b052a09fc19180850b8a16ec0108367003a00dc0d7802d10de16fc175834d08de08a412781a7008a01445338519084e0ee4188402d80a60dec16b8021001e00dc0168073006e0084029802d00620dec14a827f06460a6c16b8367003a04fc4f0806f06b2217453f82eb06021e0c0d381c900a206d43b78f09042608dc01d406f9a5e18e4695402d8062014c14a8021001e01bc09f80ff13c200b41ac82ed00e218e40418eb6805b00b469d406f8062014c1bd829504fe0c8c14d80850b8a0b5c010801d05d60c0c1808107034e07240288783036a1dcc3b787b51e121a544f0821300de08dc1ac803b819210cc01d81b080df01bc31c865a80df353c36a8c6280630dec14a827f064602142e28021035e01bc01882ea80e73a547488105195d01be010808506f60a5413f8323035e00742e2815b05d60d34180820480c3019c20d80e880930124477405b8b3a160423e40538042)) (q (ReplayFast.packedGroup 6 0x18dc494804701d500660c0826d001e0dec14a8085003a21d409681070b760184130805f06ae111c123864c802f001c17b802f08921c4c00b801900462f1c33c83470f5e1324786812d1dfe00ea00cc007001e32943828718802f001c00780171cee329431b8380802f001c0118cad0c6e0172004c0170346001c01480090032005c017800f0036388c6048e2d1ada03445078e28803700a4003801b0016006400b8037003e07fa01bc01b00a900a601b801780520064003803f0b0e116c02484a70952162c03e801700f605243628084802f005c1b38aa500320194003809f0136040c05a81170c4e17ec06e404988b6161c00b801900ca001c2c085850a7a129403e80dd0292045c03d88b4807f00240b5801b0032001c00781150a3a15240228a0d02ee1fe406d803f094a13242798053069201f42198011000e002c7988032807f006408a8007003600240b58549008a1fe406d82d702ee005c014806509760d7407080e90136085403d8021005e01d4806402980360064003840b074a109c2cf844701c20454193851d046e09343fc82d700220e2c005401b8032002400380350852114c21d85910a760cec00b84bb00a622ac08b808b064e09341238ab88033013400d81a30052006c00c8009001e05ac0218181025a0a5403386ed03ea098402f80e9069100a600d8009008a010a00dc0290036283c02d401b807a002400d8120807b137c25c84a48037006c032844701c2108c04d807b048e0c9a016ca89009e0e0a014c005000e0044005800700220e72003c049055600f40338031005a001c01487470496012c03480c904e6018c01f86571fba189425988b90ded012e018800704961d1c01480490556019c152803d06ce3e6c0f28aa520ba2834136807303ce055c0018a65021100c602482a505560a54140804b0062007413340498d5e0122031c5a70b3e152408a403f8192033403288568077004401e8caa8047004410f8023082e00ec3e98063007e0dd43cd87b10e4e3c244088abb00f2049438c89bf04aa0bf418982e50f2e1e2c471824108e602a4463808c807f087c20b8649096202bc4df882110461ca438980790e320bc401f4063843e105c01187d30076148c80689a50f961cac38984b10db201e4092803f82960c4c3cc4023882e122410f803f004613bc03c83b1075e0ecc3948787104204944df860d0aae095c3298220804700fc20b803b0912018c4df882110461ed438983710e320ec4178802280c7057c17e821f082e01fc55d806300da224a03fc2fd082e1c9c3d8807e80c70bf420b806300ff0dc4036c3b100471564011406385fa156420b87b11e12018c38c403f843e105c01d83750f361ec43938f0910222aec03c81250e3226fc17e855d062600fc031c6ab0da6035427a403f85fa00fc0a6403b843e105c01d83750f621c9c78480bc807700ec20b807f091212ac25284c900c624141b8406380c6105c10f83b100da208c4df80810e521e1c38c82d908d902060a2807880db087c06b4063882e087c31b89c102a2403201dc08100fe00ec01e80f51b8900ee040803d010201b41b48fb3043e105c82e803b141a019c0488157045e10ac03140818022127c20b821f00fe0044075806d06d203d482e8a0d10e6055c03383410856002c0318155045e04b46c3407f80fe0b8c00887190efe20744df86d1005d01fe07a803d0d4206cc047406980d206c201eca11055e152c01e802880ef167c31540758c6e127a039c0c3019901c61a0809080df002c50580ea80d700444e54069801e28f406340678b0e05da019c00f0065018e485812f11b1018625f905b0aca22aa02fc05b06a212ec28984df1232146a02ecca30bd62f1a02cc4171949015e31d802e80a716940404051814a35b2014c029000d013e250809c803f068c7f784c1003e12947c9809d005e270c24f40418a8a13047c98a85094900be26d8de2801701fc6c1400990de002c01780090d6900be0088365000a0d9c01785bd03c2029201ec291007a202c0208282809723d413f868b15560aac281403d83c600f2024c875000d0106199832903ba0af201ec8f5055e152c15e82830666049c405403b83ea23d47d98245006100ce6c080f51bb500c647a89d9003a21d414a81bd009100be07a836a805b012c003402b81ea3602013c6051b09009644e8075097e0d4419d88bc8023004401280ed0075009600880ed0056009401380110042001400781f907aa353469e88e505c62122015c0110246004401280270056205c0fc802c8057009c00880ed002200ac012800f004200bc11d8647062900be63980f5190d00b607b84950c8231ec11d80330f6a36c41b9844d07a60eb44334027804a0044016802f0062009c19b803b81f200840024031806e01cc029402f804a00b401b8062805b0044012802f005a03b40fc800f004206bc0028a3b006200dc7528e971d3e414408d87a4806300b451d802101da00140fc800f03a200dc7528d2705c60572017c00f005e00dc61280bf1a4d00be091802d805a00c40fc800f005e00ec10c803d1a4e27347e6403d81da003c3c681128077003c658878d199500be0fc800f00760ae4017848a807700dc6584031801e03b40fc86db005a1ff41e68ea51d2e32c474f821903a2122c37f8a550eca1aac408885a805b003c0fc80371962) (q (ReplayFast.packedGroup 5 0x40524007831e001600380310009001e00280070002008401340078042281a002c011000202dc07b80508007000c02b88168007009c000c011000e0024005800305aa0024001818f000a000400d40098002001c5208003000e00241a080eb005e1b4410d8001001a005c009882301ea26fc635400d809a0026003802f0002002400c8e6e8013001c0018009043600bc007800d01d615041e18667095613240098ac90f86102c02c81a11445003631c800c8013001c1be849900190006507800d0012001c52080150006063c0038001001e00bc31c80eb0682002c0028041005500560078007002a39dc01780198c6e003200ac0030436001c0008545001e205c00987c3023a002c00a854107860df433384c9073610cc51183a5065a01dc2184015800e1262009c0030ed21c4c3ce400d902e000a004c0090006205c003800f00060b54005821b001a329402c8ac9005e1924325899c801b001c00640098046001c00085450012080c0058013076606342a080eb0c7200ba009c00719560036026837d0931002600380ab04fa3782001c001001a043401080070026002c001802f00021514007837b052a09fc0d580090c6e39bc73b854d1d09004e0018021000e00bc0048071092100260018007052a0dec16b801d201a08540d382cb022d000e0108007005e0004007837b010a21d409682d7064616ec001800b0026002400a80eb015a08ac13540158042001c17c802e80270084003802f06f604b443a8323010a16ec001800b0a3a2a24075852d0013001c0008545001e37846ed854d1bb1000e16b800700020d0401280eb05d610fc1a6824f0dc2188c28e83b90801000600880070032004c00480010006005400f80ea802b001c6488949005d000e0048013000e0004648821f005e002c037810108510006003802f0002002c03784290c721b4420589708003001c10d802f00260fc4002800101f603aa000c01307e2001400380090436006401785fb008a270c7f78015005214f4019802d007a1bb40bb8003000200e41ae4033995a307c74281d5094500a6003800f09522a242648e77183e0c3c742401580323fbc00a802d0195006e003806a8033001c004801900d6005a00cc019000e008c01940198012001c5478017800e003c63f8dd90046376a009c295000e005c0098259005e002c004800f03ee042c00c8119008a07d42fd834903de038c0d387750e72111c1f24019800e03ac31c82f70032328c0418dd88033001c1c085e918fd005e0d18009000e005c00580350bfa10a42298a0b0a7614d4218847f0902010c4cb8326802f001c0178009002e328c10f80191cde) (ReplayFast.packedGroup 0 0x110002000c0024001800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33645 : (runProg 6 (evenMask 217) (s33645,get4 s33645 0) p33645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6339 := (m.poolC false [12, 57] [63] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h54 h74 h75 h77 h85 h89 h115 h118 h119 h121 h122
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s33645 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1038,Z5712,Z1038,Z1038⟩,⟨Z1918,(R Z6787 u77 77),Z1918,Z1918⟩,⟨(R u54 Z2748 54),(R Z7460 u77 77),(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z281,Z4757,Z281,Z281⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5870,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2071 112),(R Z6936 u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3048 u121 121),(R Z7615 u122 122),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u74 Z501 74),Z5186,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1547 96),(R Z6254 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2259 48),(R (R Z7079 u77 77) u122 122),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5410,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1757,Z6546,Z1757,Z1757⟩,⟨(R u112 Z2428 112),(R Z7323 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u54 Z1113 54),Z5755,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1959,Z6839,Z1959,Z1959⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7491,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z299,Z4854,Z299,Z299⟩,⟨Z1380,Z5980,Z1380,Z1380⟩,⟨Z2110,Z6958,Z2110,Z2110⟩,⟨Z3105,(R Z7751 u122 122),Z3105,Z3105⟩⟩,⟨⟨Z574,Z5263,Z574,Z574⟩,⟨(R u32 Z1582 32),(R Z6300 u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2305,(R Z7104 u122 122),Z2305,Z2305⟩,Z3357⟩,⟨⟨Z925,Z5459,Z925,Z925⟩,⟨Z1800,(R Z6620 u122 122),Z1800,Z1800⟩,⟨(R u112 Z2475 112),(R Z7364 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3615⟩⟩,⟨⟨⟨Z173,Z3858,Z173,Z173⟩,⟨(R Z1173 u55 55),Z5787,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2007,Z6861,Z2007,Z2007⟩,⟨(R u49 Z2910 49),Z7533,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z345,Z5001,Z345,Z345⟩,⟨(R u32 Z1432 32),Z6062,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2171 74),Z7008,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3147,(R Z7784 u122 122),Z3147,Z3147⟩⟩,⟨⟨(R u9 Z637 9),Z5309,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1643 96),(R (R Z6339 u77 77) u122 122),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2338,(R Z7149 u122 122),Z2338,Z2338⟩,Z3432⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5498,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1839,(R Z6715 u75 75),Z1839,Z1839⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R Z7395 u75 75) u122 122),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121)⟩,Z3649⟩⟩,⟨⟨⟨Z192,Z3880,Z192,Z192⟩,⟨(R u32 Z1219 32),Z5845,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2032 48),Z6894,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3003,(R Z7565 u122 122),Z3003,Z3003⟩⟩,⟨⟨Z383,Z5127,Z383,Z383⟩,⟨Z1482,Z6130,Z1482,Z1482⟩,⟨Z2223,(R Z7055 u75 75),Z2223,Z2223⟩,⟨(R Z3207 u122 122),Z7822,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z739,Z5368,Z739,Z739⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6392 u122 122),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2376 112),(R (R Z7299 u75 75) u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3488⟩,⟨⟨Z1018,Z5645,Z1018,Z1018⟩,⟨Z1860,Z6746,Z1860,Z1860⟩,⟨Z2667,(R Z7417 u77 77),Z2667,Z2667⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3765,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1044 21),Z5727,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1923,Z6793,Z1923,Z1923⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),(R Z7466 u77 77),(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩⟩,⟨⟨Z287,Z4773,Z287,Z287⟩,⟨(R (R Z1330 u10 10) u25 25),Z5914,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2083,(R Z6940 u77 77),Z2083,Z2083⟩,⟨Z3054,(R Z7631 u122 122),Z3054,Z3054⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z5198,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1557 96),(R Z6264 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2273 112),Z7085,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5415,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1761,Z6564,Z1761,Z1761⟩,⟨(R u112 Z2432 112),(R (R Z7329 u75 75) u122 122),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3827,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1138,Z5760,Z1138,Z1138⟩,⟨Z1972,(R Z6845 u122 122),Z1972,Z1972⟩,⟨Z2840,Z7495,Z2840,Z2840⟩⟩,⟨⟨Z310,Z4903,Z310,Z310⟩,⟨Z1395,Z6004,Z1395,Z1395⟩,⟨(R (R Z2135 u73 73) u121 121),Z6964,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3111,Z7757,Z3111,Z3111⟩⟩,⟨⟨(R u74 Z605 74),Z5267,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1602 96),(R Z6312 u77 77),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2313,Z7131,Z2313,Z2313⟩,Z3378⟩,⟨⟨(R Z932 u81 81),Z5475,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1815 u115 115),Z6632,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u112 Z2479 112),(R Z7370 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3619⟩⟩,⟨⟨⟨Z177,Z3862,Z177,Z177⟩,⟨(R u119 Z1192 119),Z5807,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2014,Z6868,Z2014,Z2014⟩,⟨Z2952,Z7539,Z2952,Z2952⟩⟩,⟨⟨Z350,Z5056,Z350,Z350⟩,⟨(R u96 Z1446 96),(R Z6092 u122 122),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2189,Z7015,Z2189,Z2189⟩,⟨(R Z3154 u121 121),Z7797,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R Z692 u10 10),Z5316,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1647 96),(R Z6346 u77 77),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2345 u77 77),(R Z7155 u122 122),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3437⟩,⟨⟨Z989,Z5504,Z989,Z989⟩,⟨Z1846,Z6721,Z1846,Z1846⟩,⟨(R (R Z2574 u118 118) u122 122),(R Z7401 u77 77),(R (R Z2574 u118 118) u122 122),(R (R Z2574 u118 118) u122 122)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3886,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1235 96),Z5852,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2041 48),(R Z6918 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3015,Z7590,Z3015,Z3015⟩⟩,⟨⟨Z392,Z5143,Z392,Z392⟩,⟨(R u89 Z1505 89),Z6145,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2232,(R Z7061 u75 75),Z2232,Z2232⟩,⟨(R Z3235 u55 55),(R Z7840 u122 122),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z743,Z5376,Z743,Z743⟩,⟨Z1712,Z6412,Z1712,Z1712⟩,⟨(R u112 Z2386 112),(R (R Z7305 u75 75) u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3496⟩,⟨⟨Z1023,Z5668,Z1023,Z1023⟩,⟨Z1867,(R Z6770 u75 75),Z1867,Z1867⟩,⟨Z2671,(R Z7444 u77 77),Z2671,Z2671⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3773,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5745,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1931,Z6799,Z1931,Z1931⟩,⟨(R u119 Z2816 119),(R Z7472 u77 77),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z291,Z4784,Z291,Z291⟩,⟨(R u89 Z1338 89),Z5956,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2089,Z6946,Z2089,Z2089⟩,⟨Z3075,(R Z7738 u122 122),Z3075,Z3075⟩⟩,⟨⟨(R u9 Z513 9),Z5220,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u32 Z1573 32),(R Z6272 u75 75),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2280 112),Z7089,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3326⟩,⟨⟨Z894,Z5422,Z894,Z894⟩,⟨Z1770,Z6575,Z1770,Z1770⟩,⟨(R u112 Z2436 112),(R Z7354 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3572⟩⟩,⟨⟨⟨Z141,Z3832,Z141,Z141⟩,⟨(R (R Z1145 u85 85) u118 118),Z5775,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z1976 u118 118),Z6849,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u119 Z2873 119),Z7522,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z329,Z4926,Z329,Z329⟩,⟨(R Z1411 u75 75),Z6028,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2153,Z6994,Z2153,Z2153⟩,⟨Z3118,Z7768,Z3118,Z3118⟩⟩,⟨⟨Z621,Z5284,Z621,Z621⟩,⟨(R u96 Z1606 96),(R Z6320 u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2318,Z7137,Z2318,Z2318⟩,Z3388⟩,⟨⟨Z941,Z5479,Z941,Z941⟩,⟨Z1820,(R Z6664 u122 122),Z1820,Z1820⟩,⟨(R u112 Z2483 112),(R Z7376 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3635⟩⟩,⟨⟨⟨Z184,Z3868,Z184,Z184⟩,⟨(R u32 Z1203 32),Z5813,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2018,(R Z6881 u122 122),Z2018,Z2018⟩,⟨Z2962,Z7545,Z2962,Z2962⟩⟩,⟨⟨Z354,Z5068,Z354,Z354⟩,⟨(R u96 Z1456 96),(R Z6108 u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2203,(R Z7024 u122 122),Z2203,Z2203⟩,⟨(R u54 Z3163 54),(R Z7805 u122 122),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R u74 Z714 74),Z5323,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1651 96),Z6364,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2351 48),Z7161,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3454⟩,⟨⟨Z993,Z5537,Z993,Z993⟩,⟨Z1851,(R Z6732 u75 75),Z1851,Z1851⟩,⟨Z2647,(R Z7405 u77 77),Z2647,Z2647⟩,Z3665⟩⟩,⟨⟨⟨Z262,Z4532,Z262,Z262⟩,⟨(R u96 Z1242 96),Z5862,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2048 48),(R Z6924 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3023 u51 51),Z7598,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z404,Z5147,Z404,Z404⟩,⟨(R u32 Z1522 32),Z6168,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2239 u75 75),(R Z7067 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R u119 Z3252 119)⟩,⟨⟨Z749,Z5386,Z749,Z749⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6440 u122 122),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2402 48),(R Z7311 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3503⟩,⟨⟨Z1028,Z5679,Z1028,Z1028⟩,⟨Z1871,(R (R Z6776 u75 75) u122 122),Z1871,Z1871⟩,⟨(R Z2675 u115 115),(R (R Z7450 u77 77) u122 122),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1101 21),Z5750,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1951,Z6805,Z1951,Z1951⟩,⟨(R u119 Z2823 119),(R Z7478 u77 77),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z295,Z4807,Z295,Z295⟩,⟨(R u74 Z1350 74),(R Z5969 u77 77),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u9 Z2096 9),Z6952,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3087,(R Z7745 u122 122),Z3087,Z3087⟩⟩,⟨⟨Z522,Z5256,Z522,Z522⟩,⟨(R u32 Z1577 32),(R Z6292 u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2287 112),Z7097,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3335⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5453,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6596,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2471 48),(R Z7360 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3595⟩⟩,⟨⟨⟨Z161,Z3850,Z161,Z161⟩,⟨(R u21 Z1149 21),Z5782,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1990,Z6855,Z1990,Z1990⟩,⟨(R u49 Z2898 49),(R Z7528 u122 122),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z334,Z4955,Z334,Z334⟩,⟨(R u32 Z1424 32),(R Z6044 u77 77),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2164,Z7000,Z2164,Z2164⟩,⟨(R Z3130 u53 53),Z7776,(R Z3130 u53 53),(R Z3130 u53 53)⟩⟩,⟨⟨Z628,Z5304,Z628,Z628⟩,⟨(R u32 Z1631 32),(R Z6324 u77 77),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2329,Z7143,Z2329,Z2329⟩,Z3395⟩,⟨⟨Z967,Z5486,Z967,Z967⟩,⟨Z1831,(R Z6705 u122 122),Z1831,Z1831⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R Z7382 u75 75),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,Z3642⟩⟩,⟨⟨⟨Z188,Z3874,Z188,Z188⟩,⟨(R u32 Z1212 32),Z5832,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u119 Z2022 119),(R Z6886 u77 77),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2970 u50 50),Z7551,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z378,Z5093,Z378,Z378⟩,⟨(R u21 Z1474 21),Z6114,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2212,(R Z7035 u122 122),Z2212,Z2212⟩,⟨(R u54 Z3176 54),(R Z7816 u122 122),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z735,Z5359,Z735,Z735⟩,⟨(R u96 Z1655 96),Z6376,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2361 48),(R (R Z7293 u75 75) u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3460⟩,⟨⟨Z1014,Z5597,Z1014,Z1014⟩,⟨Z1856,Z6740,Z1856,Z1856⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7413 u77 77),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3684⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4736,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1250,Z5866,Z1250,Z1250⟩,⟨(R u112 Z2064 112),(R Z6930 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3035,Z7606,Z3035,Z3035⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5178,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1533 32),(R Z6240 u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2248 48),(R Z7073 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3264⟩,⟨⟨(R Z774 u77 77),Z5404,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1751,Z6535,Z1751,Z1751⟩,⟨(R u48 Z2408 48),(R (R Z7317 u75 75) u122 122),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3510⟩,⟨⟨Z1034,Z5703,Z1034,Z1034⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6783 u77 77),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R Z2679 u115 115),(R Z7454 u77 77),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1039,Z5720,Z1039,Z1039⟩,⟨Z1919,(R (R Z6790 u77 77) u122 122),Z1919,Z1919⟩,⟨(R u54 Z2749 54),(R Z7461 u77 77),(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z282,Z4759,Z282,Z282⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5871,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2073 112),(R Z6937 u77 77),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7620 u122 122),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R u74 Z504 74),Z5189,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1548 96),(R Z6258 u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2260 48),(R Z7080 u77 77),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5411,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1758,Z6548,Z1758,Z1758⟩,⟨(R u112 Z2429 112),(R Z7324 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u54 Z1114 54),Z5757,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1963,Z6840,Z1963,Z1963⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7492,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z300,Z4875,Z300,Z300⟩,⟨(R Z1383 u25 25),Z5992,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R Z2130 u121 121),Z6961,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3106,Z7752,Z3106,Z3106⟩⟩,⟨⟨(R Z588 u10 10),Z5264,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1599 96),(R Z6309 u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2310,Z7128,Z2310,Z2310⟩,Z3359⟩,⟨⟨Z926,Z5464,Z926,Z926⟩,⟨Z1809,Z6624,Z1809,Z1809⟩,⟨(R u112 Z2476 112),(R (R Z7367 u75 75) u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3616⟩⟩,⟨⟨⟨Z174,Z3859,Z174,Z174⟩,⟨Z1180,Z5788,Z1180,Z1180⟩,⟨(R u119 Z2009 119),Z6863,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2947,(R Z7536 u122 122),Z2947,Z2947⟩⟩,⟨⟨Z347,Z5007,Z347,Z347⟩,⟨(R u96 Z1440 96),Z6064,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2177 74),Z7009,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3151,Z7786,Z3151,Z3151⟩⟩,⟨⟨Z671,Z5310,Z671,Z671⟩,⟨(R u96 Z1644 96),(R (R Z6340 u77 77) u122 122),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2342,Z7150,Z2342,Z2342⟩,Z3433⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5501,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1843,(R Z6716 u77 77),Z1843,Z1843⟩,⟨(R u113 Z2551 113),(R (R Z7396 u75 75) u122 122),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3651⟩⟩,⟨⟨⟨Z193,Z3881,Z193,Z193⟩,⟨(R u32 Z1221 32),Z5848,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2035 48),(R Z6898 u122 122),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3005,Z7566,Z3005,Z3005⟩⟩,⟨⟨Z385,Z5137,Z385,Z385⟩,⟨(R u21 Z1486 21),Z6132,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2226,(R Z7058 u75 75),Z2226,Z2226⟩,⟨(R (R Z3210 u118 118) u122 122),(R Z7830 u122 122),(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨Z740,Z5371,Z740,Z740⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6396,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2377 112),(R (R Z7300 u75 75) u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3489⟩,⟨⟨Z1019,Z5649,Z1019,Z1019⟩,⟨Z1863,(R (R Z6764 u75 75) u77 77),Z1863,Z1863⟩,⟨Z2668,(R (R Z7420 u77 77) u122 122),Z2668,Z2668⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3767,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5738,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1924,Z6796,Z1924,Z1924⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),(R Z7467 u77 77),(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩⟩,⟨⟨Z288,Z4775,Z288,Z288⟩,⟨(R Z1333 u10 10),Z5922,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2084,(R (R Z6943 u77 77) u122 122),Z2084,Z2084⟩,⟨Z3056,Z7632,Z3056,Z3056⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5213,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1558 96),(R Z6266 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2274 112),Z7086,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3318⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5416,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1762,Z6568,Z1762,Z1762⟩,⟨(R u112 Z2433 112),(R Z7330 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1142 u85 85),Z5768,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1973 u118 118),Z6846,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u54 Z2853 54),(R Z7498 u122 122),(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z320,Z4910,Z320,Z320⟩,⟨(R u89 Z1397 89),Z6008,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2136,Z6965,Z2136,Z2136⟩,⟨Z3112,Z7758,Z3112,Z3112⟩⟩,⟨⟨(R u74 Z606 74),Z5278,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1603 96),(R Z6314 u77 77),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2314,(R Z7134 u122 122),Z2314,Z2314⟩,Z3380⟩,⟨⟨(R Z933 u81 81),Z5476,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1817 u115 115),(R Z6644 u122 122),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u112 Z2480 112),(R Z7371 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3620⟩⟩,⟨⟨⟨Z179,Z3863,Z179,Z179⟩,⟨(R u119 Z1193 119),Z5809,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2015 119),(R Z6871 u122 122),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2956,Z7540,Z2956,Z2956⟩⟩,⟨⟨Z351,Z5058,Z351,Z351⟩,⟨(R u96 Z1450 96),Z6096,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2192,Z7016,Z2192,Z2192⟩,⟨(R Z3156 u121 121),(R Z7800 u122 122),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R Z694 u10 10),Z5318,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1648 96),(R Z6348 u77 77),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2346 u77 77),Z7156,(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3439⟩,⟨⟨Z990,Z5505,Z990,Z990⟩,⟨Z1847,Z6722,Z1847,Z1847⟩,⟨Z2628,(R Z7402 u77 77),Z2628,Z2628⟩,Z3660⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4348,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1236 96),Z5857,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2044 48),(R Z6919 u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3018,Z7591,Z3018,Z3018⟩⟩,⟨⟨Z398,Z5144,Z398,Z398⟩,⟨(R (R Z1516 u77 77) u85 85),Z6148,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2236,(R Z7062 u75 75),Z2236,Z2236⟩,⟨(R Z3236 u55 55),(R Z7841 u122 122),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z746,Z5377,Z746,Z746⟩,⟨Z1723,Z6420,Z1723,Z1723⟩,⟨(R u112 Z2387 112),(R (R Z7306 u75 75) u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3498⟩,⟨⟨Z1024,Z5669,Z1024,Z1024⟩,⟨Z1868,(R Z6771 u75 75),Z1868,Z1868⟩,⟨Z2672,(R Z7445 u77 77),Z2672,Z2672⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3774,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5746,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u54 Z1932 54),Z6800,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u119 Z2817 119),(R Z7473 u77 77),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z292,Z4797,Z292,Z292⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5960,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u9 Z2090 9),Z6949,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3077,Z7739,Z3077,Z3077⟩⟩,⟨⟨(R u9 Z515 9),Z5230,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u32 Z1574 32),(R (R Z6282 u75 75) u122 122),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2281 112),(R Z7092 u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3328⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5426,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6576,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2460 48),(R Z7355 u75 75),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3589⟩⟩,⟨⟨⟨Z158,Z3842,Z158,Z158⟩,⟨(R (R Z1146 u85 85) u118 118),Z5776,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1977,Z6850,Z1977,Z1977⟩,⟨(R u119 Z2876 119),Z7523,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z330,Z4932,Z330,Z330⟩,⟨(R u32 Z1414 32),(R Z6038 u75 75),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2158 u10 10),Z6995,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3121,Z7769,Z3121,Z3121⟩⟩,⟨⟨Z622,Z5287,Z622,Z622⟩,⟨(R u96 Z1607 96),(R Z6321 u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2319,Z7138,Z2319,Z2319⟩,Z3392⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5480,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1821,Z6668,Z1821,Z1821⟩,⟨(R u112 Z2484 112),(R Z7377 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3637⟩⟩,⟨⟨⟨Z185,Z3869,Z185,Z185⟩,⟨(R u32 Z1206 32),Z5814,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u119 Z2019 119),(R Z6882 u122 122),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2965,Z7546,Z2965,Z2965⟩⟩,⟨⟨Z360,Z5071,Z360,Z360⟩,⟨(R u96 Z1457 96),(R Z6110 u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2204,Z7025,Z2204,Z2204⟩,⟨Z3165,Z7806,Z3165,Z3165⟩⟩,⟨⟨(R u74 Z715 74),Z5324,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1652 96),Z6366,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2352 48),(R Z7170 u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3455⟩,⟨⟨Z999,Z5557,Z999,Z999⟩,⟨Z1852,Z6734,Z1852,Z1852⟩,⟨Z2648,(R (R Z7408 u77 77) u122 122),Z2648,Z2648⟩,Z3666⟩⟩,⟨⟨⟨Z263,Z4620,Z263,Z263⟩,⟨(R u96 Z1244 96),Z5863,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2050 48),(R Z6925 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3025 u51 51),Z7599,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z405,Z5152,Z405,Z405⟩,⟨(R u32 Z1523 32),(R (R Z6234 u75 75) u77 77),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2240 u75 75),(R Z7068 u77 77),(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R u119 Z3254 119)⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5389,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6444,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2403 48),(R Z7312 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3505⟩,⟨⟨Z1029,Z5692,Z1029,Z1029⟩,⟨Z1873,(R Z6777 u75 75),Z1873,Z1873⟩,⟨(R Z2676 u115 115),(R Z7451 u77 77),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3800,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u54 (R u21 Z1102 21) 54),Z5751,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨Z1954,Z6808,Z1954,Z1954⟩,⟨(R u119 Z2829 119),(R (R Z7486 u77 77) u122 122),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z296,Z4808,Z296,Z296⟩,⟨Z1360,(R Z5970 u77 77),Z1360,Z1360⟩,⟨(R u9 Z2099 9),Z6953,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R Z3099 u122 122),Z7746,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u9 Z528 9),Z5257,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u32 Z1578 32),(R Z6294 u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2292,Z7099,Z2292,Z2292⟩,Z3337⟩,⟨⟨Z920,Z5454,Z920,Z920⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6600,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2472 112),(R Z7361 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3596⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3852,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u21 Z1151 21),Z5784,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2002 u55 55),Z6856,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u49 Z2901 49),Z7529,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z336,Z4957,Z336,Z336⟩,⟨(R u32 Z1426 32),Z6046,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2166 74),Z7002,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3131 u53 53),(R Z7779 u122 122),(R Z3131 u53 53),(R Z3131 u53 53)⟩⟩,⟨⟨(R u9 Z630 9),Z5305,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1633 32),(R Z6328 u77 77),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2332,Z7144,Z2332,Z2332⟩,Z3397⟩,⟨⟨Z968,Z5494,Z968,Z968⟩,⟨Z1833,(R Z6707 u122 122),Z1833,Z1833⟩,⟨(R u113 Z2507 113),(R (R Z7385 u75 75) u122 122),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3644⟩⟩,⟨⟨⟨Z189,Z3875,Z189,Z189⟩,⟨(R u32 Z1215 32),Z5834,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2023 119),Z6887,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2971 u50 50),(R Z7554 u122 122),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z379,Z5103,Z379,Z379⟩,⟨(R u21 Z1475 21),Z6115,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2214,Z7036,Z2214,Z2214⟩,⟨Z3181,Z7817,Z3181,Z3181⟩⟩,⟨⟨Z736,Z5360,Z736,Z736⟩,⟨(R u96 Z1656 96),Z6378,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2362 48),(R (R Z7294 u75 75) u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3462⟩,⟨⟨Z1015,Z5608,Z1015,Z1015⟩,⟨Z1857,Z6741,Z1857,Z1857⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7414 u77 77),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3697⟩⟩,⟨⟨⟨Z275,Z4742,Z275,Z275⟩,⟨(R u89 Z1281 89),Z5867,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2065 112),(R Z6931 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3044,(R Z7609 u122 122),Z3044,Z3044⟩⟩,⟨⟨(R (R (R u9 Z429 9) u10 10) u25 25),Z5183,(R (R (R u9 Z429 9) u10 10) u25 25),(R (R (R u9 Z429 9) u10 10) u25 25)⟩,⟨(R u32 Z1534 32),(R Z6241 u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2249 48),(R Z7074 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z775 u75 75),Z5405,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1752,Z6536,Z1752,Z1752⟩,⟨(R u48 Z2409 48),(R Z7318 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3512⟩,⟨⟨Z1035,Z5704,Z1035,Z1035⟩,⟨Z1899,(R Z6784 u77 77),Z1899,Z1899⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7455 u77 77),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1040,Z5721,Z1040,Z1040⟩,⟨Z1920,(R Z6791 u77 77),Z1920,Z1920⟩,⟨(R u54 Z2750 54),(R Z7462 u77 77),(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z283,Z4763,Z283,Z283⟩,⟨Z1307,Z5872,Z1307,Z1307⟩,⟨(R u112 Z2074 112),(R Z6938 u77 77),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3051 u115 115) u121 121),Z7621,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R u74 Z505 74),Z5192,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1549 96),(R Z6260 u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2261 48),(R Z7081 u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5413,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1759,(R Z6558 u122 122),Z1759,Z1759⟩,⟨(R u112 Z2430 112),(R Z7325 u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u54 Z1115 54),Z5758,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨Z1968,Z6841,Z1968,Z1968⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7493,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z308,Z4899,Z308,Z308⟩,⟨(R u89 Z1388 89),Z5996,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6962,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3108,Z7753,Z3108,Z3108⟩⟩,⟨⟨Z590,Z5265,Z590,Z590⟩,⟨(R u96 Z1600 96),(R Z6310 u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2311,Z7129,Z2311,Z2311⟩,Z3372⟩,⟨⟨Z927,Z5468,Z927,Z927⟩,⟨(R Z1812 u115 115),Z6628,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2477 112),(R Z7368 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3617⟩⟩,⟨⟨⟨Z175,Z3860,Z175,Z175⟩,⟨(R u119 Z1181 119),Z5800,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2010,(R Z6866 u122 122),Z2010,Z2010⟩,⟨Z2949,Z7537,Z2949,Z2949⟩⟩,⟨⟨Z348,Z5028,Z348,Z348⟩,⟨(R u96 Z1444 96),Z6068,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2180 74),Z7010,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z3152 u121 121),(R Z7794 u122 122),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z679,Z5312,Z679,Z679⟩,⟨(R u96 Z1645 96),(R Z6341 u77 77),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2343 u77 77),Z7151,(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3434⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5502,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1844,Z6717,Z1844,Z1844⟩,⟨(R u113 Z2552 113),(R Z7397 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3882,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1229 96),Z5849,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),Z6900,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3006,Z7588,Z3006,Z3006⟩⟩,⟨⟨Z386,Z5140,Z386,Z386⟩,⟨(R Z1489 u25 25),Z6134,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2227,(R Z7059 u75 75),Z2227,Z2227⟩,⟨Z3211,(R Z7831 u122 122),Z3211,Z3211⟩⟩,⟨⟨Z741,Z5372,Z741,Z741⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6398,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2378 112),(R (R Z7301 u75 75) u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3491⟩,⟨⟨Z1021,Z5652,Z1021,Z1021⟩,⟨Z1865,(R Z6765 u75 75),Z1865,Z1865⟩,⟨Z2669,(R Z7421 u77 77),Z2669,Z2669⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3769,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5743,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u54 Z1927 54),Z6797,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),(R Z7468 u77 77),(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩⟩,⟨⟨Z289,Z4779,Z289,Z289⟩,⟨(R u89 Z1335 89),Z5930,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2086,(R Z6944 u77 77),Z2086,Z2086⟩,⟨Z3061,Z7734,Z3061,Z3061⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z5215,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1559 96),(R Z6268 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2275 112),Z7087,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3320⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5417,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1763,Z6572,Z1763,Z1763⟩,⟨(R u112 Z2434 112),(R Z7331 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5770,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R Z1974 u118 118),Z6847,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2865 u55 55),Z7499,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4912,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 Z1399 89),(R Z6020 u122 122),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2144,Z6969,Z2144,Z2144⟩,⟨Z3115,(R Z7766 u122 122),Z3115,Z3115⟩⟩,⟨⟨(R Z616 u75 75),Z5282,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1604 96),(R Z6316 u77 77),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2315,Z7135,Z2315,Z2315⟩,Z3384⟩,⟨⟨(R Z934 u81 81),Z5477,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1818,Z6648,Z1818,Z1818⟩,⟨(R u112 Z2481 112),(R (R Z7374 u75 75) u122 122),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3632⟩⟩,⟨⟨⟨Z180,Z3864,Z180,Z180⟩,⟨(R u119 Z1194 119),Z5811,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2016,Z6872,Z2016,Z2016⟩,⟨Z2958,(R Z7543 u122 122),Z2958,Z2958⟩⟩,⟨⟨Z352,Z5062,Z352,Z352⟩,⟨(R u96 Z1451 96),Z6100,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2200,(R Z7019 u122 122),Z2200,Z2200⟩,⟨(R Z3157 u121 121),Z7801,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z695,Z5320,Z695,Z695⟩,⟨(R u96 Z1649 96),Z6352,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2347 u77 77),Z7157,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3451⟩,⟨⟨Z991,Z5506,Z991,Z991⟩,⟨Z1848,Z6724,Z1848,Z1848⟩,⟨Z2645,(R Z7403 u77 77),Z2645,Z2645⟩,Z3661⟩⟩,⟨⟨⟨Z247,Z4400,Z247,Z247⟩,⟨(R u96 Z1238 96),Z5859,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2045 48),(R Z6922 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3020 u51 51),(R Z7594 u122 122),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z401,Z5145,Z401,Z401⟩,⟨(R u32 Z1520 32),(R Z6160 u122 122),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2237 u75 75),(R (R Z7065 u75 75) u122 122),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u119 Z3248 119),(R Z7852 u122 122),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z747,Z5380,Z747,Z747⟩,⟨(R (R Z1733 u33 33) u50 50),Z6424,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2388 112),(R Z7307 u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3500⟩,⟨⟨Z1025,Z5670,Z1025,Z1025⟩,⟨Z1869,(R Z6772 u75 75),Z1869,Z1869⟩,⟨Z2673,(R Z7446 u77 77),Z2673,Z2673⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,Z5748,Z1095,Z1095⟩,⟨(R u54 Z1934 54),(R Z6803 u122 122),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u119 Z2821 119),(R (R Z7476 u77 77) u122 122),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z293,Z4802,Z293,Z293⟩,⟨(R u89 (R u74 Z1341 74) 89),(R Z5966 u75 75),(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u9 Z2093 9),Z6950,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z3078,Z7740,Z3078,Z3078⟩⟩,⟨⟨Z518,Z5233,Z518,Z518⟩,⟨(R u32 Z1575 32),(R (R Z6284 u75 75) u122 122),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2285 112),Z7093,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3331⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5427,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6580,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2462 48),(R Z7356 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3591⟩⟩,⟨⟨⟨Z159,Z3847,Z159,Z159⟩,⟨(R Z1147 u118 118),Z5779,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1978,(R Z6853 u122 122),Z1978,Z1978⟩,⟨(R Z2892 u118 118),Z7524,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z332,Z4935,Z332,Z332⟩,⟨(R u32 Z1419 32),(R Z6040 u75 75),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2159 u10 10),(R Z6998 u122 122),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3126 u53 53),Z7770,(R Z3126 u53 53),(R Z3126 u53 53)⟩⟩,⟨⟨(R u9 Z624 9),Z5290,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1627 32),(R Z6322 u77 77),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2326,Z7139,Z2326,Z2326⟩,Z3393⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5483,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1822,Z6672,Z1822,Z1822⟩,⟨(R u112 Z2485 112),(R (R Z7380 u75 75) u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3639⟩⟩,⟨⟨⟨Z186,Z3870,Z186,Z186⟩,⟨(R u32 Z1209 32),Z5815,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2020 119),Z6883,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z2967 u50 50),(R Z7549 u122 122),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z372,Z5072,Z372,Z372⟩,⟨(R u96 Z1458 96),(R Z6112 u77 77),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2205,Z7026,Z2205,Z2205⟩,⟨(R u54 Z3166 54),Z7807,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R u74 Z716 74),Z5325,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1653 96),Z6368,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2359 48),(R Z7171 u122 122),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3456⟩,⟨⟨Z1005,Z5583,Z1005,Z1005⟩,⟨Z1853,Z6738,Z1853,Z1853⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7409 u77 77),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3668⟩⟩,⟨⟨⟨Z267,Z4720,Z267,Z267⟩,⟨(R u96 Z1245 96),Z5864,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2058 112),(R Z6926 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3031,(R Z7602 u122 122),Z3031,Z3031⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5164,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u32 Z1530 32),(R (R Z6236 u75 75) u77 77),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2241 u75 75),(R Z7069 u77 77),(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R u119 Z3255 119)⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5401,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6448,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2404 48),(R Z7313 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3506⟩,⟨⟨Z1030,Z5697,Z1030,Z1030⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6778 u75 75),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R Z2677 u115 115),(R Z7452 u77 77),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3810,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u54 (R u21 Z1104 21) 54),Z5752,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1955,Z6811,Z1955,Z1955⟩,⟨(R u119 Z2833 119),(R (R Z7487 u77 77) u122 122),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z297,Z4811,Z297,Z297⟩,⟨Z1369,(R Z5971 u77 77),Z1369,Z1369⟩,⟨(R u9 Z2102 9),(R Z6956 u122 122),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R Z3101 u122 122),Z7747,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z531,Z5260,Z531,Z531⟩,⟨(R u32 Z1580 32),(R Z6296 u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2295,Z7100,Z2295,Z2295⟩,Z3339⟩,⟨⟨Z922,Z5455,Z922,Z922⟩,⟨Z1796,Z6604,Z1796,Z1796⟩,⟨(R u112 Z2473 112),(R Z7362 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3854,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u21 Z1159 21),Z5785,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2004,Z6857,Z2004,Z2004⟩,⟨(R u49 Z2904 49),Z7530,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z341,Z4961,Z341,Z341⟩,⟨(R u32 Z1430 32),Z6048,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2167,Z7003,Z2167,Z2167⟩,⟨Z3145,Z7780,Z3145,Z3145⟩⟩,⟨⟨(R u9 Z631 9),Z5306,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1636 32),(R (R Z6337 u77 77) u122 122),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2333,Z7145,Z2333,Z2333⟩,Z3399⟩,⟨⟨Z970,Z5495,Z970,Z970⟩,⟨Z1834,(R Z6708 u122 122),Z1834,Z1834⟩,⟨(R u113 Z2509 113),(R Z7386 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3645⟩⟩,⟨⟨⟨Z190,Z3876,Z190,Z190⟩,⟨(R u32 Z1216 32),Z5835,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2025,Z6891,Z2025,Z2025⟩,⟨Z2999,Z7555,Z2999,Z2999⟩⟩,⟨⟨Z380,Z5104,Z380,Z380⟩,⟨Z1476,Z6116,Z1476,Z1476⟩,⟨Z2217,(R (R Z7053 u75 75) u77 77),Z2217,Z2217⟩,⟨(R (R Z3205 u118 118) u122 122),(R Z7820 u122 122),(R (R Z3205 u118 118) u122 122),(R (R Z3205 u118 118) u122 122)⟩⟩,⟨⟨Z737,Z5362,Z737,Z737⟩,⟨(R u96 Z1657 96),Z6380,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2364 48),(R (R Z7297 u75 75) u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3465⟩,⟨⟨Z1016,Z5624,Z1016,Z1016⟩,⟨Z1858,Z6742,Z1858,Z1858⟩,⟨Z2665,(R Z7415 u77 77),Z2665,Z2665⟩,Z3701⟩⟩,⟨⟨⟨Z276,Z4751,Z276,Z276⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5868,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2067 112),(R Z6932 u77 77),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3046 u115 115) u121 121),Z7610,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R u74 Z497 74),Z5184,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1535 32),(R Z6242 u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2253 48),(R Z7075 u77 77),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z777,Z5408,Z777,Z777⟩,⟨Z1754,Z6540,Z1754,Z1754⟩,⟨(R u48 Z2410 48),(R Z7319 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3515⟩,⟨⟨Z1036,Z5706,Z1036,Z1036⟩,⟨Z1901,(R Z6785 u77 77),Z1901,Z1901⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R Z7458 u77 77) u122 122),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1041,Z5723,Z1041,Z1041⟩,⟨Z1922,(R Z6792 u77 77),Z1922,Z1922⟩,⟨(R u54 Z2754 54),(R (R Z7465 u77 77) u122 122),(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z286,Z4769,Z286,Z286⟩,⟨Z1325,(R Z5895 u77 77),Z1325,Z1325⟩,⟨(R u112 Z2076 112),(R Z6939 u77 77),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3052,(R Z7630 u122 122),Z3052,Z3052⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z5193,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1556 96),(R Z6262 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2269 112),Z7082,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5414,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1760,(R Z6560 u122 122),Z1760,Z1760⟩,⟨(R u112 Z2431 112),(R Z7326 u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1133,Z5759,Z1133,Z1133⟩,⟨(R Z1971 u118 118),Z6842,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u119 (R Z2839 u115 115) 119),Z7494,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z309,Z4900,Z309,Z309⟩,⟨(R u89 Z1390 89),Z6000,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6963,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3109,(R Z7756 u122 122),Z3109,Z3109⟩⟩,⟨⟨(R Z591 u10 10),Z5266,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1601 96),(R Z6311 u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2312,Z7130,Z2312,Z2312⟩,Z3375⟩,⟨⟨(R Z930 u81 81),Z5473,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1814 u115 115),Z6630,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u112 Z2478 112),(R Z7369 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3618⟩⟩,⟨⟨⟨Z176,Z3861,Z176,Z176⟩,⟨(R u119 Z1184 119),Z5803,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u119 Z2013 119),Z6867,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2950,Z7538,Z2950,Z2950⟩⟩,⟨⟨Z349,Z5053,Z349,Z349⟩,⟨(R u96 Z1445 96),Z6080,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2183 u122 122),(R Z7013 u122 122),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z3153 u121 121),(R Z7795 u122 122),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z680,Z5313,Z680,Z680⟩,⟨(R u96 Z1646 96),(R Z6343 u77 77),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2344 u77 77),Z7152,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3436⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5503,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1845,Z6718,Z1845,Z1845⟩,⟨(R u113 Z2558 113),(R Z7398 u77 77),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3885,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1232 96),Z5850,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),(R (R Z6917 u75 75) u77 77),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3009,Z7589,Z3009,Z3009⟩⟩,⟨⟨Z389,Z5142,Z389,Z389⟩,⟨(R u89 Z1499 89),Z6140,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2229,(R Z7060 u75 75),Z2229,Z2229⟩,⟨Z3234,Z7832,Z3234,Z3234⟩⟩,⟨⟨Z742,Z5373,Z742,Z742⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6400,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2385 112),(R (R (R Z7304 u75 75) u77 77) u122 122),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3495⟩,⟨⟨Z1022,Z5658,Z1022,Z1022⟩,⟨Z1866,(R Z6769 u75 75),Z1866,Z1866⟩,⟨Z2670,(R Z7422 u77 77),Z2670,Z2670⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3771,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5744,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u54 Z1930 54),Z6798,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),(R (R Z7471 u77 77) u122 122),(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩⟩,⟨⟨Z290,Z4782,Z290,Z290⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5950,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u9 Z2087 9),(R Z6945 u77 77),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z3067,Z7735,Z3067,Z3067⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z5219,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1561 96),(R Z6270 u75 75),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2279 112),Z7088,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3322⟩,⟨⟨Z883,Z5420,Z883,Z883⟩,⟨Z1765,Z6573,Z1765,Z1765⟩,⟨(R u112 Z2435 112),(R Z7353 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3566⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3831,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5772,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R Z1975 u118 118),Z6848,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u119 Z2872 119),Z7500,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4916,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1401 89),Z6024,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2150,Z6992,Z2150,Z2150⟩,⟨Z3117,(R Z7767 u122 122),Z3117,Z3117⟩⟩,⟨⟨(R u9 Z619 9),Z5283,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1605 96),(R Z6318 u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2317,Z7136,Z2317,Z2317⟩,Z3385⟩,⟨⟨Z936,Z5478,Z936,Z936⟩,⟨Z1819,Z6652,Z1819,Z1819⟩,⟨(R u112 Z2482 112),(R Z7375 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3633⟩⟩,⟨⟨⟨Z183,Z3866,Z183,Z183⟩,⟨(R Z1195 u85 85),Z5812,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u119 Z2017 119),Z6873,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2959,Z7544,Z2959,Z2959⟩⟩,⟨⟨Z353,Z5064,Z353,Z353⟩,⟨(R u96 Z1452 96),(R Z6106 u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2201,Z7021,Z2201,Z2201⟩,⟨Z3158,Z7802,Z3158,Z3158⟩⟩,⟨⟨(R Z697 u10 10),Z5322,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1650 96),Z6362,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2349 48),(R Z7160 u122 122),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3452⟩,⟨⟨Z992,Z5508,Z992,Z992⟩,⟨Z1850,Z6729,Z1850,Z1850⟩,⟨Z2646,(R Z7404 u77 77),Z2646,Z2646⟩,Z3663⟩⟩,⟨⟨⟨Z261,Z4512,Z261,Z261⟩,⟨(R u96 Z1241 96),Z5860,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2047 48),(R Z6923 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3021 u51 51),Z7595,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z403,Z5146,Z403,Z403⟩,⟨(R u32 Z1521 32),Z6164,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2238 u75 75),(R Z7066 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R u119 Z3251 119)⟩,⟨⟨Z748,Z5381,Z748,Z748⟩,⟨(R (R Z1734 u2 2) u33 33),Z6428,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2389 112),(R Z7310 u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3501⟩,⟨⟨Z1027,Z5671,Z1027,Z1027⟩,⟨Z1870,(R Z6773 u75 75),Z1870,Z1870⟩,⟨Z2674,(R Z7447 u77 77),Z2674,Z2674⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3794,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u54 (R u21 Z1099 21) 54),Z5749,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R u54 Z1943 54),Z6804,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u119 Z2822 119),(R Z7477 u77 77),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z294,Z4804,Z294,Z294⟩,⟨(R u74 Z1347 74),(R Z5968 u75 75),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2095,Z6951,Z2095,Z2095⟩,⟨Z3086,Z7741,Z3086,Z3086⟩⟩,⟨⟨Z519,Z5247,Z519,Z519⟩,⟨(R u32 Z1576 32),(R Z6288 u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2286 112),Z7094,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3333⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5439,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6592 u122 122),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2465 48),(R (R Z7359 u75 75) u122 122),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3594⟩⟩,⟨⟨⟨Z160,Z3849,Z160,Z160⟩,⟨Z1148,Z5781,Z1148,Z1148⟩,⟨Z1988,Z6854,Z1988,Z1988⟩,⟨(R u49 Z2895 49),Z7525,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z333,Z4937,Z333,Z333⟩,⟨(R u32 Z1420 32),(R Z6042 u77 77),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2162 u10 10),Z6999,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3127 u53 53),(R Z7773 u122 122),(R Z3127 u53 53),(R Z3127 u53 53)⟩⟩,⟨⟨(R u9 Z625 9),Z5303,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1628 32),(R Z6323 u77 77),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2327,(R Z7142 u122 122),Z2327,Z2327⟩,Z3394⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5484,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1828,(R Z6704 u122 122),Z1828,Z1828⟩,⟨(R u112 Z2487 112),(R Z7381 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3641⟩⟩,⟨⟨⟨Z187,Z3873,Z187,Z187⟩,⟨(R u32 Z1210 32),Z5816,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2021,(R Z6885 u75 75),Z2021,Z2021⟩,⟨(R Z2968 u50 50),Z7550,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z377,Z5073,Z377,Z377⟩,⟨Z1466,Z6113,Z1466,Z1466⟩,⟨Z2209,(R Z7034 u122 122),Z2209,Z2209⟩,⟨(R u54 Z3167 54),(R Z7815 u122 122),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R Z721 u77 77),Z5353,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1654 96),Z6372,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2360 48),Z7172,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3458⟩,⟨⟨Z1010,Z5586,Z1010,Z1010⟩,⟨Z1854,Z6739,Z1854,Z1854⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7410 u77 77),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4732,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1247 96),Z5865,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2061 112),(R (R Z6929 u75 75) u122 122),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3032,Z7603,Z3032,Z3032⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5167,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u32 Z1532 32),(R Z6238 u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2243 48),(R Z7072 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3260⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5403,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1749,Z6533,Z1749,Z1749⟩,⟨(R u48 Z2405 48),(R Z7314 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3509⟩,⟨⟨Z1031,Z5702,Z1031,Z1031⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6779 u77 77),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R Z2678 u115 115),(R Z7453 u77 77),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3813,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u54 (R u21 Z1105 21) 54),Z5753,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z1957,Z6816,Z1957,Z1957⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z7488 u77 77),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z298,Z4848,Z298,Z298⟩,⟨Z1378,Z5976,Z1378,Z1378⟩,⟨(R Z2104 u33 33),Z6957,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z3104 u122 122),Z7748,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z565,Z5262,Z565,Z565⟩,⟨(R u32 Z1581 32),(R Z6298 u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2300,Z7101,Z2300,Z2300⟩,Z3352⟩,⟨⟨Z924,Z5456,Z924,Z924⟩,⟨Z1798,Z6608,Z1798,Z1798⟩,⟨(R u112 Z2474 112),(R Z7363 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3614⟩⟩,⟨⟨⟨Z172,Z3855,Z172,Z172⟩,⟨(R u21 Z1160 21),Z5786,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u119 Z2006 119),(R Z6860 u122 122),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u49 Z2907 49),Z7532,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z342,Z4962,Z342,Z342⟩,⟨(R u32 Z1431 32),Z6052,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2169 74),(R Z7006 u122 122),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3146,Z7781,Z3146,Z3146⟩⟩,⟨⟨Z634,Z5308,Z634,Z634⟩,⟨(R u32 Z1642 32),(R (R Z6338 u77 77) u122 122),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2335,Z7146,Z2335,Z2335⟩,Z3401⟩,⟨⟨Z979,Z5497,Z979,Z979⟩,⟨Z1837,Z6712,Z1837,Z1837⟩,⟨(R u113 Z2516 113),(R Z7387 u75 75),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3647⟩⟩,⟨⟨⟨Z191,Z3878,Z191,Z191⟩,⟨(R u32 Z1218 32),Z5837,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2030,Z6892,Z2030,Z2030⟩,⟨Z3000,(R Z7564 u122 122),Z3000,Z3000⟩⟩,⟨⟨Z382,Z5110,Z382,Z382⟩,⟨(R u21 Z1481 21),Z6120,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2218,(R Z7054 u75 75),Z2218,Z2218⟩,⟨(R (R Z3206 u118 118) u122 122),Z7821,(R (R Z3206 u118 118) u122 122),(R (R Z3206 u118 118) u122 122)⟩⟩,⟨⟨Z738,Z5363,Z738,Z738⟩,⟨(R u96 Z1658 96),(R Z6390 u122 122),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2375 112),(R (R Z7298 u75 75) u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3467⟩,⟨⟨Z1017,Z5643,Z1017,Z1017⟩,⟨Z1859,(R Z6745 u122 122),Z1859,Z1859⟩,⟨Z2666,(R Z7416 u77 77),Z2666,Z2666⟩,Z3703⟩⟩,⟨⟨⟨Z277,Z4753,Z277,Z277⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5869,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2070 112),(R Z6933 u77 77),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3047 u115 115) u121 121),Z7612,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R u74 Z498 74),Z5185,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1546 96),(R Z6243 u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2254 48),(R Z7076 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5409,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1755,Z6544,Z1755,Z1755⟩,⟨(R u48 Z2411 48),(R Z7322 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3517⟩,⟨⟨Z1037,Z5707,Z1037,Z1037⟩,⟨Z1912,(R Z6786 u77 77),Z1912,Z1912⟩,⟨(R u113 Z2724 113),(R Z7459 u77 77),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33645 ok33645)
