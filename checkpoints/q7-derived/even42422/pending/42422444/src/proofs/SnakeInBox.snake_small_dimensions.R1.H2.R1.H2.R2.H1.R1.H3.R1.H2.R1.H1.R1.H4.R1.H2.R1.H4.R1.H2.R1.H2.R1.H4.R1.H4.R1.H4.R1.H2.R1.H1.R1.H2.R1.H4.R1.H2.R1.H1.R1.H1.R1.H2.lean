import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s27349 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 7527046286976412385308) (lf 1171593) (lf 1171593)) (node (lf 95119232770189) (lf 115457378844754) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 7231889371298733047830) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17114456239)) (node (node (lf 9346855575561) (lf 7527055302971760164908) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 97865662087176) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530437) (lf 882796797436133412) (lf 119311307530437) (lf 119311307530437)) (lf 9372081034555501002938)) (node (node (lf 119309428007061) (lf 765686712101060616) (lf 119309428007061) (lf 119309428007061)) (node (lf 103916399583387) (lf 9002776796880513089548) (lf 103916399583387) (lf 103916399583387)) (node (lf 67626072694811) (lf 945849387484594218) (lf 67626072694811) (lf 67626072694811)) (lf 3506473)) (node (node (lf 270361) (lf 738678859909857306) (lf 270361) (lf 270361)) (node (lf 2105535) (lf 6051207677487115059220) (lf 2105535) (lf 2105535)) (lf 14966972575) (lf 6862891436130552741904))) (node (node (node (lf 10268844169) (lf 9371783744745506291740) (lf 10268844169) (lf 10268844169)) (node (lf 11879702699) (lf 78074452492296) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 909809595349286934) (lf 14027448523) (lf 14027448523)) (lf 1126034063570387122)) (node (node (lf 7674638256168252850312) (lf 8043618180232095678508) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9002857884217955877012) (lf 9224470989938833129480) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406084) (lf 111061680865316) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1153060609606779068)) (node (node (lf 120409073901723) (lf 1157515273583230988) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227823600260169882) (lf 115458116829196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 120410684874907) (lf 7748542335944778924082) (lf 120410684874907) (lf 120410684874907)) (lf 3457353)) (node (node (lf 125356406538405) (lf 909817295487451172) (lf 125356406538405) (lf 125356406538405)) (node (lf 5637767237) (lf 765703206050545684) (lf 5637767237) (lf 5637767237)) (lf 1810593) (lf 7600833256674315042832))) (node (node (node (lf 41783321034765) (lf 7527046288075924013086) (lf 41783321034765) (lf 41783321034765)) (node (lf 3288702993) (lf 6051225685288554807304) (lf 3288702993) (lf 3288702993)) (node (lf 14027448521) (lf 882796796765044762) (lf 14027448521) (lf 14027448521)) (lf 139104664461525)) (node (node (lf 954862087519273109) (lf 9298276000423524368428) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8120639543) (lf 9002677717688710758412) (lf 8120639543) (lf 8120639543)) (node (lf 122060287959190) (lf 97867675828274) (lf 122060287959190) (lf 122060287959190)) (lf 2105593)) (node (node (lf 86322065875085) (lf 91270270795790) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980091061) (lf 738668411462385678) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 909834884116725828) (lf 6241755165) (lf 6241755165)) (lf 3514795)) (node (node (lf 12416524455) (lf 882798996258062378) (lf 12416524455) (lf 12416524455)) (node (lf 12101460473106039078920) (lf 7748434233061047418900) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 16712081637) (lf 6862900447727854010392))) (node (node (node (lf 43433863667727) (lf 9297996769550045495326) (lf 43433863667727) (lf 43433863667727)) (node (lf 3892756531) (lf 801732002264268808) (lf 3892756531) (lf 3892756531)) (node (lf 119861130461395) (lf 9224173762259030786074) (lf 119861130461395) (lf 119861130461395)) (lf 1153058410180837560)) (node (node (lf 118209782210711) (lf 8855419042361449857082) (lf 118209782210711) (lf 118209782210711)) (node (lf 33539064487963) (lf 7453223273088327909388) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384921) (lf 7748434245155675324458) (lf 14564384921) (lf 14564384921)) (lf 3490073)) (node (node (lf 86441664369572614550798358) (lf 91270270844948) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325179) (lf 9224173755661961019406) (lf 17114325179) (lf 17114325179)) (node (lf 6376087583) (lf 1098989367538319434) (lf 6376087583) (lf 6376087583)) (lf 3506557)) (node (node (lf 128655344107691) (lf 909834887673495620) (lf 128655344107691) (lf 128655344107691)) (node (lf 129207314784459) (lf 9932996628) (lf 129207314784459) (lf 129207314784459)) (lf 16846250155) (lf 6641539521041959993372)))) (node (node (node (node (lf 1368207) (lf 6862972507520915324956) (lf 1368207) (lf 1368207)) (node (lf 6936768500368374268044) (lf 2105452) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 9002776802378071228438) (lf 112713566560397) (lf 112713566560397)) (lf 139654084542638)) (node (node (lf 82209907356971112272592904) (lf 7379508371979579588652) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 103915996995733) (lf 7748542312855034740744) (lf 103915996995733) (lf 103915996995733)) (node (lf 134705007206611) (lf 7453250307880231714852) (lf 134705007206611) (lf 134705007206611)) (lf 2072701)) (node (node (lf 7969822190145161576584) (lf 909815644542287880) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015911276699) (lf 801717706734059532) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357895706) (lf 1098971775352274986) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3522863)) (node (node (lf 1319065) (lf 882794047985975322) (lf 1319065) (lf 1319065)) (node (lf 2105533) (lf 82473304375316) (lf 2105533) (lf 2105533)) (lf 778321) (lf 7895909104260166680592))) (node (node (node (lf 13490135177) (lf 8043699236229295472668) (lf 13490135177) (lf 13490135177)) (node (lf 11745452199) (lf 6272559592575707807752) (lf 11745452199) (lf 11745452199)) (node (lf 999913480378728590) (lf 1098960780235997206) (lf 999913480378728590) (lf 999913480378728590)) (lf 66528305913909)) (node (node (lf 46731190542357) (lf 8043681230626878980140) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307680279) (lf 639588120148426764) (lf 34638307680279) (lf 34638307680279)) (node (lf 1761367) (lf 11006738468) (lf 1761367) (lf 1761367)) (lf 1720445434923302974)) (node (node (lf 119859250954395) (lf 882794047046451212) (lf 119859250954395) (lf 119859250954395)) (node (lf 4094124061) (lf 134149814779916) (lf 4094124061) (lf 4094124061)) (node (lf 8191345281055680184474) (lf 9224281861844227407922) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3391829)) (node (node (lf 12282306727) (lf 17248321572) (lf 12282306727) (lf 12282306727)) (node (lf 116561924391109) (lf 91269398102036) (lf 116561924391109) (lf 116561924391109)) (lf 1712289) (lf 9150359758868735950864))) (node (node (node (lf 112710479126669) (lf 7527055295275178770462) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702701) (lf 7748326140072920563720) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 11141333018) (lf 16174948557) (lf 16174948557)) (lf 9298276040563618513108)) (node (node (lf 47832447049751) (lf 7822257255745224917044) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639529) (lf 6567716507153875517452) (lf 8120639529) (lf 8120639529)) (node (lf 5973401673) (lf 945866983562952778) (lf 5973401673) (lf 5973401673)) (lf 3514795)) (node (node (lf 103914386137229) (lf 801718807654973454) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228341815) (lf 7231889366900686536718) (lf 4228341815) (lf 4228341815)) (node (lf 16980353243) (lf 9002956971651933814852) (lf 16980353243) (lf 16980353243)) (lf 3482023)) (node (node (lf 12416524453) (lf 93469293772842) (lf 12416524453) (lf 12416524453)) (node (lf 119310502109321) (lf 9224173758960495902740) (lf 119310502109321) (lf 119310502109321)) (lf 16712081577) (lf 6641602569237720039448))) (node (node (node (lf 42884040736783) (lf 7600977379558972555294) (lf 42884040736783) (lf 42884040736783)) (node (lf 102266796671155) (lf 7231889363602151653384) (lf 102266796671155) (lf 102266796671155)) (node (lf 1744981) (lf 111061009776666) (lf 1744981) (lf 1744981)) (lf 68727731871803)) (node (node (lf 13745439023113) (lf 88520082333708) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576115739) (lf 9224110704167666089996) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885001) (lf 9224173771055123808298) (lf 16711885001) (lf 16711885001)) (lf 3440925)) (node (node (lf 105014032031895) (lf 801729254290505748) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819226783) (lf 9224254820455253835790) (lf 12819226783) (lf 12819226783)) (node (lf 8523604047) (lf 9224471026222716846154) (lf 8523604047) (lf 8523604047)) (lf 3408255)) (node (node (lf 26941055131661) (lf 13154656324) (lf 26941055131661) (lf 26941055131661)) (node (lf 128656686547147) (lf 137448886583316) (lf 128656686547147) (lf 128656686547147)) (lf 68726792233005) (lf 7600770212876601507868)))) (node (node (node (node (lf 22541666230281) (lf 6862999529118679597084) (lf 22541666230281) (lf 22541666230281)) (node (lf 846771849111306380) (lf 6567671468958578475016) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990906280989769924) (lf 7453286328980669349910) (lf 990906280989769924) (lf 990906280989769924)) (lf 1974481)) (node (node (lf 97316511015053) (lf 7896017206044386557996) (lf 97316511015053) (lf 97316511015053)) (node (lf 101716973625493) (lf 945830695786921992) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319253) (lf 93469494558756) (lf 134704470319253) (lf 134704470319253)) (lf 68727329366077)) (node (node (lf 50029859676187) (lf 10805641224) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001260109995) (lf 9002893890470824935436) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733373595) (lf 9224471008630530801706) (lf 121510733373595) (lf 121510733373595)) (lf 3375425)) (node (node (lf 2953117733) (lf 88521021685786) (lf 2953117733) (lf 2953117733)) (node (lf 1450145) (lf 9002704743684521541652) (lf 1450145) (lf 1450145)) (lf 106390194915959185433296928) (lf 7526983229984559317008))) (node (node (node (lf 110512261243017) (lf 9150566931048665137180) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819226791) (lf 81372987424776) (lf 12819226791) (lf 12819226791)) (node (lf 7583965263) (lf 6272631660065350516762) (lf 7583965263) (lf 7583965263)) (lf 68177573347380)) (node (node (lf 46182978224149) (lf 7600977387255553949740) (lf 46182978224149) (lf 46182978224149)) (node (lf 105015642841255) (lf 6051198665889813790732) (lf 105015642841255) (lf 105015642841255)) (node (lf 5839151127) (lf 137449960325156) (lf 5839151127) (lf 5839151127)) (lf 17114587327)) (node (node (lf 33537051025429) (lf 1157540562351046668) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094009373) (lf 666610817424326670) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956382669815962) (lf 9224317890641246437426) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3359067)) (node (node (lf 26940786647049) (lf 97867676262450) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839118409) (lf 7231889370199221420052) (lf 5839118409) (lf 5839118409)) (lf 1990891) (lf 7527172381168909221904))) (node (node (node (lf 112160656195725) (lf 8043600158137004769310) (lf 112160656195725) (lf 112160656195725)) (node (lf 11879686289) (lf 6567779555349635563528) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 765696606296424474) (lf 16174948497) (lf 16174948497)) (lf 9298276040562678857908)) (node (node (lf 47282624118807) (lf 9298276004821570879540) (lf 47282624118807) (lf 47282624118807)) (node (lf 12416639129) (lf 747682209934295052) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 14094221394) (lf 8120901717) (lf 8120901717)) (lf 3440913)) (node (node (lf 8117414157133615890572) (lf 88520216379406) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228309023) (lf 9002776797980024717326) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 13154222148) (lf 14832803997) (lf 14832803997)) (lf 3408249)) (node (node (lf 32438747504683) (lf 17248370730) (lf 32438747504683) (lf 32438747504683)) (node (lf 972891882211803272) (lf 7748542319452104507412) (lf 972891882211803272) (lf 972891882211803272)) (lf 136355549839528) (lf 8043618169236979400728))) (node (node (node (lf 96217938927759) (lf 8043744273325080887326) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482805) (lf 9002776794681489833992) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 9224317877447106904090) (lf 64327403610181) (lf 64327403610181)) (lf 69277487677498)) (node (node (lf 84628054252200188107210760) (lf 725157614459142152) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 32439015923739) (lf 945847190608822284) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 9002893906963499352106) (lf 1794139) (lf 1794139)) (lf 3359007)) (node (node (lf 7010483411371519295630) (lf 88520619032596) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 466993) (lf 115458251046926) (lf 466993) (lf 466993)) (node (lf 14967070935) (lf 1126015363751706706) (lf 14967070935) (lf 14967070935)) (lf 3539327)) (node (node (lf 59926403964941) (lf 111061479817290) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388921925) (lf 84672461881366) (lf 44535388921925) (lf 44535388921925)) (lf 68177036410924) (lf 9150296715071022415900)))) (node (node (node (node (lf 21991843299337) (lf 8043618171436002656284) (lf 21991843299337) (lf 21991843299337)) (node (lf 34637770743823) (lf 6567680476157833232392) (lf 34637770743823) (lf 34637770743823)) (node (lf 990904631520952460) (lf 97866601611286) (lf 990904631520952460) (lf 990904631520952460)) (lf 16443662515)) (node (node (lf 114910844559501) (lf 9297969755648862617644) (lf 114910844559501) (lf 114910844559501)) (node (lf 134702322458773) (lf 1098953083654602760) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206597) (lf 107763145932836) (lf 134705007206597) (lf 134705007206597)) (lf 139105067049149)) (node (node (lf 49480036745243) (lf 666609719321985036) (lf 49480036745243) (lf 49480036745243)) (node (lf 9224227824150620029098) (lf 9002920912068589207564) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003676356811) (lf 882803390747803698) (lf 138003676356811) (lf 138003676356811)) (lf 3506497)) (node (node (lf 125906229502117) (lf 91270472278052) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 7748371182666264117268) (lf 46734412161093) (lf 46734412161093)) (lf 2105567) (lf 6420241635954756255760))) (node (node (node (lf 42333143965709) (lf 8043537107742221467678) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719401) (lf 7231799291609604079624) (lf 3288719401) (lf 3288719401)) (node (lf 7583965257) (lf 90170288537626) (lf 7583965257) (lf 7583965257)) (lf 139104664576181)) (node (node (lf 98966516727957) (lf 9298113870836938735660) (lf 98966516727957) (lf 98966516727957)) (node (lf 855785096552431766) (lf 7231790286609372577804) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122060287959250) (lf 93469629317162) (lf 122060287959250) (lf 122060287959250)) (lf 1056889)) (node (node (lf 85835946946058649289785356) (lf 1125988426924900364) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685107357) (lf 82472901722126) (lf 12685107357) (lf 12685107357)) (node (lf 8389369947) (lf 134152364916786) (lf 8389369947) (lf 8389369947)) (lf 3408225)) (node (node (lf 97318121824421) (lf 1360033) (lf 97318121824421) (lf 97318121824421)) (node (lf 5772001352) (lf 9002776801278559600660) (lf 5772001352) (lf 5772001352)) (lf 1876133) (lf 6346382606463792283672))) (node (node (node (lf 1171471) (lf 7822257243650597011486) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 9002749773083725561864) (lf 1466419) (lf 1466419)) (node (lf 6040485971) (lf 7748434236359582302234) (lf 6040485971) (lf 6040485971)) (lf 13872528070710125068344)) (node (node (lf 12282175639) (lf 8043699252721969889338) (lf 12282175639) (lf 12282175639)) (node (lf 16711622837) (lf 84671790792716) (lf 16711622837) (lf 16711622837)) (node (lf 8120901657) (lf 16375922804) (lf 8120901657) (lf 8120901657)) (lf 3375385)) (node (node (lf 52228882915351) (lf 1125988427059118094) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341855) (lf 7748434229762512535566) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 137452107808836) (lf 1826911) (lf 1826911)) (lf 3539321)) (node (node (lf 102816082665643) (lf 909824992068845618) (lf 102816082665643) (lf 102816082665643)) (node (lf 5235114059) (lf 945837292856688660) (lf 5235114059) (lf 5235114059)) (lf 2056427) (lf 8043744270026546003992))) (node (node (node (lf 13892837519) (lf 9371927861033094037534) (lf 13892837519) (lf 13892837519)) (node (lf 64324987412517) (lf 7453286321284087955464) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 134150754304026) (lf 64327135043605) (lf 64327135043605)) (lf 139105067163867)) (node (node (lf 119307280507029) (lf 738678858701897736) (lf 119307280507029) (lf 119307280507029)) (node (lf 94905178124558541550665770) (lf 7231889365801174908940) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 67626341195859) (lf 909820590465564714) (lf 67626341195859) (lf 67626341195859)) (lf 3490079)) (node (node (lf 8191210140627843072142) (lf 882794047717539862) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564861) (lf 1125977980356362254) (lf 1564861) (lf 1564861)) (node (lf 14967038159) (lf 16375513196) (lf 14967038159) (lf 14967038159)) (lf 7600743184681767469072)) (node (node (lf 59927477723149) (lf 13556596769) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928820162629) (lf 9002749780780306956310) (lf 59928820162629) (lf 59928820162629)) (lf 17114734799) (lf 8043537106642709839900))))) (node (node (node (node (node (lf 1237129) (lf 7600833263271384809500) (lf 1237129) (lf 1237129)) (node (lf 103915460059277) (lf 1098993768604794962) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082885) (lf 7453250300183650320406) (lf 114912724082885) (lf 114912724082885)) (lf 139654084772046)) (node (node (lf 26939175854093) (lf 7600842279266732589100) (lf 26939175854093) (lf 26939175854093)) (node (lf 101716973740197) (lf 9224173752363426136072) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771155) (lf 91270471843876) (lf 134704738771155) (lf 134704738771155)) (lf 9372081034554964132026)) (node (node (lf 6789122479188201341064) (lf 801715503818350600) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001394393259) (lf 93467883945996) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626072629275) (lf 9002956957358282653738) (lf 67626072629275) (lf 67626072629275)) (lf 3522857)) (node (node (lf 270353) (lf 91270270894106) (lf 270353) (lf 270353)) (node (lf 1548473) (lf 6567716511551922028564) (lf 1548473) (lf 1548473)) (lf 17114587295) (lf 7379400270195359711248))) (node (node (node (lf 11342585993) (lf 7527172387765978988572) (lf 11342585993) (lf 11342585993)) (node (lf 11879702695) (lf 9224011622776840503304) (lf 11879702695) (lf 11879702695)) (node (lf 114912858300559) (lf 9002920917566147346454) (lf 114912858300559) (lf 114912858300559)) (lf 2007157)) (node (node (lf 7674638256168252833928) (lf 8855274919476792344620) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9002857885867424645268) (lf 137448081276936) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8117540287063797563540) (lf 9224281854147646013476) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1153060609204125884)) (node (node (lf 102265185861787) (lf 91270270779404) (lf 102265185861787) (lf 102265185861787)) (node (lf 1548349) (lf 1098955282677858316) (lf 1548349) (lf 1548349)) (node (lf 138003407855771) (lf 909824988512075826) (lf 138003407855771) (lf 138003407855771)) (lf 3490121)) (node (node (lf 125356406571173) (lf 945846092506480676) (lf 125356406571173) (lf 125356406571173)) (node (lf 117111747322053) (lf 801732003069575188) (lf 117111747322053) (lf 117111747322053)) (lf 1777873) (lf 7895981161854204739600))) (node (node (node (lf 41784394776589) (lf 7600833264370896437278) (lf 41784394776589) (lf 41784394776589)) (node (lf 3288670225) (lf 747682209665859592) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 909818394529316890) (lf 16174948559) (lf 16174948559)) (lf 139104664461493)) (node (node (lf 1237015) (lf 8043618181331607306286) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 9224038646573628030988) (lf 3825639465) (lf 3825639465)) (node (lf 122060220809366) (lf 11946737714) (lf 122060220809366) (lf 122060220809366)) (lf 2105585)) (node (node (lf 103914386186389) (lf 765700456868823054) (lf 103914386186389) (lf 103914386186389)) (node (lf 12684992669) (lf 90169483231246) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 9002920942854914785348) (lf 8389369885) (lf 8389369885)) (lf 3539297)) (node (node (lf 97318121808009) (lf 909820594022334506) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027399365) (lf 801722104780570644) (lf 14027399365) (lf 14027399365)) (lf 16175112361) (lf 7600770210677578252312))) (node (node (node (lf 25290780835855) (lf 9371783745845017919518) (lf 25290780835855) (lf 25290780835855)) (node (lf 102816619602099) (lf 91268592795656) (lf 102816619602099) (lf 102816619602099)) (node (lf 133055269994707) (lf 107762474844186) (lf 133055269994707) (lf 133055269994707)) (lf 2056315)) (node (node (lf 14429905047) (lf 9150566947541339553850) (lf 14429905047) (lf 14429905047)) (node (lf 33539064422427) (lf 7748371178268217606156) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564368585) (lf 801734199408476202) (lf 14564368585) (lf 14564368585)) (lf 3522841)) (node (node (lf 86441664369572614550798350) (lf 141298385453076) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819292335) (lf 882783599538503694) (lf 12819292335) (lf 12819292335)) (node (lf 6376054863) (lf 13556875338) (lf 6376054863) (lf 6376054863)) (lf 3539325)) (node (node (lf 128655344124075) (lf 945863684692525124) (lf 128655344124075) (lf 128655344124075)) (node (lf 129207314800843) (lf 1125981278891245588) (lf 129207314800843) (lf 129207314800843)) (lf 15772246187) (lf 6862900449926877265948)))) (node (node (node (node (lf 1368215) (lf 7527055294175667142684) (lf 1368215) (lf 1368215)) (node (lf 846773498580123812) (lf 137449758998636) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121509793849485) (lf 93468555034646) (lf 121509793849485) (lf 121509793849485)) (lf 139653681889454)) (node (node (lf 82209907429036952849072140) (lf 7527082324569524437036) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 99517816152213) (lf 909801898767892488) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330785941) (lf 7748398213060121411620) (lf 121510330785941) (lf 121510330785941)) (lf 68727732084845)) (node (node (lf 7969822190145161560200) (lf 909801900177178632) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015911211163) (lf 9002812825677532119052) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733439179) (lf 11409391658) (lf 121510733439179) (lf 121510733439179)) (lf 3359031)) (node (node (lf 1319057) (lf 909815645750247450) (lf 1319057) (lf 1319057)) (node (lf 1515697) (lf 9224047658170929299476) (lf 1515697) (lf 1515697)) (lf 1056863) (lf 8043483056850111528976))) (node (node (node (lf 92919001391241) (lf 8043708243428550230044) (lf 92919001391241) (lf 92919001391241)) (node (lf 105015105904783) (lf 6567707497755597504520) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712209) (lf 10067214358) (lf 1712209) (lf 1712209)) (lf 68727329169461)) (node (node (lf 46732801155093) (lf 8855337969871575646252) (lf 46732801155093) (lf 46732801155093)) (node (lf 1396149973103861782) (lf 78074720927756) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 5973401683) (lf 1125990074984267812) (lf 5973401683) (lf 5973401683)) (lf 17114816735)) (node (node (lf 119859250970779) (lf 882782501436162060) (lf 119859250970779) (lf 119859250970779)) (node (lf 8389107771) (lf 9224470992137856385036) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029675162) (lf 945853785531105330) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3424597)) (node (node (lf 12282355879) (lf 1125990077601628196) (lf 12282355879) (lf 12282355879)) (node (lf 125358017413317) (lf 1098969578476568596) (lf 125358017413317) (lf 125358017413317)) (lf 9445732885817342951584) (lf 9297933711458680799248))) (node (node (node (lf 112711552868493) (lf 8043564129339985739806) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702697) (lf 693629116653715464) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 1125991176643493914) (lf 14027432081) (lf 14027432081)) (lf 9298276040563618382004)) (node (node (lf 29688827412503) (lf 8043618184630142189620) (lf 29688827412503) (lf 29688827412503)) (node (lf 8120639513) (lf 9002686724887965515788) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 13557350474) (lf 8120901719) (lf 8120901719)) (lf 3547567)) (node (node (lf 8117288054694580748428) (lf 882794047180668942) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4228341807) (lf 7453250295785603809294) (lf 4228341807) (lf 4228341807)) (node (lf 14832853149) (lf 115461874925636) (lf 14832853149) (lf 14832853149)) (lf 3506545)) (node (node (lf 11342749833) (lf 1098971778372239402) (lf 11342749833) (lf 11342749833)) (node (lf 13490495625) (lf 882786898073387028) (lf 13490495625) (lf 13490495625)) (lf 16174882985) (lf 6862963498122637312024))) (node (node (node (lf 10671497359) (lf 8043699237328807100446) (lf 10671497359) (lf 10671497359)) (node (lf 133053122248883) (lf 7453250292487068925960) (lf 133053122248883) (lf 133053122248883)) (node (lf 64327135158341) (lf 945840591391571994) (lf 64327135158341) (lf 64327135158341)) (lf 69827243499579)) (node (node (lf 31337759301653) (lf 88520216551438) (lf 31337759301653) (lf 31337759301653)) (node (lf 67624193450035) (lf 765703205513674764) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564270233) (lf 7453367404769078444074) (lf 14564270233) (lf 14564270233)) (lf 3473693)) (node (node (lf 122606218076311) (lf 882794047583322132) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325167) (lf 909805197302775822) (lf 17114325167) (lf 17114325167)) (node (lf 6375989279) (lf 137452510462026) (lf 6375989279) (lf 6375989279)) (lf 3441023)) (node (node (lf 33538124898341) (lf 1126007669787672644) (lf 33538124898341) (lf 33538124898341)) (node (lf 128657491853515) (lf 6051225692985136201750) (lf 128657491853515) (lf 128657491853515)) (lf 68177238007884) (lf 7822131141761518780444)))) (node (node (node (node (lf 40133852274697) (lf 6863008536317934354460) (lf 40133852274697) (lf 40133852274697)) (node (lf 846773498580074636) (lf 630578721870413832) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8117504253868195217548) (lf 7748434234160559046678) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1974449)) (node (node (lf 114908697059469) (lf 8043591158634331406380) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702591025317) (lf 9002956938666584981512) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 9224137738959569895460) (lf 134704738771141) (lf 134704738771141)) (lf 114852675792889672658288700)) (node (node (lf 50031738724379) (lf 1125988426656464904) (lf 50031738724379) (lf 50031738724379)) (node (lf 138001260109979) (lf 107761535320076) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139035) (lf 137450362978346) (lf 138003542139035) (lf 138003542139035)) (lf 3408193)) (node (node (lf 3489988645) (lf 1098966830100152346) (lf 3489988645) (lf 3489988645)) (node (lf 2105521) (lf 84672327663636) (lf 2105521) (lf 2105521)) (lf 1827037) (lf 7600770206279531741200))) (node (node (node (lf 900812294652559497) (lf 9298140883638609985564) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12819226767) (lf 5682272789415183171592) (lf 12819226767) (lf 12819226767)) (node (lf 5436465169) (lf 6567779565245240213530) (lf 5436465169) (lf 5436465169)) (lf 136905641320661)) (node (node (lf 46182978256917) (lf 8043708252224643252268) (lf 46182978256917) (lf 46182978256917)) (node (lf 105015642841239) (lf 747678911399362572) (lf 105015642841239) (lf 105015642841239)) (node (lf 12617996333166656897046) (lf 801734203300790314) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 1153061709118423230)) (node (node (lf 51129237069845) (lf 88520082161676) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107741) (lf 9002677718788222386190) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 1098976173398786098) (lf 1810525) (lf 1810525)) (lf 3391835)) (node (node (lf 31338833158153) (lf 107763280912452) (lf 31338833158153) (lf 31338833158153)) (node (lf 647241) (lf 7453250299084138692628) (lf 647241) (lf 647241)) (lf 16242262244) (lf 7600977371862391160848))) (node (node (node (lf 112161729937549) (lf 7379535385880762466334) (lf 112161729937549) (lf 112161729937549)) (node (lf 16174686381) (lf 7453223270889304653832) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 9002776804577094483994) (lf 1728595) (lf 1728595)) (lf 2039929)) (node (node (lf 10671562903) (lf 8043618185729653817398) (lf 10671562903) (lf 10671562903)) (node (lf 16711622839) (lf 6272586616372495335436) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 1126015366704611410) (lf 5973385241) (lf 5973385241)) (lf 3457297)) (node (node (lf 1302559) (lf 1098966829294845966) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 93468018163726) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 1126007667170312260) (lf 16980353229) (lf 16980353229)) (lf 3424633)) (node (node (lf 3087368235) (lf 1125993376136511530) (lf 3087368235) (lf 3087368235)) (node (lf 1663051) (lf 909808495837659156) (lf 1663051) (lf 1663051)) (lf 131956697792680) (lf 8043699234030272217112))) (node (node (node (lf 113810124972175) (lf 8855419026968287068190) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339638579237) (lf 93467615510536) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972254741) (lf 1098962979259252762) (lf 48933972254741) (lf 48933972254741)) (lf 140204713140467)) (node (node (lf 84628054252200188107194376) (lf 725160912994074632) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67623924949035) (lf 91268861231116) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398278171) (lf 107763548586026) (lf 51133398278171) (lf 51133398278171)) (lf 3408159)) (node (node (lf 8191075032088930599054) (lf 1098966829697499156) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1056825) (lf 9224317870850037137422) (lf 1056825) (lf 1056825)) (node (lf 14967070927) (lf 134154512400466) (lf 14967070927) (lf 14967070927)) (lf 5756068777307456864272)) (node (node (lf 26941055082509) (lf 1098989367538040865) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551710789) (lf 747687708163604502) (lf 59928551710789) (lf 59928551710789)) (lf 17114734827) (lf 9297870667660967264284)))) (node (node (node (node (lf 39584029343753) (lf 8855274910680699322396) (lf 39584029343753) (lf 39584029343753)) (node (lf 1360121175547961358) (lf 7748272096877392019464) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 990906280989720716) (lf 9224173760060007530518) (lf 990906280989720716) (lf 990906280989720716)) (lf 16846315731)) (node (node (lf 6493974569610265067656) (lf 9371756731943835041836) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 9002857885867424759972) (lf 9127690248) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330671253) (lf 7748542328248197529636) (lf 121510330671253) (lf 121510330671253)) (lf 139104664395965)) (node (node (lf 49481915793435) (lf 725162012774154252) (lf 49481915793435) (lf 49481915793435)) (node (lf 9224227824150620029082) (lf 111060070252556) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245001371) (lf 9002893911361545863218) (lf 122610245001371) (lf 122610245001371)) (lf 3522881)) (node (node (lf 98967590600869) (lf 765702107411333156) (lf 98967590600869) (lf 98967590600869)) (node (lf 46184589230149) (lf 738671709997269012) (lf 46184589230149) (lf 46184589230149)) (lf 1826977) (lf 6641602564839673528336))) (node (node (node (lf 42334217707533) (lf 6420241643651337650206) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719377) (lf 675614718144200712) (lf 3288719377) (lf 3288719377)) (node (lf 5436416017) (lf 9224110711864247484442) (lf 5436416017) (lf 5436416017)) (lf 139104933028053)) (node (node (lf 116558702772373) (lf 9298122878036193493036) (lf 116558702772373) (lf 116558702772373)) (node (lf 3825655861) (lf 7453151215494289850380) (lf 3825655861) (lf 3825655861)) (node (lf 999917878962176150) (lf 11409866794) (lf 999917878962176150) (lf 999917878962176150)) (lf 1056881)) (node (node (lf 85837127663781805736280084) (lf 725160913396727822) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091067) (lf 6567734522651896659982) (lf 16980091067) (lf 16980091067)) (node (lf 6241869853) (lf 9224471013028577312818) (lf 6241869853) (lf 6241869853)) (lf 3440993)) (node (node (lf 101716168335525) (lf 2105510) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 93468420816916) (lf 1646665) (lf 1646665)) (lf 16443547845) (lf 6862891440528599253016))) (node (node (node (lf 25840603766799) (lf 8043618172535514284062) (lf 25840603766799) (lf 25840603766799)) (node (lf 32439284441139) (lf 90169080578056) (lf 32439284441139) (lf 32439284441139)) (node (lf 6040502355) (lf 801725403315453978) (lf 6040502355) (lf 6040502355)) (lf 16712114393)) (node (node (lf 14429659287) (lf 8043708259921224646714) (lf 14429659287) (lf 14429659287)) (node (lf 12416524441) (lf 9224065668171392303116) (lf 12416524441) (lf 12416524441)) (node (lf 14564384981) (lf 16778575994) (lf 14564384981) (lf 14564384981)) (lf 3408153)) (node (node (lf 34636696870927) (lf 725164212334313492) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325111) (lf 801718806245687310) (lf 12819325111) (lf 12819325111)) (node (lf 6376087639) (lf 945866979670638666) (lf 6376087639) (lf 6376087639)) (lf 3391869)) (node (node (lf 129205167038635) (lf 945853783786012705) (lf 129205167038635) (lf 129205167038635)) (node (lf 6040420427) (lf 9002956945263654748180) (lf 6040420427) (lf 6040420427)) (lf 1925323) (lf 6198817663272125448220))) (node (node (node (lf 113811198828687) (lf 6641602578033813061672) (lf 113811198828687) (lf 113811198828687)) (node (lf 64324987412501) (lf 7748434226463977652232) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762089264516544363790356) (lf 137449289236506) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 140204578857147)) (node (node (lf 101715094462601) (lf 91268592181256) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916399648939) (lf 7453250294686092181516) (lf 103916399648939) (lf 103916399648939)) (node (lf 67626341195851) (lf 9002920928561263624234) (lf 67626341195851) (lf 67626341195851)) (lf 3522847)) (node (node (lf 1318945) (lf 945844442500841494) (lf 1318945) (lf 1318945)) (node (lf 1564857) (lf 134149948997646) (lf 1564857) (lf 1564857)) (node (lf 17114587351) (lf 1126034055449444460) (lf 17114587351) (lf 17114587351)) (lf 7895891089861657165840)) (node (node (lf 97318390292645) (lf 13557309514) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162573) (lf 90170020102166) (lf 59928820162573) (lf 59928820162573)) (lf 17114734767) (lf 6641602571436743295004))))) (node (node (node (node (node (lf 1368201) (lf 7822194192156302082076) (lf 1368201) (lf 1368201)) (node (lf 97318390243469) (lf 14094180434) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 7748398205363540017174) (lf 114912724082829) (lf 114912724082829)) (lf 139654084772014)) (node (node (lf 26939175837705) (lf 6715425585324827770924) (lf 26939175837705) (lf 26939175837705)) (node (lf 101716973740181) (lf 9002893888271801679880) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307530389) (lf 1098969579550310436) (lf 119311307530389) (lf 119311307530389)) (lf 9298289549712696230074)) (node (node (lf 7969714099905612644488) (lf 801715509120090120) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138001394393243) (lf 9224137725765430362124) (lf 138001394393243) (lf 138001394393243)) (node (lf 104575551798932480008470554) (lf 115460130095146) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3359023)) (node (node (lf 1319071) (lf 765700457674129434) (lf 1319071) (lf 1319071)) (node (lf 1548465) (lf 675621315213967380) (lf 1548465) (lf 1548465)) (lf 9371950412022486253726) (lf 7600761199080276983824))) (node (node (node (lf 13490069641) (lf 8043681221830785957916) (lf 13490069641) (lf 13490069641)) (node (lf 11879702671) (lf 6051198663690790535176) (lf 11879702671) (lf 11879702671)) (node (lf 14966972619) (lf 111060741341206) (lf 14966972619) (lf 14966972619)) (lf 68727597867093)) (node (node (lf 1220629) (lf 7527172396562072010796) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 6051171644292049518604) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 945846088949710884) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2089087)) (node (node (lf 119857371906203) (lf 765700456734605324) (lf 119857371906203) (lf 119857371906203)) (node (lf 4094124085) (lf 9396125708) (lf 4094124085) (lf 4094124085)) (node (lf 138003407790235) (lf 9002920932959310135346) (lf 138003407790235) (lf 138003407790235)) (lf 3391821)) (node (node (lf 100617059377319) (lf 90170758889508) (lf 100617059377319) (lf 100617059377319)) (node (lf 125908377247941) (lf 882796796362391572) (lf 125908377247941) (lf 125908377247941)) (lf 1777825) (lf 8043555114444149587984))) (node (node (node (lf 41784394874893) (lf 8043555122140730982430) (lf 41784394874893) (lf 41784394874893)) (node (lf 7583703081) (lf 6272586614173472079880) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 945847191548346394) (lf 14027448465) (lf 14027448465)) (lf 139104664330421)) (node (node (lf 30238650343447) (lf 9297996778346138517550) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825639449) (lf 747680010911006732) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 107763280478276) (lf 1777753) (lf 1777753)) (lf 3449251)) (node (node (lf 121506572230805) (lf 801718802353233934) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980091053) (lf 11141234702) (lf 16980091053) (lf 16980091053)) (node (lf 14832853205) (lf 111063828348996) (lf 14832853205) (lf 14832853205)) (lf 3408241)) (node (node (lf 11879653541) (lf 909820591874850858) (lf 11879653541) (lf 11879653541)) (node (lf 114912455598217) (lf 9002812830075578630164) (lf 114912455598217) (lf 114912455598217)) (lf 15369576617) (lf 7895918115857467949080))) (node (node (node (lf 42882966880271) (lf 8043681222930297585694) (lf 42882966880271) (lf 42882966880271)) (node (lf 133603213615283) (lf 11141185544) (lf 133603213615283) (lf 133603213615283)) (node (lf 133055538430163) (lf 9224254827052323602458) (lf 133055538430163) (lf 133055538430163)) (lf 69827377979483)) (node (node (lf 963870386419859607) (lf 9298140900131284402234) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 67624059232283) (lf 9002749775282748817420) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885013) (lf 9002812842170206535722) (lf 16711885013) (lf 16711885013)) (lf 3375389)) (node (node (lf 86441664369572614550765582) (lf 765700457271476244) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819292319) (lf 9002893891570336563214) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 1126010965705195594) (lf 8523604055) (lf 8523604055)) (lf 3359103)) (node (node (lf 1417261) (lf 107762944933956) (lf 1417261) (lf 1417261)) (node (lf 1053962173398221003) (lf 134150351650836) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 68727060930637) (lf 7379409283991684235292)))) (node (node (node (node (lf 91269532598408) (lf 7600842270470639566876) (lf 91269532598408) (lf 91269532598408)) (node (lf 792728653582860428) (lf 16778535034) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724033677) (lf 9224137731262988501014) (lf 114912724033677) (lf 114912724033677)) (lf 1974385)) (node (node (lf 82209907429036952849072136) (lf 7600869300864496861228) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 134702322573477) (lf 9002920909869565952008) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470319301) (lf 765702103854563364) (lf 134704470319301) (lf 134704470319301)) (lf 68727732084797)) (node (node (lf 1269787) (lf 945844441561317384) (lf 1269787) (lf 1269787)) (node (lf 138001528610971) (lf 97865930522636) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003542139091) (lf 1125993373519151146) (lf 138003542139091) (lf 138003542139091)) (lf 3522871)) (node (node (lf 1351717) (lf 945844442769276954) (lf 1351717) (lf 1351717)) (node (lf 1515681) (lf 6272586620770541846548) (lf 1515681) (lf 1515681)) (lf 761945) (lf 6346391609265000529936))) (node (node (node (lf 110511187435657) (lf 8043744272225569259548) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819226795) (lf 666607518889443336) (lf 12819226795) (lf 12819226795)) (node (lf 5436465229) (lf 134150485868566) (lf 5436465229) (lf 5436465229)) (lf 68177774944308)) (node (node (lf 46732801187861) (lf 9150485875051465343020) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 9224011624975863758860) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106587159) (lf 134151425392676) (lf 48934106587159) (lf 48934106587159)) (lf 17114816703)) (node (node (lf 1286173) (lf 909815644810723340) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 137448349712396) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029609626) (lf 9002956961756329164850) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3539285)) (node (node (lf 100067236446375) (lf 93469629751338) (lf 100067236446375) (lf 100067236446375)) (node (lf 125358554284229) (lf 11141283860) (lf 125358554284229) (lf 125358554284229)) (lf 1925349) (lf 7527055287578597376016))) (node (node (node (lf 112711552966797) (lf 6862999530218191224862) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702673) (lf 84671522357256) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 7231889373497756303386) (lf 16174948553) (lf 16174948553)) (lf 9150688575524852891828)) (node (node (lf 47281013456919) (lf 8043744285419708792884) (lf 47281013456919) (lf 47281013456919)) (node (lf 12416639157) (lf 82472767504396) (lf 12416639157) (lf 12416639157)) (node (lf 5973401625) (lf 1126010968658100298) (lf 5973401625) (lf 5973401625)) (lf 3383707)) (node (node (lf 8117414157133615939732) (lf 909815644944941070) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228341791) (lf 7748398200965493506062) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 9224317900536851087428) (lf 14832804045) (lf 14832804045)) (lf 3539313)) (node (node (lf 6789194545579406164104) (lf 11408850977) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027399305) (lf 9002893894868871446548) (lf 14027399305) (lf 14027399305)) (lf 16711753897) (lf 7527046284777389129752))) (node (node (node (lf 11745239183) (lf 8043708244528061857822) (lf 11745239183) (lf 11745239183)) (node (lf 133053390684339) (lf 7748398197666958622728) (lf 133053390684339) (lf 133053390684339)) (node (lf 46734814781461) (lf 9002956948562189631514) (lf 46734814781461) (lf 46734814781461)) (lf 69277555056698)) (node (node (lf 48929945346069) (lf 93469293944874) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638576050203) (lf 801732002532704268) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711884953) (lf 7748515309948968140842) (lf 16711884953) (lf 16711884953)) (lf 3490077)) (node (node (lf 105014032031887) (lf 909815645347594260) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325151) (lf 111060204470286) (lf 17114325151) (lf 17114325151)) (node (lf 8523603999) (lf 1098993765584830546) (lf 8523603999) (lf 8523603999)) (lf 3473791)) (node (node (lf 24741897609229) (lf 1126007667640188996) (lf 24741897609229) (lf 24741897609229)) (node (lf 128657491869899) (lf 693636813235109910) (lf 128657491869899) (lf 128657491869899)) (lf 68177238007852) (lf 8043492070646436053020)))) (node (node (node (node (lf 40134926016521) (lf 7600896313666168111132) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 9002641686692668473352) (lf 1433647) (lf 1433647)) (node (lf 936861435992506508) (lf 801723204292198422) (lf 936861435992506508) (lf 936861435992506508)) (lf 16846332147)) (node (node (lf 97316510998665) (lf 8855247897879028072492) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702591025301) (lf 115457848393736) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307415701) (lf 801730900873592868) (lf 119311307415701) (lf 119311307415701)) (lf 114852675792889672121417788)) (node (node (lf 50031738740763) (lf 725157614727577612) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001260044443) (lf 7748542315054057996300) (lf 138001260044443) (lf 138001260044443)) (node (lf 122610245066955) (lf 7453367409167124955186) (lf 122610245066955) (lf 122610245066955)) (lf 3440961)) (node (node (lf 3490021413) (lf 10805788698) (lf 3490021413) (lf 3490021413)) (node (lf 9445588753034933305504) (lf 9224065672569438814228) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1827033) (lf 7895918111459421437968))) (node (node (node (lf 1155085) (lf 9371927859933582409756) (lf 1155085) (lf 1155085)) (node (lf 7010555477762724118670) (lf 6272568599774962565128) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448841) (lf 7748371185964799000602) (lf 5436448841) (lf 5436448841)) (lf 136905641320629)) (node (node (lf 117110136316053) (lf 9298086849239174463532) (lf 117110136316053) (lf 117110136316053)) (node (lf 855785096552530086) (lf 6272559594774731063308) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 119311441748119) (lf 882798996593606698) (lf 119311441748119) (lf 119311441748119)) (lf 1056895)) (node (node (lf 33537051025421) (lf 1098966829160628236) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107381) (lf 81373390077966) (lf 12685107381) (lf 12685107381)) (node (lf 6241869909) (lf 11946262578) (lf 6241869909) (lf 6241869909)) (lf 3490139)) (node (node (lf 1333096279248805896) (lf 111061815795786) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 712777) (lf 7748398204264028389396) (lf 712777) (lf 712777)) (lf 2007269) (lf 7896125277042280857616))) (node (node (node (lf 112161730035853) (lf 7527109338470707314718) (lf 112161730035853) (lf 112161730035853)) (node (lf 11879653521) (lf 7748371176069194350600) (lf 11879653521) (lf 11879653521)) (node (lf 50033618231379) (lf 93468823470106) (lf 50033618231379) (lf 50033618231379)) (lf 1693423836756607064)) (node (node (lf 100615985504407) (lf 8043744286519220420662) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416622761) (lf 6567734521552385032204) (lf 12416622761) (lf 12416622761)) (node (lf 8120901705) (lf 134151559610476) (lf 8120901705) (lf 8120901705)) (lf 3490065)) (node (node (lf 17044242358287) (lf 9529729038) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228243487) (lf 9224137726864941989902) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 134153572876356) (lf 14832738461) (lf 14832738461)) (lf 3449251)) (node (node (lf 3892674603) (lf 882803394304573490) (lf 3892674603) (lf 3892674603)) (node (lf 50033081294923) (lf 9002920916466635718676) (lf 50033081294923) (lf 50033081294923)) (lf 136354744303784) (lf 7896134288639582126104))) (node (node (node (lf 113811198713999) (lf 9150566932148176764958) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538661834789) (lf 9224137723566407106568) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327672045637) (lf 10335649818) (lf 64327672045637) (lf 64327672045637)) (lf 140204713140459)) (node (node (lf 84122774184073) (lf 666607520298729480) (lf 84122774184073) (lf 84122774184073)) (node (lf 67623924949019) (lf 11141218316) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626206978075) (lf 9224254835848416624682) (lf 67626206978075) (lf 67626206978075)) (lf 3440927)) (node (node (lf 8191210140627843104918) (lf 10805739540) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1056817) (lf 1098956382189486094) (lf 1056817) (lf 1056817)) (node (lf 17114587355) (lf 9224471030620763357266) (lf 17114587355) (lf 17114587355)) (lf 6346364587667236257808)) (node (node (lf 33538124849165) (lf 1098989370558283850) (lf 33538124849165) (lf 33538124849165)) (node (lf 42336231399437) (lf 6567779563046216957974) (lf 42336231399437) (lf 42336231399437)) (lf 16175161551) (lf 9371657643955939688476)))) (node (node (node (node (lf 39585103085577) (lf 9150422815860589019164) (lf 39585103085577) (lf 39585103085577)) (node (lf 97318524510375) (lf 639585921125171208) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695823) (lf 107762206408726) (lf 1695823) (lf 1695823)) (lf 16846315699)) (node (node (lf 7674566190327676371080) (lf 7379535393577343860780) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9002857885867424759956) (lf 1125974681821478920) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206549) (lf 909817291930681380) (lf 134705007206549) (lf 134705007206549)) (lf 1153060609606975708)) (node (node (lf 49481915809819) (lf 725164211797442572) (lf 49481915809819) (lf 49481915809819)) (node (lf 9224227824150619963546) (lf 945832894810177548) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003676356763) (lf 107764085456946) (lf 138003676356763) (lf 138003676356763)) (lf 3547567)) (node (node (lf 1026919682631073957) (lf 801730904430362660) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 5100863557) (lf 90169885884436) (lf 5100863557) (lf 5100863557)) (lf 1810649) (lf 6862963493724590800912))) (node (node (node (lf 42334217805837) (lf 6641602572536254922782) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703087) (lf 9002686722688942260232) (lf 7583703087) (lf 7583703087)) (node (lf 7583965201) (lf 765703206453198874) (lf 7583965201) (lf 7583965201)) (lf 139104933028021)) (node (node (lf 116560313385109) (lf 8855419034664868462636) (lf 116560313385109) (lf 116560313385109)) (node (lf 3825655849) (lf 7748299120674179547148) (lf 3825655849) (lf 3825655849)) (node (lf 999917878962176150) (lf 1125993376472055850) (lf 999917878962176150) (lf 999917878962176150)) (lf 2105599)) (node (node (lf 85837127663781805736280076) (lf 725164211931660302) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058221) (lf 84671925010446) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 137450899849266) (lf 6241820749) (lf 6241820749)) (lf 3473761)) (node (node (lf 11342766245) (lf 137450094862458) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 7231925398996240449556) (lf 5973286981) (lf 5973286981)) (lf 16443547813) (lf 7526974227183351070744))) (node (node (node (lf 43432789811215) (lf 8855274911780210950174) (lf 43432789811215) (lf 43432789811215)) (node (lf 3624304691) (lf 9224110701968642834440) (lf 3624304691) (lf 3624304691)) (node (lf 120410953392339) (lf 9002812833374113513498) (lf 120410953392339) (lf 120410953392339)) (lf 16712114361)) (node (node (lf 12282224791) (lf 8043735281518988918842) (lf 12282224791) (lf 12282224791)) (node (lf 16711622809) (lf 747687707492515852) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 7231925411090868355114) (lf 14564384969) (lf 14564384969)) (lf 3424537)) (node (node (lf 52228882915343) (lf 693635715132768276) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325103) (lf 9002812826777043746830) (lf 12819325103) (lf 12819325103)) (node (lf 6376087631) (lf 9002956974950468698186) (lf 6376087631) (lf 6376087631)) (lf 3416479)) (node (node (lf 102266259734699) (lf 1125997771565187105) (lf 102266259734699) (lf 102266259734699)) (node (lf 6040436811) (lf 115458653700116) (lf 6040436811) (lf 6040436811)) (lf 1925291) (lf 6346391615862070296604))) (node (node (node (lf 927837191354318991) (lf 8043618178033072422952) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 64325255864357) (lf 801715507710803976) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 765703207124287524) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140204578660539)) (node (node (lf 101715094446217) (lf 91270270746632) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916399648923) (lf 7748398199865981878284) (lf 103916399648923) (lf 103916399648923)) (node (lf 67626072694859) (lf 111062083518506) (lf 67626072694859) (lf 67626072694859)) (lf 3424553)) (node (node (lf 270367) (lf 10805755926) (lf 270367) (lf 270367)) (node (lf 1564849) (lf 9224470993237368012814) (lf 1564849) (lf 1564849)) (node (lf 14967038111) (lf 16778215532) (lf 14967038111) (lf 14967038111)) (lf 5829873768000938803216)) (node (node (lf 97318390292621) (lf 1126010968322555978) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551661581) (lf 9224110709665224228886) (lf 59928551661581) (lf 59928551661581)) (lf 16174932143) (lf 6862963500321660567580))))) (node (node (node (node (node (lf 1237135) (lf 8043555121041219354652) (lf 1237135) (lf 1237135)) (node (lf 103915460010125) (lf 1126015366369067090) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849541) (lf 765694407273168918) (lf 121509793849541) (lf 121509793849541)) (lf 131957100495022)) (node (node (lf 44531361882121) (lf 6862999537914772619308) (lf 44531361882121) (lf 44531361882121)) (node (lf 103915996995749) (lf 107761266884616) (lf 103915996995749) (lf 103915996995749)) (node (lf 121510330785989) (lf 11141414948) (lf 121510330785989) (lf 121510330785989)) (lf 9372076526007534436538)) (node (node (lf 7969822190145161576596) (lf 909801896485855240) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015911276715) (lf 7748434228663000907788) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608357357961242) (lf 9224317886243199926314) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3457327)) (node (node (lf 1319069) (lf 801729254693158938) (lf 1319069) (lf 1319069)) (node (lf 1548449) (lf 9002686729286012026900) (lf 1548449) (lf 1548449)) (lf 778333) (lf 7822122127965194256400))) (node (node (node (lf 11342651529) (lf 7600977378459460927516) (lf 11342651529) (lf 11342651529)) (node (lf 105015105904807) (lf 747678911130927112) (lf 105015105904807) (lf 105015105904807)) (node (lf 13893197967) (lf 115458787917846) (lf 13893197967) (lf 13893197967)) (lf 68727597867061)) (node (node (lf 29139004497941) (lf 7896107278036934131756) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772796951) (lf 6272532573176966791180) (lf 31339772796951) (lf 31339772796951)) (node (lf 9003002018649834291348) (lf 115459727441956) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 14093889002893577273406)) (node (node (lf 981886983952629915) (lf 801729253753634828) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094124077) (lf 1125976880844734476) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675210) (lf 111062620389426) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3539277)) (node (node (lf 11745435815) (lf 11006148641) (lf 11745435815) (lf 11745435815)) (node (lf 1026937276964864197) (lf 945847191145693204) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 2105553) (lf 8855211853688846254096))) (node (node (node (lf 95118293082253) (lf 6862972508620426952734) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703057) (lf 6567734519353361776648) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 91269800755226) (lf 14027432137) (lf 14027432137)) (lf 134705544077493)) (node (node (lf 47830836387863) (lf 9371783754641110941742) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825541145) (lf 6272568601973985820684) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 13154697284) (lf 5973401685) (lf 5973401685)) (lf 3482023)) (node (node (lf 121506572230797) (lf 801729253887852558) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091037) (lf 6567806580245934718990) (lf 16980091037) (lf 16980091037)) (node (lf 14832853197) (lf 945863681135755332) (lf 14832853197) (lf 14832853197)) (lf 3457393)) (node (node (lf 101716168319113) (lf 945849391041364010) (lf 101716168319113) (lf 101716168319113)) (node (lf 14564270277) (lf 97866467393556) (lf 14564270277) (lf 14564270277)) (lf 16712081609) (lf 8043492068447412797464))) (node (node (node (lf 42884040622095) (lf 9298059819944828796958) (lf 42884040622095) (lf 42884040622095)) (node (lf 133603213631667) (lf 6567806576947399835656) (lf 133603213631667) (lf 133603213631667)) (node (lf 133055538446547) (lf 909811794372542490) (lf 133055538446547) (lf 133055538446547)) (lf 69827377979451)) (node (node (lf 1253401) (lf 9371927876426256826426) (lf 1253401) (lf 1253401)) (node (lf 34638576115755) (lf 90169349013516) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368537) (lf 97867943788586) (lf 14564368537) (lf 14564368537)) (lf 3391773)) (node (node (lf 87421577519247) (lf 1157518572655034388) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325175) (lf 107761669537806) (lf 17114325175) (lf 17114325175)) (node (lf 6376054815) (lf 134153975529546) (lf 6376054815) (lf 6376054815)) (lf 3383707)) (node (node (lf 26941055131685) (lf 1098986072023400516) (lf 26941055131685) (lf 26941055131685)) (node (lf 119860593524939) (lf 9224470996535902896148) (lf 119860593524939) (lf 119860593524939)) (lf 68727060930605) (lf 7526983236581629083676)))) (node (node (node (node (lf 1122313) (lf 8043564128240474112028) (lf 1122313) (lf 1122313)) (node (lf 846773498580123788) (lf 6272523563778688778248) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121509793800333) (lf 7231925400095752077334) (lf 121509793800333) (lf 121509793800333)) (lf 1657395039200477232)) (node (node (lf 82209907429036952849055752) (lf 7822230229749414133804) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 134702322573461) (lf 111059801817096) (lf 134702322573461) (lf 134702322573461)) (node (lf 117112149942421) (lf 9002776810074652622884) (lf 117112149942421) (lf 117112149942421)) (lf 68727329366109)) (node (node (lf 32437673631771) (lf 1098966828892192776) (lf 32437673631771) (lf 32437673631771)) (node (lf 102816351084699) (lf 9224173754562449391628) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439131) (lf 134151828045866) (lf 121510733439131) (lf 121510733439131)) (lf 3359035)) (node (node (lf 29140078370853) (lf 1157540563290570778) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105529) (lf 693635713723482132) (lf 2105529) (lf 2105529)) (lf 1056857) (lf 6862900443329807499280))) (node (node (node (lf 110512261177481) (lf 8855419025868775440412) (lf 110512261177481) (lf 110512261177481)) (node (lf 11745452175) (lf 9002677715489687502856) (lf 11745452175) (lf 11745452175)) (node (lf 5436465225) (lf 137449020801046) (lf 5436465225) (lf 5436465225)) (lf 65978550091828)) (node (node (lf 28589181566997) (lf 9298059827641410191404) (lf 28589181566997) (lf 28589181566997)) (node (lf 101717107957911) (lf 5682263784414951669772) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641470487) (lf 9224471005331995918372) (lf 52232641470487) (lf 52232641470487)) (lf 140204578693311)) (node (node (lf 15944730714125) (lf 945844441829752844) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094074909) (lf 6567707501054132387854) (lf 4094074909) (lf 4094074909)) (node (lf 9224362949183415074970) (lf 115460666966066) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3424599)) (node (node (lf 1384489) (lf 141298654036010) (lf 1384489) (lf 1384489)) (node (lf 125358554316997) (lf 6567806583544469602324) (lf 125358554316997) (lf 125358554316997)) (lf 1990885) (lf 8043618164838932889616))) (node (node (node (lf 94568470151309) (lf 8043591150937750011934) (lf 94568470151309) (lf 94568470151309)) (node (lf 11879686313) (lf 747687707224080392) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 7748398207562563272730) (lf 14027399313) (lf 14027399313)) (lf 9298262528114529304756)) (node (node (lf 47282624069655) (lf 9298239976024551850036) (lf 47282624069655) (lf 47282624069655)) (node (lf 12416639145) (lf 6051225687487578062860) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 115459861872722) (lf 5973385289) (lf 5973385289)) (lf 3408145)) (node (node (lf 8117414157133615939724) (lf 945844441963970574) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341883) (lf 765690009226657806) (lf 8523341883) (lf 8523341883)) (node (lf 16980353237) (lf 1098986069003436100) (lf 16980353237) (lf 16980353237)) (lf 3375481)) (node (node (lf 1400875) (lf 11409825834) (lf 1400875) (lf 1400875)) (node (lf 14564270217) (lf 107762072190996) (lf 14564270217) (lf 14564270217)) (lf 136355549839560) (lf 7822194189957278826520))) (node (node (node (lf 13892722831) (lf 8043735266125826129950) (lf 13892722831) (lf 13892722831)) (node (lf 133053390700723) (lf 765686710691774472) (lf 133053390700723) (lf 133053390700723)) (node (lf 64327135158293) (lf 115459056353306) (lf 64327135158293) (lf 64327135158293)) (lf 68177976049722)) (node (node (lf 84628054252200188107210772) (lf 137449759055994) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67624193450011) (lf 882796795825520652) (lf 67624193450011) (lf 67624193450011)) (node (lf 9150562459341049888920) (lf 882798992701292586) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3522845)) (node (node (lf 122606218076303) (lf 945844442366623764) (lf 122606218076303) (lf 122606218076303)) (node (lf 516145) (lf 945833994321805326) (lf 516145) (lf 516145)) (node (lf 4649007398023202455582) (lf 14093746258) (lf 4649007398023202455582) (lf 4649007398023202455582)) (lf 3506559)) (node (node (lf 59926403964965) (lf 945866983227408458) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679437) (lf 9002704744784033169430) (lf 1679437) (lf 1679437)) (lf 61579966644268) (lf 8855148809891132719132)))) (node (node (node (node (lf 40134926082057) (lf 7822257242551085383708) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941189349391) (lf 6272532570977943535624) (lf 26941189349391) (lf 26941189349391)) (node (lf 990906280989769868) (lf 9002812831175090257942) (lf 990906280989769868) (lf 990906280989769868)) (lf 16443662547)) (node (node (lf 114908697043081) (lf 9150395803058917769260) (lf 114908697043081) (lf 114908697043081)) (node (lf 103915996881045) (lf 9224317867551502254088) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771093) (lf 97867541135396) (lf 134704738771093) (lf 134704738771093)) (lf 139105067245757)) (node (node (lf 31887850700827) (lf 725160913262510092) (lf 31887850700827) (lf 31887850700827)) (node (lf 7010609527555859234970) (lf 909804097791148044) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 122610245066907) (lf 7748515314347014651954) (lf 122610245066907) (lf 122610245066907)) (lf 3473729)) (node (node (lf 99517413531813) (lf 1125988427864424474) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 747687708029386772) (lf 1613893) (lf 1613893)) (lf 1827025) (lf 8043492064049366286352))) (node (node (node (lf 24740957921293) (lf 6862945487022662680606) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719405) (lf 6567716504954852261896) (lf 3288719405) (lf 3288719405)) (node (lf 5436448785) (lf 738675008532152346) (lf 5436448785) (lf 5436448785)) (lf 139104664576213)) (node (node (lf 117110136348821) (lf 9150539918246993887276) (lf 117110136348821) (lf 117110136348821)) (node (lf 855785096552530070) (lf 6567707499954620760076) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 122609976631447) (lf 945849391376908330) (lf 122609976631447) (lf 122609976631447)) (lf 1056893)) (node (node (lf 51129237069837) (lf 10805673996) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107373) (lf 675618016679084046) (lf 12685107373) (lf 12685107373)) (node (lf 6241869901) (lf 1125997771565662258) (lf 6241869901) (lf 6241869901)) (lf 3375457)) (node (node (lf 10920724719606218129416) (lf 115459862306898) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 712783) (lf 765693307761541140) (lf 712783) (lf 712783)) (lf 1876165) (lf 5829873772398985314328))) (node (node (node (lf 918828892453732493) (lf 7600896314765679738910) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16174686353) (lf 738665112927502344) (lf 16174686353) (lf 16174686353)) (node (lf 5772050515) (lf 7231925402294775332890) (lf 5772050515) (lf 5772050515)) (lf 1693423836756377656)) (node (node (lf 118208171548823) (lf 8043681238323460374586) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416622745) (lf 693631315676971020) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 1359980) (lf 5973286937) (lf 5973286937)) (lf 3522833)) (node (node (lf 34636696870935) (lf 10805690382) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341871) (lf 7231925395697705566222) (lf 8523341871) (lf 8523341871)) (node (lf 16980353181) (lf 9224471022924181962820) (lf 16980353181) (lf 16980353181)) (lf 3506553)) (node (node (lf 3892690987) (lf 909824986230177825) (lf 3892690987) (lf 3892690987)) (node (lf 49483258363979) (lf 111060607123476) (lf 49483258363979) (lf 49483258363979)) (lf 136355549610152) (lf 9298086838244058185752))) (node (node (node (lf 11745353871) (lf 9298140884738121613342) (lf 11745353871) (lf 11745353871)) (node (lf 29140480991253) (lf 7231925392399170682888) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995510293) (lf 1125984577426128922) (lf 51132995510293) (lf 51132995510293)) (lf 140204713140443)) (node (node (lf 101715094462613) (lf 725164211529007112) (lf 101715094462613) (lf 101715094462613)) (node (lf 67623924883483) (lf 6567806579146423091212) (lf 67623924883483) (lf 67623924883483)) (node (lf 52232909905995) (lf 7748542331546732412970) (lf 52232909905995) (lf 52232909905995)) (lf 3473695)) (node (node (lf 8191210140627843104910) (lf 1125988427461771284) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96718788214909369626001440) (lf 9530343438) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070879) (lf 137453047332946) (lf 14967070879) (lf 14967070879)) (lf 7526956208386795044880)) (node (node (lf 59926403915789) (lf 1098989368410800202) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710733) (lf 7453223278585886048278) (lf 59928551710733) (lf 59928551710733)) (lf 16175161519) (lf 6862945485923151052828)))) (node (node (node (node (lf 39585103151113) (lf 9297996768450533867548) (lf 39585103151113) (lf 39585103151113)) (node (lf 97318524510351) (lf 9002650693891923230728) (lf 97318524510351) (lf 97318524510351)) (node (lf 5302214671) (lf 9224254824853300346902) (lf 5302214671) (lf 5302214671)) (lf 16309182643)) (node (node (lf 7674638256168252850316) (lf 7527109346167288709164) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002839869819446395028) (lf 134149546344456) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 9002920925262728740900) (lf 134704470204565) (lf 134704470204565)) (lf 1153060609606975676)) (node (node (lf 120409073885339) (lf 738678858970333196) (lf 120409073885339) (lf 120409073885339)) (node (lf 9224218816401005428890) (lf 9002956940865608237068) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138003407855819) (lf 9224254840246463135794) (lf 138003407855819) (lf 138003407855819)) (lf 3424585)) (node (node (lf 125355869667493) (lf 882795697723179044) (lf 125355869667493) (lf 125355869667493)) (node (lf 5637734469) (lf 9224110708565712601108) (lf 5637734469) (lf 5637734469)) (lf 1810641) (lf 7379472327789397770256))) (node (node (node (lf 24191134990349) (lf 6862963501421172195358) (lf 24191134990349) (lf 24191134990349)) (node (lf 3288703017) (lf 82472499068936) (lf 3288703017) (lf 3288703017)) (node (lf 14027448525) (lf 801732003472228378) (lf 14027448525) (lf 14027448525)) (lf 136905641074869)) (node (node (lf 116560313417877) (lf 9150666019036560490540) (lf 116560313417877) (lf 116560313417877)) (node (lf 3825655833) (lf 666609717912698892) (lf 3825655833) (lf 3825655833)) (node (lf 118761685926038) (lf 882803394640117810) (lf 118761685926038) (lf 118761685926038)) (lf 2105597)) (node (node (lf 85837127663781805736230924) (lf 738678859104550926) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685058205) (lf 6272631653468280750094) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 7748542345840383574084) (lf 6241820701) (lf 6241820701)) (lf 3490145)) (node (node (lf 11879653543) (lf 801734202965245994) (lf 11879653543) (lf 11879653543)) (node (lf 4899512329) (lf 7453286327881157722132) (lf 4899512329) (lf 4899512329)) (lf 15369543845) (lf 8043483061248158040088))) (node (node (node (lf 43433863553039) (lf 9150422816960100646942) (lf 43433863553039) (lf 43433863553039)) (node (lf 3892740147) (lf 765703205245239304) (lf 3892740147) (lf 3892740147)) (node (lf 133605361361107) (lf 97866870046746) (lf 133605361361107) (lf 133605361361107)) (lf 16711884985)) (node (node (lf 14429708439) (lf 8043744288718243676218) (lf 14429708439) (lf 14429708439)) (node (lf 1531963) (lf 6272631652368769122316) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 7453286339975785627690) (lf 16711885015) (lf 16711885015)) (lf 3473689)) (node (node (lf 52231030431771) (lf 738678859507204116) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819325087) (lf 97866064740366) (lf 12819325087) (lf 12819325087)) (node (lf 8523604059) (lf 115462277578826) (lf 8523604059) (lf 8523604059)) (lf 3473789)) (node (node (lf 128654538801323) (lf 1125997774183022642) (lf 128654538801323) (lf 128654538801323)) (node (lf 120410416455883) (lf 1098959680724369428) (lf 120410416455883) (lf 120410416455883)) (lf 16846250187) (lf 6420178592157042720796))) (node (node (node (lf 1187857) (lf 6641611587432091074604) (lf 1187857) (lf 1187857)) (node (lf 64325524299813) (lf 9002812823478508863496) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762974726248130400518164) (lf 801732004143317028) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 9372081034555501134042)) (node (node (lf 119307280490633) (lf 91268592967688) (lf 119307280490633) (lf 119307280490633)) (node (lf 138001394393267) (lf 765688909715030028) (lf 138001394393267) (lf 138001394393267)) (node (lf 50033349713947) (lf 9224281857446180896810) (lf 50033349713947) (lf 50033349713947)) (lf 3457321)) (node (node (lf 270365) (lf 1125988427595989014) (lf 270365) (lf 270365)) (node (lf 1564833) (lf 137448483930126) (lf 1564833) (lf 1564833)) (node (lf 17114587343) (lf 137455329034356) (lf 17114587343) (lf 17114587343)) (lf 6420169578360718196752)) (node (node (lf 103915460059301) (lf 115455969345569) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344237589254090412032012) (lf 11141300246) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 17114685615) (lf 7379472334386467536924))))))
set_option maxRecDepth 524288 in
private def p27349 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d9e0bf8e0a8ebb05fc6f4475582fe3842369c1810da51d2629d8dea8e870b3c6f7474189a6393239ec53f1c891906269864082130b6c08444cd8302133234ac6b70d291c760bf8e348cb31ae432c46578d72195a32ac6b90ca904f60bf813c827705fc09d413982fe04e209fc17f027d1a9e35a86a68113060c044408f8306023a045c183011503ce0c080f281df060407740f1830203c2349c6b70d251c2638e87088ddf1c7437747358e821cd2391c7410e451be63a086f88e0f1d24383472f8eaa1cba395c7550e551c7e3aa871e8e671d7439947258eba1c92398c7670e6116463a185908e771cf42c847398e76164239bc7390b211c6639b859086ef1c641bb47178e2e0dda0b0c17d02c1058e0be8162811b060c0464e638afa398a6fdc5731bf539860c58e689cbb062c7304e538312394a72cc3371cb9365e0c18d969c1f14ec72c4e0189c638026e7c2d51c1d104e22384129b030b546e740a38316028a04ec18b0139026e0c5809a8143062c050414d830e053204fc18b013d052e0c3814a829f061c0a74179830a05e20bac18502e91afe35d8d8082170624085410583120412083c189020d1a8e35f86a28cc31b043304173830a05ca0bbc18502ed1ace35e86b28d431afc350469f8d7e1a7a34ec6bf0d3937960c58e668ea70d0c6f24715836a0ddc38a86fd8eaa1bf238dc3770b221d4c38d47118e220dda73dc3770e3a1c6a382c7670e0939e604080669cef13c41f547478e8e26ea739c1551ce539d629083ec9ce714044384e718a060f72737c12f007d1ff63fe80390f391eb63d687b300c21e42736c05d00be212a735c15500d119060bf80a9058e03ca31bc6370c8216ca734c251013d042601381089ccf114412b80a09bf710fc6fd4e65888e151c2d5460f8d76183a731c18901ae05e2730c44f013d397e35f82d90c7a19820a8c18702a139760ec8e028d2b0ccc34a4d838b6e360a72dc5930b2e105a719c4dd0af211042d541658b2238cc0b24e5982fe0ca4089813a9c6316842c9835f1c61133626680c701dd395e0c180390a8204fa72ac61709221192369c2cb09b2164436980ee9ca713840834e51859206da727c40900a13936054853f1c59392e3a586d58e821b526cbc247087a022a1ffc53707fd239e29083ea90f3127c1d645a78b6a16ca2ccc5a70b3210a2431c5bd1b2d1bb63a086ec906b18642d948218b7616ca3fac863106a208408a87f490c721e4431811111cd39262de82128df70e8c20d46cb8d961bea43cc113021e21e2723c2f703a91b9e0bf86e69c8b13440bf82cb01521b9e07986e7027512f622e84bc9c8716fc1d74e418b7e0eb271fc1810a86029c71a46ff8e921bfa716c1811c5938f61bb80f10e2a1b763aa86dc9c771c541bb4df18d861af42d38df10c1138e60c080f3011e38de36e87550da11c363ac82ab0d961c32385c7670e1537ae0bf81110ac237ac09e46e18e821b8271ac333027d38ce37887368da71b743aa873a8d8f1b1c3694e31800205e2378c7670de138be01480d31b7538b607986e7027d38ae27e845a9c5316f40d04e27853216f405c80270341379e24f8de69b070f2c1d546d78d961b5a3a3c5dd1b051b9e373875d0db51c8636387468ca31d24390464b8ca216bc3254e25814a129a381c6cb0e05388e0e5819e8eb71d743ad46e38d961b8a710c0071b75387e30f826e9c3b1874189826e9c370c4c0914e1981d2007a70bc2810329385627e84589c271af42bf85aa9c2314ec2ad8e0a9c1f093c0cb81cc9c1b0ddc32b86c50e2938062238e009c1737ac09f4df18b321af46f84e098b6e0eba39fc5910e7e11fa3b2c5911b46377439b46cd8d9a1d946d14def86c637ba6facdf50a51381e2df81a09c0b16e40d04e038492083a700c3a307a137fe27184a49bef11042b98dfd1bee16ac1ef84e3075d104e1d1854d082537f62a28547075d37ee1ef84288e271c4c1bb4df9840e068a6fbc441085137d623084630c3614b26f9c3df082d377e6ef83769be310a42ed86049bdf06a415c4ded85e609826f1c4cb1bd51d4e365874286a70d4c6f146c58d8a1d4a6f5c5910dce1d7439c4de992c604e26f3c5b5075d37960c38555009a053a39fc7390e531d7439446c98d921cfc2c84de3857637861bb8da31bbf1c446eec7670ec9376e17a8cdc9bb30bdc3e04dd78b6e0eb26eac5bf03452486490891f0729374e19b826c9ba318546dc4dcf832e373619e829a9b9716fc20841038312040a4b1c6ed06ee1b2438c46ad8bb208c4356860a92c325844b18394935f26b44d783949b9308540d64dc786b60c5a6e2c291037606826e0c0b91b8202fa6e1c2db1b83139c6dd4dbf851602e24b3c96512ce0e526dec18909d604226ddc189021105c60c2835f02e136e62f085b29b6f178c2d94db58bba16ca6d9c5e307d936c62ef83ec9b5f18746d4470f8ece1c3a6d6c5db07d936ae2ee831103c536a62ec85b287ff0f541ff4da787de0f6a354c6b50ad21aa26d2cd9f0bd9368e35a86a89b431d743734d9f8d76183c1bb87470e921c5a6cec48f08c9366e100804e9b3316f42d94d978532068a08ec1550239365627f83dc9b27186c2d94d9188120eba6c7c12f0235363609780b29b1709e412f4d89891e02fa6c3c1f707ee361609780449b071b0c35e82290c09360621c82450c1d) (q (ReplayFast.packedGroup 6 0x3f7e2a5852a9fbb0814103831e9fb7176c21383e89fb312c422b4fd788d202ea04ec1bd000a379404e844f0ba53f560de8005033e379410285d3089e02827e9c20103c13f462a486a09f9b07ec7e64fcf837a16e416c81a09f9b07fc0de85b903b206b41ad81a1059a0c7a20cc5b908313ea610081df03c239fc7d44fcb849a01d404f4fc988d60e827e3c201083519f62ba867d0d653f162f18fc386d60d840f14fc18bc60d8c1ad81e29f7f1a0434386150d453ef62df85e31f46068c0cf81e1066a3eb27ddc57f06cd3ee61b086b29f6f178c7dac3e90b7e390c1f583ab09c615cc2a2844106413e1e2b88f869f5308047958f9d1f52068a7d9c68b0c613c6e78d86929f5707840ef819f03463e8c19a8faa9f530cd47d44fb18bba077a7d7c31502513eb62f18f7903be3eae1ae8fa984960c7a7d3c55502a13e962a881509f47068c16a819e9f43071c0cf4f9f838e06827cec2011e560b540d14f9b800e3b642328f9989b6130200ec08100393e5e2a683209f2b067c19e81a0883306f40cf44158832167c20a4f93877e0e727c8c4fd07b93e3e0f1833703bd3e3610e825303bd3e2e2ee81e09f1317743054f8789ba1af27c2c5e104523c62181c30303c13e0e1678f769f03078c7bb81de81c30d940708f7f8afa05e27bdc5dd04523dec7be835f001605e27bec5dd1ed93dee2c085830c153de62f181e09eef093c19b831e9eeb11e41cf4f73837a17527b8c185030e0c3c0914dbf830e06246df49b18632048a3eac00913611f160c3818901751dee0c5818503121f543bd805d0f893dbe30f84629edb08a40f14f6b8afa05ca7b4c4db1ecf15e41904f658c3a09b27b1c3f307b13d861af8577024205d27afc34302993d7612681de9eb7177c1f544bd89b612f27acc57b06cf0d9c35947ff868a1a823c1c783007200f43cf47838ffe00ec3c14f5184ae028a7a2c4ed020d3c8635085d91e073b0c3514ec5829202e231cc639068216cc2ec86a09d3f147c1f54e7f83be0d740f04e658a8e15342324e3380aa014412880a09bef122c609c0bf01760b5c6dd49a9982611ac60741a7834e3c0a3a3c1a71cfd1b0e0d38ec48d83069c74f46bd834e39922d5c1a71c650e560d38df68643069c2d5431f834e0e52150c31f06f20c8214fc2a107060a7a0d3c1a71ea216c43a386c30d7a181479086c113523d127abc3ef1ced3d5679f88769ea7044440f4f51834e26a4463c5db0b65231646288c70cca230a7a7c61f08cd3d360f881d291b3186c6dc4829905221ac08788d89e97148c0924f49913e200408788409e7b3cf44004f478fba2114089883e9be3178418a81e09377150c09f4599827a0e4e6cb86c70dd50e3e075871a8713187c136438185ee075a0d3c9a90d861b041c9838f07120e042cc8747135e00240d34599935216644dd86c30d82069e2e881a71be116660e789bb07260e0411a86c30d7a16624ddc009137516662cc86089e8b069c2e84f4383de06427a0c5e11e313cfe472810f10653cf608888409e7710741ec4f3989fe116279bc6c50e713cd6235839e93a3050402a49a993521d1c4e84a0987de015a4d4c5ad0d861af43028a091d0e07bc2dc89a89e67140422d4f3184e237a2797c40907d13cb620d83ea9e5708040cf4f2982c21b2c2c84f2789e20f72792c28103253c8e27e83da9e431b0c35e8393070208d421386029e3f0bcc0eb4f1d835e064278dc75b0e6d3c6618a81e29e2f0f7c2934f15861e078a1b8c1830e761ce436386dd011a0dc4079414b8296053c19f80bc9e2715142964f118686083a787c03105b6042a786c61b0a461192774c3f31dd13c2e2e6864c9e130a2c1364f078b7216ca782c5231db13c0e19e8249072924c6498892f0729263e4c7898d07293c0630a86450d093bfe23586309dfb0fdc1f98aee9df7072c0d04a1996ae0efc50c4ef983ca07526efcddf0d4d0a4e0e482931c513bde2348ef589e21162779c44b1cc1010e0f880429de30eec6eb467f8d0e19fc19d86a29ddf0fcc1d04eed86821a8a169c2d30cc13bae1f9861b1dd30f6c773c4f108ca3b9623483a09dc7122c2324ee18c363b7e2ec8eae9dbb16ec1d54edb891a118a76cc61b08cd3b5e048804e9cff05047088125017602fc182830d030a39fa76ac5d91d853b4e1898e109da30eec1d34ecf86fa3b361c58223037e3b2e15b81ac9d9317644104ec785be3842762c125030e051c2d54ec38c2a169a760c3c3082d1a0e1e58dd68d031a0c2d886809d7f01ac06981789d7b13c422d4ebb8d8a1daa75cc61d1d5d3ade13c81949d6b0fbc23483ae9d67137c3304eb183de37aa757c5b70b653ab627883da9d5707bc0ca4ea99c9a1a9a753c0e9019d3a96390860e9d3f0c1474f4ea3852606ec7144ea18896028274fc30d07293a7627680bc9d370a5c0d14e9985be075274bc7510eb61a4a74ac40f075d3a4e1b281789d230fcc1ce4e8f84e2097a746c46d074137ae0ea819505be37aa745c3450d453a2623784569d0f08540e94e8588da115a741c08100853a0613c825c9cff0b5c1ca48218c2a208273ec2f11cd3097c0ea827103ca068a733c5d91b313936364876e8e0f086c38387169c8b07c41fb85f09c6b1874189826c9b3318546cc4e11828204a2705c3f707b1054e0a9812a9bdf13fc22d4deb84e209b26f4c141017d) (ReplayFast.packedGroup 6 0x5ec3df868f021e0ca43cb82f90b1e163426984d709b221bc43288750da20e6c3968e7b0486091c41c85cb10e51cb60c282c70b9a20e21cdc5a5071a06143b186610c4618ec1cd47178b4a166c1c6837f0dff40cc33046d1830a061c1a4834f10a21c3c3fa42f9830a1a3c087818b0f2e0ca43df8665071a05ec0c3838705f220e40088243058e1cb43fa871710e61aec21e87ed0692214438788750dfe38e404780a5014e1b4442786c50dfa19647288623031a0a8a37fc2c7048600440c28187070e0e4401a8037025e3d1c07982130dbe063437f8e508fdb0b1c121801106ee1e2c36a87ec8e2f062c0c2879702f617e42fd886d00fa212c2198e6d069623ac38b472d8f7e0b1c0c58185021e1e5c1218011065205ec35a834f0f1639ec1bb812f0ee21b5404785890d4d0be60c2868f021e1efc33282f9057e0b2c162885110ea213c2e4872d10e51f1e31e86a28e5b0614087818b0f2e0ca42d28e5f05a61f1c43b86230d2617143af470f8b4a166c1bf903305a50be6347810f030a061c17c834b06920d3c42588510fea06960d2870f0bfe166c1c6837f0d660ad430e86848e1f0e1c2d086458e0a1a8a2e2c7211c6d0be6347810f0b8a062c0c287970cca05ec0c383870b420be411d8247109621cc2fb85cb0bfa17ec432886d0fea3efc21d85690d421a9c3e38e4c85f31a3c08785c5031606143cb83290f7e05ec71d83770dba1b54407886505f2173443a439b8d2621da17cc68f021e06141cd884f0f7e062c3cb817b0b8a0ca471d86dd06ee1b5440788650b9621cc37687110e1e39ec3968763070e168417c86a30c461914437853f10490e6e0bd868f021e17141948e3b0dba1efc053839b01e520960548e57073a11fa17cc68f0652043c3328185030e0e1c1c887c710ee1a5434986270bce188c4278f471b02065c12c820b039e0be2407c01308761fe607987ed825e023a2e2c1850d761ae443985c910e90e6e0c2868f021e0e1c2d0839b0d6e3c8443b439b8d1e061408787bf03161e5c0098865014e0ca433285a502f6061c2d485a11cf638ec1bb872d0dba1bb40778e5710521fb4437839b074627ac20885c50bbe16cc761861b09411fb62d485a10a7e04fc01a841b072e400c23d478b8022090c7f880f28d1f061c34788330e5f16841c38f208e0b166c1bf90328d1f06140c387ed069a062c3c587bf0d120cac39788310596136434786810e0a08ec123880f0bf620ba382c6890d020b2c35b818703161e2c0c287ed02f639ec388874d0e0a37846cf882f0bf217ec415880f00ba086a347c187030a19942cd837f14161acc3fa8185030e1fb42b686b703161e2c0bd87f9105e091c21e8e7b0e361d6434786588ff306140c387ed0ada1adc0c5878b02f61a9c3b5876f0ee21b1473d865904761a3c40786c90bfa10cc415472f8d121efc39786810cca061c0c5878b030a1fb44bf89130026004441285cd0ff125fe000800312b205544bf503f80660044489472f8d1216942cd838d06fe1acc33085d90c2a1a12332c59b06fe198c359866489671ce439784b290bf062c0c2878f048e217240ec185030e217c088881c9ea706140c38f529eab06140c381890f7604443e04f379b2e04bc0774de18316061c3c58e37086620bc2fc882a8f8f043c2a188768f7f06140c381890f8e043c3df48c58d720b2c26c8f370cad19962d083870cc61a840c5818502f6061c0c487f50d6a3d54332885b0f5e239440c87d10ada150c6f08247048608ec470887d118a17242e585fd11c6235c46d84d9002610ec02e873b06e21b1c09780889bc3061c40c85a1070e198c35088e50a860ccc0c2885b0ada0d6435a817b1bc2061442d856d03121f440c587af0d6a05ec16382cb10fa238c2e488e1087a173430788d70e96135c3644717811a1b1c38b4f55830a061c33586671ea919960c281870cca3d4e7a98860a07b0b3415c4f5f8492084a2a5c54b1ebd40ee17e826ca07305fc0be8118a06f0b5c05a84e7021540d62ee8606a0673b5435950318992158c2c8502f8bc60fa2816c2510145126627384a08927124c24c8320a05707bc0ea50298bba08bc0f1502787d610fc1f650259cc6138406b837b020d408e1fb83daa04302cc089825ea03f11a405f501d861e3de280dc5830d65406673a8521045716c4233421f8456087c18f4f8384da0b3413743e788120f9a7b4c277032a097c0f282df03c13b661ad81a31f0638a2732c43f0c36399430d8ed91ed2119280bc4811bad40562368458a027121425a84609e3317841178f18a02306f42e9500f8b5216842088ff8a01b0c54091500b85be097a804c2290c0d401e258897ca00b061c0c2838706fe26c2801c4b108b540060c58185045e109c03e4fff85be048a7fec38d070e0e441bf89310a4224727fdc18b030e013a7fcc18b030e01427fbc27704bd3fd609d81610de21b927f9c38d070e0e441bf893108da24a27f8c6dd1c753fbe2b6835902c53fb619986929fd718641354fe986960dda7f3c46904e203027e5c4451f953f96091854b02a118d62e885d309d20b64108c6350cc10836106838504213f8e20f83d89c6f091c21e860e89870b2c26c80f11c6e023225fc4c30b2a12fa0b8c58302f1038630f80e104de05c41af8177096e3f8a070c61f06ca03840bb8fe38aee119a7f0c50108b1))) (q (q (ReplayFast.packedGroup 6 0x4540c283870b4204d419583250fe61f8435186430c7104d60458131022a044c0c281870abe1fd42ae87e90c021f7c1a581890f6e1c5c3f882cb03161df409987ef087a091c0bd8d9e826704c40458113022a06140c381330abe15743fa85f90fd104ce098808b022a044c09a8133030a061c39787f3065614e435b818b0efa06243db86650b4a0e340bd86c90b221ce43b087010dc61c7c3498623026e1f9400983c1072e056c33087f082b7188c0c28189030e1edc2d285a1059618940798e250fd504de3118135030a061c39787f303161df40c487b7071a0e1c2e385cb0fe21f6c16586270022090c72887e101e6063405282a2826b06140c481870f6e135c26c87e50b8e1fc2099c08b030a04c408a8113030e1cbc3f9832b0d6e062c3be81890f6e19940bd8589086610ec3f487e50bf217f42e387f50fbe1fc41a7823b0596377a045c1310cca062c0c2817b030e0e1c2d08f55026a1f8c3c782f9026e2074165808b0b1210f4219885d10ae17e42fe8f210fea211c7a9835704760ccc6ef408b82623d5409b881d09b20b2c17c8185030e04d43f1853b03161e3c332817b01161fd42af86c90b221dbc36b86e302661a9c1b7880f034a214c00885cb106d022e17c81311eaa04dc40e84d9030a061c09a87e30a7605ec0ae85910dc61b5c36487570596062c3c7815b10ae0cbc2fd872f108e19647a9823b00be1894407808b10b206dc429432f830a04d417c81311eaa04dc40e84d9030e1f8c29d817b02ba1b243a5885d10be183a0d2c6e30dae1fe20aec135030a04c42ae885702b717e4099c13510be061442e81311eaa04dc40e84d90596061c3f1853b03161e3c332872f1c6e3d4c3a5874506661b54376875b02661a5431186250c4e17942f38859109a21540d28f46826f0be40c281350262061c0ae813702b6157c38b87f485f3061409a8187070e168435a86b70fea19144304137830a04d40988f5509a6135c42c8853036e171c42f818510ba05740c5878f0b9a20dc008808f0daa04da0dbc18503161e3c0c387e30b52168401a80390df621520aec18503161e3c21e843b10ba171c429415b826206140c381350fc614ec0c5878f1eaa05ec36487370b221d843808da10e521b5c371815b10ba17242e3883710a6090c163880e82b704c40c28187026a1f8c29d818b0f1e3d5433283870b521684306824702b6188c3518f530d2a17942f388551e8e057442c81a5109a0b1471f880f006a1bec42941a5830a061c3f1833303161e3c1c68387034a00d44dd808f014a00441518197106d06961c385a90b420e44109841b0b72065c1d185d282bb06140c5878f030e1f8c1c38391015218ac38e884d006a084c0c68197106e004416381b682b706140c5878f030e1f8c1c385a11fda2184351863b0c7a216442682c5065e203c41241358316061c09881110f02057440d843d048e06140ad87f5026a1584332815f8d4e3a943b6415d830a061c0ad87f50d6a04d40c5813102221e042b08f550cca062439786a71ea61a043b5876f0ee214e450586c502ba20742e485c7207e1fda0aec18b030e1e040bd82cb09b219643648691086639ec40a823b0bfa20220adc18b030e04c40888781030a056c40d85fb0bf2202403e805b12ad056e09885a50b360e341bf815b0dfe20720adc18b030e04443c0843d048e1aec2b08f5502f613640ad8187070e168429c881f0d4219d40c383870b4214e429a881f102e18dc351415b8d9204de3a5860e826b062c0c3813102221e047aa818506de0d640ad815706aa0d443fa8809102617ec387881b103a10f42618011034a1fda098c185030e0be442d813111c204d41ac83550fea17ec4614135830e0be440c818510b604c4470872f1e7e0ccc2a181890fa20e6c47184d90596163c0c587af0cca05ec09a87f50ada1a9c3b787710d9239ec219823b11b617f4461413583161ebc0c2885b02f617ec2fc88c311b608ec2b584330e3504ce74b86588263062417c87d10736238c26c82cb0b1e061c40c818b0f5e061442d817b070e16841c88247087a057c79f86a10d46185409b8133065e0cc409881351196228471c8643002221f40cb8db9041504de0c2885b030e0d6438287f48267057421e82470e360ddc09981370daa1b846cb815501dd0576123815c82bf091c26c82cb06661a3c0aec15f02ba05641bb86d50dc23cda347c3330a8610f412384d905961c6c2c8815b02ae1b5c6cb812f0da50e6e2c782f903121f440c3818b0f5e061442d86650b4a0e34396839b058e0afc162887d11a6232c2e4870f11c21fd421e856d0cc206243e881871032061442d817b0c4618fc31e88dd1e7e14fc2698f1a8b1f0be40c2885b0cca061c1c385a10d6a1adc47787f51e7e19d4781439b85f21d8c396839b03121f440c3881903161ebc0c2885b0cca05ec1c385a107220ddc3898e3b0daa1b84347875b0dfa235c368887d0022190446e858f0d463cfc2e385430d2a06dc470818d087a179c04788a1006a084a368c2f90ec61cb41cd86d08ec7061442d818706b20d443fa870f11a51cb60c382f91032061442d83870b420cbc19988cb0f8e3cfa368c1890fa2061c40c818b0f5e05ec1bb868f0b9a235a347c6e10daa135c407458f8c4618ec79f85430d250e6e0c587af0486091c43e85c911c10be6332818b030a) (ReplayFast.packedGroup 6 0x116c23584f10a022a7c6bf83bf0bbe0f941ce4dd191b641dc7288d670b6a236c258845b0a0237446b550779b3212c483f8ec3000a116c83b8501077e2a8a83fd07b09623f6483b846b077e2a7a7bec2df1ef90f961f783b9083a0f9283ec41d0bb60f9283dc0051b3312c446d8ccb20f632ec7ec845b08d6140466c8cdb0bbe335c40a8d99190d41ee46d8ccb096241bc2f18f3320ba336a831c41d20c541e622684dd07a104c616f813103291d861388760a0ef116c7c7839ca0eb344c761c5df1d8541ce2dc9008a0e316e4463506f8bc641b62358796a0670854819506b9b7616740a7506984e202fa833c4251b5941960e58e04a0c713c46d6506184e2065282fc75307d53d162ef8f44965f177c597505d9d86336277dcc871df6299282dc6b50d6e19b282ccda1027d410e1d083ef2086116282bc28d0345415612a80a0a0a713c46c7505187ea2bca827c2f51a1941361fa83da999b13fc6664d938bb2364a825c7bf04bd41260aa80d0a08f1404822c2f502393e3e2788f8e9d3707fc74d504389e218f2820c1471c653fc60f285f09f533fc47d4503f8402068a819c5e103c540c628183daa03709ec7d950178bc236627d4c5dd1f5140267d48ff184023fea7f6c2f105ea324a7eac41d07de40ba7c7c3ef0c793e2616f82609eeb165c2084f7383de074a08ac6310c5e1adc08a4f6d88f22ed27b3c4791eab03a40584f538b6a2dd27a8c37d04153a1e0f28e869e8b14941f54f3f825a03020c1c54103053cde1fe8f2183ee3a0a78dc47907413c3e20f83dc937716dc4dd4f098b2a05e2781c41f1cd533562da8cd488fb1cac23e4eff8b6a30a276dc5b51ac1323e2da8c8e9db309ec12f4ea583e20752750c1ef1c2d3a7e0f681949d2f07dc0ca4d498b6a16dc6a44e6d8b6a35b2732c3fd03ee011272fc2811a6539462358fd89c9b0ff41d04e3f83ee385a71ec34303c138e61fe839c9bbf11b46ef4e2588da11ac5ef47978f2e0e82560c277158138362378fd88e9b1afc0da87030e992ee613c82771771378665c81f715d5377e2358bb898cb11b43c74b33849e084a3d7c27b0f5d2cbe29283ec941709dc0c949bb8b6a353a4bfccf518ca0bc468f491384ee3aaa47bc5b50b6e2f320e3c1c70522066a477c68b1dfd23ae17981d4857f033406882bf01e5238e16f8f6c91c3408422c48dd877e3dd246dc4b11bdd235e1df8f3491a70efc236839e919711e46b648c586220782461c46b1e7122762378458829b013c0298555029921f62b98f1290f3050405d487789421f1243ac59f0a9a38ca439c25304ae014a437c3610c1521b622885d690cb16bc2d6830704de0d8c0f1486185f60cf40f0485f809e3a8402a485d867a082a42dc29b067e02ea42cc2d709c236ea428c12d0235202619f833d1012214242bc2ad035921565bb871f16fd214e21286b290a30e1419f833d0142013a427c4db094d21361f583e90ae614aa425c1c10359211e11481ac9073112c20848378d1619ba419c30f03c120c61b181a6905f002c260482b85e20752414c1490406013a412c3f31f25207e25883bf103620761f7839c90373af41f5481987e61ca240ac2f12055204e2d1880f882238ca404c0550896013a403c35b063d1c3e202870e8fff0fb48138f668ff3164c2ca84a68fef167c2d184a682e715dc0b947f585a2041a3f6c4630fda119a3f9c36902f11fc60c4818701711fbe12680a08f6f1edc599827716b91fb62a284a68fd706bc3f2c2a503591f8e0d781ac8fc3184422385d68fbf152434e47db84523e3a3e8c1e503291f1e1798d8a8f7f079416f8f788f6f09e41408b2e8f5f0bc412f479787de3bd41f5478f88ae0ed41cf478b877e0e7a3c0c4e701711db62a2854d07d51d8e28a84c08ec3039c05e475b884210141f44745896a118a397c31107111cb628f86651cca0fb2394c4ff07b51c96187826c8e3f0bcc815471d85e2362a38bc1e11cfe0c6a181c20306051c3e20583208e0b0bd412f47018b2a14aa37ec3ef07d50be60fe822103bd060e0c182f886a71ad41a9432f83020cba08ac181022904ce0c181328db7060446246d5885e40c2369c5bd1db102767ea809c8da31ae436946958c2e3b6a1ffc42d07fd0d4626c83508a87150c7f646938b7621e2348c5dd20111a3e1e39016897b15c425e467d8b723dca332c5df1d3d19161148f888c87187c78441098312042231ec5e307d50db61b6901a82e30db40b842d389be0b4a31cc4511ea1179e16e8f448bcb0d8433e458f8aa61ffa2c4c5e303c515b62758f0e8a7316fc1d5453189e212a423343038bc20c0a297c22916a1130e17d821e880314c42c9852e8737135432b436f849208d21acc23d0c1d0d461658656866703cc23f87290db50cbe26c82cb1c790cae117807c85f310dc01c87370e4a10020dbc6010d0106960c581870f4a00e4403415d884e36b20adc0c51fe904de009889c826b23dc002898282670b1c3c5413183ca078208ac2cb09b23832045c08b030a061c09389948117062c0c281870cca04c4045811502261df409987ef048e10f409a81370fea0d3c0af4137826a061c098808b022a062c0c281130efa04cc3f7843d0d7605ec1c385a1026e38dc3a586c90a7214d43f987eb0d421a8c33a8636826f061c0c281890f6e136438b87f0826b061c098808b0226)) (q (ReplayFast.packedGroup 6 0xec40250fb89e243ba87cc3ed1ff5038e0c581871b36038a87bc185030e048a87ac52121dd401e1dd8e409deb3bd40924979a1e626244a5811d12f125ee00489b8914b1874188826e910343cc80390ed12f5208e2ee8eae901707b40ea47b58b7236ba3d6c5db1d5d1e263c487a3007a1ed2030c18b030a061c03087ad0f62220401b880a8f63016c02f886881c73fec0718ff88f07062c0c3878310461ec401b88a49b5316e46d450f3801626e2878c77b00ad43be0c28187024943ae0c38189091e02ea7c4c2df106d21de22d84f11f12022a406c4f102491e662d285a110ed1dfe4fa896d1e362782030c18b030a2034875877f007a1e3403087988eff062c0c281870efe01843be50eb830a061c01d805d00721f72406c7a1007220323d0c18b030e1e8401e8784a1cf166c0c281870b4225f23bdc9b900121dea872c9d912da09ec4fa497d8a4e04923bdc9b9001625f487290e71372002c87585a50b3613042d48429000a24446df897521da03a43bd8956a1db12c450250eba1ce16944dc800b0b3613047a784f113f63c3c4ab50e99372002c4be4909921203a44b650e79372002c873821503ca074c4e750e786fe0e3415b90e5137243860de81aca1bf0f5422d4fc78852181a406c185030e203402d87e89e3b0fbc75649b1830a061c1c3837f1e9626c2746c59b030a061c2d0812502460c5429348f9825e045a1f6c8f903ca0fbc1f6890f831606241ce83bb1e3a00ca1f6c3970b5216841f68fc71332001447c48fd88d23a3c06048f9921e23e41ef83ed07de3e4c47e82291d19437613887f09d1b178c2c485e50c15243e1cb85a90b42104247cc185030e0fb4045812503b60e5c2d485a11f8e079480788f91d1a243c0ca827105021fc4479500f87de3e4a746c38706fe3b5441a831a924f1acc302491b924a249c48d891d136f0bc408e496185321fc222fcdaf062d0fb607183870722083a108c1230a55038e8728211072e403c86f83ef0b4a06140c383870b420dfc4b0845f136e0fb40458e8d0c363d2c18b90ad1e9e129c146826b01c620ba746c08b0b4a166c0c283870b520dfc86e49b7872e403c0f2838706fe148428f831d136e187c1c481990b6526de1cb900f0a3e14841c6838707220dfc4d789b7105623ac4cb49b7930e391c4ef445f87de43941cb900f21be08444b08187031236fc3f880bb21c2066422f85b292c30e5c87389b71d1a0e341c3839106fe2582873c5a5030e16840c487f101760a642504211a1ca0e5c80790df000a16942d483d1037a16e40d085b30b4a0e34108867ca1bf16942cd8185070e16a41bf83e10bbe437a872c3870722082a871c4f105be022a870c5a50b3606141c385a906fe022c3618316a1bf022c86ec6c30639436e07c84970175436624a849b06411c363868656a1af0d8418e50d58a9a1292869c1bb0506433e86781a0a1a316dc2ea50c98b724322867c5af04d543361fa83a0a147187c1af90a2a193432470250cb9c0e43267bb81a2905f3d3c85684db0af213023f6c61f0fda129c41785712159143634f86a30a1a153c85650c789821fb27e8c1a90335122634f8fd109121a82862c2d7213d430e27084e708c533262738cc8a18309540514c3385ee0bcc6194e238b72388a76ec4db0a9e0c823acc175000e05da399c4a31dba129217fc2ff1ec91c0e1ea85370e6e1ccc28441b5836a1c0c3ac509d80024272327c6170c9d42fe1ad82b8a17b16fc0cf40478686011c85e859f029d42f60238e60a177000c0bc45578aae1a8a84ec451213942e610081dca16f07ec85ac1c3033d3c461278f10a167098c85680b7025112262449094900f0b3440348c5837a38a2418c2cd118a20c46d550b188d202f2857c0b9017a15440a74ea78c3209b2669c61f1d4e0a9413582711ea9333611181bf0359332605a8106845b17843434221845a0882625c5dd1f1a1812113c5e3060e089c0f1484f909e42b2621cc4319a631142818cc89887312c28084fd1885312e6668c4aa15b187c232508d8eda4232855c54707be14b2854c5e303bd429e81b80e4a07b387c81e83889c7b38f409147018a8a1c0425250a58246428e1b2826ea14307fc14381e10b5a068a84cc1b92131427e30f826aa13307ec84c85ad033d1c263848770a13b095c04f509b860e0c44359509983f608740ef46d38c320a3413586d304d9425e30b84630b763a7284ac61708c9424e0de8e04a12306f42fb81aca11f0144222806f1c65423626d87fea10f151426d857106413a7684383ac8c9b3a74326508b86320d7c09250899f0e101c2d583eca10f0ebc7c384649f2f0eb41d584db1f2d421620483aa9edb11ac7b650838a02047241ac5b510694206179825ea0ff16e47d4507d853238a283dc079025541de0a0885e86a715941a946358b5e18d27cdc61b1f351cb62ef872c813b16e404e47db8bba1f6a462c5e1118910c621883588eb7176c3ad478182821e046f450698282048a3b0c2d70535033e067876104b937462928e108443088418f4d99845216226bfc12d20d1236e278811c8cbb107c6ca43e59b3212c406188db1ba20f9467e8fd905e2116c234846d08d614045eb8d6704be35ac2da82710c2a0014326865d0cb636ec05e43e587ca3b0c83d84b108b613c42808aa3077e0e741dc83ef20f90f9683d84b11fb2) (ReplayFast.packedGroup 6 0x39540f689a282b3061c0c489f1134239347f38e9e82af1dec0c3815702b225b44f8812f07fa07c44004159821a06140c3838706fe0fd482684f11e7a022c0f681f1062e415c4d241578ef643a40c2817b030e062447689c312ca27241fa812f1c9a20043f380410f7a11cc23b83d9048207e40ac815708660e3a0d2c77b015616942d08135094e06942d285a1094e062c0c3896d13ea1dfc0978479100a1e1a0d2c10d070e0dfc1fa904d09e213fc0458317215a25bc78d8a02826b1f1405584691c9a0e841fa89f0815743e449b4067815608440d281351022019c3f690f906551f764a6850312b10cae874818b030a24e44968503023a245473880e3883a0caa033c7dd00ce08440d281351022043487480e30c7a13c4055811d10833f6c48a47dda1f20692071c7dd0316061c1c3837f124a0c7402b80e307120794830899a902304d4108806710223dc47fc8924902304d43e981a48fdb062c0c390f112491f4e87c891c826b166c2d08135102214b40d280670fa6262c4cb83f507b613f43f6898c8fa704d44088067034a06142cd85a10a5a43a40c4883f10821fb48188a0709fe1f4a420c067034a04d4408859b0b4214b441f89fd108227bc85684691c9a27c2420d0e9030a062428087d388b621ac06387d2907f0fd41fe89f0904f43a441f89ef104e281a41fd0e9023a420c27f89fc904f140c08e481180ce084409a90e71ee2270c0d283f50fda13c4108813500ce3dc44e1904d03491fb677290ac826b084403390e9030a061c09a8f7121ea271c09284f1200504d67ed81348fbb166c1c385a106fe440a09ac2110fba26142cd85a10c7a14ac033861f006a169440882291b6e3ec409a87ed070e0e446df82129023260c3eec211015643a41c3837f0fba0c744a188db01151f7687480ab0c7a13c408e8956834b0844055806713823dc47fc8929034a18f42788f710fb906964c489eb0b36062c0c285a113c214b4281808b12f20f741ed811b083a00f403e81d903491f7680089788f97062c0c281d7042a0f7420e807c8f1b062c0c2818710821f7401c878c842308444f447b38316061c3d988b1006e209a3c1c18703121ee401c87cc842326e405582111df216942d4800507a21e0c1df89108cdf245c6df891e842302ac0c58187126e3be402b40ab80ce0b7c055838904e206140c3812304223fe46df866f0f9620fc4088e9f123920fe492819503ee272240bc5db07d1204617b8e9f12711f2e4cd89ab05ee2602337c0671b7e166c2d0808b030a061c05581230a5a0e241388f7903ca19bc3e547d5832a267a3e5c195133119be2cd85a1011606140c380ab024619bc29642118b36168416f808b030a061c03380ab024614b4879837f042240f4337c5890356387a108c1870316014416f8067030a061c0918211132a0b7c055808b071209c427890e90cde0bdc4bb8939025e046400489588cdf0e341c3839106fe259c33789248233055408c466fa1e616942cd84c11ede11a46c64211935a260c17b89bc8157022c2cd8185030e16841084067830a061c0338fff00ce1f2c05590f513f502ae05580670cde43bc2788a050faa204480a896890233a340c381891fae410a3eac7d5030e062447e84588fab40544ba47cb8f963fe449b47cb80ce19bc1fa87bba1f60f6a337c9b30012252c33789e100ce1a3620f8f2721dd19be055863d09e2019c29090e92006278a033c37f070e0c6c055859b0b42022c2968589042a40bc20e90e900ce261c73587d4826b0e1c1c88e4880cf0dfc1c3831b0156166c2d0808b0a5a40bc03381351ff224e209ac08b09e240047fc90e9123a411448a406786fe0e1c18d859b0b42022c2968589042a10743379001127a019c04081348cdf43a410a841d1cd640040f4c229128102ae2d2838d030e0e1c2d0839106fe0c643e589910cde0a7425390050d1a20fc05589d3130a259c4e582f5119102ae0c38189220a07a44c98973025e205c3dd80ab102107a688281e9113e256a0f4c18703d225dc464c12f08f2205a41fc18713ce27044c4896b04f6441409788108d1b1a347fc89288d1b40143e585a50b4219bc2538387071a0a744c8837f063220fc7fc868d126920fe0c5818712b6245c4bb8965220e015a346c93911922492337c38706fe0c640c2818702462644874838706fe0c6404584f1071a0e4441f910521ba097a0f4d0e9011613c43378e47023a1adc34681e90ce243a40bd81d71bda0d5c153870693230e1c1bf8319011613c487489df137e43dc4c382f7023a1f563ea894691930bcc44fc47904f623223e5c38706fe0c640c281870246062c0c387cb113e0144492489f913e247487c898892c30144494489f8316061c44f80511271227e0c581871c8e079402b89368f970e1c1bf8319011613c43e589df137e261c17b8d8f12d2391c4b081ed13391f2e04584f121d20e341c3839106fe1f2c41fc9d3130a0bd408e8943001226ba3e5d1050f96262401a83870722083c41f89908f97441444f89eb0f96441e0f28e46913f441404584f1006a0e1c1c8820f107e20ac0f689a51b1e218c4b8483f87fa07c444f47cba1d206140c489e503e2098441f80c50f95441617882f3132d440e295808b0c7a0c72880c5bb118d3b462348ed0a1ff08a47d850fd83da074a87cd0f91ff1415e2de9056900b)))) (q (q (ReplayFast.packedGroup 6 0x1bb410c80eb06ed04d601b803d925e43a42588ebd03d100de1bf808b21e616942cd8387072200f487a81e9097613c41078036807743a406383b8806f01848748135006e020401d80c71b06082201ed0f30b4a166c2d4877b085204d41c6805d098200de8748135006e031c0c581870f1100de0c58189006e00f40c143ed89e207a2171c08b00c243a40c5818921ea43ac3bd893b01d20b8a1bfc08b030a061c0928fdb21d213c41bf82df07da400c4f787cb138d0fb67ed84f106fe0184875800105be0fb449687cb12490fb61bf82df0ef6062c0c482e321d2002448487cb135900ee01b803b0f050e360c387b30f4200ec01c880286ff43dc045421187ba24b2104c45b121907a6877808a818b116c4a7408b932a166c2d0821103d214b42d290f309820dfc1c3808b06363d3c87490ed05be06140c4882707da1f64438838d018a082446a43ed83d2166c2d082110a5a169487984c106fe0e1c045831b1e9e0b7c413897b0fb90e361bf83870422166c2d081e90a5a022c18d85a521e61304874838d030a061c0c487d910e220b406288d50572098c00488cd014e24ea0f4c21100c2062c0c3838706fe393c5068995126e0fb4875897503d20c744e7808b05ee414a0f4c061030e062c727899507da43ac80081e887db26541088a0d140a14040554211932a25ec874895702aa01840c3818b0422393c2d290f30b3613040c2893703d243ac87687950102244400289b8842308447fc83ef12f6255c7f189fa84232654030821121d625ec0f4c93712ae25d409781e8871f09c46ea4211842211a487490ed08ae2812108c59b070e16a41bf838f011608442d8861d0cf60c5c4bd84290c1608a44dc421184220e3c045838706fe36e422f438f8b4a43cc2cd84c10b4237d2195c7291d6a3ce2108c5b700c1082613187f082af01848758e8c80c301844f483ed0b5216847fd841a815f03a405740aba00643a2033c1ed1d0501860c5818700c22584874806100ce055c7a289890656252c0aa8211070e0e441bf8035015613c4045863d05be082418b8dbf11f225aa055c061071e2754030832b1296019c0ab8f45131243a44bc82f1138240bc20e80aa871f0184195894b00ce055c7a28989042207940f48979025e0b7c4b58dbf1eca41844cf432b9fb6055a108c06100ce055c7a2898921d208440aa8fdb12950b8e01b8183007200f601e877482af01840ab897b1295060e0c58187031200dc3dc803b0ee5055e03081831312055c03390e902aa08443bd8311011643a4030818313120554108877b03ca055c033859b0b4214a439782711ff224a40f4812f12d636fc3ea421180c2062c0c38057026a24a20c1c06702ae06140c38e1a82af019c0c1877b02ae01840c1877b12f6252c874859b031606142d4898902aa08443c882e30116076442484290f610b8e030897b129608444f084f1083e0f5a108c06113c23fe449483f713c907a610890e8830701847fc892913aa062c0c28187070e0dfc09a8183138207a41718989062e0bc43fe8f4885c701844f08ff9125204d40c189d521d227941fb8037018a031c43b89b113c507a60308135030627040f889e48307018403390e912f637c44a58155131105661fb8e8280c343a41c3839102b200d40c181e900c20554107813480c3019c030866500ce01847a285df21d20dfc1c3838d0722263c1f584f109620dfc1c3838d0722116c4c741e980ce018433281e91fb6253a0f4d0e90962018403385df1035060e03380611e8a43a431e902f12f613c428f841d0306253c49e83e5128e07a46d54183a1d202ac1bf8387071a0e444c7901512b63b0c3cc415980ce01847a290e921f224740ac863d205e25ec278841d015624520acc8411e8a43cc1c6838707220dfc7ad84f10a3e056448d8931202a19ba0acc91d124a43a40aa88e907a643cc1c6838707220dfc278851f02b2246c08c811d1262187416f82e31eca09bc13882a51d56064c0ca904901960b1c0e884ad095e1d0403181830741056648e892521d2055487984f11236047430e82df1eca09bc13882a50326065406581d10022018a055c11d1cd60b7c8194061815601843e9806702ae0564030838d031606140c3838707220dfc3bd8057122e0cac4988ff31de90cae0c38067030a3d2a0acc06100ce055c3bd87ed0316061c02b8067071a06141c3839106fe3d2c091879905be218c490902b1265018641f806082af06140c38f4b1d1901864bd8060826b05643c64037830e062401b87bc80c3019c055813502ae1dec03089c313e207c40e9804300b61e32030c77b03f227241ec83db083a13c4030808b042a0b7c0eb41f9883e382a0abc067015626540c28187201904d60c28187127a40344a68135128500de0c581890f9a00dc3bb413587b613c44a8808b03e23a62055c0670156055c4bd813506560fd40fc838f12763c6c80b8952871f0fd48748185030e05543f3812f12e22064775896e865743a44b6894d025e08460aa811721c604620fcc1f9127e24ec4a68d8712a107e68748185030e05540ac87e71d0604bc479890f12bd06966c0803282b3062c0c2818702b21f9c01b879082b3062c0c28187007a00ec3be4157815606140c3877b034a055c4318159138627244cd83f503ee3cf41ed415990c606140c3815907ea413427884ff1e7a) (q (ReplayFast.packedGroup 6 0xcec1a08887069a0d1c3fd810f06460e142b885751122226c35487690ede368437c816302c2016402e80c30192031c3cd88850f92027c3fa8035014a04e23e2c5590afe1f0e2b9889b11261ef633586a68f7705843798da10de21ae40bf8ff5027a029425187bb0e32135426c88890f920e8c085888b005a00e43cd47bb885e10b444483a311151ee631d86608e87030c1a2833b0682221c1a681610de63684378842b068e1fec0bf83230a8204f401c879b08a2113c44a88890d761c6426a84d7112e1f2431d87a082ef043c089883d112615dc0bb410386461bcc6d0813d006a1b2c3788345068202b423480a7014a0e0c1c28103021600b444484cf0e36164435d909d11291c6e1a28341085610d444585e78aa61a0c20d41038b4613b427584e10146225c444889100561ae443d86d5059222343888fcb047221fa041c887069a043c1c18323070a05840b180c300b2041c08185e71ca6168c26284eb112e224444480c9110a020c3cd802b013e21ec01a82c9027a1ba4362865681071ae4443834d021e05f4191805b087621fc39b8da1027a020c38d82c90e8621ea3d9c4350e6e368409e8035007202a604f879a814f029c3e480a9111d029e05680a70f9d1ec636f8acf186207c461b47a980b608ec046416582fa10cc02e8164896711542ad84b282cb15ac0b242dd85ba13b46dd47a786be05e2014c0291b791e9606981708f471534223808a807b112c01e47a189da0b74330479f83021364364479d872a151422e844907d2149a37fc4df0af61bfa360c43d0d811e6621f8df281e3031c0784795866a0d74030479383260e7c13890b08f232cbc7a08525062a06da3c6c3e9018a0faa3c4c5db0f0f10240bd4785890213ac86185af0759117e246845e8f0730645fd827918591dfe17a82f114e91df617882f318f51dee25383ac8ef32e6c0f88ab08eef3db4676846f17611dd66ef8cf08ee72e4413b8c5c8eab2f5413b8d248e932f2c7128bd88e5f1cbc13b8e5e8e5f2f0c13c8bde8e5b2f2413c8be68e1f258c09e470383da2bca371c6e3161e0bc456d46e385ee0bcc56a46e198e607bc62946df8dbe07dc0f68c508dbf2b5c0f78ad288fb156c22a84c708fa1ce2369c55d085a1c0a329c2c90cad0dce050837300e601d441d4373908601c444142c5847a3fa209bc4c5030204dc05380a91126223c44488950ab6139435d8739112e1b14165839a826f13142d18653058a003c09b88bd0e1e1aec05080a3006a1d9c2b38563108a01cc4594137801e13142d181810ab60dcc3aa8591006a1bbc0518e0f026e1e721b9c0e70d76228c45f811309ca0304094895c858b13140c086d30ab60b142c886bb06e6228c08986e6858b1bbc3718e0f01e60b1444346d3898a16540c088a1112622a445e82c50d761b9c079810d021e1b7c3718f470d8e1b540bb88b300b201cc3d286c1848e0232329c4c503021ae4165865301e61b8436e87570e72156c1cd88a88ca71ae432984a9098a16542d1800f0d8200d43b387550ace158c422870f116601cc05046c18302003c05186c10da61c3c29d855b0e5a1ae439b8da10e5e029c44480130f351cbe36880c3018e04ec08681751e8d1cb645680130f511c3e45480130f491b4e36988ab087a1e7a369c01308721e9a360c8a700261e8a35ec2d702051a3624784ae8cf70c3c137466f860238f22d5c5a914a2296413d8a248b5316a453f8281145516a613c8277145d169621f85a187860eaa2cdc46310fa119a29bc38305aa42ba261cc7105e6316225dc41f1f2112be2578462806f00dc36944af806e3a72110c037044112b601b8f96894f00dc86c4493806e3b7223bc037211911ce01b87fe88bf00dc84b43ed806e20c21cac037210d0e4601b8806871b00dc8654387806e42221bfc03721910c8601b872c863f00dc38742e3806e124a120c0370985087e01b8fdc842300dc10f4209806e3e1a0f4c0371f99069e01b8f80831700dc7d64189806e3dda0c3c0371f55061601b8fbc830700dc7db417b806e3ed20abc037034d04d601b86c0824f00dc35e40ed806e16aa062c037072902ae01b8e12811700dc1904061806e0c7a01ec04b205900ee04f8e611eb900de2d48187030a062c2cd85a5011600dc02883ef0d8613c41ed80370116062c0c3806100a20fbc727804f0ef63dc40c2803b02460b7c0ab820112da3fdc4d0403b8076022a01bc5a1006e16a420b808b21ea00f201dc7bb13b100de045810d006e0fb40f4803b01563ff201dc037125a03b448a8009124500de01b803b007b022c0c28187101a220422d8a048077022c7b88061030a061c87a90eb21de048c27882df007a00ec06280ed12da097c8728277091a390c4d040ed8d1a022a071c4f11e1d031678789d8807b002404590f5136a022c87784f107ba06140c580e28077022c87784f121ea25341ed83f712a100de030837f006e245401d82e31b0623c201dd0e9129e12c40f484f1018900de1bf8037026a00f449288e901160184874859b031606140c385a9031243d48758429125a245c20f821109e2049c1ec82df03ae075402d87790f0a00ec0768331086a1d2209ac037124a23a41bf808b021a0184874859b031606140bd81870b52062409a90f521d61dec214892d122e107c434884304221e4c3f48241066214dc09e80690f86) (ReplayFast.packedGroup 6 0x21621d85950ab2164c0bf805d0106223437880ab0af2226c44886b509921c62018c43b110e1fec2ca85590b2605fc37286ef010e3774042883d00ba223405585791136224435a84c90b2100be44387fb082e16542ac800f00261f246dd810b0186029409d86e51bba1bc4042883d069a0582016c347068a0d043fd833b110e0e0c1918031005a1e6c017808b082e03bc09d813d014a00d401c888b0152003c08586fb014d02a61918341068a0cec44383470ff600c4016879b005e022c20b80ef027a00e444581390ab202a444d8583015620f4446834d02c610cc37b86c70d821ea444a85fb10fd02a61918341068a0cec44383470ff600c4016879b005e022c20b80ef027a00e444581390ab2056c2bb8573107a22347f780a90dee225c36386c10b8e22520adc32306820d1419d8887068e1fec018802d0f3600bc045841701de04f401c888b006a1564449866b02b614241e98e5a82b70d1419d8341110e0d3c0ad4139806a022c2ac8177107a15dc2c1857d1126226c448834f027105de0458559069a017444680ed015615cc448889b112604e6335813902b71cd43b786a68273141c284845507a6104c44740ef910e022c2ac86e51bba021c042883d069a0174051c88d01561f0a042c5590109021e37286f11bba221c3fd84170ab2059441e80858aee160c449889b069e1ef2017c341068a00b43cd8031068e1fec19d888706460de42ca84c509d213742758139112e22443e482cb010a00bc71680350072222c1e3841a810b01ec09d86e90dba03bc26680c302f220f203dc10d02ed00be1a0834509d61f24274889705961ae426e8891068e1fec09c84c50b2a05fc19d888706460de402c802f00720214043888b00f604ec707810d021e224c41e817501861b442b18565111a226c33b90aa80f71ba43768da10dba0ddc39b84cd0696158c41e887f00f62232017c4eb0f92004443d8139027e1bac3638d970b962252016c347068a0d043fd817f0676221c191838506f200b43e4815b0b2a131427484dd0272225c44886b9059600bc00780a3014200d409f86e90dda1b74266883d00e221fc1a582c506ee225411c85cb10f500be16586b90dce38b4086810f006a05dc41e80a300e205d4017887f018621ec1a58239065d105e0878113107a15dc449415b870a056c05180011cb90e56398850682b70094018808b0ab20d041a2802d0f920d1c3fd833b110e0e0c191838506f20284003800900d6015415c883d1c022214087834d014e056a0b2c34d02c500b61c18385005a36f400380a080630d1c1a283410ff60cec443838306460e142ce85530d32153c2a4888b1126044c08186e90dd6368436e86c700620594016839482cb1fec44787c902ca01540514165801e00bc320887a80631fec4458165110e224c089888f02fe015c3cd8039086e00c406087c9155e2b0c48c84d30e6e13e427d8abd1576176c473403180620e5605f810a8063003c018808f048621ea0b2c0a5014e042c2b6800f005a21ec3cd8039086e090c0474103827a04ec01c80a5014e1e6c016810a81e301bc1a2834101d602a4446833b110e0d341a387fb021e05fc19186f30df236843b7813d02761f1407888890272022c2a9854f1116223c01c81030f3504e627184eb014d03c6191806f068a0cec1a08887068e1fec08786f31b4204f401a86cb01d602a444686b902fe0e1426a8591087610d43cd888b013e154c213841680df0d141a080eb0152223419d8887069a0d1c3fd810f070a14cc2c6853f0a76223c4498573072a022c44884e709c61f2444480c70596058437a86dd01e2003c009879b00de0282075c34506760d04443834d068e1fec08780eb0a82222c2258449087e1e6c44a888d00ba058c2e286f681d710ac1a2833b0682221c1a387fb021e1ae40bf838306461a2406480eb0de61bc46d087190276135426584d9014a222444887c9088e394c3a1888a81d710ac2cf8887069a043c35c817f02c603ac6d0873709aa132c444889101da113c446805d0f3503ae443834d021e058421580c908d21ae4191813b014a020c3e484d901d61e7c3ab86310cb10326443810f0d7205fc191888f09a21cdc2c88da10d9604ec0528083014d02a61a2833b0682221c1a683470ff6043c35c817f06460e1409c8891019202a43728da11bba1bc40b1805900ba1e6c050800f02ca223c268873d0e6e1f24217802d111105961a2833b0682221c1a683950926224c2bd87bd113503261a08345027222441a387fb0a7e032426d888e81530d041a2813911220cec443834d068e1fec08786b902fe0e0c191813b014a02a444780a709a2394c04180c3020605943cd40a986820d1409c88910676221c1a683470ff6043c35c83830646153c1ca84db0926224c2bd889b015213643e48e53018612dc3dd40a9868a0cec1a088870cd60d341a387fb021e0c8c1c280a90d4d04e61a2833b0682221c1a683470ff6043c35c817f06460e1426587cb0de61bc43658da1027204f436a8719006a2224219842d0f36222c05185e70aa61bea09cc341068a0d1c3fd853f111e032427181388f9b19dc35940c9868a0d041a387fb0a76224c29980c901151f2e0b1816100b20174063879b0f920284016813987622222054c17f0ed21dbc6d086f90d9204f40b18433006a016405440c9868a))) (q (q (ReplayFast.packedGroup 6 0x16646d080590e6e409426c87c880df14ec0bf80a51c1e368439b84d509b2222471787c880630d141a0802f1126005c2d18383010e157c1a2833b0682221c335834f068e1fec29d86bb002e10ac0bf8383064603ac41e8031014a1a9c3b786c90f3e132c3e4809f112100c62af866b069e01ca017c6bb002e168c2cf8347068a0d043fd833b110e00b444b80310cc61a5c33b889b069e01bc4458541005e224422e84a1094a02940468569111a11042db83aa811b0d1419d8341110e0d3c00b83470ff60c8c039c6a70a8210ac0bf87690ede36843648e5709aa1e6c227888880df10ac225843f0f362234123856902bd00c600b859f0d3a0d1400b80310896165c2cf834700de149c246804f082901be01883e10c6d00c61a28341005a0d1c3fd888b0a8200c422e80170b46165c25c405d847a367a018c3450682225c00b859706f2224401786b3113500be26586bb002e10ac1a3834506821fec0bf833b00e6221a016c383002e168c3dc402b887e223200bc341068a0d1c3fd8383002e14fc447802b112e13943dc402b868a0cec1a0802b11360d1c3fd80170a76224c29f888f0b0e14cc037883d0aee022c27184e70f920b2c4448887069e0e6c366874e80570d141a083470ff6005c29d889306f215d43e64017868a0d040168889002e225421c802f00ba0de40188549011602343e487cd0056226c447849309ca224444b85650db500ae1a08345005a00bc02e801700621524045808d0f9213140158889112a10e41a387fb02fe0cec4438323070a0de43e6889b069e028c32d84df0d3a224433185651d51028e44d834f1112225421c817f112e173c16585ad1b3e1814123879b00ea028403d800f0e79023626283450682222444a8439068e1fec0bf833b110e0de427088910f9a226c039c34f0aca1d92018c02b068a0d044498031068a0d040168889002e225421c802f00ba0d1c3fd833b110e0e0c19183850116154c2a7888b111e0e6426780731136180443f83590e961bb43918e0f07820294053800f021500c61a2833b0682221c1a387fb1126044c015841d005a222400b8895087200bc02e817f06460e141bc859d098a00c4447808d09da13842e788910b6a11542ad869d0e32198c1ca408d911e131444387fb1126044c4448895087205fc3e480a7026e383c44886eb1b42137c3908737112e38dc1ac85610e7a1e6c007837280630d141a0802d1112005c44a8439005e0d1c3fd833b06460e141bc8493011900ae1a28341005a222400b8895087200bc02e83470ff60cec4438323070a0de44468031112600ac2a784930116023644884e7026e1f22018c549011615243e686030b5a17642e7865b0d3900ae44784cf087205fc089855d0d9216443a586ef0d7e38dc707813d10f61e6c05380350056430200bc02f00ba0d141a0802d11120d1c3fd817f0676221c1c18379002e225c26a8031113617e4446842f011a0ec444887cd112615740648591107a1bbc70780a5014e027e06b8e52811b0d141a0802d111200c444d802f002e225c02e854f0926022c44884e70f920b2c2a78347068a0d043fd817f0676221c19185f30bf617e431b887f111a1a741a586d50ce639ec2d982390b8621ea018c3450682005c44b802f0676221c1a780310116023424984e711221f242b28da31d760d42046c34506820234445802f0062022c19d8887069e00b44448017112e13541c18379013e224427785651b461dac36286570caa0b041648623110a21ec34e85c31b5e036415b409f868a0d0419d8887068e1fec19184e10f92029c1a783510e9e1d446ee8da10d52383c09f888d112600d43cc408d805e00c40458345068200b444483470ff60fbc04685651122124c270888f014e03041cc8bcf0b6e0e9a046c345068200b44448435005e0cec443834f002e225c26a805d068e1fec0bf876480e710d40bf81130cd61b4c2af87b3111a164402c86ef0d96059409e883d007201cc3cd4031868a0cec1a08887069e00b44448017112e1354017805d068e1fec0bf85530a92222c44984350cd6157c7544017805e01741a28341005a22242e4887b0062226c00b869b0cb6022a00bc34506760d04443834f068e1fec0bf838306463acc33087a11122131427287c9014e15944478017058e04cc3a080f30f3600d436e86390e361ce2018c5c106f200c202ec341068a0de435d86b50d72225444d88970b8200c635986730cea16ca017c341068a0cec44383470ff6105c2ca85590b2600b4444817f005e1e6c018883d069a01743b8809f011a164421780a2811b0d041a285950b26222435a889b015615ec046409f8b2a0d141a08383099e135444780878f72225a02ec323070a1bbc365813d02ca00d402c809e806315640bf85770b0616042be889311362234448866b0d6a0d3c2178086805f0d041a2833b110e0d1c3fd8417005a22240bf8383064610ec01780310f92135c02e883d0b0215f4046c88d010b0ec4448405d8b2a15642c9834d010a017444680ab0af2226c44886b5018e3ca2042c1630dee1bc4363871906ea0232018c323068e0d141a087fb0676221c20b802d111200c409d80a5070600bc21d855902fe02a441e8083010a1bdc07886c7112e1b0404688950486172443d40a98ab215dc2c1857d1126226c448866b0d6a0d3c043c4c91d51) (ReplayFast.packedGroup 6 0x90e1fe81f10be108f6188815f84da057c137423b8b7e068c0cf8271035e3d5470c8469200d058e2478d9d0b6216bc1f581630759086e2428744839b12c479941b58a4210242018407091e1204045816502ef15f42c0901882cb04ac09283391f4d058e1d1846508c216c41c3416187fa3e4a03ac0750fdd057e16685891ef23f040ab415b859a0ad41bc829a82970eac1d6843f094d04fe07c80ee827b216c05e4139824a1e9c094406f80de180a087c1e103be0c2c180810e826f0e141c5829a826714947d740d78b5e148406b84668227024c028410f843a0182085c40d13a1040e2878ee281e7123c78640f189223c32077c14b017503ae42c80ba81af16bc2d6852108ee1192064c4e1017503060a0908e8157147c23240a98ae637ec1d483af088216bc21484630a1603b2053cf4f08ee42b2051c26d1f06055a04fc61d1c3a0fb4392408f8db21bc40b0408d81aa05e2044c44f004a0282043c0dd1d2502160da86528107368c384821a80f70b6c0e64073800e0b72037c36b0d6500e624383af090e00c62d78464805f38dc72586c0805b185c24884628057133c1cc873e802f0f1c6eb4015800605c2009c34506820cec1a383830646221c3fd817f002e10ac2d18015111e14fc01680130f361144227844508962254444888d11161aec1cc802b014a029c083810b010e003c39d8651078100ae1a28341002e004c3cd844f11120054447844b11160e6422888950d76111419183830676221c1a387fb005a14fc2cb842b0b3e05fc01585910e721bbc395813b1c1e11ec086889308a614a4295867907d100ae1a28341002e004c3cd8445111a165c1bc85690aba226c3e688928027005400b8341068a0d1c3fd833b110e0e0c191837900de004c2c5802b1112111c220844d1116223444a80391cae15a42b1855d048e1bac44d889111261b1c33b86ff1b2e3d6444b8059110a0b0403d83490eb900ae1bc8323068e0d041a2833b110e005c00a806f0ff6223c29f842b005601ec09d86eb0e4200bc44a82470c1d00be1918347068a0d043fd8015111e14fc19d801700de0de4443802b00f604ec374872b0706004c01684430892223444585690aba0e6444d889308fe19dc31187de80570de41918383068e0d041a2833b110e005c00a806f0026162c2cb842b0b3e1fec0bf8059005622342b485630aba226c44888930cee1bfc7ac8897110a0b041a4802f112a11242fd888b1fb621fc01c852d047604343ae402f848e367a015c43f0886222c44a80390726395a009c7fb005a223c29f8597085605fc00980c1005e225435d87670b2200e4377888b0276111c086810f111220f40ba80d711220ec4015402f80fe1fec447853f0856113422488891116015c1cc80390ece0ea449540138ff600b4447853f0b4600c408587c9005e1aec47a889500261134444402f8b4610ac0bf87670b2200e4377888b0276111c03d888900b200bc1b840318ff6223c29f842b02fe003c03988950d761cec2c886c70dde1b04018813a80e701fc44787fb089a112444483a91116015c1cc8039157101be03f837906460e0c44387fb005a223c29f85a3085605fc05280a7020e042c007806f112a1134221844911120ea4446888b00ae0e640438039125601cc2c8406f814e0e0c2d180a50216003c08383790646221c016888f0a7e10ac0bf86bb00de00e44458447087e222444680870e321bc4041883d01ae0212043c5630ad6224406b883c80df091c35d888f0a7e165c215859f02fe01cc04785910d9e368409e810d021e044c03d883d1126035c4488df50ac6108c446402d911e14fc2d184cf09a6131c44487c91122111c227844d11161e6c44a802d0206395c08780a5013e20f2016c5c50dd5005600b85a3068a0d041c1802d112a1134444806f068e0d141a087fb002e00b444a844911161504221888d08a21e6c22688890b2e10ac0bf8323010e029472b86eb0dde1b1c00a85910daa15a42ae88911136224c33b85f30f3900561a3834506821fec00b802d112a112444584510f3600e4226888908561ae41ba8897011e172400a887a810f0d1c1a283410ff6005c01688950892222c2a084510f3600e4221888d089a22242d1842b0b3e0cec443838306460de401780730e4e021c1cb83ff0762224c448845d0e65021e1bc832306820d1419d8887068e1fec00b842b005a2254228879b0892222c01c85410706168c2268889005e01cc221888d0b3e05fc3fb84a30c76225c35c85910daa1574448845d112501ce37786d7027a0224018c05900f500be007801302161f22016c345068200bc4498017006210fc446855d088e2224225879b068e1fec29d86bb085605fc016889709aa1b243a58e3680df13540434031868a0cec1a08887068e1fec0178893022614ec00b842b06460de444580310ab615742b08891111a20f422284410f36222401c8247027a166437580590d8e398c04780130f9100c61a2834111160cec44383470ff600bc44981130a761aec00b85a3085605fc1c18323005a225c075883d00de00c43cd803900e604f46f1889080630e0c1a083450676221c1a387fb002e10ac2d186bb005e224c075883d00de00c444d81130a76167c0bf844f088a222444684d507aa1b2438c874b0e6210c4282887f08a617fc31b84a480e71aec0bf8039027a)) (q (ReplayFast.packedGroup 6 0x31a237dc3bf06991b6e00586da8de31bc463a46f9800a293237bc6171dd11bd64898b948de7185c2d346f187e600247f18b3c8ddf0be403046ed9b4e360a374c4fd20050c4618888a48dcf0fbc70446e588be31e236dd0ad09aa3dba1f6c3f31fc50c4630e831107da09b236cc3f307420f6c36bc46909e242b236ac3831b811b4e14582b48cfb06f42e890790cf91b461ac90e109f610621e6c3cd0c22175a15ad09f056a0e221e4c2911f3d0f161e483c48d9f0df41c283188d9b0cd418c46cb967a107c63446c783de07b458446bf8d7e1b048278c508d830bcc1788c768d7f338c69b82f718b51af620f83b8820b430c08246bb8d3a1f7c24390ac8ac701d4817422b8456239a1e0c4210ac503b61e0848f01da0ea21e0c48f07820eba26ec4e309ba3dba35cc27b210100e628580388d6b40bc062863c8d67176c1f483eb08421132354c5b10c0d1a9e2d683aa8d4316fc795469f9a521a2c691469b8a8e1534230417580fa001c85181748d33187c0af469788961fba2c7c48108990d062c786a106823752342c33d041d19fe204855b02c919e633c8b1d03da329233cc1f10caa2b8a33bc0ed2109062e30f815f059e0bec1838189031500c62438031090e3a5233ac2d91d6519ce42880be878b0f140454433880e10ca083c7f5218a041a335ca7519262c145aa8f371a19198e17b90828cb309bc19a826a8cab07dc0f78afc8ca716bc2ea46519a0e1a2c681444d8a2a1132326c97f0c9a0bdc1798c568c9b376c62646419bca181a296c7490a5a351c2378d4e8a5b11b446544cf899e2a9c2968b3e8c7709dc74f46399c06083c1298606837306e40dd80608c6f0a3c753462996022b940f78b228c4f0eb486a83aa8c4b0c1c030460f833e079447545ff8bb620d22fdcc671842348c1f28d5a8bf316b430290350afe1aca2f9c2530c0914c62d790490a6204722f3c4e51edd172620f834c8a1b18742ec868485ff14341a082fe8b8f0a2481d40d182aa12c406845c588d61e3a238c62f06920b06160870c873f11c41de839e8b87171c76d85c31ea6107c4dd85c90b8a39b41ccc34d07321e3a2e2c5c71db6170c7a9841f1376335420985c48b93171c76d85c31fc63d4a02bc07f00ad171e66a85c70b8b00142e245c799aa26ec2d785ad077e3e4c1cf83ef08d20fa420e83b90952118c73684b100163bfa2e2c5b51531170e0048cd4814716bc2d68865014517062d78ee88b4b0b543ca459984063e2a2c8c04b1de50d161a28f5e8b1b0b5c0ab458b80420b446dd42cf859e0b5484f458782ba3f6c2139029045e3d847d88583807a01f22bdc5af05a20b5c13545799b4e01422b6c5af0b5a19fa2b5c15501d20332009c0130d3d15962048fda8ac7109404545578aae158c45b862b1181158e31486271171155e44c88970c4a223a1a3c3470aad04c60988d8a898f16fc81b86bd052236f41d640eb81d602fa226c50b01150f4630985d086af175422683d081070d5c041437786fa0dda259c4c70965158624b864c8a7b14f484f45298c4614a215bc2cd056d0c8e0ff8322858b1564162455f861242921c6c5bf071915762dc8c8e88f711ec197455b8a42058a046c365011902ae30d80aa8ab316dc2d2421d843a312a2a7c2fb21410cbe2a3832e8a97138c3d142f98bba0be22a4c0091ef51506030821f038a42f229ec003000e3dbc07090a68a77178c7974535800237ea024c0490835133e26781ed03de2aa2299c5790af6182a296c1ed03ee2d3a017c3bf005d14ae17881d68193136c0644529888611bc23c8d16896714d4259450986f23d42283c77903da07bc55f450597fe12c4668431786ba091c18b44fb86ba055a23ec53508f913e6126806089db309420f8b3889d307c474144e1891e187c25744d98a2e022a26bc3cb0d0641940e580b5006513562b884c10b3a14b2051c30f1e2a028c0f0414382860bf4091434d869a1e3a075c0eb08c513462918f0d1c6a0c4c2ec8f00899f2a940f88b408877096421d827b04f22ac2264c03305ae33220e1c061043e070c0cd410f8706080c08744b98282013a00fc01f01ce1e4a256c1e10d02154c74544a5808a0e84251c12d203d05660fb815889270da47bf447f97f22fd413d8b8088f716542ce8f16886b2f3c5ee8bc717120f945c9402b886a14f4015445d86ca0182228c7770eea340a221cbc1178a11ac5de444197322f6c13c8bc088772b945608b0a88732bec58b81ef15c108261048571081a12b221bc5b91b2510ce201808a8863123484a442f8b6e1a32216c141017110ae028854b00a510a613b9020884702cc096900b02510cce2698332882f0dec1c182850631105621183e8858b16dc1624413877e0ee41ee84a909e20e7c234846087ff15f43d343c18b5e118a1d8c0c107d101d6222807483030a3c7f5417d830205f425880cc874f3e54107439b9b0206b21cac80905350e4e0058a368723372c0cf438786b60d9409143778f2a0da40914375843e3f421b9c28b21250dc61008418856f0adc1bc829c86d730147818cf686b30ab486943518102019211ec61d04790d3e157828504d10d361dc845507b90cee19a8390865f15cc21f808a864707ec7e18060859713a433041a784960e2c1be85e1034d0b1e14590ce858b15e425642b586b6068c0d082cf0311091e1bc83850469) (ReplayFast.packedGroup 6 0x185c1cac49101d50cc60a0845f072906c613b825d032a064c7aa80af05520a9c19881b10a7e1c3a3fdc5dd045243fc43b81e28cef176c37943e78c2e1fec84a422b824a05dc09c40318812148406b822b006219dc1f346d58416217436a487f871604dc6e047318d4e1cc42db86271b220f0c2078dfe8f3b178c43f453b8bc6102429d888107d6239c05487df0f3a163a440c5e3081214ec002888107d6423c08f8d989103178c204853b000a0fac84785731fbd21fe47385210a9243fc026812490fb09e443845558bc6148481388e7083615242aa812490f7178c47385490b4921de0f282df04c21fac0c84871a096065222acfe108aa3cca435cf210f7f0fbc3ee456d84f23aaa26dc5c10b85051e78285231e1a364c0a384db0ada1aac26040418f7e0102434cdef08ae34942358d1490cb305c8368c0e90b7149459781250b0204e221cc439032121665f1863b164d206617888151032097a3c7c78f17c121466b4884116311fbe67587ef17650536048814c909307bc2f8484580163052421cdef076e365219cc3391b812106179880a907f05bc293483d86320cd436a483b9ae2205469846f598ee1bd4630483183da391a416c1ef102a391c69e482783de2c92410c2f71d491ece3d985d29037141c5db81f71569206613b8b84825f08540344041825e02046c78f8f008102b617a8501015a3f8208dc3ef08123a0c56740ad823602b438248118c3e0c3c33d8725216641a428b8086872b123c1ca8d88901b10ac31e480780da12e220ac4050829168620685a08fbf123c01c81630152145429d87de900b0fbc2db8568895b12b430a822c9007084c2c4837d063520062ce85950a4d1ffe20f84128ffb42b47cc8f4e82a70bdc338406982a601a23fdc47708cd037e2908141202604940bb80df063e08aa2bec595027112f625e84c10afa04923fbc4b900d641a23facde9072b21e416b83948fe30bcc75247ef8b76185c34647ed88de406a3cfc79f04dd1a9e20481410182393c7198f2f089e1a9a3f4c61f2186121414280bc8fcf32c417b8c388fbf40bc077878508651f763c683aa881f103c82047d984522d4a3eac40d094d0f5640a8a9080af0fbc0aa811d022e0f54096805700c91f4e77e90508f9f140c81147cd83de391a3e5c1f103ee31f23cdc1e51b091e663cc82770f3508ee0f2823a8e3311e438c47c995a23a0c52147c58c3e04123e1c29100c11ef629080a68f773ac46b147b99c2e2efa3d9c2cb0ba11ea613b87048f470d74304479f84d61964151837b06391e76222842a8f3709ec6424799972e09e45d5479793a220e425c479383423c440d14791852238123c7cee9179d1de6656868b19511dde30f87508eeb382c1fb8f4d00be010a1c7c2f303aa097c0f2838e8ed3061c3458ff08ecf0bcc73443f587ea40c23a6c5dd0de51aee663867d9dd2335a164c0050cf9021616480848d6b164c3b3467f8b3a1da2221c397088515a635a83aa810715a40414679839e19e22a9c2450e990dde1bd83768a6f0b6c29b42ff85fe1aea1a0c55306811696290867e80931554024422b8a4208aa01cc4070071162e2f180a68aff03642c5456789d638ba266c5b9202103762bf80dc818f092c2d2408f8ace031c04784cc895b178425647739dd2320a3b8cee919711dbe30f8eb08ecf143c3b390ac8ed707b475b4769828a37da3b3c55102711d962cb880e828f164c0a3850f027114a614a8028803303a400c4443888614a42368d2c8ebb14740b781248eaf11a4798475187ea3b9c826474f896230723a4c4b1093e033a39fc3150e7e3d021ffc1410a463c147a58e1101be0ffa252c3f509491d1613880e71e7d1d0e7f2812a8e7f384439f90688e830c547a08e1120d214741b490ba8e7f14743f9450da0d2147474944d18a46134418982ff0a191cf67748b768e77176475c8c188e7307f403047378b6e36ba39ac1f71c9a39940ca84691afd1cce236846b17a91cc62db83c721091cae000858689df0e741d083bb08d213ba099cf45026601346f840c5818a4212343c5df0df1161e00385868aff1494597831320f503762928b2f0bbe037430e83130e5615fc343472b9c3a0c4c749812a868b3d041a28df081bb149470e831301ba04aa1a2c3450f211c9e2f286048ce711bc059445588d21154339472388da1e5a252c4a503291c6e1788ff68dff11a485644a584e2129237cc4091e5e0fac2db80c50755147e28f85df014d1bc613c8e96845f08bc7d846e983da37aa36dc1e521fd123636d86f9091a31a463d8c6f09fa1bfa246c6f90de23124374848d18721bfc27884310dca31e22fccf8d0bf11ba662f8c490db631a438d800b18f62fc43748c6e8e371bc4246870d8c3e208a37cc00918911b967be8d8a8db730e4378848d0db617844108c79026309e409846db8622317a365c2790ee512363788c690e1a123415086cb1872315462f8c7b17e21b942298401097e12c436d46e598be31ec63782f31b161b9236dc2f309fa237a365c00b189112363868c4918d2123463d8f9100121b2a246c70d0de2312461c8c6f00161b6c2468bf108d2123c63c8b9305023d5437c471985023d52246c48d0db51c36378870d1872315462f8c7503de3b2475b8c788e1b187461c8c550e133ac463a46f18de2318a37fcc690d960f72378cc490de2))))) (q (q (q (ReplayFast.packedGroup 6 0x2b2409b8890810702040fb8e831d2e00fc1f78271025a18f477b80be80cb178c0328bc11a5a0a0474b86f9160d019603a8011045243fc00581e5170606443f580d080233a2444e846f05023c941db80b301620444008806480eb178c5e280750df22c2a03ac08103ee39ba02bc057167a015c3fd80cd16a601d4067881505c22dac415852b046e2de42818e710106054a067cb53102a2dbc4218b6a819b015c3fd80cd019e2d4c13a8b531d86205450e83bf102a2de438287a91c8e10a45984275902a117c5b140cf819a015c3fd8b53019e09d21a9c00b167109d640a8b6f05e2097c138827705e22de422a8b30819f033c40a8b6f07ca002c59b40cf902a3b245b140cd8ff6015c5a980758e3a2dea02bc7fb00ea12340668057019e205413a8353083e0f742788e5508261c6c516435384ea205454583bf05c2359441587a90e0a10a45e942e18c460e7a13ac8151daa09d420f83dd111213c42188d5284eb205422f8d40819f033c76a8cfd111229d41df8e911a19033e76a80cf1112117c67a40cf99fe1ea43f740578ff601d424680cd019e09d440a82f105c2107c1ee83d90cba20ac1f883d513fe28040f28679077e1e2c02b84b30d790b8600585fa84eb20541708275111219746b8427585c2357c178825f04c209d46b5850107023ccc81c8671042e0d4a170c81505c219747648d4685c320547648d40819f123406782e10cba29b4174c3bf1d223402170c48d19ee0f940058c02819f0b841748889019d0ba667b8cff05ea1ea43828bb304e21152170c2e1083e3b246ca8cec85c33b2467540cd80ea12343fd80cd05c21c7440a82e9073e0dac38e8a8d1ad20efc3d487051c8e2f54214c18f003d0e7e2e18d9285d30b8440a871d05d2359c1b5c8891af50ba640a871d1a9e1c7440a861b1ac2107c1ee84f11b3a1194214888c85c327341b5843504f20e7c6c58e81032a064c17482e1047e0af4251841f0826240438a44a384f2273453589c51f2638ec3628cf90bd2195c316443599f61ffc538436b86d609e47408193054a06bc21a8ee119d606b400582151e06300221ac279032606bc74082a50e0a33fc0d6800b042a3c0c606436b99f633c44448ee11a210cce67d8d030df629c2066c075091a1fec066871d1ae619746b340cf8cba341a066c0cd04f23a040c982a5001606bc0d6821506d6197467e40cd99f619746814075819a19dc0678075019a31e413c8d8b032a0bcc0f7832118ed033e03a87fb18a901d606680750cee033a15fc5db0b4d033e40a871d1af101d606687fb057e19dc0678f9307de199468782791d02064c0ca8705054a06bc0f285db0cd606b41f4807500a50afe33b8321057e33c43268d8a857f0c8468782791b161c140ca86bf03ee176c37c8b04854f185c88040cf8cee29c46c583210efd03360668c6f019a033c526800b18c6176c40f8bf081cf3d5c80140cd819e1fec00580cd054e0bc454a8d4b077e3e4c1f7825f04ee176c1f5882b09e2063c08e80e6854f29b46768c051f2605541f785db07d60fa4278841d02320d44096908f15f9033600582a70e3a0bc412f8277057e03341f283bf1056063c073c01f1711033660e82f104be09c40aa84b11fb2033423480e7017a10d215fc25f04ee09cc15f83e509e50afe1998a38854f002c15f84a3054e130c1f28c0a898730048238ec319e9128e46b8cf2857f28d41f28a68855333c46848f3716010a9e67883e51811033e3fd800b054e0aa40678c4f18d607bc0ea8195098609e47618c6c819f002c15f80cf0b76134c24f84a3075d134e450825f05e63b2437a40cf89a6033c13c819503de31d2067cbef0dc212c47ec819503aa11a406744d38d9606540f786e1171e38345f642bf8bb60afc13c827718a62e34349849f0b761e34251cd9107de1b8a15fc6f90dbe0652154ca331496291452484b103de115c0ca81d508d2225c067c25b019d0a9e00587fb0c520a9c349849f0b7636441d7840701de00a41c18295029e02fa153c397014a0a9c39782a90e3a0bc440a825f185209c40aa8fd90946045a154cd0f04f23a040ca8193054a07940d785db035a08541548b03010207dc0318155180d0aa620488a700a50a9e27983d502aa3f6425880d105520a9c0be80cd0666134c13c871d1b160afc0ca819312020b8436e88808c53002c3148819113620545ec8ec90f5220ea40cc89f05e2205440c825f208e09dc7648be28c5318a4397cd050e3a20546b646298c520bc440a872f04bd18a65dc825d032a064c15281e5035e18a4204805500a6206c2d681ad114f01d4797481b9b2242142a8c5511bfd18a65dc881b11c211bc68481f70c511b8e36f8e8315a6075476186e2914b342c451cf211605228613b8b92913f227c13b8bba913f1c1483a489b976a1ea47618d0687ab0f5453644f3946a205451d433382aa400c7ec84b109e60ccc066489784ee28c244ac5e30df1224e2d685b10d1922462588fd908b611a4278905f017d223e1df8f931faa0ee2446cbd511122f9c445c8f71b251bee20f86fa9113107c7384887842a10743544885825a04923b0c8790ec237a22aac79d0aa91e6e1f7879a8fbb176c1f785b70fb920164028f209107176c37c41bf835a06fc83b4529893e1a4c6f4852910f110a62348428910308fc71d4877891e36742d783ae8e1f) (q (ReplayFast.packedGroup 6 0x2ce7c983ef08da176c1f4881f0182002c5c340b19aae0bcc6f681d503ae3fdc15281e5042a06fc5e6409b813602c42ed80b31aea210458f40b38036207c0058aca816328544208aa08137355c4208b10811f026c0088013011e02cc008801301621fec2ed8f930f160fbc1d88dde81672a4c5388a850bc6043c3918a2f0ec2002c2348fd91479026e3fd8d02811f026c1b5401b877e020400e8f93036631941f7801b07d210741a88e7907720d5404740b18ff633c204dc0b10ff60aa2020c013002214947a283ef0082026c0598279032a07bc6c582df1c2214b41d08d50816709e42ef8e9f162641b4590409b81660b0c04d8d0a85873d141f78b2f083a177c1a2827905863e4c13fc27f15f10b0e534906d14d909d613c8d0114de0f5c57f40b38166026c6828cf31ca206de0058c0a816709e41a28274808300447a283ef002601046a78f9315310106008801300823d141f78525016607bc0ca81d504ee0b7c7088bcd1f2616a2059c3ef03de2ca47418a9e80830104687809b9e8a102c597852506063d0418a86a3036d01067a283ef068a02cc538401380220104190855b00620a7c43d820d01361edc267801311320b0c1ea856d16f2210455443d5969e1a2c5aa42c385c22d4204dc011008221ec2ad83210062026c161856d0f8e2162161c2790a42156c1618a6f176e362c00582df180e04a409680ae85db004c3458898858709e401882759d2e2c0a04dc55b006221ec13a809b06420b0a13acbb916023a5c684409b8b52285474b8a988083010404d801104ea0b8413c8e9f05da1c7c3988aa885db1cc455642e196ea1c7c5be42759e8a10245bd82791d3e2aaa020c09b0022010413a82c304f21f1c74f819503de1cc459342c3858635ec17988411fee2c8c3538bde858707bc48981d5032a0bcc39686a70bb616dc4358b2a84eb3d141f7840900ce09d413c8827032909d67a284091651026e0088041013609d413c86e50e62133c0ca427584ea2d442f1853b0a5e0b8204dc011008209d417682c301361b94680409b8022010413a82ed058609e437286510e62083457e86550102004c3d58899026e026a161cd031ada14ec1618b1e85db004402082ed04f20f5437283d70e622bfa1ebc25d03260a940d781ad001608546038e7920c6400a1eac2ed00221cc413c8e970dca002c56384b108ae11a4704801708660e7e28d906685db0044176836b8ff63422176c04104ea0b0c3988b010bc608a4170cfb10fb6084c7c6824f043a1a447dd81ac85871f7479042759e8a10241a28b531e8a10241f78b2f083a02cc13c827515fe09fe73c825d032608543f542759e8a0fbc20488a281672c047908d088083010405981528473287438f8a2282a7033c13c8d8b032a0bcc0f78a9c819f2a8438f8a98816701047a28409153e09e474f819503de284a020c041016629b443e8a92816702cc353853b145229c453787ed14e902ce058807504f221c453740b180ea09e4438819503ee283a03ac7fb14e1015e53a8131154101067a28409068a29c453786f1141d004602b8c5f0082004402b8ed5105a34d2020c05700822d7a032c3b708b50106020801100ae019403a80b10166033a068c4131a31033e05889d71a4a34547c9878b02a6348a058ca7914ee107c7b18a7c80eb015c032804100ea033c6928d2111ae3452032c0650082015c7708d3d1112349a032c04100c9020e0058c108083004402b80b100ae34d402b80110082020c54081ef039e075417b83210c9a34ec4ee8f9302a61e2a020c057010603445ae804116b1034602b80830022034468b8a7b077e34b44ed839d0f16054c6954217810207b474f803f0e8a006a0a9c1ef1d563dcc1fc8191058609fc315821704323692068c0d11a3a044646b8d3881a329fc2e28a768107004402b8083016325244a28b5d16b607bc75581d503a60644161827f05da08e438340838022015c0418d350bb61be42db886b1619020e482890314fe29f40f78eab1ee6064413e827f042e086438a401180ae317c008805716bd010650c8f3516ad004602b80110082020c66f8ed5111233a2041c0830e9a349c05880cf883e033668e83bf069a34ba058c65d14f5020e22f8d2711123b2432e8d308083004402b804119be299c672841f010633741df8f3508263382041c057002201040418ce119be22242db8d9319d1020e32e8cde8083015c02080831a4e222405880b3883e104c68e40b194ee2a0c30d8ee914f9020e02080571a4e22242ee8eaf0c3634f2020c05700ca01d40208d171a420efc7488d2a8083010443484b1001626a479c8c1080eb29e453f8a7b118629da032c0571a5e015c693841f09fe3ce41eb84690dcd010632e8d248023004402b8ce6802300442f18ec3045243fc3ed81e303ca0c6c0c88fc10fc50046008805700822a0469a85e3064234e468e888f0f1612a4234846109e234f4471883680832a043ef83210a7601945e18d331612010470b4065864214ec03a8065156e1b6c70b40659c7e2f1a008c06500ae2a040088d2f00ae178c041906d21fe002c0f28c0f032a09c444840838bc6346c44784b100162192008c0831a362ef40088d168107110c3c5406580ae2a040328895161216dc2b483ef0db63a0a032c0571502019444a8083100a2c1a041c0830bc643fc3ed800b0426) (ReplayFast.packedGroup 6 0x176c06785b70e62002c4358ac882a71efc424414790d62c2a067c14701ce054c0f780cf032a18ac7ec41538e622bda073c0e71e41051e6728d3b03de033c0ea8669200504be3108822821f212c03040578036004c53f8a7b14f22a0c34585db00ae299c1c980cfa00613c437e884880af176c54190ff04521f6c29d81e304260b7c10e86a50cd9006e00980111f0a2a0467385d91a4e3d1437c83ef00ce2c32009c0570036004c067810f16ce185c39e410f9daa043c5b880f301362da2087ca1b0136288a079c3bf069a3e4c1db90de819f004c22f80570036004c7648b7101362dfa02bc0570036004c5b68ec310a901a60d78dc880af006c3fd8b528037004c008801b00ae033c22f841f0c2e0f742788e5500d21e3a067c075083e185c1ee84f11caa425423487fb019e2ec47748bb6819f09dc2114075883e3c9c21840578026006c008805700ea3b546b581cf0c2e0bcc42081d51fee097c0f7818f001610e45e981410729015e009801b00ae185c015801080eb185c015c0d7118d006e0088013003601d4067802b083e0f641f7806901e6107c1ec806907de043c17981d503ca07bc33c805502822f62087ca971ae220946a640f39bce2f72067c0110026006c03a86150056107c31183d907ba3b2406785d901e62a4450089ff1a8e0efc1f8878b08fa1af2079cf631a9216ca067c41f00d100ae76a841f07ba13f427b83d907de188c0348399019e27b4015800b183d033e2dd8de70166002c5c5402b896205f47ec802b0d7902ce2588fd91da21af203ac01b0026004403a80b3019e352c6bb8a9510820bcc3c5825f16423fdc23482711bd22f72067cec31a7e356c544816103de244c3c58b15032a1d5c5e840b39daa02cc6b582f304be3fdc0ea818f1a8a2f5c547801f877e007a059ced50166176c6a88a9b103e03060058c2a816707bc0ea82f30016176c6ac8aa3103e30ba03ac01b002601d47648d5f0bb635dc42086f9164101d603a8ec91ac6176c6be88410df22c9203ac1ef122607540ca82f304b6002c7648c2f0e922fa200dc01300361fec03a8d05011f107c1ee84fd1a2501d603a8a6d1d920ba46764075883e0f641cc8ec919e5006e02b801100261fec68285db021a29cc00d8b030df233cc6328f9301822eea00dc5db003633cc01a8d0b114a3a5c1f782771bce2eea020c2550971004e009804100222dec03a808f0f8e2dfa047c76b1556002c0a340138026004404780110082004c059841f00d20f741ec84f107de043c20f80f31aaa104c067410f90ee2f92034c27707ba0654278825f05be074403440f3821e03cc6c984db1aa903ce1cb80f31115043e13b819304ba06bc152825f035a0b7c005812e8167004c008808f0ff6343a009c0b30082004c008810f04f2362c740819305be0bcc15281af035a002c6b5812f9e0a148c249812a821f01040098011151a043c6a1878b08d23c346b482f31bda21440ea825f054a07940d98754821f2a344f989f7002204340878b1900160cc461181b117a9043e420863b1ad203cc5ea40b38026015e3fd8cfc80830044020805716e22dec13c81950326097474f81e5035e0a940d68aab044641dc42f812d0ce62cd204dc4fd1c560edc1ee40578082015c03ac279032609740d782a50fb206b202bc7fb16a10106020801100ae107c03a83d91aaa0fcc1cc8d6c80af0044009804100ae026c13c819503de35142e28d5a8137350c6ae8a8d0f160efc2348733042e1fd458c405780ae107c03a87fb066633c202bc05704f206540c9825d047e0af46c58349064e02cc04d86e519ed026e46b809a81671b94675409b9216241c38a40418082004c008809b04f206540f7808f1ac5026e02080130022026c6b3841f07b20fbc1ee84f11af207bc0ea85b705be0eac1d78e110aa204a204dcd6716521dd46bc404180820044047801319fa1b94020408f883e01d66c582df04f209741528193035e0f74278812f0359015e3fd8cfa8083004400980410ff6340c67d84bb1a2101067c28d0e8027004400980410642015c03a80b3016208e203ac05716ce148451083bf01362d4a02bc05700ea023c19080b102a5023e1908d570e3e353a03ac2790a42064c12e81af054a362c0d6800b05be04ac0bb87f280af01d404780570f3a02c453940578642015c058c5db201e239a04dc81d0c79015e13c805710fa27345078901032a064c12e81f303ea0af46c582eb0e29015e53a85e300ad023e03a8521011e1e74679408f84f2026c372827f083a36b203acd5500ea1e74687407580ea2ca479b836a8083004c0088041011e02c417080b3021e2dcc38f8b6e821f235c3e38a2281672da438f8b6281633d141f785df01622d9c8368f93143502c67a283ef143e3e4c5b2408f8ff62d3450b8b5111ae2d22020c0130082023c0588279032a07bc6c582f31aa617146b840b1811e004c00880b10166176c2e286e5021d06ce6669076821f29b446e8f93176a03061f783b08167004c04780b30dca33b2059c0130082023c05886e519ea33bc008801304f21fb45d8800b028221fc3e8885e816302c405988d70dca2bf479b8d008167171443e8a6c816302c43728274816309e474b86e515f1026e43e8a68811f023c02080130022043404d80b102a63e4c3c583ef016635d417985db04be3fdc1f480c10881))) (q (q (ReplayFast.packedGroup 6 0x33f2073c011022e176c07388831d72133c5a98b7716fe2dec4aa8aab0d16017687e880b1d3e0d2c192827d0be217b41fd805c81cf00442ed85b711063ae4073811b0182002c51f886b1599046e2ed80c30962400c278811b0cc605dc1f58dad080e107421283b902720eec0a5812f02c905de63a8ad910d6293208dcd7d154621ac59640e78bb606dc5398d0b01ce2c0a08bc619220102a6054801081a3050406882b1055a370413190691c22043e2bb817881a30044666907704160cdc19e8268815308a42ee88230fb6078c1838267199a043a040c011045217740f1830721fe1f6c29d82131f1a08744298690803313c437e8e828023004464b80111686004400c80a9000a020465080cd883e01d61ec841307e6295a00cc0110bb602a403a88e707de00640028c991f26296a03ac0cd015201d400c80111932002c0028c390bb63fb4658826104be0a9415d86f31922391c1c0905b065a08540d681af17f60e0410c8e47046e05544db89a7195a296c08b84f50e261ebc1df801d20b103362ee82290a920344337800b03c60b7c1858ecd01990346068801100ea123465088891961034600885dd0452152405480750032162400580050fb6155418d8fc51f8218140d686f30912172c6588c9917f6296c61c8779077e055443340a98022329c00880a9010201d400280d1077e172465040a98022020465380a90223002c5fd40a98bb6207c0028a5a80eb004403a80a90102186c067cca11dd232a2054c32100eb033c0408011003201d4002801b14a60efc76a8f35193d02060088019193101d664c8ca71d8600fe0028a5b11ae32b200cc005010200440888019007e01d4198845f196232b45ce86b9192101d60408011022202a401f848d19423c3c7f18075111213c41f78c91195e21dc3d78b9e810308a42ee801903c60b7c08887db05f202a4040830b019b018413082a510950206008831b06b60d840d686050b9616dc1d583ef1fc6328200cc00b007e02040548111002203340bb841f07ba13c408d8fe307de21dc0be8ded05e63c7c152825f03aa08540d681af08be00620becadf03f232320bbcca315c232743f88c88819b152411485dd0cde43fc06681e2810302a42468011022200fc0bb845f010105de008822902360bd413082a50fb643fc59981ac82372ba465181f9195502a601f85db023610243ad8f2f07d6163c054411b801600fc08d81478bb614842ad8e7511ce10942d28407027204be0bc837902a1046e01f81110236004415380819922020461b8c3b159e30cc75240819fda20ac295826104be085415281ad035e00642478537027a1e1408440198a0e10ec23f85ab0102006208dc87b04521f6c40190fe82233b8401fc03f019f0044653403f807e033c44180110016328420f8f9102ee2ff2068ca5d0976294a067c011194e00fc34380111942107c1ec83ef001616dc0598bfa81073e44658403f807e004420f80831c162b9a041c011195100fe0088083019e328c64d8ae114a6020401f8c8905e637b400581d7054a2fdc10a81ad1fb206bc2348ef1003900fe0088549001643fc5fb81e5208e400c01f848d09e22212067c011019e03445738cb10fe232a2068c0111921033e11487db21fe1624066c21305be093c06640838022328400880cf010629546458ae302220bc4068411195c6322c7528ca4810717646488083001604447a283ef15ce32a42748a5a822329043d88beb023639dc80140838bb23b24178825f0016044422d845709e211a41f580831b610446258878281a330d47a283ef0cf23a0a067c2290fb643fc2c4821305be069c066c7e504c10046002801081630b2c2e9401b883e0e647f1401384ee3a5a008c01316be006c0098011083e033454080d10036004c00880b11501033620f80cd150102c64128d1c8023004c00880b1019e185c0158d26819f004c693801b002634745408d2f0bb6207c0d840b18036004c0088a81019e349c0588d1c819f004c00d8a811a3a0444697401b8036117c0678013001634bc0bb8c18819f004c69380131502004c69a85db003616ec009886b0df22c3200dc01b019e0044097800b028d04be009817d025e34d40f78ce682fb033c009801b002243fc0f2800b025e051e1e98331091e19fc7048ec11bad04be69c8e17178d033e009801100363b8409780cf0366051c0df817d1a4506fe2ad8031053e083436381be82fb07bc0be803106621ee20bec1ef041a07cc2ad848f0d3e05f470441f3853e1ee40dfc5210bb636b41f58425036a101c21984610d3a137c2ab41479a66349406b80310bb6051a0d9cce519be338c2ad8031175e38fc57b417d87de2122097c01110f6349a067c01114fe29e4541855b006221ec14f85a9041a284453e81f705d9006e009801b019e05f4696841f002234ac7058b07001604bc67081ef1c2e2f040a0887f0daa217a0bec0cf0036004c0be41b1801630620bec41f001605dc7c88c1a82ef3f8c1f785b70165033e0098d2f0026006c20f80111f0a339c69a8d391c1607bc586800b0e76400c70681d509e23b1c5e3401b8026006c6958d23108a176c80184f11fb236b41f584690107109402bc0170865006e009801100ae006c69085db0b6e1cc44358b068037015c00d8013025e033c6928cdf0d3e020c2db8fd91d6a2122067c0130022) (ReplayFast.packedGroup 6 0x1745fd803f00220174015861f0f5a3282015c02b002200fc02e873707a6002c0a980668057002c02e8bfb007e004402e861f09a200ac22f8ca100cf187c17f800b083e32c43bc8005085e296c3e28b9d01d21f5c1ee84f1105d00fe02e8b4300ba326402e811100ba004401f807500fe0204034832100ce3242034c0691911020603a807f07a601a4648407f825e324203ac07f00ea187c0408321019d02060618ca10bb630e465887e70702047410a84f1022901d620f800500e901fe002861f019a00ac650403f80ba329c02e8b430022017464c807f1942176c41a803e80ff006c64c406380ba2d0c02e8ca700ba0044031807f00ba00440978c910bb6045c65680051952044452d8e0d173a1a9c57381f10032400a031c05d0022018c03fcca1083e1cdc041406380ba30e400880a919620734088405d80220174031807f010203045b38b6d0db22dda060c61f00550206008805d00c6032c02e80c100c6020400840c181820044031805d0197187c08d40c18022018c060805d00ce2d4a060c0110a3e017203fc01100ba187c03f806308be2ddc5bd842f1d422cd203fc063002201fc0978b5280ff01fc1e9806300220174040c06916a501fe031801100ba187c03f802b025e2d2a03fc01100ba018c0608b4b00d30c440b2406380fe004402e806300d2187c01587bb0ede107c6a88413000a2a6a03fc01100ba018c03480cb0c3e002c015845f09da309461580050b6e02040fc83dd159a13c403f8f4f05a6023a065c01100ba018c034861f0056117c002842f0f76107c3b78d7917c22a6c14080cb1ea9018e034801100ba018c005861f1d6230aa031c01100ba01a40ac848d00c6187c08c84a91e9e13c40bb40639b26187c75880631ac50566190815909523d3c278861f0e1205de08e8eb105ee35f20acc3210232187c3844119839e0462071c61f1dbd030600880c100b901a6008800b00d204bc605801100d204bc02e861f005605642548f4f01c633f20acc01100d204bc02e861f005633f420f8d0b02b23ba467941598c3e00142178a731776334c065c6d707b901a6008805d0016056403480cb18160596005861f0452177408a84d51ede166c78985750c8904567a785330ff9032e0348159002201740058067181501a60ac801100ba187c065848d00d212a47b78f4f0b3613c478985750c8a3c3c67e406980d233f420f8e711a2501a611480690c3e41241528e1f0cb2333431240cb82b2004402e861f118e019c0b284a91ede3d3c62a8d1308d213c40aa811d05be0b941778e1f07120a9413886470196064c0ca8d0f047e04520b2c01100ba0564033811918a90566008805d0622364c30f81591dbe33cc2e08d0a82b30c841888cfc82a710c426a86948233187c82482a5213e387c32c8271063a064c1ae87e28183187c3d640818102387a047c2b1055a06a41e8806080ff202481d4069859e215a033c18b0182211a031c61f1d621ba46f58b2500c60a9484f8e1f04e20b7c0c9806903ad018e0f28155209214c425481d11e9e018c278807f02320f6c0968a0880bb023c033805d1abe35bc41280e7800a2a52059c0950971023e04783530166023c25880e71c562dfa073c08f00221874073811b9d622dda073c08f00220c445a940b3811e019c5b6408f80ba006c033801100ba023c2e28d670c321eea047c06719fa023c08d8d6b0022030c25884bf0a9204bc24684011ce5023e188801080cf019c04780050022176c02e806701ce02cc41a8d77152a35bc6b983bf0e3207bc5ee8e4702c231bc59081410eb6207471940b38c3a02ca073c01100ce039c6828227045243fc0608589035a07040c440e786223412060c2290b121f6c11385db055a099c03085f9118d019e02e801100ce171406085db1ca2039c30c8005103e2a7a073c0e7118d019e02e801100ce030483781b68183176c00588351859019e02e8e5100ce017400880c10bb6400c2808005103e29340978a72818312c42ed80c1111e052e0028aa2818320d4688406780ba004418880670c3a36bc0738eb10181039e7588e510b85019e0058c0b1ca23b0c687405d80ba352c02e8b6700ce01740738d4509763562097c2290bba3c52073c0110622039a033c05d1a9601740338b6681a33334030406780ba004409781530022052c068800519e62a1c00585db0e9e116c2788dad07d610941f7813900ce050458940d19ab2318c679866301a1054e097814b0bb620d45e78cf31aaa0a040ca81ef1aa1052e2ed822900163c546ac8c63039a3072097c23d01cf18746798eb11aa103460058c1c8153176c75c405d800a0172040c2df2055017602e8b7100ba0204047c00b184d020602e808100221cdc054808f0c323414059ceb11add023e00880c3011e12340408d05152a35bc6af8d7303de056470b8b2101a22f72054c01100ba020439b85db022e34146b78d771ae61a2c2db81528103004411485dd0622020478a848d16e20c44047cd5f111235da02ec0050152039c02e801116da16dc6d78b7f09fa400c1a9405d8152023c073801100ba1864764800b0f7616ec059405d80221cdc02e800b0b6e02ce05984bb185d02ce7f183ef016501766b18d6b1ace017408dc00b1849017634581ef13f2391c8018e0d03aa017424684f117ae0b7c7088b1a811f039c0088737011e)) (q (ReplayFast.packedGroup 6 0x100e208826c84130f4c1898879051e0a240d181410806128420a820908530154211c26d0415082643c8141074a1034045816b20d20494131820901c910561e0800c881f385465e440387a621e40a085a3092a203a1fdc25504ae175a1fcc59d0b2a0fc6293813887af0504069812487ab05e40008c1284db0504028825113a10356135842d05a237a4273826d034603546dd80011c620a4c7ba808c87a3050430e8619078609941848de9085a139c25085930b3e15142a686c31d7e01421e1c1411c2241a42bb85270b3a15142a3887900a2034c0108c128627050404f830f05fe41a42bb85270a8a151c43c8de913a20b5c14481fd062601842d883771e29090630f81410abe090440843c18346032a1dbc4850282148406f84bd1e9d0c8e6f4887905ae0c8c3b08dcd066a1fda1b5c5b906d50ebe8368cd8874f097c238825c860f008425c419b81b209a20a4c14907060de410f8297038a066a07ac761028237a443c8379066a202407a810e8483171c392830f050a1ce43fb418b8316162c2f18415089a1fa403081fd04810bee0da8dba855f0acc13740e19d061cac5a240a78d320bec18385e3014e1ef430f80030eb60be42c3844d00c2038486182ae838737840f78702823b16e408e41bf8d16239208ec1bf0239068e0a0828b0386068421681a305b6087c184838704d1048e0008b44821f04a40878122872b2dc41ca8005002200dc0088b7b037a381c51088d716cd0e560088359051a0a1c1ca82b1073302c4030439580220a341438359002202c4870823100c1047683e8299093e0ebc08e8692872705046f4842d09ce12842c9859f0a221b0c069813887031834266408f968a187c0088359070206f478385b90f660e4c8499091050e023a1c9ceb30bce19821c0cb4506ff00dc00842c7858e0dfc5bf8b3d05ea2d140de8e8f1c510dfe5a282c70c2e16f45b08b3b083207947238db5168d0dd611890e086d708fc12243638b7e0c9c7ce903f0d1a077414e42c7968a10dc008423d8b0e00aa09fc485027d06d616b82db034100c601881b5096a10ca114c5870eb60be420480a1101907a60dc8359058e0a2c1ba823c83170bec1448388820f0d64083415b819643fc11481e903c5041e0dd8ea31b8a06b415b81a081f7032c87f822903d2162201dc0a70a2a1a6417d818b0076168c21086b3024e112c224803301f6041c07e815a81f70bec07d815ba136056a01dc0a700760d5c226435b844216220dbc0611f8a06da1abc61f031613748618032855f12d415780e486ab1a3c2198d82828b39d429088e7084204e40a2841a848342a41208f7886a7000453240c79cb242f40638dd486a33a2c7768dd4869b06143cd81828697109c11286068457050406f852104550c8e0a08001000e1c3a149c14113a2014404a829285c701ac04984d902490a4e105885d1ba5005e0c281ff0306101c20185e305260c8c00b405788060b8c02b40178bc606dc21283c105c6005a1a4c5bd0ecd0d162ee8293054d0d062f19072866716e431088c680c71cac2dc806286633d145978525062a3d0430084ac80bb145402e41b58a4206d4230432d8b7e40fc7ce807505390c9e2d885af20110716011804e816316e40e283d10c2602c2192c2210a9e42a42c481fb0c490c4e187867b1f06117217fc30f02510bbe0aa835085db0ae413442eb8b720a0c0e481a0847708ec0ea42778006000413b42e98b7e1e4c19f82e085cb37f429342e19f4a3e9c1d742d3850e40ea167c00304ed0776051830f0a9e3e7433d90b903ba0d8c03042cb86ae1742164d0ad0ff21ff2161c84f1e9d053610f814d00c10af6030821f216909be184826e857711e431842a983960e9c71142778396388c83283cb1b061a0c2c884c8821316f413b8108854f096c0a9403f81fe167401f410989220a6483e86170ac2042405e427f81ca03e4359869b011509f6224860884ef124414c802d01b602f2125c6211b6907760fd819f0496077213ac2f51d1e115211ec23d215d099e14885370341096e0ff83011f15054e11081e302a6077a10ac2152101070e14585af04d609b41ad81410b8e10b406c857b03863702122c1412116384211fc2971bf108f68358dc08473018409a823782da41a2113c21f033d08762348e4c842f3a6c85b83c900c1044606685b906ba044406384fb033d0856138906483eb15cc7df41f38bbe1e1a0e8c00702821d740e78001094e06ca0e7c40d02250736102821f026a07060b49068837f18542df849f0d2641f414c8f0a82b316fc0ac41b78442182a0d9c879098e37a20a7c38301de053c16b80be836315d430541a78a6613020c9c4c10d350626185842d01fa01820bec26b217e09b20bbc0690a72390c1e184a682cb001c015415b844218220acc1590a720ebc24d83c482b3101c20183c50ef5054e0fd814786160182097cd831c46164426b411d8b9a0d0432540318062051a08dc3970fa504662dc82c8810b091404241178b3e103a08ac0cb02b50446066837e819f1594441404988960122066c1c90f21027604e80108197002400840a98b161a642788f888107164c3b24081862638742868ed280ff13f4376407586021662034c403080e019e25380170115018e2b4868f080610cc226805d884a36ca01fc48501dd00ae643801180ba2d0c01f80630016) (ReplayFast.packedGroup 6 0x122c242809705c6014405a816f011611240b68077009e001c00084910a463d8481480810282036410f8291085a06d42d6892681b321fc36a40b5828201cc2458485012e0b8c028804f000e000404090691e960494197807d03b20d7441e409780e61214245808102820ffc06c8149016a01440108097085a022c19e85171c220494122836d03b6160406ac1d90c1502d60a480d501b2000c1ff80730916123c2c881a3016a0054208843f04f902d62488485010205048348125066e145c093810303fa062405a81a4834702040d19069066e0d740ec831883473dd43f9414981aa03640018073092212142458081028212e418380f5038a0094216808b0a2e384425e833508ce0a6c2d780dd85b2175206ac0d900e6122c0a080d513a203d40e2839081ab03640a4800307fe01cc2488485091602040a0820106d6021c28b808b012e014429a81270892037483487f301aa069421640dd86c21e8a06cc0d907fe01cc242848b091e02040a0800d0106022c07a81a319960814100820706d613c40b4906906320d741b080dc82d3034c0b487c30859068e03984850916123c0a080d90106022c07a800d07fe12440408147085a04dc6e682d91b021f8430880510112175a0a3c08101ee034c83483370206050e0fe814682070cdc7a8831881b3002c002801107fe01cc24884850916123c04081410106022c07a820101b103d625c844b13a1036e00883710102050406cc207010e0dec1c3823107363702039c08100e60c8c07a8879005a036c72a8617218615c4260407380e637a40a082011b36218c14b832713a20d8c081883880e737a443c82d7028201cc25c89d104ae112c09285170a1e022c3c2841080e737a443c82d7010203640a180090646001c0398dcf033200a42ea41439bd221e416b8141028600440cb821f070e06061bb81ac8287036478680811bd20cf4122850f0a2e13c443c82d70282003406980f920d2022c18c84fb06c2332c06ec5791bca111430440d99e1a02046f4833d048a143c28b887902820004001802101fe01440458dfb0892021c1bb80d520d20d8430440d58f4a1822043c319021d02061e080811996021c29083b72159021e0a08087061e0bfc18990690aee40742c481fd040601dc3f98369069e0182043c3c1010e03541bc83830512050c17e8ec501a60bb2043c0810782332c06e82550782068c0a0808720d2050c09282df0612146c0c0802b01b2093c1c98cd904e20a14030826d07de08241358cc51f92333a135c1ef106e32f2127c141051e37a41358497063e01420c0c141024a144406e8001000e093c2168dc1011a0b440c0424fa0d20c240a0812502860a14030826d1dae024423d84fb00f902366f484990859021e0a080871bd210b4273808d07261284035840b00a102360a086190c6e09ac090808d009d021e1428289051e0a4c43c824f09722744035840b0942165427284e3010e0f44030907704de008c32943d1849e12e41498879051e274420584a109c613941fd424f852621e414782890346082c046826d049e094c288857707ae1282149c1a305120a140a080d30ace095c105808d06fa093c1298f61021e000403985d684af034c0a084b9060e01ac42f8dbb06fa3c2212ac14109e2384409282fd0612035414984b913a20f44205806b01b209ac142828f00c2025412a8257082a21e4069857d1b75105625084e509c6175a135cde9085a09ac273857e87af152c27285d687a30a4c25c89d1089613c470882fd01aa0c240a081250822164c2ce854d10f20f5c1ea429381020f0466584f1011b057470882fd03ca035416f8141024a3b4c1e080d9011a09c41478cd90413075465b8cbd197223bc65a408d885a09ac1cf808c81b31864132839281ab02041e081a30282332c20484288103068c06a83d304120c4c06c83d1010238d41e182fd085a0c2403082db0c321e846f4820b13a20e8c86842418416013a06cc0d5010210b40a085c70abe0364135420981aa020421681410c3e427c2e3855f01b30b4403040d5810237a421684e707a6050406c861f0482123c84f80d50afe0494278857881b30f4c04080d907a2186421687a104da37a41d181410412013c12790d0841309b46f4838b085a139c0a08021049a095c6e080d3024a0cbc35440d9810209ac13683ef071637a421684e7028215fc06c804f1b820924129857907b213c420e812500020054304408187a60504142828904120a4c2af8061010209b2149c61d04ca0f0a040c37d0412020405a83d302820a4c2ce85a30b2a03e4275841502f23b5c2c6825308220eb403c85ad0c0d10562ca859d1c3625f2149c081016a050478e8125052600040b38c1285270a1404080b507a63c740a081250526034c0a081251c22304c09c8e311ee90a4e2b38dd68413020405a8289050a050430f90ad0abe13c40308da704d9020614482850282020430f855f00c209b443c848b091e11a41e0827107a6068c2088099009e07940ca8c811dde320a040c87905120a141e981a302820c4c21882090002000c04083c304ca0c241498061082a02541d1804f049e00ca218c3130512068c2a6842313a1082643c83d3041210541448285028212540e7808b0eba05bc1e18125061215cc03080911dae092403e4415851e0a24142814107a212842af85a300c2)))) (q (q (ReplayFast.packedGroup 6 0x8e02a807301020504020802300ea013c0288207048a151c041841100ee146c713831f011a03fc0cb80df10f1020e2a38597080a149a03bc14100ea014402a80810046013c10382450a8e081402084110a360c7c064807701f205a421690690676039203bc14100ea013c02a80810046081c006808706f60e1c6e08197030101d603b80750046020402a836b0a8e112c020841080ef01d42c888630896008c020805500e602040a08393052e01dc0058005010e0df4050407780ea015404080230b22218c020807307260a5c12283e108f601dc00186970c8101de03a85911c46003203ac02300aa01cc04089d104da081c12280750142167c2cb875b0a4d01d602a8081004627441038245008201cc0a080031c4e008443c842d01fa12840cc88010c42205c1f185b28047050403a807700a2008c041407780ea000c0a080770b26151c09c407780ee081403a81411c4e0104039808d0522087c09a83771c2241a46e88535002a09f4208408380ee01d400181411c4e01040398021004a21e421680fd094213940cc85d480ef01d400181410972274407a8307038e008c04a8879033e04d407e8dd11b9501d6020814100ea01dc2ce85a31c66020c09c85250821020e0a080770b4638cc2ce808101f2020c21681cd04e212e482a819f0016372c6e882df04be330a03bc075028201dc04181cd13a203d4045854d0a8e21e412b8124810703dc148842c80ef01040398141182604e42a284a1053241f421682db1b8101d602081410a3a04942c08b2f010501060a085bf047e01d403b811700f6165428e8e11024a0c340b582fb085a0a4410f80610082089a03dc14100f6129c045887901f206ca03dc40d00a2113c29c40778b7e08fc1e482bd061a3844289851d078a0eb43ea83aa80eb16fc11f80550102091403a86a70a36056203ac12f010216fc11f805500e60914172859709e2050471983ef00ea06cc005807080eb02042df823f00aa01cc1e1831906fa41dc0a0824505ca165c71983ef09e2127c038800b01b501c61ed8cca80ab01cc0a0809700e201d403b849b011241a409283150616149c2cb80b50112050409284f1012e032c6658da702820224092809700e201dc24d807320d20c5429385750ae6165c03a80551c66000c03d408980e201dc24f80750102050405980030016034c0b5842d094e042c206820103fa373c6e6805101120b6443640b59b3616fc350821720a902ce03a809700e61cfc1e187a70b0205c403d807700e227441d2849f00e60204125407b80ea01cc04b873f0786076c06a407780e2020443c8de905ae01dc069856704ae14a472082030ec101de43c8de905ae41a4180830b0ddd01d6038809700e60504000800700ea01ec09280771002126c609407b812e01cc038807507860c0400385290282073c040816f00d6129c6cd876080ef01dc0398075012e0f0c0a081250a4e15cc2ba822f03b6182a03bc09700e601d41e181d9100d01d67a0831500ee41a2038c09700e6050405a807b10f210b403a873f1e820c0c18a82111c2241a414a851300e2128402885a3082101d603d842d10f2025c040814100ea02cc0d18301061604842ce854d0a8a12744e8826d024a360403082d90291048604b8797012e01ec43c80b303460c2c180842d00e605040fe8061052a12842d1880108220494080c06b00a102ce03a807b10f202d404b8073028221d404183f080eb01ec2168879016a025c0398141000201d41e1830b01fa0fe4250829500c207f405940fd8b26151409c407b812e01cc03d8001060e03f43a0807502860f0a03dc0b5012e01cc0a0807b0e7e020c09c8527100221d4609407b8266080c0fe809700e63c6403d8101031101ee78c8147016a048409981fd00f60b7404b80730282304c0d181db03b2052409285450a4e15cc0d84149816a0504609816f0291068e0398e1120d2151441f4189900201841858e10829301ac02881271c02022c22485d6826702d404b814113a203d40994147816a025c0a0820113a203d418381338822049e2ce854d182504860a080cb00124264100830710bd02d609080b50006025c039814110f210b409381fd0406018414a800710ea204c250412790f2025c4e880f50a9a1042090c0b501ee048418086ee8243034c83440b58616070204bc0730282178c04b80b51c22049431e8db3204e0d7c18084090816160404590bb02f2436c046827105f2217c0b481e5032a00aa05ac0970266178c28d80b502423de40f18fd303ca1fcc01581470207418421640b58a36144404b85e300e602040a0866f016a000c1d886a7063e436c06480f9011a039416682a7053502d604b80b521520804008800d20d2178c33780b5215207f404b820100560794830818881bf16442a58032816b41a418582df0bc619bc28d8097010205040ec84b913a209341f78409063e1a5c03080c9000a03fc0c4827105b213bc12f8cbe812f04cc2f180730282000400383b1012e11ec05a906901be01b40ec804e81bf160c85440b580ee3d842c44097812e0492039c081028201cc19085210456037c708812500020d7c41e809780f236ca039c081028201cc2458485012e0b8c02780b502de040c7088337024e3e6c1224127828201cc2458485012e0b8c02880b502de022c224807700f240d2081c14100e6) (q (ReplayFast.packedGroup 6 0x32605a80310bc641cc01880030bc6171466c85bd030e07940648ac507ca0d1456840c9808a04b471384530a0a3a145d6408584b6021205acf9314c902ce395800c810b0334048403181a6032404280d30166008405a8af501a602cc2f1803103ca0644438827319ae058471c83fd0aa617ba05ac0d30166178c0988cd9073e02d2064c72b168a178c06440d38e5600aa059c5e30e562d1405980c98262034c66c40b3998e0e5c0598c490bc641bc82e80c88167114c2f180b31ed22e92069c18d0196117c66885e3031a032c7648cdb00b20e5c7b48bad016a379c349807b0df20f2c66b8275073e0fbc0fb87c8819309d466d40b5998e015c6f340318062335c05980210e6a2bd2059c39719a202166638c65175900c666b81e10602077c6f88cdb1066239c73a852101ae0f9c244843f0bfa3364117839f04421a2c6618031198e02cc57a907f00420c7c015829f0f322eb4262865f119e234446e8085141500c61cf8030816700d4378841b0056167434d8fa10392067433a82ca81432bc40108ba6807300e40b18893091e156c28a80ef0f0a10cc07683e8812f167409f40958bba06da049c38b016102462ee8152811b17740ad4089864e0772043cfd10195020e04783948103072c2dc85d30c260aa203ecd9108121db4426407b819e2bd203cc3f703e217ba03bc39f00ad01d61c58383041e3e8a039cfa91dfa3312038c31f0d6501ae8378cd880ab17146634051801600243a1810f02f2164c0a8404f883e048a025c41901950106706800717e500f67ed8b4480473f3c2e840218102015401e84b901ea013c0108023085a014418390690d9e0284020837b00950106011803d085a0c1c25c814100a203d40408055009e41a436780a1000e20f2011c021009e00f407a89d10972015404080750a8e022c2bb9069082e1b341be8023060e012c05040238102013c01e802113a201d407a8547011601542bb90690046105c19a829b10f2146c24f84108043013c01e89d1004601cc040859d0b2a1e0403a8801081201c4010906900d621e424b8137008242ec83b406b804241a401e806b0f010086038804f007a1e0425c802300aa020420b83350d9a0a6c1be849720ee008443c40718f0201c403ac04f00aa02047088335048901c63c08073010200f402789d10972015423d880107c21fdc036886f0d99013e01e89d107de008c065804f0a4a3ab4665404f828204940288e11060a00f40278071004600f44e880510102127c1d283a305360b5406e4051807a03d44e884b91bd210b43c0854d060e022c0b7816b01420e2c6dd404f8282049401e804f00a201c643c806b85ae095a028ce11061a0c140a08125007a03d44e8802301021534028829b092e022c2088581165d014601e89d10a9a01cc1c5829520ee12842ca90ba809f0504092803d00d612e2025c0011c4101061bd8379004601cc040829b011900f601180550a1201540408141007a010408783370632216c027804b07de00f401180cb01020504020810f066e015418c836f19960f6c278812502721604120825300e9013e027803d0046050401581e500a238cc0108102809f00f401180cb01020504020810f066e015418c8597027213c42928ccb07b60fbc2114041807a000c020804f101201da027c02300aa013c01180cb00f2010402a803d06de02040a0829b00c2436c136825302d60c7c001814100e2022c43a80d310f101c62cf843f00ea0154039808100e101e6020807781a610b2038c52704890106834833700aa008c020804f8716082a020c02301960204834833700aa0c640a081250a4a332c278806104a215e201ec007007a0cf4000802300aa02040a0804120d220f43ae804f039e14a42538760809f0504020812500aa00040409069107a144c039803d009e00042d1809318260144250843f052a055c03e404f82820104092805500020204834883d0a261494027803c808300040a08041024e0402020c16f00e600f40a0804100e20f5404581cf012612840288295087e11240ab80758bb2181a038c04100ea000401e85a3009f008c02a80810282036442e8529080501060b780730046020401e833d00aa0504122852700d601441f0885d04a60d2a01ec001004601540a080071b820e2c1c1820a8047015403980810282008c000803d1c2204940b68167107a07440208205043e1d1c148842d0f02370c71484a100d615340284041807a38440a08023024a05b402a80010102059c41e830503a201cc4e88ed710c6049c0308291011900f6027802309e200f44e883ef001201c201ec03d0aee41a416f851d0b2a013c011800100aa01cc0a081e50012001c6658c1308d207542078cb6807b008c0008141007a16742a28007182500f601e89d1004601dc0488041009e01cc293808b0f020a4409a8237043d00f6011807701220104027800100e6151c6e5803d0a4e08fc7d1823880ef0104027802300020504028854700f61042020c023000201cc0a0859f0b46073c0498051000e10fc6098041094210b46e1907c809f008c0a080770a36013c2028112809f01dc288804f01160a5c3c04077804601540408141024a0dac03ac079165d013e011851101163f6c01187810a4a01cc148847b07c20104048806d00d6018443790688083050402780230522087c0b6837700f9) (ReplayFast.packedGroup 6 0x2400880311daa16f422f8cdb006e1d9c65f4031802e3b5401c846907421e2c018406d8012332a00bc0110c2e117c009806d002e01c4032c065196901c600985bd1b260dfc163807111123152038c61708be004c67a8ee91a19005e30b8017002216f40098ccb169631a46018d9302aa00141bf82a1021233fc535810519be2ecc17a80e90f8101b600885bd00da01c473e8c6880e309642de861708be004c6c98e690c9a3ba4360406d802201b46348071006e30fa038c45f000a0dfc62d8c57104a291a036c617002e00442de801300da332c6c9800506fe0a840848a79020a0b1c6088d29177e03a40aa8dd880db00442de861708be01b46c9837f058e3c3c2818d1f1dd234da036c011006e185c22f806b997e3ba46604011891a01540088b451996107c7388ed519b5013e30b845f00ca013a02ac00900a9019600987711995015602a8ccb00c7185c33e405d802632ea02ac45f198d013e0098cb480831ddc36c8af28073185c01c403b8c1a17b201cc46309aa4252019c5970b46431a009c08d0025005e7b5817308cd00562df868c8027005c0098ccb009e00ec00b80390066004c6658f9107ba336c27886151e320c5411680150255005e01c80330026332c00b8b45083e29947c88cdb01e63b246634017807600e400b80131996001c78c8cdb09fa141422d403b806600ec020901719b5011e03f8cca808300e4009803f8136332a01dc039002601746654039802e3342019c01719a200e464385b9007600cc66c8013199600fc39485c500e500fe2e28c40807700cc0098ccb0b7e0cac6244033807600e401f85bf006617740c381ff012203345d6403f8026332c0158f1919b6001c27e900317e500ee01c8cd900761714640403b806633642e28085174900ce01980350072336402a846f014a00ec020802a8077004c66585bf08b213c427e803f19b500ce57a80390026332c0318033040237c466d822f008d00ce0098ccb005632041178f19006600ea031ccd900c611bc05280390026332c035802b1e32385466d406380723364032806315ea00845cb806b81120cb2032c01319963f241f9811b00422ea201cc18d0026332c01c805d9086123201cc05d013e178401c8cd880c72e940108aee80bb004c6658cdb09fa01940098ccb1f22336a026ccd71c162bd2023c4bb168900fe18a825b05c204a201dcf2319b500ce0098ccb07e6046c1008c8280630fcc0008a62802f005c0098ccb006200cc66b803b03f22d1201dc00102c22992018cc870bba1bcc66c80310bba00e60988cc2802f005c66340338b723ea457a40318026332c30f86bb002f1c3400b402d80422bd2012c42f1745005e22f8cd90026332c66185dd0b6e236466d801720fe2bd466b83f70ed1005e2ee8131190d004e07d8017004a01740168cd7175a01ec1aa882300c608f430f8013198500b607d8cc7002e03ec016861f00620afc66c403181f600b400b832119b602a466b402d81f6330c00b80fb004e009407d8bad04f6005c016852101f60c8466d825f05ea3122016c02501f6005c1908cdb0bc6162c1f38cd919ae330c5d6868b04f60aea013c67719b1009600b802d0a4203ec0128587168a00c401383ef205e1acc20e809717fe2bd462482ef14c9009e07d8031004a005c01c8026805b009400b8031007203ec2f183eb07de009e05a8cc6804b178c00b8003006200fc02e86b3008e11242108321004a01bc0ef4025802e00c42f18003007e00b402e86b3008e111c2258001007600943a98033004e1e841e640338066360405c40478326022a012c003000200e42f18025028900fe0018001007216540a2803e8063005c33b806b002e0c8401880010042178c0268485017602f419f804703be39fc38b83570fd213e2023c04d002e011c1ab8d81079e00ca026c04d002d01ae00b803101fe013602e8070805b0f9c3b1802c806303ec00b804d001a00c431e85150682008405386b30eb6086c24284b501f2185c05e813d022a0dec3ac827e809b3f6c018c587002e03ec018804d0816101410181fd06420d0401085e3001a01ac30b806d0c3e162418d835f06f63f0402e8095053609fc1ef8477017d01b600b80fb001a00c4026820300ba088418f80f7090a02ea035c21b089a11cc233403180420c842f181df1cfe00c441480530e2e10142c5861f089a062c10d800c806301b434b8562804b164c2cb851b1e59005e00b80fb19a1005e07d8016804706ec0114017802e178c41a8cd920de005c663803108a60094035807d061e312203ec3110bc6057c7bc85890b5e09240518213004201f2035c025062200c422985e3021a16dc03e806b05be3de42c48f5f01470de41c1833d068602e4134819b057101ae18885e30b6e336c0128db708aa0994430828506b5009601880d3004a16dc6db861915ea2eb466c82811d2e335a012c31108a6178c79784090c7a1cac06285bb014608a42158701004a0ea2018c031198e005c2f1883500d5005e00b8cc2806306140ff803105d60c92018c277030a07942f1817b07de16fc804801715da03845304017802e178c01885b920120fbc0c18cc715ea0ff466b401780620324663827708a6096401880c9198e02cc0038b45030a07ec0ff81e50bc616fc80480170f922bd41a68e83144e099c0bb84250129005e00b83310665))) (q (q (ReplayFast.packedGroup 6 0x3b8400b80330b7e014c257861f1985014e019845f002e11a466b801719b609c47d98cd88087184430440338002005c0098033199601ac0ae85210086331465a8aef10423102021c0170066332c7ed800102ba142c20d844b0892148428a8321084e176c02180151981010e03781748067000400b803319822bcc3bb8cc48067000402886d9002b005c0178aec8003010c003861f0002005c01980530b7e005425782b508d209c45d68bff002e3d545324053802e321c024861f1d6200c2019c033002e332c02486d900a3005c6634049802e335a019c001002e05747ed84270eb6159428a8521089a00cc00384850086187c3f480eb02fa01240ba8233044a1e5481e4043800e004401ac017198500ce00b80070022330c00383210cee05742908515084e176c00b80130c3e027c0be8033050e0534119860b06ce3ee470f40338026187c04f80170f3e010c15c4031802e0172012c45f002e3364008801318fe32cc66081ef1c2e009200bc017019616e46c981bd002600c40058419034200440f280330042339c69e8e4718bd00c600b80cb0b72364c0188035008b024468e4035802e032c005807e8063005c0188b0d072e34d40178d1c8067002c00b803300260044065807d19cd00ce00b80cb012e002c15b40178c3e002c01a82b1055a0114060801701960b4c0048005035606a403086b50146016402d826300a2087c11390bd0b5a00cc16184110a2e014c439805480b7002c02280cb006a187c0d582ad000a028c02c80090d6a0ac416980610352030400b8389056a021c70385ad04a61c9c16140598c860a2c36980b9017a16b408f8485034e3d3a022c0cb008a0024047404580b20dfc022800b006a0ac4156838900be0e3416485e500b60264030405f800a0ce40f4405b808a0e2401a82b100260e14111831d010e17642f94045806a0ac41568287051a0e62021c37906f60acc04a4039802632e465a802f15d500d670f909f0da2032a017c0351d4a00bc726847908ea00d40f883fd0096010c022832902761bac390805a806b00d427880390a4241340098cfc8073012c0098c54806b0874856803507fa000c042403580260044673402f843a0ff41ce802f00be00d434483bb005e0ff400985f103ee15741fe86890bd618342f881f70c2e118c84a85710c2e173c26f84c1057e00e202fc0131a1d00d601780131a1e4254009803500960eec1df861700be148423185710b6a192432784df04e2130474b80398072059202fca4501020afc246402f87fa07c40228e4d048600bc2a1875f0e420ff4021805b83e238dc2f7402f83e20ff402185ef1d4a199c33483fd073a0ef47a6802f087a1adc29f817f00be016c71b874b0d920ed42b7404b80e2002c0388089009602a4055861f1afa07c46f5808d196102ae00880890096032c0468d36815301c430d8da9019501c60258cdb00e2332c05584691c9a335a038c04b00e1022604483210166022430d80a88167022430d80130ea233e2054c0131dd233f2044c04b0026344a025c3f501120bdc7528cd70016012a044c04b00160172025c03500260044025808919c60ff41ce8f930776299c65980810195022600882f71c8e202c0f281f1192a1064660404b8096332c02580350026022405483fd01663e4c1ce8a5f07760202059c04b011202a41fe801318fa1f2c6c28735174102a60098cb881130bdc75282f70c3e202c8388c828097022472381e5009502260098088814f00241bf40a3a18636ea04fc37b07060c747c14099866e021a04bc617057e00e204ac2a302f9015612680991f8d00ee00380108063002c00840278372089a008c0271b26004401380130062185c06581bd0832068413881e504ba0a9403e8d0f1a16344c345803b0c6900c600880cb004e06f40d082711e0e00c412e82a521c217dc01187b28063117c00880cb004e00140098055006229cc6858825118e33f2018c0110196009c73480310ef901d603a90bd1c0e3e543428e0306fa3b2a048c01300ab33cc02a8d58810b004c042408d83e20ff471c85ef07760e02044c00514e6058468540859f2629ca03fc013037a10647038ecf0d0901f68708e870831009e2dc80cb0023004c65d801100fa009c1908cdb05e6362c643407d80ba0c8466d85b90ecd01c666d861b0cf90046008805d00e2018e2dc806280e716e473e4071990e336413c819500ba07bc66b406d80aa032a035cccb00cb0c8466d40638ece10dc66d4055837a16e4307404d9996107c026404f8056000452740398022002c76a85bd002e117c0098cdb007232fc3b38cb480733b5466d8ccb002e01545a286f7002632e46608215083e104c5314017806e117c0658cc70196332c06586d919ad004600b8011007200dc06580628073004401b80110072185c22f80cb19023ac466240118022013c01880170c2e117c035804f007216f476a876719b5013e00880170072013c065845f00ca32fc22f806d01e233144898ba480db336c38f8cc480cb185c3a88ee91daa330466d8af305e600847fb8ba8809f032c30b845f0ee6320201cc04f0196004402e80318c2e117c018909508c6145c08c865b098100c60de85bd000a117c24182cb0c7e231200bc01319fa332c06580370b7a364c6b583491a4d004600b806d002e185c22f8013002200240324011802e) (ReplayFast.packedGroup 6 0xc06581bd000a16e40078359152a28c46328a87006e42f47038f9501261a142a0800d85620032007c005002629cc0078003000a004400a8a311daa2a7c237827b1db23f64317825d05ce3a2426582c0802b003c036814a80230004073400f800a2a02006c0cb001e4382001c003001a032c009909308320a640498684801b000c065909304e2003414b85b9019a0044013400d8002000c0659093051634bc001800d0196424c14582990b8a34e2006c0030196424c145800d1a39004612e82a506e9003e11880d080070004668800d198e003c00180110b8a336402e8c871daa210466d400f801e330a008c003001a331c0c685c519b20a642de907d035e3bec1df8f9301e600741f7803d1995000e0068cc7001e330c000805d0006029400880a100e63112008c011199603cc00d835316890046001805d0b7241c42e2876719b2185466d400380ba003c661800119a22bd400680210022000c663401185e23122001c021000631241f28bfe8007030c0018007168a00ac0ea81d704be07ac0f3821904e6063c13082ab0e16007c47f88fb0e21003e0078ccb006200346638011190e00dc66c884308d63124866802c80230034663818d001e332c02e8031108612340108af503da1292007c00d198e00c42ed8835075d003600882770022003c0068011000a0f2c3498cd9002a09e402e8e9f15e90056009800d002200140e1868309360f2c34985b7041a009466b8cd919b61a7434588af07660ed445a82c51175003e002800f009d004600880cb001a06f400580cb0b7e004c703828b00e900460088c87000200c400a8177073e31242c9811d0f5a017400683510052336c31082f705161152014c4250bb61aac28c860b018e1a0200bc029007e00c200ac031002a00fc66d401580ba3b7c665801519ae07c41fb807907b2183444381d2802300340088af4802b003457a4011802632ec0f685b70022332c00a8cd9002e375c1d5849508660e7c0178c48802f005466c85db0b6e00341e38017005e31241cf80690f1900be723871d0053336c012cdaf1985005e0038fdb02ba380421984070a3603bc0a78028802b3b246f38cdb00ee0092008c00107a607b40c68031001a004c0088b45108612340038bff0a0a12fc80184f109fa202c74f8cdb05be3b240948fd9041a33641a3862b117500461e9804d001b000400880cb0042033c2468ccb001a001c01885051bdd003600a83ef0022032c0678ccb0042123400680210022032c2db8017019e123400a83ef005e332c2ec86ab1e76182a017c0cf1996164c2db8013048e40c466d8daf0bb21aac18b81f50026091c0678ccb0c06184c11a835d001a164c7568fbe802b00840678011091a032c6658e0908d23ce401840118002008400985bf047e03342a080170b2600440049093037a1064005809d05320a2c74580150f6612fc11886b121c2371c1b2802f080218842c285f51d5d00be35886ad0ae61a0200acd91016e393a008c02f19b604742df80170b260d4466c80210026029462487890022005414582f71df23752017c5bf002e033411f8541004207cc66586af005e11a40188f39189100c60008cd0805f04742c983511c860fbc79d85d91c860fbc30581111d5a1a0200bc5a100ce129c74a40118002004c1508401188600441c78c3d19720bd40df40118002310c20080131966004c150801111ca1a2c660401599762eec1b980ca801b40c466d4001801a012400b802f0c2e00046658ee900a1003600b8cd9009200c400681ef002a005c0178ccb00721b6401a402f809200e400b802f0bb61bcc66c8065002e00c4345824315e900be018800d002e176c3798cd90642336c019802f00421f34624403980020142019c0311d420032000c031002e16dc6c98cdb001a00043d6861f0065000600b85b71b26336c0068001006700e40244001802e332c019801708be336400682810b6e00045a28d9319b6107c66b868b07ba13c437f8630806716dc270802f802e2eb200aceb7001b000400b802b002a187c0178017001a331c00b8001168a0fb466b402fa0e2332a006c001005616fc00a861f095e120424382b505060a1c22f80130f6a00bc006809300c20acc70f853d0f2a435c25b808b0ab2010a006c017000200ac167800c805f005c000802b002a0b3c2df82b505060a1c22f800d0c3e024c1578060802b00040158017006a018c018401185e60bdc61f40018002005c00a801119b6186c01d8cc109a23b7c0254011805e00cc00b801519060004579801319720044662804110823302008c01708be336400980010066005464181c30b6e385c5d484e1000e0044660402f8066005c00a8c8300022bcc0098cb9199601ac0ae85211062311a00ac0310066005c64380170002004c0e18015199601ac0ae8521004b075417b8c48802b004c00b8001038600cc1e98025091a00547238cda802b00540718013002e00040e1801500660f4c012848d10562bb43e78ee119b5009600a80330002005c017805319b6186c003802480a7005c01cc71f198500be00980170386117c66c861f09a2336c3458e45085e385c5594015802e331c01780010076005430f8039002e00cc7588adc806700ec0194039802e00e2025c01715e633140258c46802b005c00a8cbe8067005c01985bf00a60ad466140538066)) (q (ReplayFast.packedGroup 4 0x540658009037a381c138800b000a000c00d8d2f178e2d7c60c84b1015e08ec801856b025a0b7c278812918bd006e06581bd002a381c138801101960974152807c802b000400880cb0b72005473380a7003634bc3b38d768037006c00a80a70196399c00885b9000631945f48767178d006e00a80a70196399c0224015800a000c004800b002a007400d8c651aaa383460e401d80022dc46af8d4b07da35ba00ac5db0002032c2dc81bd000a000c00581a104e200546b98bdd1a963d9c6134015800a000c00a801b97ca235c5e74015802a234c7068d54802b30748368c2c8023000406581bd000a004c001801119ce34145dd87b50012344c04184bb19fa176c41a8093003a42f470387890d0900460018013019600140088015177600247338b531a2612ec0568cfd18aa176c1cf801b003b234c679401b80ae05ea00ac0011a09004600080131a0a000c0098bbb0002000c009825918ca00442288fd900163002008c0cb0b7206f40098003217a381c004800b1f2a0a740838fcf004643442fe85f70c720eec37c80110962302a008ce89077233ec20f8b7a801f14941748128800b001402e800514ca000c5d6803118ca331c1e5800f21a206bc0e58cd71e86321a007c0010d060f2c2db84e50c4e3b243198cdb0f5a011a002c0010026) (ReplayFast.packedGroup 3 0x80310002001c66c800500062eb413d846f1c1a3a2425583a6800f003400080071996002c04d8ec919b5001e00280010026000c5d6803100ba319466385b7019e01ec31d8c87071e39f47348cdb18920b7c00740058002330c000805d000a00240068001002a002c00885db019e2bd441a800719ae07c466c8b450032227200ac00b0b6e000400b40118002330c004800b0b6e00040188bff1b5e336c04d8e0d199617fc66c400b8002000c5d6800b001b0004018400b8002319466340098002000c5d64001819616e40de8f9500020d6401b80b1001a0182000c0010022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27349 : (runProg 6 (evenMask 217) (s27349,get4 s27349 0) p27349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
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
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h35 h50 h51 h57 h67 h99 h116 h118 h119 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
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
  have u52 := (R u51 (R u49 (R u35 Z2578 35) 49) 51)
  have u55 := (R u51 (R u49 (R u35 Z2587 35) 49) 51)
  have u59 := (R u51 (R u49 (R u35 Z2589 35) 49) 51)
  have u19 := (R u51 (R u49 (R u35 Z2591 35) 49) 51)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u175 := (R Z3752 u196 196)
  have u182 := (R Z3810 u194 194)
  have u186 := (R Z3842 u194 194)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s27349 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z5093,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1127,(R Z6635 u118 118),Z1127,Z1127⟩,⟨Z1948,Z7333,Z1948,Z1948⟩,(R u119 Z2833 119)⟩,⟨⟨Z354,Z5422,Z354,Z354⟩,⟨Z1327,(R (R Z6837 u59 59) u123 123),Z1327,Z1327⟩,⟨Z2164,(R Z7491 u19 19),Z2164,Z2164⟩,Z3154⟩,⟨⟨Z607,Z5983,Z607,Z607⟩,⟨Z1500,Z6979,Z1500,Z1500⟩,⟨Z2314,(R Z7668 u118 118),Z2314,Z2314⟩,Z3514⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6294,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1647 96),Z7174,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2436 112),Z4757⟩⟩,⟨⟨⟨(R u67 Z172 67),Z5147,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R u119 Z1178 119),(R (R Z6746 u59 59) u123 123),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u119 Z2006 119),(R Z7372 u118 118),(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R Z2942 u123 123)⟩,⟨⟨Z404,Z5459,Z404,Z404⟩,⟨Z1358,Z6882,Z1358,Z1358⟩,⟨Z2183,(R (R Z7544 u59 59) u123 123),Z2183,Z2183⟩,(R Z3208 u118 118)⟩,⟨⟨Z660,Z6048,Z660,Z660⟩,⟨Z1518,(R (R Z7020 u59 59) u123 123),Z1518,Z1518⟩,⟨Z2339,Z7705,Z2339,Z2339⟩,Z3656⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z6370,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z7215 u19 19),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2480 112),Z4805⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5213,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1215 32),Z6779,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2061 112),(R Z7413 u19 19),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2989⟩,⟨⟨(R Z511 u66 66),Z5506,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1420 32),Z6914,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2240 u99 99) u123 123),(R (R Z7583 u19 19) u118 118),(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z702,(R Z6118 u19 19),Z702,Z702⟩,⟨(R u96 Z1558 96),(R Z7090 u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2363 48),(R Z7743 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3763⟩,⟨⟨(R u116 Z1024 116),Z6454,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z1844 u52 52),Z7241,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u116 Z2665 116),Z4926⟩⟩,⟨⟨⟨Z320,Z5266,Z320,Z320⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z6807 u19 19),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7443,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R Z3101 u123 123)⟩,⟨⟨Z557,Z5743,Z557,Z557⟩,⟨Z1472,Z6951,Z1472,Z1472⟩,⟨(R u112 Z2275 112),Z7636,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3437⟩,⟨⟨Z747,(R Z6182 u19 19),Z747,Z747⟩,⟨(R u96 Z1602 96),Z7127,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2405 48),(R Z7809 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3878⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z6538,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1905,(R (R (R Z7285 u59 59) u118 118) u123 123),Z1905,Z1905⟩,(R u113 Z2725 113),Z5060⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z5104,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1142,(R (R (R Z6684 u59 59) u118 118) u123 123),Z1142,Z1142⟩,⟨Z1957,Z7340,Z1957,Z1957⟩,(R u119 (R Z2838 u115 115) 119)⟩,⟨⟨Z375,Z5433,Z375,Z375⟩,⟨Z1339,Z6856,Z1339,Z1339⟩,⟨Z2168,Z7504,Z2168,Z2168⟩,Z3158⟩,⟨⟨Z616,Z5998,Z616,Z616⟩,⟨Z1504,(R Z6987 u118 118),Z1504,Z1504⟩,⟨Z2319,(R Z7679 u118 118),Z2319,Z2319⟩,Z3543⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6310,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1651 96),(R (R Z7186 u59 59) u123 123),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u48 Z2458 48),Z4762⟩⟩,⟨⟨⟨(R u67 Z176 67),Z5160,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R u119 Z1187 119),Z6752,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R Z2025 u99 99),(R Z7389 u118 118),(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z2962⟩,⟨⟨Z472,Z5468,Z472,Z472⟩,⟨Z1372,(R Z6896 u118 118),Z1372,Z1372⟩,⟨Z2189,(R (R (R Z7559 u59 59) u118 118) u123 123),Z2189,Z2189⟩,(R (R Z3236 u55 55) u59 59)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z6062,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1522 32),(R (R Z7034 u59 59) u123 123),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2343,Z7711,Z2343,Z2343⟩,Z3708⟩,⟨⟨(R u67 Z970 67),(R (R Z6396 u59 59) u123 123),(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z7222 u19 19) u118 118),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u112 Z2485 112),Z4810⟩⟩,⟨⟨⟨Z288,Z5226,Z288,Z288⟩,⟨(R u96 Z1229 96),Z6786,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),(R (R (R Z7421 u19 19) u59 59) u123 123),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2993⟩,⟨⟨Z531,Z5601,Z531,Z531⟩,⟨(R u32 Z1431 32),Z6921,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2247 48),(R Z7605 u19 19),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3337⟩,⟨⟨Z714,Z6127,Z714,Z714⟩,⟨(R u32 Z1573 32),Z7108,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2377 112),Z7751,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3830⟩,⟨⟨(R u116 Z1030 116),(R Z6474 u118 118),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1859,Z7247,Z1859,Z1859⟩,(R u116 Z2672 116),Z4953⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5277,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1301 u73 73) u81 81),Z6819,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2136,(R (R Z7466 u59 59) u123 123),Z2136,Z2136⟩,Z3115⟩,⟨⟨Z567,Z5879,Z567,Z567⟩,⟨Z1478,Z6958,Z1478,Z1478⟩,⟨(R u112 Z2285 112),Z7642,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3454⟩,⟨⟨Z762,Z6190,Z762,Z762⟩,⟨(R u96 Z1606 96),Z7136,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2409 48),Z7816,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3882⟩,⟨⟨Z1098,(R (R Z6562 u59 59) u123 123),Z1098,Z1098⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z7292 u59 59) u123 123),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2754,Z5065⟩⟩⟩,⟨⟨⟨⟨Z158,Z5116,Z158,Z158⟩,⟨(R Z1146 u118 118),Z6720,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R Z1971 u118 118),Z7345,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u119 (R u116 Z2872 116) 119)⟩,⟨⟨Z382,Z5437,Z382,Z382⟩,⟨Z1347,(R Z6864 u118 118),Z1347,Z1347⟩,⟨Z2172,(R (R Z7510 u59 59) u123 123),Z2172,Z2172⟩,Z3176⟩,⟨⟨Z622,(R (R Z6022 u59 59) u123 123),Z622,Z622⟩,⟨Z1510,Z6998,Z1510,Z1510⟩,⟨Z2330,Z7686,Z2330,Z2330⟩,Z3614⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R Z6330 u118 118),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1655 96),Z7199,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u48 Z2471 48),Z4775⟩⟩,⟨⟨⟨Z187,Z5184,Z187,Z187⟩,⟨(R u119 Z1192 119),(R (R Z6762 u59 59) u123 123),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2038 48),Z7399,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5473,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1397,Z6903,Z1397,Z1397⟩,⟨(R u35 Z2204 35),(R (R Z7566 u59 59) u123 123),(R u35 Z2204 35),(R u35 Z2204 35)⟩,(R u119 Z3257 119)⟩,⟨⟨Z677,Z6076,Z677,Z677⟩,⟨(R u32 Z1533 32),(R Z7048 u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2347,Z7717,Z2347,Z2347⟩,Z3733⟩,⟨⟨Z1001,(R Z6406 u19 19),Z1001,Z1001⟩,⟨(R u35 Z1770 35),Z7228,(R u35 Z1770 35),(R u35 Z1770 35)⟩,(R u113 Z2515 113),Z4859⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5253,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1241 96),Z6795,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),(R Z7429 u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2998⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5650,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1445 96),(R Z6933 u19 19),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),(R (R (R Z7616 u19 19) u59 59) u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3394⟩,⟨⟨Z723,(R Z6150 u118 118),Z723,Z723⟩,⟨(R u32 Z1578 32),Z7115,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2387 112),(R (R (R Z7761 u59 59) u118 118) u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3859⟩,⟨⟨Z1044,(R (R Z6488 u59 59) u123 123),Z1044,Z1044⟩,⟨(R Z1866 u99 99),Z7265,(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u116 (R Z2676 u115 115) 116),Z5007⟩⟩,⟨⟨⟨Z334,Z5298,Z334,Z334⟩,⟨Z1307,Z6826,Z1307,Z1307⟩,⟨Z2150,Z7473,Z2150,Z2150⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨Z590,Z5958,Z590,Z590⟩,⟨Z1483,(R Z6964 u19 19),Z1483,Z1483⟩,⟨Z2295,Z7649,Z2295,Z2295⟩,Z3460⟩,⟨⟨Z771,(R Z6214 u118 118),Z771,Z771⟩,⟨(R u32 Z1636 32),(R (R Z7156 u59 59) u123 123),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2428 112),(R Z7826 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3886⟩,⟨⟨Z1105,(R Z6610 u118 118),Z1105,Z1105⟩,⟨Z1925,(R (R Z7305 u59 59) u123 123),Z1925,Z1925⟩,(R (R (R Z2759 u50 50) u53 53) u182 182),Z5070⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z5143,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1162,Z6737,Z1162,Z1162⟩,⟨(R Z1975 u118 118),(R (R Z7351 u59 59) u123 123),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u113 Z2928 113)⟩,⟨⟨Z395,Z5441,Z395,Z395⟩,⟨Z1353,(R Z6875 u118 118),Z1353,Z1353⟩,⟨Z2179,(R (R Z7529 u59 59) u123 123),Z2179,Z2179⟩,Z3194⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z6035,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1514,Z7013,Z1514,Z1514⟩,⟨Z2335,(R Z7692 u118 118),Z2335,Z2335⟩,Z3618⟩,⟨⟨Z927,(R Z6350 u19 19),Z927,Z927⟩,⟨Z1723,Z7208,Z1723,Z1723⟩,(R u112 Z2475 112),Z4799⟩⟩,⟨⟨⟨Z262,Z5203,Z262,Z262⟩,⟨(R u32 Z1206 32),Z6769,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2047 48),(R (R Z7409 u59 59) u123 123),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2979⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5492,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R Z1411 u123 123),Z6907,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R (R Z2236 u99 99) u123 123),(R (R Z7573 u19 19) u118 118),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z692,Z6098,Z692,Z692⟩,⟨(R u96 Z1548 96),(R (R Z7066 u59 59) u123 123),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2351 48),(R (R Z7730 u59 59) u123 123),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3759⟩,⟨⟨Z1016,(R (R (R Z6442 u19 19) u59 59) u123 123),Z1016,Z1016⟩,⟨(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),Z7235,(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163)⟩,(R u116 (R u113 Z2552 113) 116),Z4906⟩⟩,⟨⟨⟨Z300,Z5261,Z300,Z300⟩,⟨Z1254,Z6803,Z1254,Z1254⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7437,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,(R Z3078 u52 52)⟩,⟨⟨(R u67 Z546 67),Z5720,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u96 Z1452 96),(R (R Z6944 u59 59) u123 123),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2261 48),(R (R (R Z7630 u19 19) u59 59) u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3432⟩,⟨⟨Z737,Z6166,Z737,Z737⟩,⟨(R u32 Z1582 32),Z7121,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2401,(R (R Z7768 u59 59) u123 123),Z2401,Z2401⟩,Z3864⟩,⟨⟨Z1070,Z6502,Z1070,Z1070⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7273 u118 118),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R u119 (R u113 Z2718 113) 119),Z5042⟩⟩,⟨⟨⟨(R u67 Z344 67),Z5306,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1316,Z6831,Z1316,Z1316⟩,⟨Z2156,(R (R Z7486 u59 59) u123 123),Z2156,Z2156⟩,Z3139⟩,⟨⟨Z595,Z5974,Z595,Z595⟩,⟨Z1488,Z6972,Z1488,Z1488⟩,⟨Z2307,(R Z7662 u118 118),Z2307,Z2307⟩,Z3465⟩,⟨⟨Z775,Z6254,Z775,Z775⟩,⟨(R u96 Z1643 96),(R Z7166 u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z7846 u59 59) u118 118) u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z4743⟩,⟨⟨Z1115,(R (R Z6621 u59 59) u123 123),Z1115,Z1115⟩,⟨Z1936,Z7317,Z1936,Z1936⟩,(R u119 Z2821 119),Z5083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z5094,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1129,Z6642,Z1129,Z1129⟩,⟨Z1951,Z7335,Z1951,Z1951⟩,(R u119 (R Z2834 u115 115) 119)⟩,⟨⟨Z356,Z5423,Z356,Z356⟩,⟨Z1335,Z6838,Z1335,Z1335⟩,⟨Z2165,(R (R Z7496 u19 19) u118 118),Z2165,Z2165⟩,Z3155⟩,⟨⟨Z612,Z5985,Z612,Z612⟩,⟨Z1501,(R (R Z6980 u59 59) u123 123),Z1501,Z1501⟩,⟨Z2315,Z7670,Z2315,Z2315⟩,Z3515⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6298 u19 19),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1648 96),Z7177,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2437 112),Z4758⟩⟩,⟨⟨⟨(R u67 Z173 67),Z5148,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R u119 Z1181 119),Z6747,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2007,Z7374,Z2007,Z2007⟩,Z2946⟩,⟨⟨Z405,Z5460,Z405,Z405⟩,⟨Z1359,(R (R Z6883 u59 59) u123 123),Z1359,Z1359⟩,⟨Z2184,Z7545,Z2184,Z2184⟩,(R Z3210 u118 118)⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z6050 u19 19),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1519,(R Z7028 u118 118),Z1519,Z1519⟩,⟨Z2340,(R Z7707 u118 118),Z2340,Z2340⟩,Z3658⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6374,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1749,(R Z7216 u19 19),Z1749,Z1749⟩,(R u112 Z2481 112),Z4807⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5214,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1218 32),(R Z6780 u19 19),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),(R Z7415 u19 19),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2990⟩,⟨⟨Z512,Z5537,Z512,Z512⟩,⟨(R u32 Z1424 32),Z6916,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2241 u99 99) u123 123),(R (R (R Z7586 u19 19) u59 59) u123 123),(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z703,Z6122,Z703,Z703⟩,⟨(R u96 Z1559 96),(R (R Z7093 u59 59) u123 123),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2364 48),Z7745,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3764⟩,⟨⟨Z1027,Z6462,Z1027,Z1027⟩,⟨(R u116 Z1856 116),(R Z7243 u118 118),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u116 Z2667 116),Z4929⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5267,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1281,(R (R Z6813 u19 19) u118 118),Z1281,Z1281⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z7451 u59 59) u123 123),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3105⟩,⟨⟨(R u67 Z558 67),Z5744,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨Z1474,Z6952,Z1474,Z1474⟩,⟨(R u112 Z2279 112),(R Z7638 u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3439⟩,⟨⟨Z748,(R Z6184 u19 19),Z748,Z748⟩,⟨(R u96 Z1603 96),(R Z7132 u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z7810 u59 59) u118 118) u123 123),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3879⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z6542,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1911,(R Z7286 u118 118),Z1911,Z1911⟩,(R u113 Z2726 113),Z5062⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z5106,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R Z1143 u118 118),(R Z6686 u118 118),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1959,(R (R Z7341 u59 59) u123 123),Z1959,Z1959⟩,(R u119 (R Z2839 u115 115) 119)⟩,⟨⟨Z377,Z5434,Z377,Z377⟩,⟨Z1341,(R Z6858 u118 118),Z1341,Z1341⟩,⟨Z2169,Z7505,Z2169,Z2169⟩,Z3163⟩,⟨⟨Z617,Z5999,Z617,Z617⟩,⟨Z1506,Z6989,Z1506,Z1506⟩,⟨Z2326,(R (R (R Z7680 u59 59) u118 118) u123 123),Z2326,Z2326⟩,Z3572⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6318,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1652 96),Z7187,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u48 Z2459 48),Z4763⟩⟩,⟨⟨⟨Z184,Z5167,Z184,Z184⟩,⟨Z1188,Z6753,Z1188,Z1188⟩,⟨Z2030,(R (R (R Z7390 u59 59) u118 118) u123 123),Z2030,Z2030⟩,Z2965⟩,⟨⟨Z475,Z5469,Z475,Z475⟩,⟨(R (R Z1385 u19 19) u59 59),(R (R Z6899 u59 59) u123 123),(R (R Z1385 u19 19) u59 59),(R (R Z1385 u19 19) u59 59)⟩,⟨(R u35 Z2191 35),(R Z7560 u118 118),(R u35 Z2191 35),(R u35 Z2191 35)⟩,(R u119 Z3251 119)⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z6063,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1523 32),Z7035,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2344,(R Z7713 u118 118),Z2344,Z2344⟩,Z3710⟩,⟨⟨(R u67 Z979 67),Z6398,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z7224 u19 19),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u112 Z2487 112),Z4811⟩⟩,⟨⟨⟨Z289,Z5230,Z289,Z289⟩,⟨(R u96 Z1232 96),(R Z6788 u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),(R Z7422 u19 19),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2995⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5603,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1432 32),Z6929,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),(R (R (R Z7610 u19 19) u59 59) u123 123),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3339⟩,⟨⟨Z719,Z6130,Z719,Z719⟩,⟨(R u32 Z1574 32),Z7110,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2378 112),(R (R Z7752 u59 59) u123 123),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3831⟩,⟨⟨(R u116 Z1031 116),Z6482,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1860 116),(R Z7252 u118 118),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u116 Z2673 116),Z4955⟩⟩,⟨⟨⟨(R u67 Z331 67),Z5280,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R (R Z1304 u73 73) u81 81),Z6821,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2144,(R Z7469 u118 118),Z2144,Z2144⟩,Z3121⟩,⟨⟨Z568,Z5883,Z568,Z568⟩,⟨Z1479,(R Z6959 u19 19),Z1479,Z1479⟩,⟨(R u112 Z2286 112),Z7644,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3455⟩,⟨⟨Z763,Z6194,Z763,Z763⟩,⟨(R u96 Z1607 96),(R Z7147 u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2410 48),(R (R Z7817 u59 59) u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3883⟩,⟨⟨Z1100,Z6566,Z1100,Z1100⟩,⟨(R (R Z1922 u69 69) u97 97),Z7293,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R (R (R Z2755 u50 50) u53 53) u182 182),Z5066⟩⟩⟩,⟨⟨⟨⟨Z159,Z5127,Z159,Z159⟩,⟨(R Z1147 u118 118),(R Z6726 u118 118),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1972,Z7346,Z1972,Z1972⟩,(R u119 (R u116 Z2873 116) 119)⟩,⟨⟨Z383,Z5438,Z383,Z383⟩,⟨Z1348,Z6866,Z1348,Z1348⟩,⟨Z2176,Z7511,Z2176,Z2176⟩,Z3181⟩,⟨⟨Z628,Z6026,Z628,Z628⟩,⟨Z1511,(R (R Z6999 u59 59) u123 123),Z1511,Z1511⟩,⟨Z2331,(R (R Z7687 u59 59) u123 123),Z2331,Z2331⟩,Z3615⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z6338,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1656 96),(R (R Z7200 u59 59) u123 123),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2472 112),Z4776⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5185,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u119 Z1194 119),Z6764,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2039 48),Z7400,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2975⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5483,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1398,(R Z6904 u19 19),Z1398,Z1398⟩,⟨(R Z2212 u59 59),(R Z7567 u19 19),(R Z2212 u59 59),(R Z2212 u59 59)⟩,(R Z3260 u123 123)⟩,⟨⟨Z678,(R Z6082 u118 118),Z678,Z678⟩,⟨(R u32 Z1535 32),Z7050,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2348,(R Z7724 u118 118),Z2348,Z2348⟩,Z3735⟩,⟨⟨Z1003,(R Z6410 u19 19),Z1003,Z1003⟩,⟨(R u51 (R u35 Z1771 35) 51),Z7230,(R u51 (R u35 Z1771 35) 51),(R u51 (R u35 Z1771 35) 51)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z4868⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5258,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1242 96),Z6798,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2083,Z7431,Z2083,Z2083⟩,Z3052⟩,⟨⟨(R u67 Z543 67),Z5658,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u96 Z1446 96),Z6934,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2255 48),(R Z7617 u19 19),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3395⟩,⟨⟨Z724,Z6158,Z724,Z724⟩,⟨(R u32 Z1579 32),(R (R Z7116 u59 59) u123 123),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2388 112),(R Z7762 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3860⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z6490,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1871,(R Z7267 u118 118),Z1871,Z1871⟩,(R u116 (R Z2677 u115 115) 116),Z5024⟩⟩,⟨⟨⟨Z335,Z5303,Z335,Z335⟩,⟨Z1309,(R (R Z6827 u59 59) u123 123),Z1309,Z1309⟩,⟨Z2151,(R Z7480 u118 118),Z2151,Z2151⟩,Z3132⟩,⟨⟨Z591,Z5962,Z591,Z591⟩,⟨Z1484,(R (R Z6966 u19 19) u118 118),Z1484,Z1484⟩,⟨Z2302,(R (R Z7650 u59 59) u123 123),Z2302,Z2302⟩,Z3462⟩,⟨⟨Z772,Z6222,Z772,Z772⟩,⟨(R u32 Z1638 32),Z7157,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2429 112),(R (R Z7830 u59 59) u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z4733⟩,⟨⟨Z1107,Z6617,Z1107,Z1107⟩,⟨Z1930,(R Z7307 u19 19),Z1930,Z1930⟩,(R u119 Z2815 119),Z5071⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z5144,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨(R (R Z1173 u19 19) u55 55),Z6741,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨(R Z1976 u118 118),Z7352,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u113 Z2936 113)⟩,⟨⟨Z400,Z5442,Z400,Z400⟩,⟨Z1355,(R (R (R Z6876 u59 59) u118 118) u123 123),Z1355,Z1355⟩,⟨Z2180,Z7539,Z2180,Z2180⟩,Z3203⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z6038,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1515,(R (R Z7014 u59 59) u123 123),Z1515,Z1515⟩,⟨Z2336,Z7694,Z2336,Z2336⟩,Z3619⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z6354,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),(R Z7210 u118 118),(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,(R u112 Z2476 112),Z4800⟩⟩,⟨⟨⟨Z263,Z5208,Z263,Z263⟩,⟨(R u32 Z1209 32),(R Z6774 u118 118),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2048 48),Z7410,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2984⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5497,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1414 32),Z6909,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2237 u99 99),(R (R (R Z7576 u19 19) u59 59) u123 123),(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z694,Z6102,Z694,Z694⟩,⟨(R u96 Z1549 96),Z7071,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2352 48),Z7731,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3760⟩,⟨⟨Z1017,(R (R (R Z6444 u19 19) u59 59) u123 123),Z1017,Z1017⟩,⟨Z1818,(R (R Z7236 u59 59) u123 123),Z1818,Z1818⟩,(R u113 Z2556 113),Z4910⟩⟩,⟨⟨⟨Z308,Z5263,Z308,Z308⟩,⟨Z1255,(R (R Z6804 u59 59) u123 123),Z1255,Z1255⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z7439 u118 118),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,(R u116 Z3092 116)⟩,⟨⟨(R u67 Z547 67),Z5727,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u96 Z1456 96),Z6945,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2269 112),(R (R (R Z7632 u19 19) u59 59) u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3433⟩,⟨⟨Z738,Z6174,Z738,Z738⟩,⟨(R u96 Z1599 96),(R Z7123 u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2402 48),(R Z7798 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3874⟩,⟨⟨Z1077,Z6505,Z1077,Z1077⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z7275,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,(R u119 (R u113 Z2719 113) 119),Z5057⟩⟩,⟨⟨⟨Z346,Z5314,Z346,Z346⟩,⟨Z1317,Z6832,Z1317,Z1317⟩,⟨Z2158,(R (R Z7488 u59 59) u123 123),Z2158,Z2158⟩,Z3144⟩,⟨⟨Z599,(R Z5977 u19 19),Z599,Z599⟩,⟨Z1497,Z6974,Z1497,Z1497⟩,⟨Z2309,Z7664,Z2309,Z2309⟩,Z3467⟩,⟨⟨Z777,Z6266,Z777,Z777⟩,⟨(R u96 Z1644 96),(R (R Z7170 u59 59) u123 123),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2433 112),(R Z7847 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z4745⟩,⟨⟨Z1122,(R (R Z6622 u59 59) u123 123),Z1122,Z1122⟩,⟨Z1940,(R (R Z7318 u59 59) u123 123),Z1940,Z1940⟩,(R u119 Z2822 119),Z5089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z5095,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1133,(R (R Z6646 u59 59) u123 123),Z1133,Z1133⟩,⟨Z1954,Z7336,Z1954,Z1954⟩,(R u119 (R Z2835 u115 115) 119)⟩,⟨⟨Z365,Z5431,Z365,Z365⟩,⟨Z1336,Z6845,Z1336,Z1336⟩,⟨Z2166,(R Z7498 u19 19),Z2166,Z2166⟩,Z3156⟩,⟨⟨Z613,Z5987,Z613,Z613⟩,⟨Z1502,Z6981,Z1502,Z1502⟩,⟨Z2317,(R (R Z7671 u59 59) u123 123),Z2317,Z2317⟩,Z3536⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6302,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1649 96),(R Z7183 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2453,Z4760⟩⟩,⟨⟨⟨(R u67 Z174 67),Z5152,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R u119 Z1184 119),Z6750,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u119 Z2017 119),(R (R Z7375 u59 59) u123 123),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z2958⟩,⟨⟨Z459,Z5464,Z459,Z459⟩,⟨Z1360,Z6887,Z1360,Z1360⟩,⟨Z2185,(R Z7547 u118 118),Z2185,Z2185⟩,Z3211⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z6054,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1520 32),(R (R (R Z7029 u59 59) u118 118) u123 123),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2341,Z7709,Z2341,Z2341⟩,Z3672⟩,⟨⟨Z967,(R Z6382 u118 118),Z967,Z967⟩,⟨Z1755,(R Z7217 u19 19),Z1755,Z1755⟩,(R u112 Z2483 112),Z4808⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5217,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1219 32),Z6781,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),(R Z7416 u19 19),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2991⟩,⟨⟨Z518,Z5540,Z518,Z518⟩,⟨(R u32 Z1425 32),(R Z6919 u19 19),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2242,(R (R Z7592 u19 19) u118 118),Z2242,Z2242⟩,Z3333⟩,⟨⟨Z704,Z6125,Z704,Z704⟩,⟨(R u96 Z1560 96),(R (R (R Z7105 u19 19) u59 59) u123 123),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2375 112),(R (R Z7746 u59 59) u123 123),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3827⟩,⟨⟨(R u116 Z1028 116),Z6463,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1857,Z7245,Z1857,Z1857⟩,(R u116 Z2670 116),Z4931⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5272,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1287,(R (R (R Z6816 u19 19) u59 59) u123 123),Z1287,Z1287⟩,⟨(R (R Z2134 u73 73) u97 97),Z7452,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3108⟩,⟨⟨(R Z561 u73 73),Z5745,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1476,Z6956,Z1476,Z1476⟩,⟨(R u112 Z2280 112),Z7640,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3451⟩,⟨⟨Z749,Z6186,Z749,Z749⟩,⟨(R u96 Z1604 96),Z7134,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2407 48),(R Z7811 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3880⟩,⟨⟨Z1095,(R Z6550 u118 118),Z1095,Z1095⟩,⟨(R Z1918 u97 97),(R (R Z7290 u59 59) u123 123),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2748,Z5063⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u99 99),Z5107,(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,⟨(R Z1144 u118 118),(R (R Z6710 u59 59) u123 123),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1963,Z7342,Z1963,Z1963⟩,Z2840⟩,⟨⟨Z378,Z5435,Z378,Z378⟩,⟨Z1342,Z6860,Z1342,Z1342⟩,⟨Z2170,(R Z7507 u118 118),Z2170,Z2170⟩,Z3165⟩,⟨⟨Z618,Z6002,Z618,Z618⟩,⟨Z1508,(R (R Z6990 u59 59) u123 123),Z1508,Z1508⟩,⟨Z2327,(R Z7681 u118 118),Z2327,Z2327⟩,Z3579⟩,⟨⟨Z883,Z6322,Z883,Z883⟩,⟨(R u96 Z1653 96),Z7190,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u48 Z2461 48),Z4769⟩⟩,⟨⟨⟨Z185,Z5178,Z185,Z185⟩,⟨(R u119 Z1189 119),(R Z6759 u118 118),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u48 Z2032 48),(R (R Z7395 u59 59) u123 123),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,⟨⟨Z478,Z5470,Z478,Z478⟩,⟨Z1388,Z6900,Z1388,Z1388⟩,⟨Z2193,(R (R Z7564 u59 59) u123 123),Z2193,Z2193⟩,(R u119 Z3252 119)⟩,⟨⟨Z671,Z6070,Z671,Z671⟩,⟨(R u32 Z1530 32),(R (R Z7036 u59 59) u123 123),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2345,Z7715,Z2345,Z2345⟩,Z3715⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6402 u19 19),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R (R Z7225 u19 19) u59 59) u123 123),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u113 Z2507 113),Z4817⟩⟩,⟨⟨⟨Z293,Z5236,Z293,Z293⟩,⟨(R u96 Z1235 96),(R (R Z6791 u59 59) u123 123),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),Z7424,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2996⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5638,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1440 96),(R (R Z6930 u59 59) u123 123),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2249 48),(R Z7611 u19 19),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3341⟩,⟨⟨Z720,Z6138,Z720,Z720⟩,⟨(R u32 Z1575 32),Z7111,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2385 112),Z7753,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3832⟩,⟨⟨Z1036,(R (R Z6485 u59 59) u123 123),Z1036,Z1036⟩,⟨(R u116 Z1863 116),Z7254,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u116 Z2674 116),Z4957⟩⟩,⟨⟨⟨(R u67 Z332 67),Z5287,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R (R Z1305 u73 73) u81 81),Z6822,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2145,Z7471,Z2145,Z2145⟩,(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,⟨⟨Z569,Z5907,Z569,Z569⟩,⟨Z1480,(R Z6960 u19 19),Z1480,Z1480⟩,⟨(R u112 Z2287 112),Z7645,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3456⟩,⟨⟨Z764,Z6202,Z764,Z764⟩,⟨(R u96 Z1608 96),(R (R Z7150 u59 59) u123 123),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2411 48),(R Z7824 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3884⟩,⟨⟨Z1101,Z6567,Z1101,Z1101⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7302 u118 118),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R (R (R Z2756 u50 50) u53 53) u182 182),Z5068⟩⟩⟩,⟨⟨⟨⟨Z160,Z5140,Z160,Z160⟩,⟨Z1148,Z6728,Z1148,Z1148⟩,⟨(R Z1973 u118 118),(R Z7348 u118 118),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u113 Z2924 113)⟩,⟨⟨Z391,Z5439,Z391,Z391⟩,⟨Z1349,(R (R Z6867 u59 59) u123 123),Z1349,Z1349⟩,⟨Z2177,(R Z7517 u118 118),Z2177,Z2177⟩,Z3182⟩,⟨⟨Z634,Z6030,Z634,Z634⟩,⟨Z1512,Z7009,Z1512,Z1512⟩,⟨Z2332,Z7689,Z2332,Z2332⟩,Z3616⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R Z6342 u59 59) u123 123),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1658 96),Z7201,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2473 112),Z4778⟩⟩,⟨⟨⟨Z247,Z5186,Z247,Z247⟩,⟨Z1195,Z6767,Z1195,Z1195⟩,⟨(R u48 Z2041 48),Z7404,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2976⟩,⟨⟨Z501,Z5486,Z501,Z501⟩,⟨(R Z1408 u123 123),Z6905,(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨Z2219,(R Z7568 u19 19),Z2219,Z2219⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z679,Z6090,Z679,Z679⟩,⟨(R u96 Z1546 96),(R (R Z7051 u59 59) u123 123),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2349 48),(R (R (R Z7725 u59 59) u118 118) u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3739⟩,⟨⟨(R (R Z1014 u19 19) u52 52),(R Z6418 u19 19),(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨(R u51 (R u35 Z1773 35) 51),Z7231,(R u51 (R u35 Z1773 35) 51),(R u51 (R u35 Z1773 35) 51)⟩,(R u116 (R u113 Z2550 113) 116),Z4870⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5259,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1244 96),Z6799,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2084,(R (R Z7432 u59 59) u123 123),Z2084,Z2084⟩,(R (R Z3073 u52 52) u59 59)⟩,⟨⟨Z544,Z5693,Z544,Z544⟩,⟨(R u96 Z1450 96),Z6935,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2259 48),(R (R Z7624 u19 19) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3397⟩,⟨⟨Z735,(R (R Z6161 u59 59) u123 123),Z735,Z735⟩,⟨(R u32 Z1580 32),Z7117,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2389 112),(R (R Z7766 u59 59) u123 123),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3861⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z6494,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1873,Z7269,Z1873,Z1873⟩,(R u116 (R Z2678 u115 115) 116),Z5030⟩⟩,⟨⟨⟨Z336,Z5304,Z336,Z336⟩,⟨Z1312,Z6828,Z1312,Z1312⟩,⟨Z2153,(R (R (R Z7481 u59 59) u118 118) u123 123),Z2153,Z2153⟩,Z3133⟩,⟨⟨Z593,Z5963,Z593,Z593⟩,⟨Z1485,(R (R (R Z6969 u19 19) u59 59) u123 123),Z1485,Z1485⟩,⟨Z2305,Z7651,Z2305,Z2305⟩,Z3463⟩,⟨⟨Z773,(R (R Z6226 u59 59) u123 123),Z773,Z773⟩,⟨(R u32 Z1640 32),(R Z7164 u118 118),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2430 112),Z7831,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z4736⟩,⟨⟨Z1112,Z6618,Z1112,Z1112⟩,⟨Z1931,Z7309,Z1931,Z1931⟩,(R u119 Z2816 119),Z5072⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z5145,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1175,(R Z6743 u118 118),Z1175,Z1175⟩,⟨Z1977,(R (R Z7360 u59 59) u123 123),Z1977,Z1977⟩,(R u113 Z2937 113)⟩,⟨⟨Z401,Z5454,Z401,Z401⟩,⟨Z1356,(R Z6877 u118 118),Z1356,Z1356⟩,⟨Z2181,(R Z7541 u118 118),Z2181,Z2181⟩,(R Z3205 u118 118)⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z6042,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1516,(R Z7017 u118 118),Z1516,Z1516⟩,⟨Z2337,(R (R Z7695 u59 59) u123 123),Z2337,Z2337⟩,Z3620⟩,⟨⟨(R Z931 u81 81),Z6358,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R Z7213 u59 59) u123 123),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2477 112),Z4802⟩⟩,⟨⟨⟨Z267,Z5209,Z267,Z267⟩,⟨(R u32 Z1210 32),Z6776,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2050 48),(R Z7411 u19 19),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2985⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5499,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1418 32),Z6910,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2238 u123 123),(R Z7577 u19 19),(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z695,Z6110,Z695,Z695⟩,⟨(R u96 Z1556 96),(R (R Z7080 u59 59) u123 123),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2359 48),(R (R Z7732 u59 59) u123 123),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3761⟩,⟨⟨(R u116 Z1019 116),(R Z6446 u19 19),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u35 Z1820 35),Z7238,(R u35 Z1820 35),(R u35 Z1820 35)⟩,(R u113 Z2557 113),Z4912⟩⟩,⟨⟨⟨Z309,Z5264,Z309,Z309⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6805,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2110,Z7441,Z2110,Z2110⟩,(R u116 Z3093 116)⟩,⟨⟨(R u67 Z555 67),Z5733,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u96 Z1458 96),(R Z6946 u19 19),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2273 112),Z7633,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3434⟩,⟨⟨Z739,Z6175,Z739,Z739⟩,⟨(R u96 Z1600 96),Z7125,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2403 48),Z7800,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3875⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z6529,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z7276 u59 59) u123 123),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,(R u119 (R u113 Z2720 113) 119),Z5058⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5368,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1322,(R Z6834 u118 118),Z1322,Z1322⟩,⟨Z2159,(R Z7489 u19 19),Z2159,Z2159⟩,Z3147⟩,⟨⟨Z605,(R Z5978 u19 19),Z605,Z605⟩,⟨Z1498,Z6975,Z1498,Z1498⟩,⟨Z2312,(R (R Z7665 u59 59) u123 123),Z2312,Z2312⟩,Z3510⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6286 u59 59) u123 123),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1645 96),Z7171,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z7848 u59 59) u118 118) u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z4751⟩,⟨⟨Z1124,Z6626,Z1124,Z1124⟩,⟨Z1943,Z7319,Z1943,Z1943⟩,(R u119 Z2823 119),Z5091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z5097,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1138,Z6650,Z1138,Z1138⟩,⟨Z1955,(R Z7338 u118 118),Z1955,Z1955⟩,(R u119 (R Z2836 u115 115) 119)⟩,⟨⟨Z366,Z5432,Z366,Z366⟩,⟨Z1338,(R (R Z6846 u59 59) u123 123),Z1338,Z1338⟩,⟨Z2167,(R (R (R Z7499 u19 19) u59 59) u123 123),Z2167,Z2167⟩,Z3157⟩,⟨⟨Z614,Z5997,Z614,Z614⟩,⟨Z1503,Z6985,Z1503,Z1503⟩,⟨Z2318,Z7672,Z2318,Z2318⟩,Z3540⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6306,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1650 96),Z7185,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u48 Z2456 48),Z4761⟩⟩,⟨⟨⟨(R u67 Z175 67),Z5157,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1185,(R Z6751 u19 19),Z1185,Z1185⟩,⟨(R u119 Z2019 119),(R (R Z7381 u59 59) u123 123),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z2959⟩,⟨⟨Z471,Z5467,Z471,Z471⟩,⟨Z1363,Z6889,Z1363,Z1363⟩,⟨Z2188,(R (R Z7550 u59 59) u123 123),Z2188,Z2188⟩,(R Z3235 u55 55)⟩,⟨⟨(R Z668 u69 69),Z6058,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1521 32),(R Z7030 u118 118),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2342,(R (R Z7710 u59 59) u123 123),Z2342,Z2342⟩,Z3679⟩,⟨⟨(R u67 Z968 67),(R (R Z6393 u59 59) u123 123),(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R Z1759 u97 97),(R Z7220 u19 19),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u112 Z2484 112),Z4809⟩⟩,⟨⟨⟨Z287,Z5224,Z287,Z287⟩,⟨(R u32 Z1221 32),Z6782,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),(R (R Z7418 u19 19) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2992⟩,⟨⟨Z519,Z5541,Z519,Z519⟩,⟨(R u32 Z1430 32),Z6920,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2243 48),(R (R (R Z7595 u19 19) u59 59) u123 123),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3335⟩,⟨⟨Z706,Z6126,Z706,Z706⟩,⟨(R u96 Z1561 96),Z7107,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2376 112),(R Z7749 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3829⟩,⟨⟨Z1029,Z6466,Z1029,Z1029⟩,⟨(R u116 Z1858 116),(R (R Z7246 u59 59) u123 123),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u116 Z2671 116),Z4932⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5275,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1293,Z6818,Z1293,Z1293⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7463 u118 118),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3109⟩,⟨⟨Z565,Z5746,Z565,Z565⟩,⟨Z1477,(R (R Z6957 u59 59) u123 123),Z1477,Z1477⟩,⟨(R u112 Z2281 112),(R (R Z7641 u59 59) u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3452⟩,⟨⟨Z761,Z6188,Z761,Z761⟩,⟨(R u96 Z1605 96),(R (R Z7135 u59 59) u123 123),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2408 48),(R (R Z7815 u59 59) u123 123),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3881⟩,⟨⟨Z1096,Z6558,Z1096,Z1096⟩,⟨(R (R Z1919 u69 69) u97 97),Z7291,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2749,Z5064⟩⟩⟩,⟨⟨⟨⟨Z141,Z5110,Z141,Z141⟩,⟨(R Z1145 u118 118),Z6719,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1968,Z7343,Z1968,Z1968⟩,(R (R Z2865 u52 52) u55 55)⟩,⟨⟨Z379,Z5436,Z379,Z379⟩,⟨Z1343,(R (R Z6861 u59 59) u123 123),Z1343,Z1343⟩,⟨Z2171,Z7509,Z2171,Z2171⟩,Z3175⟩,⟨⟨Z621,Z6018,Z621,Z621⟩,⟨Z1509,Z6991,Z1509,Z1509⟩,⟨Z2328,(R (R Z7685 u59 59) u123 123),Z2328,Z2328⟩,Z3589⟩,⟨⟨Z894,Z6324,Z894,Z894⟩,⟨(R u96 Z1654 96),(R Z7197 u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u48 Z2466 48),Z4773⟩⟩,⟨⟨⟨Z186,Z5183,Z186,Z186⟩,⟨(R u119 Z1190 119),Z6761,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u48 Z2035 48),(R (R Z7397 u59 59) u123 123),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5471,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1389,Z6902,Z1389,Z1389⟩,⟨Z2202,Z7565,Z2202,Z2202⟩,Z3253⟩,⟨⟨Z676,Z6074,Z676,Z676⟩,⟨(R u32 Z1531 32),Z7042,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2346,(R (R Z7716 u59 59) u123 123),Z2346,Z2346⟩,Z3719⟩,⟨⟨Z989,(R Z6404 u19 19),Z989,Z989⟩,⟨(R (R Z1763 u66 66) u97 97),Z7227,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u113 Z2508 113),Z4854⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5242,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1238 96),(R Z6793 u19 19),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),Z7427,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2997⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5648,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1444 96),Z6932,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2253 48),(R (R Z7613 u19 19) u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3393⟩,⟨⟨Z721,Z6142,Z721,Z721⟩,⟨(R u32 Z1576 32),(R Z7113 u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2386 112),(R Z7760 u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3858⟩,⟨⟨Z1042,(R (R Z6486 u59 59) u123 123),Z1042,Z1042⟩,⟨(R u116 Z1864 116),(R (R Z7255 u59 59) u123 123),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u116 (R Z2675 u115 115) 116),Z4959⟩⟩,⟨⟨⟨(R u67 Z333 67),Z5293,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R (R Z1306 u73 73) u81 81),(R Z6824 u118 118),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2146,(R (R Z7472 u59 59) u123 123),Z2146,Z2146⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨Z588,Z5951,Z588,Z588⟩,⟨Z1482,(R Z6961 u19 19),Z1482,Z1482⟩,⟨Z2292,(R Z7647 u118 118),Z2292,Z2292⟩,Z3458⟩,⟨⟨Z765,Z6206,Z765,Z765⟩,⟨(R u32 Z1629 32),(R Z7153 u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2427 u175 175),(R (R (R Z7825 u59 59) u118 118) u123 123),(R Z2427 u175 175),(R Z2427 u175 175)⟩,Z3885⟩,⟨⟨Z1102,Z6602,Z1102,Z1102⟩,⟨Z1924,Z7304,Z1924,Z1924⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z5069⟩⟩⟩,⟨⟨⟨⟨Z161,Z5141,Z161,Z161⟩,⟨Z1151,Z6736,Z1151,Z1151⟩,⟨(R Z1974 u118 118),Z7350,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u113 Z2927 113)⟩,⟨⟨Z392,Z5440,Z392,Z392⟩,⟨Z1350,Z6868,Z1350,Z1350⟩,⟨Z2178,(R (R Z7520 u59 59) u123 123),Z2178,Z2178⟩,Z3191⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z6034,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1513,(R Z7011 u118 118),Z1513,Z1513⟩,⟨Z2334,Z7690,Z2334,Z2334⟩,Z3617⟩,⟨⟨Z920,Z6346,Z920,Z920⟩,⟨Z1712,(R Z7202 u19 19),Z1712,Z1712⟩,(R u112 Z2474 112),Z4779⟩⟩,⟨⟨⟨Z261,Z5197,Z261,Z261⟩,⟨(R u32 Z1203 32),Z6768,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2045 48),(R Z7406 u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2978⟩,⟨⟨Z504,Z5491,Z504,Z504⟩,⟨(R Z1409 u123 123),Z6906,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨Z2228,(R Z7571 u19 19),Z2228,Z2228⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z680,(R (R Z6094 u59 59) u123 123),Z680,Z680⟩,⟨(R u96 Z1547 96),(R Z7063 u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2350 48),(R Z7726 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3758⟩,⟨⟨(R Z1015 u52 52),(R Z6422 u19 19),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u51 (R u35 Z1782 35) 51),(R Z7233 u118 118),(R u51 (R u35 Z1782 35) 51),(R u51 (R u35 Z1782 35) 51)⟩,(R u116 (R u113 Z2551 113) 116),Z4904⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5260,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1247 96),(R Z6801 u118 118),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z7434,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R (R Z3077 u52 52) u59 59)⟩,⟨⟨Z545,Z5712,Z545,Z545⟩,⟨(R u96 Z1451 96),(R Z6941 u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2260 48),(R (R (R (R Z7625 u19 19) u59 59) u118 118) u123 123),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3399⟩,⟨⟨Z736,(R (R Z6162 u59 59) u123 123),Z736,Z736⟩,⟨(R u32 Z1581 32),Z7118,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2390 112),Z7767,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3863⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z6501,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R Z7270 u59 59) u123 123),(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R (R Z1893 u5 5) u33 33) u165 165)⟩,(R u116 (R Z2679 u115 115) 116),Z5034⟩⟩,⟨⟨⟨(R u67 Z343 67),Z5305,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1315,Z6829,Z1315,Z1315⟩,⟨Z2154,(R Z7482 u118 118),Z2154,Z2154⟩,Z3134⟩,⟨⟨Z594,Z5970,Z594,Z594⟩,⟨Z1486,Z6971,Z1486,Z1486⟩,⟨Z2306,Z7660,Z2306,Z2306⟩,Z3464⟩,⟨⟨Z774,Z6230,Z774,Z774⟩,⟨(R u32 Z1642 32),(R (R (R Z7165 u59 59) u118 118) u123 123),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2431 112),(R (R Z7832 u59 59) u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z4742⟩,⟨⟨Z1114,Z6619,Z1114,Z1114⟩,⟨Z1934,Z7312,Z1934,Z1934⟩,(R u119 Z2817 119),Z5077⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5146,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1177,Z6745,Z1177,Z1177⟩,⟨(R u35 Z1990 35),Z7361,(R u35 Z1990 35),(R u35 Z1990 35)⟩,(R u113 Z2939 113)⟩,⟨⟨Z403,Z5455,Z403,Z403⟩,⟨Z1357,(R (R Z6881 u59 59) u123 123),Z1357,Z1357⟩,⟨Z2182,Z7543,Z2182,Z2182⟩,(R Z3206 u118 118)⟩,⟨⟨Z654,Z6046,Z654,Z654⟩,⟨Z1517,Z7019,Z1517,Z1517⟩,⟨Z2338,Z7696,Z2338,Z2338⟩,Z3654⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z6362,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z7214,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2478 112),Z4803⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5211,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1212 32),(R (R Z6777 u59 59) u123 123),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2058 112),(R Z7412 u19 19),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2988⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5503,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1419 32),(R Z6912 u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2239 u99 99) u123 123),(R Z7578 u19 19),(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z697,Z6114,Z697,Z697⟩,⟨(R u96 Z1557 96),Z7083,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2361 48),Z7741,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3762⟩,⟨⟨(R u116 Z1022 116),Z6450,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u35 Z1822 35),Z7240,(R u35 Z1822 35),(R u35 Z1822 35)⟩,(R u113 Z2558 113),Z4916⟩⟩,⟨⟨⟨Z310,Z5265,Z310,Z310⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z6806 u19 19),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2115,(R (R Z7442 u59 59) u123 123),Z2115,Z2115⟩,(R u116 Z3098 116)⟩,⟨⟨(R u67 Z556 67),Z5738,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨Z1466,Z6947,Z1466,Z1466⟩,⟨(R u112 Z2274 112),Z7635,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3436⟩,⟨⟨Z740,Z6178,Z740,Z740⟩,⟨(R u96 Z1601 96),(R (R Z7126 u59 59) u123 123),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2404 48),(R (R Z7801 u59 59) u123 123),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3877⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z6530,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1899,(R Z7284 u118 118),Z1899,Z1899⟩,(R u113 Z2724 113),Z5059⟩⟩,⟨⟨⟨Z353,Z5418,Z353,Z353⟩,⟨Z1325,Z6836,Z1325,Z1325⟩,⟨Z2162,(R Z7490 u19 19),Z2162,Z2162⟩,Z3152⟩,⟨⟨Z606,(R Z5979 u19 19),Z606,Z606⟩,⟨Z1499,(R Z6977 u118 118),Z1499,Z1499⟩,⟨Z2313,Z7666,Z2313,Z2313⟩,Z3512⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6290,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1646 96),(R (R Z7172 u59 59) u123 123),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2435 112),(R (R Z7852 u59 59) u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z4754⟩,⟨⟨Z1126,(R Z6633 u118 118),Z1126,Z1126⟩,⟨Z1946,(R (R (R Z7330 u19 19) u59 59) u123 123),Z1946,Z1946⟩,(R u119 Z2828 119),Z5092⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27349 ok27349)
