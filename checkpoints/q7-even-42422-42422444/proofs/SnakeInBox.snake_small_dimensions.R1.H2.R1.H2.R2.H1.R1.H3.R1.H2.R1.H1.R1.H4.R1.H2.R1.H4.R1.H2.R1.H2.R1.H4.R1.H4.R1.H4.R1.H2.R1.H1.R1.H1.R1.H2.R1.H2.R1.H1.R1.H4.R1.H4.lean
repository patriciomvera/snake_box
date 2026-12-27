import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s23647 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 8043744273325080887326) (lf 1204363) (lf 1204363)) (node (lf 93696104730989123407855638) (lf 108862658060358) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126021967399051466) (lf 9224173768856100552742) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3375385)) (node (node (lf 98966516727954) (lf 7600896323561772761134) (lf 98966516727954) (lf 98966516727954)) (node (lf 4228341815) (lf 1157562558757945448) (lf 4228341815) (lf 4228341815)) (node (lf 1908935) (lf 8781596043866528170054) (lf 1908935) (lf 1908935)) (lf 3506553)) (node (node (lf 1319057) (lf 9371846811632964010042) (lf 1319057) (lf 1319057)) (node (lf 12101532535098593321030) (lf 9076473702282449567758) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 1974385) (lf 8855337958876459368472)) (node (node (lf 855780697969049742) (lf 88520753479702) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 117661972979858) (lf 9076545764274534137878) (lf 117661972979858) (lf 117661972979858)) (lf 69827243499579) (lf 8043708243428550230044))) (node (node (node (lf 13758505099) (lf 9371729708147047514152) (lf 13758505099) (lf 13758505099)) (node (lf 3825655861) (lf 1157552658723962918) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 9002956955159259398182) (lf 1826911) (lf 1826911)) (lf 3506473)) (node (node (lf 118208171548823) (lf 9298086850338686091310) (lf 118208171548823) (lf 118208171548823)) (node (lf 17114325175) (lf 909805199181824014) (lf 17114325175) (lf 17114325175)) (lf 65977744687144) (lf 5829873768000938803216)) (node (node (lf 57727649128487) (lf 9298140900131284402234) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 7748380186566983991310) (lf 1679437) (lf 1679437)) (lf 68727597867093) (lf 8043492070646436053020)) (node (node (lf 11879702701) (lf 137449759113338) (lf 11879702701) (lf 11879702701)) (node (lf 65426781003847) (lf 1044926384021766182) (lf 65426781003847) (lf 65426781003847)) (lf 114852675792889672658419804) (lf 7379454321087469649950))) (node (node (node (lf 43433863553039) (lf 7896134297435675148328) (lf 43433863553039) (lf 43433863553039)) (node (lf 1531963) (lf 1157560356110778418) (lf 1531963) (lf 1531963)) (node (lf 17114587351) (lf 8560181060790966075442) (lf 17114587351) (lf 17114587351)) (lf 3490121)) (node (node (lf 6107160605) (lf 9371765743541136310324) (lf 6107160605) (lf 6107160605)) (node (lf 1564857) (lf 137449960439930) (lf 1564857) (lf 1564857)) (lf 68726792233005) (lf 8043564121643404345360)) (node (node (lf 8560081976655523119240) (lf 9371927886321861476428) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 61028197523471) (lf 8781541969884674048014) (lf 61028197523471) (lf 61028197523471)) (lf 69827109511223) (lf 7822203199355556839452)) (node (node (lf 1482805) (lf 1044923633766301710) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 1062958374717325382) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 115457138711704186097745982) (lf 8043591150937750011934))) (node (node (node (lf 1237139) (lf 9371765739143089799212) (lf 1237139) (lf 1237139)) (node (lf 4094124077) (lf 1157555959674814538) (lf 4094124077) (lf 4094124077)) (node (lf 1827033) (lf 9076743938051301589042) (lf 1827033) (lf 1827033)) (lf 3473761)) (node (node (lf 52231030431767) (lf 9371873831031705026614) (lf 52231030431767) (lf 52231030431767)) (node (lf 696397) (lf 1107983373995786290) (lf 696397) (lf 696397)) (lf 69826572574767) (lf 9298239956233342550032)) (node (node (lf 130304812884133) (lf 9298140915524447191126) (lf 130304812884133) (lf 130304812884133)) (node (lf 7583965257) (lf 747687708163620886) (lf 7583965257) (lf 7583965257)) (lf 16577650871) (lf 7527109337371195686940)) (node (node (lf 12685058213) (lf 909815645481811990) (lf 12685058213) (lf 12685058213)) (node (lf 16711884953) (lf 1071984265669754984) (lf 16711884953) (lf 16711884953)) (lf 2105599) (lf 9150422816960100646942)))) (node (node (node (node (lf 110512261177481) (lf 9371927861033094037534) (lf 110512261177481) (lf 110512261177481)) (node (lf 105015642841239) (lf 127554355732584) (lf 105015642841239) (lf 105015642841239)) (node (lf 8389369941) (lf 8707755006783841157158) (lf 8389369941) (lf 8389369941)) (lf 3490073)) (node (node (lf 116560313417880) (lf 9297996778346138517550) (lf 116560313417880) (lf 116560313417880)) (node (lf 4228309039) (lf 1126029660020228204) (lf 4228309039) (lf 4228309039)) (node (lf 1958055) (lf 9076870049835984470086) (lf 1958055) (lf 1958055)) (lf 3416479)) (node (node (lf 12080971941) (lf 8043708259921224646714) (lf 12080971941) (lf 12080971941)) (node (lf 972891882211819656) (lf 891802895702867982) (lf 972891882211819656) (lf 972891882211819656)) (lf 111225898279995991999184944) (lf 9372080980121890029592)) (node (node (lf 8781505959783715618958) (lf 108862456791110) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5973385299) (lf 7748434234160559046678) (lf 5973385299) (lf 5973385299)) (lf 140204713140443) (lf 8855392004271011168284))) (node (node (node (lf 11611119761) (lf 8855256902879259574312) (lf 11611119761) (lf 11611119761)) (node (lf 3825639449) (lf 1157560355305472038) (lf 3825639449) (lf 3825639449)) (node (lf 6376087583) (lf 9003056034351061729318) (lf 6376087583) (lf 6376087583)) (lf 3391797)) (node (node (lf 963857191877664914) (lf 9371900848231422787630) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 516153) (lf 801723206171246614) (lf 516153) (lf 516153)) (lf 16712016073) (lf 8043483056850111528976)) (node (node (lf 97318121824421) (lf 9372026955618059157562) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306155323595) (lf 9076545759876487626766) (lf 130306155323595) (lf 130306155323595)) (lf 68177573347380) (lf 9371657643955939688476)) (node (node (lf 16174686377) (lf 90170759168014) (lf 16174686377) (lf 16174686377)) (node (lf 103367511432038939215151126) (lf 1107976778805067814) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 114852675792886373586534460) (lf 8043537107742221467678))) (node (node (node (lf 927828394321764490) (lf 7896161319033439420456) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8254906427) (lf 1157552660871446598) (lf 8254906427) (lf 8254906427)) (node (lf 778333) (lf 9076689894855773044786) (lf 778333) (lf 778333)) (lf 3359055)) (node (node (lf 1286173) (lf 7600896327959819272246) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 945847190340386854) (lf 1548449) (lf 1548449)) (lf 68177036410924) (lf 9297978747454954586128)) (node (node (lf 3959808045) (lf 8855392031758801862734) (lf 3959808045) (lf 3959808045)) (node (lf 131405532717199) (lf 8781559984283183562766) (lf 131405532717199) (lf 131405532717199)) (lf 69277286588470) (lf 9297942725255005323292)) (node (node (lf 11363716799950966136882) (lf 1157555955648282638) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5973401625) (lf 1126008769500627014) (lf 5973401625) (lf 5973401625)) (lf 140204578889919) (lf 7600878300367170224158))) (node (node (node (lf 14161207443) (lf 9371864818334892130348) (lf 14161207443) (lf 14161207443)) (node (lf 8389107765) (lf 1157552661676752978) (lf 8389107765) (lf 8389107765)) (node (lf 1810649) (lf 9076843017243103920178) (lf 1810649) (lf 1810649)) (lf 3375473)) (node (node (lf 999887088878010510) (lf 9371900852629469298742) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 47284235075655) (lf 1071965572093034566) (lf 47284235075655) (lf 47284235075655)) (lf 61580100878382) (lf 6862891440528599253016)) (node (node (lf 1433647) (lf 9372081014206750490710) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 945846091768283158) (lf 16174948559) (lf 16174948559)) (lf 113643749955258445950812216) (lf 8043618171436002656284)) (node (node (lf 9002857885867424759972) (lf 1062938032812687382) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8255152219) (lf 1108016361223667822) (lf 8255152219) (lf 8255152219)) (lf 3416479) (lf 8043681222930297585694)))) (node (node (node (node (lf 109962438246537) (lf 6715398561528040243240) (lf 109962438246537) (lf 109962438246537)) (node (lf 105015642742935) (lf 141303620075636) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389369885) (lf 9224263840848648126502) (lf 8389369885) (lf 8389369885)) (lf 3473693)) (node (node (lf 47832447000599) (lf 8855337970971087274030) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341871) (lf 1126030759531855982) (lf 8523341871) (lf 8523341871)) (lf 1108016365787725990) (lf 3539325)) (node (node (lf 3087335463) (lf 8043735281518988918842) (lf 3087335463) (lf 3087335463)) (node (lf 50033081294923) (lf 1062939681543258126) (lf 50033081294923) (lf 50033081294923)) (lf 132507192107241) (lf 6641539521041959993372)) (node (node (lf 3288719377) (lf 127554154463336) (lf 3288719377) (lf 3288719377)) (node (lf 14832804051) (lf 9002812831175090257942) (lf 14832804051) (lf 14832804051)) (lf 1144052860663316666) (lf 9150566931048665137180))) (node (node (node (lf 94568470151306) (lf 8043618178033072422952) (lf 94568470151306) (lf 94568470151306)) (node (lf 8120639513) (lf 909824986230177825) (lf 8120639513) (lf 8120639513)) (node (lf 8523604047) (lf 9076861025044543668262) (lf 8523604047) (lf 8523604047)) (lf 3522871)) (node (node (lf 10330573028833030774806) (lf 9371909855430677545006) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 499769) (lf 97867541839922) (lf 499769) (lf 499769)) (lf 136905372803241) (lf 6862900443329807499280)) (node (node (lf 128104447402121) (lf 9371864833728054919240) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906611405) (lf 7748434229762512535566) (lf 15906611405) (lf 15906611405)) (lf 139104664330421) (lf 7822176177757792567324)) (node (node (lf 3624304691) (lf 1157516373229092878) (lf 3624304691) (lf 3624304691)) (node (lf 122609976631495) (lf 945853789289201714) (lf 122609976631495) (lf 122609976631495)) (lf 9445872513899808129212) (lf 8043555122140730982430))) (node (node (node (lf 1225005489071464462) (lf 8855401018067335692328) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 1007675) (lf 1157555959406379078) (lf 1007675) (lf 1007675)) (node (lf 761945) (lf 8781560004074392862770) (lf 761945) (lf 761945)) (lf 3490133)) (node (node (lf 1302559) (lf 9150422830154240180278) (lf 1302559) (lf 1302559)) (node (lf 2105529) (lf 1107976776926019622) (lf 2105529) (lf 2105529)) (lf 139104127393965) (lf 8855337954478412857360)) (node (node (lf 1417261) (lf 9150666037728258162766) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297806) (lf 8781596013080202592270) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140204444672215) (lf 6863008536317934354460)) (node (node (lf 103915996995749) (lf 1157562552718147598) (lf 103915996995749) (lf 103915996995749)) (node (lf 8120901705) (lf 1098989370759610442) (lf 8120901705) (lf 8120901705)) (lf 9445881521099733975230) (lf 9371765731446508404766))) (node (node (node (lf 14295441555) (lf 6863008546213539004462) (lf 14295441555) (lf 14295441555)) (node (lf 12685107381) (lf 1157560358258262098) (lf 12685107381) (lf 12685107381)) (node (lf 1777873) (lf 9224434984231558283314) (lf 1777873) (lf 1777873)) (lf 3482023)) (node (node (lf 1318945) (lf 9150666024534118629430) (lf 1318945) (lf 1318945)) (node (lf 118211393167559) (lf 1126015364691345490) (lf 118211393167559) (lf 118211393167559)) (lf 140203907735759) (lf 7600770210677578252312)) (node (node (lf 3154436111) (lf 9372081028500401651824) (lf 3154436111) (lf 3154436111)) (node (lf 16174948497) (lf 1125990076863430678) (lf 16174948497) (lf 16174948497)) (lf 136905641238745) (lf 9371783744745506291740)) (node (node (lf 65424767508503) (lf 1157559254720086038) (lf 65424767508503) (lf 65424767508503)) (node (lf 8255135827) (lf 7305712385186817523750) (lf 8255135827) (lf 8255135827)) (lf 3547567) (lf 7896134291938117009438)))) (node (node (node (node (lf 1663115) (lf 7895990182247599030312) (lf 1663115) (lf 1663115)) (node (lf 9076653869361651925142) (lf 909818394999078950) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853149) (lf 9224281855247157641254) (lf 14832853149) (lf 14832853149)) (lf 3522847)) (node (node (lf 87421443301523) (lf 7896134300734210031662) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819325087) (lf 90169484050446) (lf 12819325087) (lf 12819325087)) (lf 62129453998121) (lf 3441023)) (node (node (lf 11745435815) (lf 9298122885732774887482) (lf 11745435815) (lf 11745435815)) (node (lf 120410416455883) (lf 1125990076326559758) (lf 120410416455883) (lf 120410416455883)) (lf 9445818464107209818288) (lf 7526983236581629083676)) (node (node (lf 7583703085) (lf 134151224230004) (lf 7583703085) (lf 7583703085)) (node (lf 1761367) (lf 801732004143317030) (lf 1761367) (lf 1761367)) (lf 68727732084845) (lf 9372026939125384740892))) (node (node (node (lf 112161730035856) (lf 8855337967672552390696) (lf 112161730035856) (lf 112161730035856)) (node (lf 16711622839) (lf 1071954575231434785) (lf 16711622839) (lf 16711622839)) (node (lf 14967070927) (lf 9224471006431507546150) (lf 14967070927) (lf 14967070927)) (lf 3473729)) (node (node (lf 12416393367) (lf 9298239972726016966702) (lf 12416393367) (lf 12416393367)) (node (lf 401441) (lf 127554355789928) (lf 401441) (lf 401441)) (lf 1941613) (lf 7379454313390888255504)) (node (node (lf 128104447385737) (lf 9372026963314640552008) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535523106831) (lf 9002812826777043746830) (lf 44535523106831) (lf 44535523106831)) (lf 138554908508340) (lf 6862963500321660567580)) (node (node (lf 102266796671155) (lf 1157533965415399438) (lf 102266796671155) (lf 102266796671155)) (node (lf 135804116066455) (lf 1125997774384349234) (lf 135804116066455) (lf 135804116066455)) (lf 69827243728991) (lf 7895990176750040891422))) (node (node (node (lf 9731956873) (lf 9372026945722454507560) (lf 9731956873) (lf 9731956873)) (node (lf 1126004373065261234) (lf 1157562556476244038) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1056849) (lf 8560235103986494619698) (lf 1056849) (lf 1056849)) (lf 3539287)) (node (node (lf 4228112399) (lf 9371864823832450269238) (lf 4228112399) (lf 4228112399)) (node (lf 9445588753034933305504) (lf 945853787410153522) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 138554371571884) (lf 9298086833846011674640)) (node (node (lf 11879686309) (lf 9298122900026426048596) (lf 11879686309) (lf 11879686309)) (node (lf 7583965263) (lf 9076870019049658892302) (lf 7583965263) (lf 7583965263)) (lf 136905775308983) (lf 8855256896282189807644)) (node (node (lf 134702322573477) (lf 1157516373765963798) (lf 134702322573477) (lf 134702322573477)) (node (lf 16711885015) (lf 1062964971787092050) (lf 16711885015) (lf 16711885015)) (lf 1056895) (lf 7822257243650597011486))) (node (node (node (lf 12147990681) (lf 8855256906177794457646) (lf 12147990681) (lf 12147990681)) (node (lf 16980091061) (lf 1157555961688080488) (lf 16980091061) (lf 16980091061)) (node (lf 1712289) (lf 9224480020227832070194) (lf 1712289) (lf 1712289)) (lf 3408249)) (node (node (lf 270353) (lf 7527172404258653405242) (lf 270353) (lf 270353)) (node (lf 117661570236615) (lf 7453160223793056235534) (lf 117661570236615) (lf 117661570236615)) (lf 17114718383) (lf 7600842268271616311320)) (node (node (lf 91277957943850287122137102) (lf 141303619682337) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6040485971) (lf 7748380190965030502422) (lf 6040485971) (lf 6040485971)) (lf 2056315) (lf 8043699236229295472668)) (node (node (lf 65424633258007) (lf 1157562553255018518) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003676356811) (lf 8707664934791293583398) (lf 138003676356811) (lf 138003676356811)) (lf 3440913) (lf 7896161313535881281566))))) (node (node (node (node (node (lf 1196170) (lf 8855419026968287068190) (lf 1196170) (lf 1196170)) (node (lf 93696104730989123407757334) (lf 111061681578058) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869901) (lf 7453376409769309945894) (lf 6241869901) (lf 6241869901)) (lf 3408153)) (node (node (lf 116558702772370) (lf 8043618181331607306286) (lf 116558702772370) (lf 116558702772370)) (node (lf 4228341807) (lf 1157555961956515948) (lf 4228341807) (lf 4228341807)) (node (lf 1908903) (lf 8781695123058330501190) (lf 1908903) (lf 1908903)) (lf 3539321)) (node (node (lf 99517413531813) (lf 8043699252721969889338) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455614601) (lf 9224047654872394416142) (lf 114912455614601) (lf 114912455614601)) (lf 62129856946281) (lf 9298059816646293913624)) (node (node (lf 1071961176731410598) (lf 11007172744) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 119860996235410) (lf 9224119716864478986262) (lf 119860996235410) (lf 119860996235410)) (lf 69277555056698) (lf 8855364982673246896156))) (node (node (node (lf 11611119755) (lf 6863008542915004121128) (lf 11611119755) (lf 11611119755)) (node (lf 3825655849) (lf 1157554857747251238) (lf 3825655849) (lf 3825655849)) (node (lf 6376087639) (lf 9076743931454231822374) (lf 6376087639) (lf 6376087639)) (lf 3522857)) (node (node (lf 118209782145171) (lf 9371873826633658515502) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226783) (lf 945833996200853518) (lf 12819226783) (lf 12819226783)) (lf 16712081641) (lf 6862891436130552741904)) (node (node (lf 1333096279248805926) (lf 9371927876426256826426) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 6241755211) (lf 8560036925811680657422) (lf 6241755211) (lf 6241755211)) (lf 68727597867061) (lf 8855148809891132719132)) (node (node (lf 16174686383) (lf 725162012908371982) (lf 16174686383) (lf 16174686383)) (node (lf 47834326425623) (lf 1062940782531280934) (lf 47834326425623) (lf 47834326425623)) (lf 114852675792889672658419772) (lf 7600815249972386922526))) (node (node (node (lf 43433863667727) (lf 8855364989270316662824) (lf 43433863667727) (lf 43433863667727)) (node (lf 499771) (lf 1157562555134066738) (lf 499771) (lf 499771)) (node (lf 14967038111) (lf 8707755013380910923826) (lf 14967038111) (lf 14967038111)) (lf 3539273)) (node (node (lf 6107389981) (lf 8043618184630142189620) (lf 6107389981) (lf 6107389981)) (node (lf 1564849) (lf 801732002264268838) (lf 1564849) (lf 1564849)) (lf 68177238007884) (lf 8855220860888101011472)) (node (node (lf 8560118005452542083208) (lf 9372026965513663807564) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100949364644900102929465358) (lf 9002902898769591320590) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 66528440148023) (lf 7895990175650529263644)) (node (node (lf 64325255864371) (lf 1157552657113350158) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973401685) (lf 1071965573972082758) (lf 5973401685) (lf 5973401685)) (lf 115457138711701987074490430) (lf 6863008537417445982238))) (node (node (node (lf 1466515) (lf 7379535393577343860780) (lf 1466515) (lf 1466515)) (node (lf 4094124061) (lf 1107996569813041226) (lf 4094124061) (lf 4094124061)) (node (lf 1827025) (lf 9224317890641246437426) (lf 1827025) (lf 1827025)) (lf 3490145)) (node (node (lf 86441664369572614550765582) (lf 7896161326730020814902) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5637767240) (lf 1125997772505301042) (lf 5637767240) (lf 5637767240)) (lf 62129856700463) (lf 9372026932528314974224)) (node (node (lf 15906218149) (lf 9371927891819419615318) (lf 15906218149) (lf 15906218149)) (node (lf 5436416017) (lf 801730903692165142) (lf 5436416017) (lf 5436416017)) (lf 1144050661371592886) (lf 7600896313666168111132)) (node (node (lf 134702859460773) (lf 1157540563022135318) (lf 134702859460773) (lf 134702859460773)) (node (lf 1794139) (lf 1108013062688784488) (lf 1794139) (lf 1794139)) (lf 2105597) (lf 9297996769550045495326)))) (node (node (node (node (lf 110512261243017) (lf 9298239963929923944478) (lf 110512261243017) (lf 110512261243017)) (node (lf 135802505322675) (lf 141302814769256) (lf 135802505322675) (lf 135802505322675)) (node (lf 6241820701) (lf 8781541983078813581350) (lf 6241820701) (lf 6241820701)) (lf 3522841)) (node (node (lf 1237015) (lf 9371783754641110941742) (lf 1237015) (lf 1237015)) (node (lf 4228309023) (lf 1157562559026380908) (lf 4228309023) (lf 4228309023)) (node (lf 2023623) (lf 9224444002425929318470) (lf 2023623) (lf 2023623)) (lf 3441021)) (node (node (lf 12081004709) (lf 8855364999165921312826) (lf 12081004709) (lf 12081004709)) (node (lf 8560262142083443769480) (lf 909817294212382734) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 111225898279995991998988336) (lf 6198817663272125448220)) (node (node (lf 1071961176664227982) (lf 141300532838470) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852433491) (lf 8560090973405255712790) (lf 7852433491) (lf 7852433491)) (lf 140204578660539) (lf 9371900838335818137628))) (node (node (node (lf 13758603409) (lf 9150404808059149271080) (lf 13758603409) (lf 13758603409)) (node (lf 8120639541) (lf 1125991177113255974) (lf 8120639541) (lf 8120639541)) (node (lf 6376054863) (lf 9076843010646034153510) (lf 6376054863) (lf 6376054863)) (lf 3424565)) (node (node (lf 963870386017198226) (lf 8855401021365870575662) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 516145) (lf 945838394247364630) (lf 516145) (lf 516145)) (lf 16712016041) (lf 8855139796094808195088)) (node (node (lf 101716168335525) (lf 9372062984415078187066) (lf 101716168335525) (lf 101716168335525)) (node (lf 14832738507) (lf 9224119712466432475150) (lf 14832738507) (lf 14832738507)) (lf 139104933028053) (lf 6715371533333206204444)) (node (node (lf 16174686353) (lf 90169483993102) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215052822) (lf 1125991177314582566) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 139105067245805) (lf 8855193846986918133790))) (node (node (node (lf 927837190414786698) (lf 8855392010868080934952) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 483379) (lf 1062958374515998790) (lf 483379) (lf 483379)) (node (lf 778329) (lf 9224263847445717893170) (lf 778329) (lf 778329)) (lf 3539279)) (node (node (lf 1279072875734892573) (lf 7896044233139708969014) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 2105533) (lf 1044926382142717990) (lf 2105533) (lf 2105533)) (lf 139104396091597) (lf 9371765723749927010320)) (node (node (lf 376876) (lf 8855401038958056620110) (lf 376876) (lf 376876)) (node (lf 131405532684431) (lf 9076707889463073259534) (lf 131405532684431) (lf 131405532684431)) (lf 65978684325942) (lf 9371729701549977747484)) (node (node (lf 1387172460931514421) (lf 1157559254183215118) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 5973385289) (lf 945866983428735050) (lf 5973385289) (lf 5973385289)) (lf 140204578824415) (lf 7822239229252087496734))) (node (node (node (lf 14161436819) (lf 9298140892434703007788) (lf 14161436819) (lf 14161436819)) (node (lf 4094009373) (lf 1062964971585765458) (lf 4094009373) (lf 4094009373)) (node (lf 1810641) (lf 8781713126461723738162) (lf 1810641) (lf 1810641)) (lf 3408241)) (node (node (lf 999903581619609750) (lf 8855401025763917086774) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 5235081287) (lf 1071967771116290122) (lf 5235081287) (lf 5235081287)) (lf 69276682272814) (lf 8043483061248158040088)) (node (node (lf 3288719399) (lf 9372026973210245202010) (lf 3288719399) (lf 3288719399)) (node (lf 16174948557) (lf 1044925283570614294) (lf 16174948557) (lf 16174948557)) (lf 113643749955258445145505848) (lf 8855274910680699322396)) (node (node (lf 1499191) (lf 1071945232067444758) (lf 1499191) (lf 1499191)) (node (lf 8255168603) (lf 1126030759733182574) (lf 8255168603) (lf 8255168603)) (lf 3449251) (lf 8855337962174994251806)))) (node (node (node (node (lf 109962438312073) (lf 7379481348182792060968) (lf 109962438312073) (lf 109962438312073)) (node (lf 135801968320663) (lf 1157522971909570598) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853205) (lf 7748542329347709157414) (lf 14832853205) (lf 14832853205)) (lf 3490077)) (node (node (lf 47832447049751) (lf 9150485876150976970798) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341855) (lf 1157562559160598638) (lf 8523341855) (lf 8523341855)) (lf 1908841) (lf 3359103)) (node (node (lf 3624206375) (lf 8043744288718243676218) (lf 3624206375) (lf 3624206375)) (node (lf 5235114059) (lf 1071946880798015502) (lf 5235114059) (lf 5235114059)) (lf 132507192107217) (lf 6715326497336932417564)) (node (node (lf 7583703087) (lf 141302814539880) (lf 7583703087) (lf 7583703087)) (node (lf 16443416787) (lf 9076599807470062682134) (lf 16443416787) (lf 16443416787)) (lf 138555311210682) (lf 9298140883638609985564))) (node (node (node (lf 112160656195722) (lf 9371783751342576058408) (lf 112160656195722) (lf 112160656195722)) (node (lf 12416639157) (lf 909824989921361970) (lf 12416639157) (lf 12416639157)) (node (lf 6375989279) (lf 9003083055948826001446) (lf 6375989279) (lf 6375989279)) (lf 3375425)) (node (node (lf 10330573028833030774806) (lf 8855419035764380090414) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 499761) (lf 108862658117702) (lf 499761) (lf 499761)) (lf 132506789159081) (lf 7379409277394614468624)) (node (node (lf 97318121808009) (lf 9298086864632337252424) (lf 97318121808009) (lf 97318121808009)) (node (lf 1062970472298815690) (lf 8560090969007209201678) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 138555110105300) (lf 8043537106642709839900)) (node (node (lf 3892740147) (lf 801729253887852558) (lf 3892740147) (lf 3892740147)) (node (lf 122609976631447) (lf 1062947379601047602) (lf 122609976631447) (lf 122609976631447)) (lf 9445872510601273245884) (lf 6862972508620426952734))) (node (node (node (lf 10035389090458612408334) (lf 9298122875837170237480) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 138001394393267) (lf 1107994370789785670) (lf 138001394393267) (lf 138001394393267)) (node (lf 761937) (lf 9002920932959310135346) (lf 761937) (lf 761937)) (lf 3539285)) (node (node (lf 2080563215) (lf 8855337975369133785142) (lf 2080563215) (lf 2080563215)) (node (lf 1450145) (lf 1125991175435534374) (lf 1450145) (lf 1450145)) (lf 138554573168844) (lf 9298059812248247402512)) (node (node (lf 7315267629) (lf 9298239990318203011150) (lf 7315267629) (lf 7315267629)) (node (lf 8781650092566125265038) (lf 9002956941965119864846) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140204444672183) (lf 7379517370382741323804)) (node (node (lf 12685058227) (lf 90170759233558) (lf 12685058227) (lf 12685058227)) (node (lf 5973286937) (lf 1107996570014367818) (lf 5973286937) (lf 5973286937)) (lf 9445881521099197104318) (lf 7379535385880762466334))) (node (node (node (lf 12147990675) (lf 7600878309163263246382) (lf 12147990675) (lf 12147990675)) (node (lf 12685107373) (lf 1126015366369067090) (lf 12685107373) (lf 12685107373)) (node (lf 2105561) (lf 9003083062545895768114) (lf 2105561) (lf 2105561)) (lf 3506545)) (node (node (lf 270367) (lf 9372026953419035902006) (lf 270367) (lf 270367)) (node (lf 13893181639) (lf 738672811790483470) (lf 13893181639) (lf 13893181639)) (lf 140203907735727) (lf 8043492068447412797464)) (node (node (lf 7449468967) (lf 9372081032898448162936) (lf 7449468967) (lf 7449468967)) (node (lf 8855378520966094717072) (lf 6567788570245471715350) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 9445854497302812229816) (lf 7896107269240841109532)) (node (node (lf 34638307680295) (lf 1107974029086474262) (lf 34638307680295) (lf 34638307680295)) (node (lf 8255135819) (lf 7453286337776762372134) (lf 8255135819) (lf 8255135819)) (lf 3383707) (lf 8043708244528061857822)))) (node (node (node (node (lf 13624270987) (lf 8855220874082240544808) (lf 13624270987) (lf 13624270987)) (node (lf 9076626847213796245654) (lf 1157536166049300518) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832804045) (lf 8560235097389424853030) (lf 14832804045) (lf 14832804045)) (lf 3408169)) (node (node (lf 100615582834835) (lf 8043708253324154880046) (lf 100615582834835) (lf 100615582834835)) (node (lf 17114325179) (lf 747675612596191246) (lf 17114325179) (lf 17114325179)) (lf 66527500509225) (lf 3473791)) (node (node (lf 12282306727) (lf 9371909862027747311674) (lf 12282306727) (lf 12282306727)) (node (lf 113263389532298) (lf 6567788565847425204238) (lf 113263389532298) (lf 113263389532298)) (lf 9445818464106941382832) (lf 7600770212876601507868)) (node (node (lf 3288670225) (lf 141303619846260) (lf 3288670225) (lf 3288670225)) (node (lf 48934106587207) (lf 891803996690890790) (lf 48934106587207) (lf 48934106587207)) (lf 68727732084797) (lf 9372080982320913285148))) (node (node (node (lf 1171471) (lf 9298059825442386935848) (lf 1171471) (lf 1171471)) (node (lf 12416622761) (lf 1071954578654478386) (lf 12416622761) (lf 12416622761)) (node (lf 17114587355) (lf 9224480013630762303526) (lf 17114587355) (lf 17114587355)) (lf 3506497)) (node (node (lf 12416393353) (lf 9372026949020989390894) (lf 12416393353) (lf 12416393353)) (node (lf 1056817) (lf 129753379045484) (lf 1056817) (lf 1056817)) (lf 68727060930637) (lf 7600815242275805528080)) (node (node (lf 128104984289417) (lf 9372081006510169096264) (lf 128104984289417) (lf 128104984289417)) (node (lf 61028197556295) (lf 9076599803072016171022) (lf 61028197556295) (lf 61028197556295)) (lf 1135043461982617780) (lf 8043555121041219354652)) (node (node (lf 100067639189650) (lf 909815644944941070) (lf 100067639189650) (lf 100067639189650)) (node (lf 9076798002144061571270) (lf 909835987386449990) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 69826975227999) (lf 8043564129339985739806))) (node (node (node (lf 11879456905) (lf 9372080988917983051816) (lf 11879456905) (lf 11879456905)) (node (lf 1126004373065261234) (lf 1157552661139882058) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 663585) (lf 8707809056576439468082) (lf 663585) (lf 663585)) (lf 3375457)) (node (node (lf 6375596047) (lf 7822347328837284118582) (lf 6375596047) (lf 6375596047)) (node (lf 5704884297) (lf 1044932979212484658) (lf 5704884297) (lf 5704884297)) (lf 1135039063399170220) (lf 8855391997673941401616)) (node (node (lf 130304007577765) (lf 9298239993616737894484) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465169) (lf 9224443971639603740686) (lf 5436465169) (lf 5436465169)) (lf 17114783959) (lf 9297978754052024352796)) (node (node (lf 16443154611) (lf 801729254424723478) (lf 16443154611) (lf 16443154611)) (node (lf 14564384921) (lf 1071972171041849426) (lf 14564384921) (lf 14564384921)) (lf 1056893) (lf 7896044219945569435678))) (node (node (node (lf 14295474329) (lf 9150404811357684154414) (lf 14295474329) (lf 14295474329)) (node (lf 12684992669) (lf 1157559260223012968) (lf 12684992669) (lf 12684992669)) (node (lf 9445732885817342951584) (lf 8781560015069509140550) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3424633)) (node (node (lf 1319071) (lf 8043681238323460374586) (lf 1319071) (lf 1319071)) (node (lf 1646665) (lf 7748308128972945932302) (lf 1646665) (lf 1646665)) (lf 16040714415) (lf 9371765728147973521432)) (node (node (lf 131403519221903) (lf 134151224172660) (lf 131403519221903) (lf 131403519221903)) (node (lf 6040502355) (lf 8707610882799672016918) (lf 6040502355) (lf 6040502355)) (lf 69827377979483) (lf 9371864809538799108124)) (node (node (lf 65425170161703) (lf 97867541135393) (lf 65425170161703) (lf 65425170161703)) (node (lf 138003407855819) (lf 8781451911086266007590) (lf 138003407855819) (lf 138003407855819)) (lf 3457297) (lf 8043735266125826129950))))) (node (node (node (node (node (lf 92919001391241) (lf 9150566932148176764958) (lf 92919001391241) (lf 92919001391241)) (node (lf 101717107957911) (lf 141300801503306) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369947) (lf 7748524314949199642662) (lf 8389369947) (lf 8389369947)) (lf 3424537)) (node (node (lf 116560313385106) (lf 8855274920576303972398) (lf 116560313385106) (lf 116560313385106)) (node (lf 4228341791) (lf 1157559260491448428) (lf 4228341791) (lf 4228341791)) (node (lf 2023663) (lf 8781713137456840015942) (lf 2023663) (lf 2023663)) (lf 3375485)) (node (node (lf 98967590600869) (lf 9298077849736501100602) (lf 98967590600869) (lf 98967590600869)) (node (lf 128106595147913) (lf 747687707626749966) (lf 128106595147913) (lf 128106595147913)) (lf 62129722695761) (lf 9371864807339775852568)) (node (node (lf 1071953480082833550) (lf 91270270746662) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 119861130453138) (lf 7305712376390724501526) (lf 119861130453138) (lf 119861130453138)) (lf 68177976049722) (lf 7896161312436369653788))) (node (node (node (lf 13758603403) (lf 7379517376979811090472) (lf 13758603403) (lf 13758603403)) (node (lf 3825655833) (lf 1157555957258895398) (lf 3825655833) (lf 3825655833)) (node (lf 6376087631) (lf 9224317884044176670758) (lf 6376087631) (lf 6376087631)) (lf 3391789)) (node (node (lf 118209782210711) (lf 8855392014166615818286) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325167) (lf 1098956383531728910) (lf 17114325167) (lf 17114325167)) (lf 16175145161) (lf 7822122127965194256400)) (node (node (lf 10920940896786848227366) (lf 9150666026733141884986) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 7315497035) (lf 8781397854696597929998) (lf 7315497035) (lf 7315497035)) (lf 68177774944340) (lf 9150296715071022415900)) (node (node (lf 11879686313) (lf 1157507577135939598) (lf 11879686313) (lf 11879686313)) (node (lf 65426781003799) (lf 1071947981786038310) (lf 65426781003799) (lf 65426781003799)) (lf 114852675792889672658288700) (lf 7822176178857304195102))) (node (node (node (lf 42884040736783) (lf 9298086847040151207976) (lf 42884040736783) (lf 42884040736783)) (node (lf 8254890043) (lf 909835987185123398) (lf 8254890043) (lf 8254890043)) (node (lf 17114587343) (lf 8781541989675883348018) (lf 17114587343) (lf 17114587343)) (lf 3391821)) (node (node (lf 6107389983) (lf 9371864822732938641460) (lf 6107389983) (lf 6107389983)) (node (lf 1564833) (lf 891803994811842598) (lf 1564833) (lf 1564833)) (lf 68177238007852) (lf 9297942718657935556624)) (node (node (lf 8560118009301034123400) (lf 9372062994310682837068) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100949364644900102929432590) (lf 9224263827654508593166) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 69826975031351) (lf 8043564128240474112028)) (node (node (lf 64325524299827) (lf 1157554856136638478) (lf 64325524299827) (lf 64325524299827)) (node (lf 5973401673) (lf 1098987171736354886) (lf 5973401673) (lf 5973401673)) (lf 140204578889967) (lf 7379517371482252951582))) (node (node (node (lf 1728659) (lf 8043618180232095678508) (lf 1728659) (lf 1728659)) (node (lf 8389107771) (lf 1157560357721391178) (lf 8389107771) (lf 8389107771)) (node (lf 2105567) (lf 8707908135768241799218) (lf 2105567) (lf 2105567)) (lf 3514795)) (node (node (lf 122608365592727) (lf 8855392018564662329398) (lf 122608365592727) (lf 122608365592727)) (node (lf 1630279) (lf 945864782526431302) (lf 1630279) (lf 1630279)) (lf 69826438094895) (lf 9372080975723843518480)) (node (node (lf 15906349229) (lf 9298239994716249522262) (lf 15906349229) (lf 15906349229)) (node (lf 7583965201) (lf 891802896239738902) (lf 7583965201) (lf 7583965201)) (lf 66528440393833) (lf 7822257242551085383708)) (node (node (lf 16443220149) (lf 1044923634303172630) (lf 16443220149) (lf 16443220149)) (node (lf 6241869907) (lf 1126027461198299240) (lf 6241869907) (lf 6241869907)) (lf 2105593) (lf 9371783745845017919518)))) (node (node (node (node (lf 92369178460297) (lf 9372026940224896368670) (lf 92369178460297) (lf 92369178460297)) (node (lf 100617327796375) (lf 141303083204716) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369933) (lf 9002902911963730853926) (lf 8389369933) (lf 8389369933)) (lf 3391773)) (node (node (lf 30238650343447) (lf 7600959373956556062766) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341879) (lf 1157559260625666158) (lf 8523341879) (lf 8523341879)) (node (lf 2023591) (lf 8781596046065551425610) (lf 2023591) (lf 2023591)) (lf 3473789)) (node (node (lf 1368103) (lf 9298086856935755857978) (lf 1368103) (lf 1368103)) (node (lf 1044953874766045320) (lf 945846091231412238) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 111225898279995991730552880) (lf 6346391615862070296604)) (node (node (lf 1450033) (lf 111061480046666) (lf 1450033) (lf 1450033)) (node (lf 12544308438262711230546) (lf 8707664925995200561174) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 139654890217690) (lf 8043744272225569259548))) (node (node (node (lf 13758734481) (lf 9297978760649094119464) (lf 13758734481) (lf 13758734481)) (node (lf 3825541145) (lf 1157562554328760358) (lf 3825541145) (lf 3825541145)) (node (lf 8523604055) (lf 8781713119864653971494) (lf 8523604055) (lf 8523604055)) (lf 3359031)) (node (node (lf 963870386419859607) (lf 9150548926545760272430) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 516129) (lf 1107967980832997398) (lf 516129) (lf 516129)) (lf 15638012073) (lf 9297861653864642740240)) (node (node (lf 92919941079177) (lf 9372080998813587701818) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906480331) (lf 7305712371992677990414) (lf 15906480331) (lf 15906480331)) (lf 139104933028021) (lf 6862945485923151052828)) (node (node (lf 1466419) (lf 141298251186190) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 891810593760657458) (lf 119311441748167) (lf 119311441748167)) (lf 139105067245757) (lf 9297915704756752678942))) (node (node (node (lf 927837191354318991) (lf 9298113868637915480104) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8254873651) (lf 1157554859894734918) (lf 8254873651) (lf 8254873651)) (node (lf 778321) (lf 7748542335944778924082) (lf 778321) (lf 778321)) (lf 3424597)) (node (node (lf 1548445) (lf 8043618185729653817398) (lf 1548445) (lf 1548445)) (node (lf 1515697) (lf 1071947979906990118) (lf 1515697) (lf 1515697)) (lf 139104396091565) (lf 8043618164838932889616)) (node (node (lf 475180) (lf 9150548944137946316878) (lf 475180) (lf 475180)) (node (lf 8781650092566125297862) (lf 9224281842053018107918) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 69277219209270) (lf 6862999529118679597084)) (node (node (lf 12416622771) (lf 1107974028549603342) (lf 12416622771) (lf 12416622771)) (node (lf 8120901717) (lf 1044946175231066186) (lf 8120901717) (lf 8120901717)) (lf 140204578824383) (lf 7896026205547059920926))) (node (node (node (lf 10537345171) (lf 9372026947921477763116) (lf 10537345171) (lf 10537345171)) (node (lf 8389107757) (lf 1157554860700041298) (lf 8389107757) (lf 8389107757)) (node (lf 2105565) (lf 9003074055346641010738) (lf 2105565) (lf 2105565)) (lf 3441009)) (node (node (lf 999903581619609742) (lf 9150548930943806783542) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 5771952199) (lf 1044950571398529106) (lf 5771952199) (lf 5771952199)) (lf 17114734831) (lf 8855139800492854706200)) (node (node (lf 61026184060967) (lf 9372081016405773746266) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027432081) (lf 1071946881334886422) (lf 14027432081) (lf 14027432081)) (lf 113643749955257345633878072) (lf 9150422815860589019164)) (node (node (lf 31339772796967) (lf 1157555956185153558) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694859) (lf 1126034058268065908) (lf 67626072694859) (lf 67626072694859)) (lf 3482023) (lf 8043699237328807100446)))) (node (node (node (node (lf 900812294652559497) (lf 7600842277067709333544) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 7010591510958326464662) (lf 891803996489564198) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853197) (lf 8781559997477323096102) (lf 14832853197) (lf 14832853197)) (lf 3359007)) (node (node (lf 47282624069655) (lf 9298059828740921819182) (lf 47282624069655) (lf 47282624069655)) (node (lf 12819325111) (lf 1126035157578367094) (lf 12819325111) (lf 12819325111)) (lf 66528037642313) (lf 3383707)) (node (node (lf 3624255527) (lf 8855401027962940342330) (lf 3624255527) (lf 3624255527)) (node (lf 6040420427) (lf 1098968478562287630) (lf 6040420427) (lf 6040420427)) (lf 132507192107185) (lf 6862900449926877265948)) (node (node (lf 3288703017) (lf 141303082975340) (lf 3288703017) (lf 3288703017)) (node (lf 16443449557) (lf 8781559988681230073878) (lf 16443449557) (lf 16443449557)) (lf 139654822838458) (lf 9371927859933582409756))) (node (node (node (lf 112161729937546) (lf 7600959370658021179432) (lf 112161729937546) (lf 112161729937546)) (node (lf 12416639145) (lf 1157552659529269298) (lf 12416639145) (lf 12416639145)) (node (lf 8523603999) (lf 9076870032243798425638) (lf 8523603999) (lf 8523603999)) (lf 3408193)) (node (node (lf 1261056277933719577) (lf 9371927869829187059758) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 466993) (lf 111061681373258) (lf 466993) (lf 466993)) (lf 136904835670185) (lf 7822131135164449013776)) (node (node (lf 101716168319113) (lf 9298113886230101524552) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695823) (lf 8707664921597154050062) (lf 1695823) (lf 1695823)) (lf 138555110105268) (lf 9297915703657241051164)) (node (node (lf 3892756531) (lf 1157522970298957838) (lf 3892756531) (lf 3892756531)) (node (lf 118211661586583) (lf 1071954578855804978) (lf 118211661586583) (lf 118211661586583)) (lf 2089087) (lf 7379481342685233922078))) (node (node (node (lf 10035389090458612408334) (lf 9371909852132142661672) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 138001528610995) (lf 1157560357452955718) (lf 138001528610995) (lf 138001528610995)) (node (lf 729169) (lf 9076707909254282559538) (lf 729169) (lf 729169)) (lf 3359063)) (node (node (lf 4228112407) (lf 9150485880549023481910) (lf 4228112407) (lf 4228112407)) (node (lf 2105521) (lf 891810591881609266) (lf 2105521) (lf 2105521)) (lf 138554573168812) (lf 9371864802941729341456)) (node (node (lf 7315365933) (lf 9372081009808703979598) (lf 7315365933) (lf 7315365933)) (node (lf 1712209) (lf 8781695092272004923406) (lf 1712209) (lf 1712209)) (lf 16712130775) (lf 7822239228152575868956)) (node (node (lf 134702859460787) (lf 141298251251734) (lf 134702859460787) (lf 134702859460787)) (node (lf 8120901657) (lf 1126010968523882570) (lf 8120901657) (lf 8120901657)) (lf 9445881518900173848766) (lf 7527109338470707314718))) (node (node (node (lf 14295474323) (lf 7822239238048180518958) (lf 14295474323) (lf 14295474323)) (node (lf 16980091067) (lf 1157562557281550418) (lf 16980091067) (lf 16980091067)) (node (lf 1777825) (lf 9076870038840868192306) (lf 1777825) (lf 1777825)) (lf 3539313)) (node (node (lf 270365) (lf 9372062982216054931510) (lf 270365) (lf 270365)) (node (lf 14430052551) (lf 6124994650483552600078) (lf 14430052551) (lf 14430052551)) (lf 132507191861423) (lf 8855193843688383250456)) (node (node (lf 7449468943) (lf 88520216551438) (lf 7449468943) (lf 7449468943)) (node (lf 1728595) (lf 7305658333195195957270) (lf 1728595) (lf 1728595)) (lf 9445854497302006923448) (lf 8855337961075482624028)) (node (node (lf 30239992635415) (lf 1157560354231730198) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139091) (lf 7748434242956652068902) (lf 138003542139091) (lf 138003542139091)) (lf 3375377) (lf 8855364983772758523934)))) (node (node (node (node (lf 10537279627) (lf 9150368779262130241576) (lf 10537279627) (lf 10537279627)) (node (lf 9076653869361651826838) (lf 945847192018108454) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353237) (lf 8707809049979369701414) (lf 16980353237) (lf 16980353237)) (lf 3424553)) (node (node (lf 118207768879251) (lf 8855364992568851546158) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819292335) (lf 801718808124735502) (lf 12819292335) (lf 12819292335)) (lf 65978214719560) (lf 3506559)) (node (node (lf 100067236446375) (lf 8855419042361449857082) (lf 100067236446375) (lf 100067236446375)) (node (lf 119860459298954) (lf 7305658328797149446158) (lf 119860459298954) (lf 119860459298954)) (lf 9445818463007429755056) (lf 7822131141761518780444)) (node (node (lf 7583703081) (lf 135250735857782) (lf 7583703081) (lf 7583703081)) (node (lf 65426915254343) (lf 909818395200405542) (lf 65426915254343) (lf 65426915254343)) (lf 68727329366109) (lf 6420223629252828135454))) (node (node (node (lf 25840603766799) (lf 9371864816135868874792) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622837) (lf 1071954576506994738) (lf 16711622837) (lf 16711622837)) (node (lf 14967070879) (lf 7453376416366379712562) (lf 14967070879) (lf 14967070879)) (lf 3522881)) (node (node (lf 7969822190145161576584) (lf 9372062977818008420398) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 96718788214909369626001440) (lf 130852890673262) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 68727060930605) (lf 7379481334988652527632)) (node (node (lf 6789194545579406164104) (lf 9371900864724097204300) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 43435743043599) (lf 9224173755661961019406) (lf 43435743043599) (lf 43435743043599)) (lf 2023543) (lf 9297933718055750565916)) (node (node (lf 102266662445202) (lf 1157536164438687758) (lf 102266662445202) (lf 102266662445202)) (node (lf 8191327264458147414166) (lf 945864784405479494) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 115457138711704186634747966) (lf 8855220868584682405918))) (node (node (node (lf 14026940553) (lf 8855220876281263800364) (lf 14026940553) (lf 14026940553)) (node (lf 137451705696443) (lf 1157554860163170378) (lf 137451705696443) (lf 137451705696443)) (node (lf 106390194915959185433296928) (lf 8781596032871411892274) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408225)) (node (node (lf 6375858207) (lf 7896134305132256542774) (lf 6375858207) (lf 6375858207)) (node (lf 630857) (lf 1062947377721999410) (lf 630857) (lf 630857)) (lf 1957999) (lf 9298113855443775946768)) (node (node (lf 15906250925) (lf 9372026969911710318676) (lf 15906250925) (lf 15906250925)) (node (lf 7583965261) (lf 9076897040647423164430) (lf 7583965261) (lf 7583965261)) (lf 17114783927) (lf 9371765730346996776988)) (node (node (lf 12416622757) (lf 1157522970835828758) (lf 12416622757) (lf 12416622757)) (node (lf 16711885013) (lf 1108000968060878930) (lf 16711885013) (lf 16711885013)) (lf 1056889) (lf 8043618172535514284062))) (node (node (node (lf 14295670937) (lf 9371765740242601426990) (lf 14295670937) (lf 14295670937)) (node (lf 16980091053) (lf 1157560359734657128) (lf 16980091053) (lf 16980091053)) (node (lf 1958121) (lf 9076707920249398837318) (lf 1958121) (lf 1958121)) (lf 3449251)) (node (node (lf 1319069) (lf 8855337977568157040698) (lf 1319069) (lf 1319069)) (node (lf 5973286983) (lf 8781325797102559870990) (lf 5973286983) (lf 5973286983)) (lf 140203773255855) (lf 8043618169236979400728)) (node (node (lf 131403384938639) (lf 137449759055994) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410953375891) (lf 8781397859094644441110) (lf 120410953375891) (lf 120410953375891)) (lf 69827377979451) (lf 7822347314543632957468)) (node (node (lf 65424633159703) (lf 97867541782578) (lf 65424633159703) (lf 65424633159703)) (node (lf 999920078253867210) (lf 9002812839971183280166) (lf 999920078253867210) (lf 999920078253867210)) (lf 3490065) (lf 8855392005370522796062))))) (node (node (node (node (node (lf 110511187435657) (lf 9298140884738121613342) (lf 110511187435657) (lf 110511187435657)) (node (lf 135802102669491) (lf 127554355527713) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241869853) (lf 8560181054193896308774) (lf 6241869853) (lf 6241869853)) (lf 3473689)) (node (node (lf 116560313417874) (lf 9150422825756193669166) (lf 116560313417874) (lf 116560313417874)) (node (lf 8523341883) (lf 1157560360003092588) (lf 8523341883) (lf 8523341883)) (node (lf 1958087) (lf 9224434995226674561094) (lf 1958087) (lf 1958087)) (lf 3391869)) (node (node (lf 11544101029) (lf 9371864826031473524794) (lf 11544101029) (lf 11544101029)) (node (lf 1044953874766045382) (lf 801730903155294222) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 62129722695729) (lf 9372026936926361485336)) (node (node (lf 1071961176731410574) (lf 97867340513330) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1744981) (lf 7453286328980669349910) (lf 1744981) (lf 1744981)) (lf 69277487677498) (lf 8043735265026314502172))) (node (node (node (lf 13758734475) (lf 7822239234749645635624) (lf 13758734475) (lf 13758734475)) (node (lf 8120639543) (lf 1157559255793827878) (lf 8120639543) (lf 8120639543)) (node (lf 8523604059) (lf 8781695105466144456742) (lf 8523604059) (lf 8523604059)) (lf 3359023)) (node (node (lf 819742003801809042) (lf 9298113871936450363438) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 17114325151) (lf 90170020921366) (lf 17114325151) (lf 17114325151)) (lf 16175145129) (lf 7895909104260166680592)) (node (node (lf 1333122668064800809) (lf 9298239979323086733370) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 12249124504285802504266) (lf 9002758783581515202574) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 65978550091828) (lf 9297870667660967264284)) (node (node (lf 16174686381) (lf 90169483206670) (lf 16174686381) (lf 16174686381)) (node (lf 65426780905495) (lf 1098969579550310438) (lf 65426780905495) (lf 65426780905495)) (lf 114852675792889672121417788) (lf 7895963155152276619294))) (node (node (node (lf 783713206245908618) (lf 9371873823335123632168) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 516155) (lf 1157536168196784198) (lf 516155) (lf 516155)) (node (lf 17114587295) (lf 9002902918560800620594) (lf 17114587295) (lf 17114587295)) (lf 3457357)) (node (node (lf 6040272926) (lf 9372026952319524274228) (lf 6040272926) (lf 6040272926)) (node (lf 2105535) (lf 909818393321357350) (lf 2105535) (lf 2105535)) (lf 61579966644268) (lf 7896026197850478526480)) (node (node (lf 8560118009301034107016) (lf 9372081008709192351820) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 113813078204559) (lf 8560199055398266290190) (lf 113813078204559) (lf 113813078204559)) (lf 69277286588502) (lf 8855220867485170778140)) (node (node (lf 1387141674337476658) (lf 1071945231530573838) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 8120901719) (lf 1107994370991112262) (lf 8120901719) (lf 8120901719)) (lf 140204578889951) (lf 7527091324072197799966))) (node (node (node (lf 12013723795) (lf 7527172396562072010796) (lf 12013723795) (lf 12013723795)) (node (lf 4094074909) (lf 1157562556744679498) (lf 4094074909) (lf 4094074909)) (node (lf 1826977) (lf 8781695112063214223410) (lf 1826977) (lf 1826977)) (lf 3539297)) (node (node (lf 855771900802154638) (lf 9298113876334496874550) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 47834058006599) (lf 1062958372838277190) (lf 47834058006599) (lf 47834058006599)) (lf 69276749652014) (lf 5829873772398985314328)) (node (node (lf 1062952877965025444) (lf 9372026971011221946454) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14027448525) (lf 909817294749253654) (lf 14027448525) (lf 14027448525)) (lf 66528440295513) (lf 7896044218846057807900)) (node (node (lf 16443154597) (lf 1157552657650221078) (lf 16443154597) (lf 16443154597)) (node (lf 6241869899) (lf 1108015261712040044) (lf 6241869899) (lf 6241869899)) (lf 2105585) (lf 7600959365160463040542)))) (node (node (node (node (lf 109961364504713) (lf 9372080983420424912926) (lf 109961364504713) (lf 109961364504713)) (node (lf 135801968418967) (lf 141303217422446) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241755165) (lf 9076689888258703278118) (lf 6241755165) (lf 6241755165)) (lf 3440925)) (node (node (lf 47830836387863) (lf 7896107279136445759534) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243487) (lf 1157560360137310318) (lf 4228243487) (lf 4228243487)) (node (lf 1630375) (lf 9076843034835289964626) (lf 1630375) (lf 1630375)) (lf 3506557)) (node (node (lf 30239724216359) (lf 9371873833230728282170) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 1044925283033743374) (lf 1663051) (lf 1663051)) (lf 111225898279994892218925104) (lf 6420178592157042720796)) (node (node (lf 3288719401) (lf 115459526557778) (lf 3288719401) (lf 3288719401)) (node (lf 14564368595) (lf 8781451902290172985366) (lf 14564368595) (lf 14564368595)) (lf 139654890217658) (lf 8855419025868775440412))) (node (node (node (lf 13758734493) (lf 9371765736944066543656) (lf 13758734493) (lf 13758734493)) (node (lf 8120639529) (lf 891810593559330866) (lf 8120639529) (lf 8120639529)) (node (lf 6376054815) (lf 9003074048749571244070) (lf 6376054815) (lf 6376054815)) (lf 3424567)) (node (node (lf 1253401) (lf 9298122879135705120814) (lf 1253401) (lf 1253401)) (node (lf 1056831) (lf 91270472073254) (lf 1056831) (lf 1056831)) (lf 136905372803273) (lf 6198817656675055681552)) (node (node (lf 128104447402149) (lf 8043699260418551283784) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906513101) (lf 7453286324582622838798) (lf 15906513101) (lf 15906513101)) (lf 136905641074869) (lf 7600815248872875294748)) (node (node (lf 32439284441139) (lf 747686058359308302) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441748119) (lf 909824992270172210) (lf 119311441748119) (lf 119311441748119)) (lf 9445872513900345000124) (lf 6862963501421172195358))) (node (node (node (lf 927837191354310794) (lf 9371900844932887904296) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8254873651) (lf 1071965573770756166) (lf 8254873651) (lf 8254873651)) (node (lf 778273) (lf 8560199075189475590194) (lf 778273) (lf 778273)) (lf 3473749)) (node (node (lf 1810589) (lf 8855274924974350483510) (lf 1810589) (lf 1810589)) (node (lf 1515681) (lf 1098969577671262246) (lf 1515681) (lf 1515681)) (lf 132507057627309) (lf 7600959357463881646096)) (node (node (lf 475182) (lf 9371909873022863589454) (lf 475182) (lf 475182)) (node (lf 8191291231262545068174) (lf 8560235084195285319694) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114800375) (lf 8043591149838238384156)) (node (node (lf 134702591025331) (lf 1157560353694859278) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973385241) (lf 1071967772995338314) (lf 5973385241) (lf 5973385241)) (lf 140204578693311) (lf 8043600158137004769310))) (node (node (node (lf 12147957907) (lf 9372080991117006307372) (lf 12147957907) (lf 12147957907)) (node (lf 8389107741) (lf 1157555960211685458) (lf 8389107741) (lf 8389107741)) (node (lf 1810593) (lf 9076861031641613434930) (lf 1810593) (lf 1810593)) (lf 3457393)) (node (node (lf 8191210140627843072142) (lf 9371909859828724056118) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5772001351) (lf 1071972169162801234) (lf 5772001351) (lf 5772001351)) (lf 16175194319) (lf 6862900447727854010392)) (node (node (lf 4228243495) (lf 9372063014101892137072) (lf 4228243495) (lf 4228243495)) (node (lf 14027399313) (lf 1107975678353915926) (lf 14027399313) (lf 14027399313)) (lf 136905775554793) (lf 9297996768450533867548)) (node (node (lf 65424767508519) (lf 1098966829831716886) (lf 65424767508519) (lf 65424767508519)) (node (lf 6107586635) (lf 1126035157779693686) (lf 6107586635) (lf 6107586635)) (lf 3514795) (lf 9371864810638310735902)))) (node (node (node (node (lf 1171595) (lf 7822203205952626606120) (lf 1171595) (lf 1171595)) (node (lf 9076653869361651925158) (lf 1157533967026012198) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353243) (lf 9076707902657212792870) (lf 16980353243) (lf 16980353243)) (lf 3490079)) (node (node (lf 47282624118807) (lf 9371864819434403758126) (lf 47282624118807) (lf 47282624118807)) (node (lf 12819325103) (lf 1157562559697469558) (lf 12819325103) (lf 12819325103)) (lf 66528037642281) (lf 3408255)) (node (node (lf 100617059377319) (lf 9150548933142830039098) (lf 100617059377319) (lf 100617059377319)) (node (lf 6040436811) (lf 1107975677817045006) (lf 6040436811) (lf 6040436811)) (lf 132507057856689) (lf 7379409283991684235292)) (node (node (lf 3288702993) (lf 130852689346670) (lf 3288702993) (lf 3288702993)) (node (lf 1098999269854716114) (lf 8781695096670051434518) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 2072701) (lf 9298239962830412316700))) (node (node (node (lf 112161730035850) (lf 7896107275837910876200) (lf 112161730035850) (lf 112161730035850)) (node (lf 12416639129) (lf 1157554858552557618) (lf 12416639129) (lf 12416639129)) (node (lf 14967070935) (lf 9076897053841562697766) (lf 14967070935) (lf 14967070935)) (lf 3440961)) (node (node (lf 10268893321) (lf 9150666020136072118318) (lf 10268893321) (lf 10268893321)) (node (lf 1056825) (lf 115459727884370) (lf 1056825) (lf 1056825)) (lf 1117024664621220008) (lf 8043492064049366286352)) (node (node (lf 128105521160357) (lf 9298239987019668127816) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535523139655) (lf 8781451897892126474254) (lf 44535523139655) (lf 44535523139655)) (lf 136355885252788) (lf 9371702679952213475356)) (node (node (lf 102816619602099) (lf 891801246435426318) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804116164759) (lf 1107983375874834482) (lf 135804116164759) (lf 135804116164759)) (lf 69827243729007) (lf 7600842271570151194654))) (node (node (node (lf 1225023082331373585) (lf 9298239969427482083368) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 104466222637234) (lf 1126008769299300422) (lf 104466222637234) (lf 104466222637234)) (node (lf 1056857) (lf 9224281861844227407922) (lf 1056857) (lf 1056857)) (lf 3424599)) (node (node (lf 6375596055) (lf 9371846809433940754486) (lf 6375596055) (lf 6375596055)) (node (lf 2105505) (lf 909824990391124018) (lf 2105505) (lf 2105505)) (lf 131957301805228) (lf 8043708236831480463376)) (node (node (lf 1351139265865973805) (lf 8855401042256591503444) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 5436465225) (lf 9003056021156922195982) (lf 5436465225) (lf 5436465225)) (lf 16712130743) (lf 8043600157037493141532)) (node (node (lf 12148170917) (lf 747686058896179222) (lf 12148170917) (lf 12148170917)) (node (lf 14564384981) (lf 1044950573277577298) (lf 14564384981) (lf 14564384981)) (lf 2105473) (lf 7600896314765679738910))) (node (node (node (lf 14295670931) (lf 7896026214343152943150) (lf 14295670931) (lf 14295670931)) (node (lf 12685058221) (lf 1157554862176436328) (lf 12685058221) (lf 12685058221)) (node (lf 2105553) (lf 9224471013028577312818) (lf 2105553) (lf 2105553)) (lf 3375481)) (node (node (lf 270361) (lf 9372080996614564446262) (lf 270361) (lf 270361)) (node (lf 14430101703) (lf 6567716508253387145230) (lf 14430101703) (lf 14430101703)) (lf 17114718415) (lf 9297915701458217795608)) (node (node (lf 61026049777679) (lf 141303082745889) (lf 61026049777679) (lf 61026049777679)) (node (lf 5772050515) (lf 7453232285785140805654) (lf 5772050515) (lf 5772050515)) (lf 9445854496202495295672) (lf 9371846795140289593372)) (node (node (lf 65424633258023) (lf 1125988427595989014) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003676356819) (lf 8560090982201348735014) (lf 138003676356819) (lf 138003676356819)) (lf 3408145) (lf 9371873817837565493278)))) (node (node (node (node (lf 11611021451) (lf 9297942731852075089960) (lf 11611021451) (lf 11611021451)) (node (lf 9076653868811560468630) (lf 1157540564095877158) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353229) (lf 8781596026274342125606) (lf 16980353229) (lf 16980353229)) (lf 3457321)) (node (node (lf 100615985504407) (lf 9150512897748741242926) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819292319) (lf 891790800672309262) (lf 12819292319) (lf 12819292319)) (lf 61579698176040) (lf 3539327)) (node (node (lf 1384489) (lf 9150566947541339553850) (lf 1384489) (lf 1384489)) (node (lf 119860593516682) (lf 7453232281387094294542) (lf 119860593516682) (lf 119860593516682)) (lf 2007157) (lf 7895918118056491204636)) (node (node (lf 7583703057) (lf 141303754063990) (lf 7583703057) (lf 7583703057)) (node (lf 52232641470535) (lf 945847192219435046) (lf 52232641470535) (lf 52232641470535)) (lf 68727329366077) (lf 6862945487022662680606))) (node (node (node (lf 43432789811215) (lf 7822347321140702724136) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622825) (lf 1157555958064201778) (lf 16711622825) (lf 16711622825)) (node (lf 14967038159) (lf 7748524321546269409330) (lf 14967038159) (lf 14967038159)) (lf 3547567)) (node (node (lf 3959676957) (lf 9372080992216517935150) (lf 3959676957) (lf 3959676957)) (node (lf 1564861) (lf 135250937184374) (lf 1564861) (lf 1564861)) (lf 62129722466349) (lf 7895990169053459496976)) (node (node (lf 8560118009301034123428) (lf 9371909871923351961676) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 61028197556239) (lf 7748524301755060109326) (lf 61028197556239) (lf 61028197556239)) (lf 69827109511255) (lf 6862972507520915324956)) (node (node (lf 102266796662930) (lf 1157540562485264398) (lf 102266796662930) (lf 102266796662930)) (node (lf 9076798002144061571222) (lf 1044943976207810630) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 115457138711704186634616894) (lf 6862999530218191224862))) (node (node (node (lf 7674638256168252850312) (lf 9297942734051098345516) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124085) (lf 1071967772794011722) (lf 4094124085) (lf 4094124085)) (node (lf 1827037) (lf 9002956961756329164850) (lf 1827037) (lf 1827037)) (lf 3440993)) (node (node (lf 34636696838159) (lf 9298086854736732602422) (lf 34636696838159) (lf 34636696838159)) (node (lf 696393) (lf 1071954576976756786) (lf 696393) (lf 696393)) (lf 69826572574799) (lf 9298122862643030704144)) (node (node (lf 12684992677) (lf 9372081013107238862932) (lf 12684992677) (lf 12684992677)) (node (lf 5436448785) (lf 9224470993237368012814) (lf 5436448785) (lf 5436448785)) (lf 140204310192311) (lf 7379535384781250838556)) (node (node (lf 134702591025317) (lf 891801246972297238) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564368537) (lf 1126015366570393682) (lf 14564368537) (lf 14564368537)) (lf 1056881) (lf 8855274911780210950174))) (node (node (node (lf 14295670941) (lf 7527109347266800336942) (lf 14295670941) (lf 14295670941)) (node (lf 1564735) (lf 1126027460996972648) (lf 1564735) (lf 1564735)) (node (lf 2023657) (lf 9224281872839343685702) (lf 2023657) (lf 2023657)) (lf 3473785)) (node (node (lf 1319065) (lf 9298059835337991585850) (lf 1319065) (lf 1319065)) (node (lf 7047028807) (lf 9002686725987477143566) (lf 7047028807) (lf 7047028807)) (lf 1144046262788145326) (lf 8855274908481676066840)) (node (node (lf 131404458745999) (lf 88520216608782) (lf 131404458745999) (lf 131404458745999)) (node (lf 119861130461395) (lf 9002758787979561713686) (lf 119861130461395) (lf 119861130461395)) (lf 68727731871803) (lf 7896134290838605381660)) (node (node (lf 93694038668630720082395158) (lf 108862657576993) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1126021967399051474) (lf 9076599816266155704358) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3522833) (lf 9298113863140357341214))))))
set_option maxRecDepth 524288 in
private def p23647 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e40cf841104de33fc69d85f699ff00b436588ef81f233fa284c16d0bc2179447a85e711e6178c47b85d7132a29dc1828d430a1219b42f5867b1a8a23bc4748521079a15b2477c5e10bca23d40b689951a8a29dc18285e711e6350c284866d0bd6187447783d50df6002c093882e9a8b08bc118882f00161bea477c16d132a29dc18285e10bce23cc6a185090cda17ac33d860512ee179447a85e311ee175c2b6856b0a4623bc46080b31a6d14262f085e711e6175c23b84650a1e14241ac836509ba2384365805906a5350e0ce819f105e002436548ef811614f40b685e108e6119453b8305149a0f041d388ee99ff0d9402b416d8bc2179447a85e308e611b40b68cff079a0f5447486fb072e01f429a4cff82da178c2f085e511ea23dc239846d19fe147c290839711d133fe25c85e10bc623dc2eb8cff0eba350607a841104de34c62d4868f0bde184c0654cff8bce178c26984d519fe12e42f085e511ea23cc2eb8d310ada19ec2f5866d005a1b2c69fc19f06ca143a698c23104561bec03c88c0997309bc208856d0b5219e430fc6890d0d05b62f0816d105e33fc698861f197134de03e86fa997332e44c9461f8bc2179c479819d0bca23d41178cff0972175c093861d0c3e17ac2f6866d0c0e143c22d836106ca02d446b86cb000e1bea698c5d70bc2179447a8cff02da20bc11785e711e6067425c84550a1e19b42f5861d024d05b665985e10bca23d469888d707a2047c2f18cff11ee05b44608d370a4223a403e807f0df61d742f185e111ee09bc20885e511ea08c469ec0f7016a180c69dc5e90c1a032a69bca7b0906044c5134d3587c634ce1cc838482db17842f288f511ae0f442f388f306c2178c67f84b911ee175c16a82c70a4608ac53d856d090611f433d8a27151a17ac336850f02da060c43e4d31895a17842f385e309aa34c467f85e511ea23dc1688a7b0a46230469b8cf89a6311dc23984ad1a6133fe2f085e511ea179c47985e308ee11cc2498497092a20bc46b8d330bc2179c47985e511ea125446b8497105e124c23b847305aa0b4467f8145091e0c2a67fcd3b0bc2179447a85e30bce23cc24b882f05a2135467c8d35092a235c005806519fe020269dcd351a6f01ac2f385e309aa134c01380029a6b179c2f18d351a6e135426985e10bce23cc2f288f5092a235c24b882f092611dc239846d072e0c340058063005e020a69cc5f10c1534de69a85e10bce23cc2f288f5092e20bc2f182d109aa134c67c85e10bca23d42f388f3092a235c24b882f092611dc239846d072e0c34005802f011134d62f085e711e6179447a849511ae125c41784930bc611dc2398d3389aa34c618385e50bc60b541688535091e040c09f4d2f83ce14d2696c06101d534ae16582c7137e096a694ca8302e6288a693ca5906762a4a692c5e70bc6134a691c1f5022934860a8814a9a3f1784222847a9a3b12c42bb473d9a3a0994130873c9a3b1ce4136876e9a07340c0654d1b858e11940764d198032000a68bc45d0b7e088432d4d158bd218a40e54d1383f206d2688c487069d14762f3851c9a1f18d415e4d0d8a0613a23f3c48706a11ed63f38041007e1ed23f3c7e7007a2232349c6930579342e10c848d042934262f886669a0f060424481869a0b17ac33d4d0388ba1834344865c902320bc1488810835f0a040d746638bde198c22e4cff8046000a349c63304431a5434941c797be0fbc5ea41af84be08840d782bd19fe071a680c6890c5133fe31486890c690326064808099fb12d42bb4cfb81fe33ac23982d88c57032c0e5860f0cfa18aa67cc10304ee07a267bc483027933d621e83fc99e70774095810899e3075c0de4cef83ae0202676c48917b533ae07f80bc81cf03ec14c80e699d309bc6714ce780ca000a672c48709022f822e1c5d90b85338e2ed8411057a032c31a86890c1933862ef850d19bf0af433786710c713376344866a8cab1a5432a46498cd21a543244cdb83ce042a66ac46d08ca0b5c16383ff00d203aa668c46d08ca01ac1ff4a0f82e2053a4dfca0f0bc617842c782410bce26fc27f8169029d26fe4df8465141e121c23b834f1992178c2f0858d08da0ff4663c06b193526fe6688a0f08fa121466485e30bc216341f189bf198e04342f385e105aa0b1c53e8cd509fe060466cc01b19af018c0014cd5866a334e17f82ea937f283c2f185e10b1a0fec2c782410bce053c0b4817109fe0d244df4cd1941e178c2f0858f048216341f1814f090e179c2f0816902e213fc4dc833506920c5c5234ccf867a0c5a478c5e70bca126424d88f0999b0e841774ccb87160de2664c5e30bc232fa663c3a106f5331629181b29987092c65a4cc180c2000a65fc2cb058e32f612b858e997705dc08a4a0f8bc61784507858e9973179c2f2847708e6120418484b6996f07d44fa4cb583ee06d2659c5e50bc60e4c2994a0f84820b2c1638257195a283c650c1510299283e6508a0e99630c8418a4caf88fe2a3a656c241192932ae2a288bc995317942f181d90a69217e19d831690bb179c2f1885f10b9329e1928314994b092c0da4ca3802e0164025485f8bce178c25f84c11171217642f84bb10b932860eb810a993f019c0014c9d83b614d264dc017000532661da8384992f05cc4f64c9582e6053a649c17314f132465378173143d) (ReplayFast.packedGroup 6 0xe4c01485e70bc611cc23282d1058e0eec10b80e10df618ac36584d310791bee05b806101551b2e2f385e50bc21dea03bc0290332349446081e700ee1b2c1368a0c833300a42f385e30df606640b684d308e611dc18487ef1329066623984770612179c2f285e3096e34bc0cc47ef8bce178c2f0893b097624e237dc4810fdd19b6336826d8bce178c2f0826d0df625c2434c24d036521862f285e3193920f651b8a8705a20b1c47a47ef8052349416a82d11a8611dc239830d0bca178c2f086d5132a12ec4b9893b092a264a03cc5e50bc601ec03c853a8ef71dec25d896f0a86259a3bdc5e50bc617844b9854312d11c162f285e30a6a01fc29946fb897e21ba136c5e70bc209b236ac5e70bca12dc2f0896f10b224e424d89928c57290465b8a2884db12ec260886c842717942f1807500e614ea0ccc2d505a233da06fc2130ac500a62f085e3128e00a469285e71286037c25e866d10d1037e0148d250bca17844a285e3128e0b44165819901be07a446c8a8481bf037c69285e108e61194240847f196629341dd8a8714da0e8449f41999a4a17942f181988397005c66b419990c2327454241578be217fa0a3c0d31385037e01480df1a4a19b206fc0291a4a17842f289450bc6251c2f3894305aa0b4443484bd14ee125424b8931107a051c00485e70bc2250c36a83651a4a178c4a38869097a25dc13681990bae00d44308057003217dc37d85e90d0e168a014c029020e055c0f380de82af05442f285e1128a179c4a18029107a125c69285e3128e055c0e58a770b322a042f185e10b1e1896120814c839717842f289450bc6251c0ab8521127a037c2f38943005220f40ce822f1a4a0b5416882c7090611f423f8183112e34a42cf81d700fe085c3bd80e101ea0a2467141578bca17844a285e7128600a441e849714f6120c23e88d681bf0424014c5e10bca25142f189470bce250c2eb802912620f441b0849501be21a408188c50a4609a4115856d1a2a19e206fc199097a09b40ab850f19ba1892014c5e10bc6251c2f389430052002436a80f9033e0d9402b85f70bd2189406f88c5020621a425e826d02ad037e2f0802900161c1400486d50bca25142f189470a46037a014c5e10bca25142f189470052148c29088c5127a040c03f847705ae0b5401c8037002e017a014c5e50bc225142f1894708ee0b5c16a81cb0daa017c00b80290ef600dc208826f0206231411580f50c5500a669285e10bc6251c2f38943005221a425e8cdb1509072e69285e10bc6251c2f389430396040c43484bd03ce2a120e5c5e70bc2250c1b2819f01f217944a285e3128e175c46282690456072c31485e90bee18d402982bd0076178416b8d1b01b21fba06fc5e50bc225141ea822b0bc6251c13485e712860d940cf80f90bae119416b82c7039618a42f485f70c0618d402980b1057a00ec04580df01de1fba47bc3d5016923d6511821703ee038246cc5231189235e54685e105aa0b1c0c18a2702e6225a460c5e50bc614d2430c5e50bc225142f189470a461484462893d00fe01f43bd870501ea104413780cb07aa08c405a882f8c1a1a2430147d18bda19ba37dc5790bc2178c4a3846d08ca0b2c163825d0802241c2bf89408d97000c3368103003e0042336c2d50596059a284c5e70bca29ec5088139096d05b64c582ff132503862f085e711e6142446b83610bca23d424a85e311ee1b2c43084bd0bae0664287866f0bda198431c866d0bd6181469b816d150a148c46087d10df608c407b882f07a201fc05880e10eb91b2e2f085e711e6179447a850911ae12540b685e311ee0b541658d450a46230436588d9097629dc0b385e70bca040c25b46cb8bc2179447a87d10df608c407b850911ae0f442f388f306c200bc016875d0d96067c67f85f90bf617ac2f686050c72198407080b29a9f17c43114d458bc21f446a786fa8fa320bc2f085e511ea35446a2807d00f623043ae822b0fa1351641785e10bca23d42f18d4511ed354669b882f0bc2179c47985e511ea05b42f188f710c212f45428d458a46351269bc82f0bc2179c47985e511ea142446b849506c2178c47b85d70a3e14d469b8861033212f4136850f0cd617a434385a9082201fc3ae4d378bca178c29a851f105e178469b8d4f8bc2179c47985e511ea142446b849507a20d842eb82310ada19ec2f587d101ee17e43ae80290d96067c02b47d18bc2179c47985e511ea142446b849507a2178c47b85d719721f4425d86cb005a23626a2c07d118120be2f185e111ee179447a88e90a42179c479850911ae12540b6847708da0b4416d88d9066600646a68a85097a2184016802f0d961d746a2822f045620bc4608cd719f135362f285e30a65352e03b80028fa3178c2f088f70822179c4798365033e03e42f288f50bae0b5c3e84d458bc6178447b84110bce23cc1b2819f01f2179447a85d705ae14841e687d18ada19ec2f585f90cbe014c22e80db0076346c3e84d43891e0512284c47708e61424249830d0bc2179c47985e511ea142424b882f00121b2c00586fb1a8a350c2f085e711e60d942f288f51a930f546a3c0f700ae34ee2fc85eb0c0a02d2070c08b0bc6178447b85d708ca0b5c163841104de117415e80e101d61f42284c5e10bce23cc2f188f70a1212f425d886111b200b401786cb0eba)) (q (ReplayFast.packedGroup 6 0x1044e446518ce6089e33285fc80a7067c1b28052828f178c2f08227002e051c40746379966178c2f085e508da119432887050032089c3cd83fd0c6d19e605b870881a3034431880610151194629a8d4b0a6518de4b680c1101d18c62f185e10bca25cc239846505a20b1c1df821912d203842a1809313e918b62088d308c530ed405446138cca184a30dc5e70bc6123c240848709aa28945108503144517a62f487950ee2031439445e98bd21f9406089228c3301a464c460d84a2092c52145f18be21862302ccdf0a1d17ae02885e50bc224ac24b88328bd3030c05f880884271784109874a878f09440a642138bc222d4061888a81930944445409b944229f40fb8a3480ff01dc08e4079807e271203bc2d1058e342a03ac06b000501be07a80ca80a3178c2f085e712e217944b7806f0e0e03dc1ea823100a20f1c02885e30bc2179c4b885e512de01fc463852300ee000c030821313e101462f185e10bce25c42f2896f00fe231c291809b101a01bc383823107aa175c16882c7011602340708051043214f42b486790bd2183403c80750f3101e607b8411118901d62f085e50bce25bc037870704620f542eb85e312e201fc46385230116026c406808d01c20b441638051043214f42b486790bd21a1c31482690596072403b800300ea257420485a50af2093c03c40778bc617842f389710bca25bc03f88c70a46008c012886d09b600a403b861a80a3179c2f0806f0e0e026c406808f12ce022c2f189710bca25bc03f88c70a4601442398465091a0efc035800301921e64011802510da136c659861b005101fe31685e10bca179c4b7806f0e0e08c41ea80f70bc625c4031807f000602d430186050bd217ac30685f9118a1e64011801d004a21b43718029032e0d7c02b462d80a2120c316863100a211dc2398635891e0c1a318c06f00261b5203fc5e30bc2179c4b8841108121e6403f895c8c5b0b443188051059607a409684830c5918c62f085e7013620342f2896f00de1c1c11883d501ee178c4b885d705a20b1c28f81e70c6a275404680e1043214f42b486790bd21c14318463580ee17842f285e712de01bc383823107aa03dc2f189710116018405880030c0600942f486318f32104449f462d8bc2179c028847708e60c3449c848f02d917ce15e80b30c6e17be33e86048a77119416b82c700ce03aa04dc2270136000a1e3c7990822231441780b084b718dc15e422785ae005c68d409b88ca0b5c1638d2c80f3096c494405180a233042f385e30bc20b5c16a82c7002e089c0c08d1b1176203401e86e30042007c01484db04da01e451140518bc2179c037870700a2026c11380030bce178423282d705a20b1c03180eb042a203404680e0844f178c2f085e712e211b423282cb058e005c00c89b1137e097420089d1125215fc4b5409b80a217842f3846505ae0b1c01d80ef01a62032028c05113b2179c2f08079134a026c45d8c97069613fa04dc2d5058e121c0c140798bce178416a82c7007601e2028c9d90bce178416a82c700a2269403cc181013501464ec805102d201e40378059001a027608f811080f30b1c16a818308fa01e2028c9d90bc2179c45d805100f211f464b4051807617842f285e712de01bc383823107aa03dc02c80b30dc618140c885eb0bf2014204dc17111750266302867d0bf101e623b847305aa0b440a2830b0da901c62f7865080df01bc04c85e70bc2178c4b885d708ee11b40018017003201c43cc80f5082209bc46286130bde1a3c04d80790b5201dc25c83328137178c2f085e712e217944b785210a46257403e88c68133022c2f385e10bc625c42f2896f0bae0264036809d0136019c406879912ce03842b183c70a86089c1458a41017e331449485691a561a0c10185f10c61048e0ba8a2480f71a5431640798bc617842f3897104de104416b8d1b101a022c2f2896f0bae11b423282cb058e272c06080bf01b225ac494840104ae15e44df81ad0b4a289c342820d0be60384316822703fd01be16a82d105960b1c0378cfa80e3178c2f085e712e2179403c896e80df01ec00182d70bc617842f389710bca25bc2eb846d08ca0b1c032807100de01b4075895d118e14ec3cc880d081214841348979118a184c06085ef12d61a3c1ff85790b4901ee16b85e30bc2179c4b885e512de1194163801701de2034091879900f301ec03c80250046257401484db10da148430dc4c11509048e07980170bc617842f389710bca25bc2eb82d5058e104413788c50c1a17a430d8635128621b44a08859045e065415e828f117606040868122928317842f3800b000a24e437181971281250e2f185e10bce25c420880f3118a18342f485f7002e0b5416582c7003e009c371802906be015c0c8819b117621640c0812d1a4a059a4a0c36301ea17dc02b493f8c1a231249ec0b50d0224c63328608920f064c28748f59926288246cca1702e6294246bc01b0005231613780ca918301941c048978bde03dc30480b490c3179c2f184d4907b185432d45fb8c0a19f432f45ed8bda17ea3f7c6690c2b1a5430a419988e611940328061077901de6a68077091e06623bdc24f03691b2e09681088cdb07e4070419990c201dc336848b033119b62f285e31a5d066601485e70bc6134c336883c80ef11dc2398077060e11fc43081990906) (q (ReplayFast.packedGroup 6 0x294222ac2d500760b1c0c3830f08da1194165825d080211543048881121205d43104609861e11b4232840105ae00ec68d833f0c421f74021888288ab0c3c236846508020b5c01d8d1b0c1205d419f8455018a226a010c017004118de23b84650912123c1a64021804218dc33cc30f002e19be23b8465088e0d42010c0170041084e533825108da119420085e3042616dc532848d143605cc321c8830af62222109c5e100a2084c271890e8043008431bc0191379008600b80208bff04b408344db90ca15f443540218bce178c2ff84d5061e17942f082cb058e111c4e489c509b626fc2c789b104ae120c247848d138626e4281833b12a2008465489ac89b70c3c22384da8bff179c2f285e30bc20b5416582c70bfe005c01389c909a6059c4e28637137e163c4d882570906123c2468ca9138626e401085030676254231bc0170bfe0c3c26dc46d08ca0b2c163825d0802274426d825107e62422311c30f08da1194200831506261884311863189ca138c02846238bce084c26f888501861d1a310c3f3152518261288a928bff05442f385e109fe05a40a545fd8b6e29922fdc5090d6e010c3604509807e01043dd44db8bc20b5416389c913a20cec1f989b9091e122c0c489cf0b6e014427188b488ab179c2f087f70fea13843db444788ee119468883b887a31ed436743b98bce178416a82c709fe12240c0435d81ea08b405a43238bbe067424c850e860b10ec2ea42db90f632ac45642a781760212136c209037e0a6405342158bbe14320ccc531083a16ba0b6c5e3047a14b42b9414780d60e12093c26f0b4d037e22382a708fe1752065c45d107a038a05ec0f9081e032a058c0f504d6032a057c06507260e0a036c23107aa00ae22e85fb0161001600280170bc6178416582c70006018c12b892d0b1e1832003c0f904620f5469d8054800b001424085e30bc217944b980510056125c42d800705aa0b44002848f027d00ae0038a0a8043272c4e18565139d001e00380050bc617842f2897305ae11cc168802b017a1c241ea8231004100ae24086371336178c2f085e512e6014416a82d11326125c2b2885b133e05141dc80de804301442f085e308ee0b5416b800700be1b94005c365033e351a003c5e30bc217944b98051004202bc0058009000e216c384849706b9002e010802b015e178c2f085e512e60144372806d092e216c005870904623522036c5e10bc61b9407c8021005602bc2f2897300a2175c03684dd0a1a19bc33a86710c7e181c311812710b6002c384823111ed049e117812680db00140108305091e29e44e185e30bc20b54163806d1441008600282e50c6e178c2f085e512e601442eb82d5058e24ec1b0849507a20c0428486410cca19cc24089c300421b94008819f025a143451084dd00db05dc36a4021800a12042f185e112760084002847708ca0194036800305f200643f340218bc6178431b847308da0e5c010895e80db001424080510bc617842f289731276125403283b50006051c4f3402180a2178c2f085e512e6125416d838b128e29a40108ce6800b178c2f082d708ca0b1c3718477000a178c2f0847300da0064001830900c2085449d848302d901b62f185e100da1e6c23b82d505ae001402f86e508da11941a78955007e26f4060896d080226e419d89bf139212244d840798bfe18fc321406d8bc6178403680d1101e01e400140d185ae346a036c5e30bc209b416b8465058e1b8c02885e30bc217944b9893b092a01b4030819900ca018c382847f01a101e62f085e308ee0b5416b800500be1b9402885e708ca00640118025069e21bc26d894712aa12fc03c426d88ee00142398308800b178c2f085e512e601440028495092e24ec42d80af0016002438486e504620f54098c3651a8d001600280af005617842f184550dca03e409886650bfa015a098c5e10bc611543728005064600ac05785e512e601442eb86210ce6143426e826d021a04c442d822f0249115600280af0bc617842f289730012001c42d870906bb08bc07b83d5016a18243328621024d00ae2f185e10bca25cc028845508a60d941ae86e5128e0024003802d0056216c384886f0f3608bc305c26b1a790c8e002847708e60c1a057c0510bc617840ce819f10b6002437240058bc6178400280af0cf109b623b846505aa0b1c34340af800a17942f380af064612dc098800f04da3302191c5e30bc217944b985d7046224ec1e88005011603dc059805106c2182c31f866705ae1194163832308ba18c4371c0ed101d18c606d89c28647178c2f080af00c2003c00180210032251c1918a5a800b178c2f0893b05ae119416380ef101e001438486310dc6279a318c0050bce179425b81310c62003c13680028c63178c2f08465058e0b5c0778215101d09b623b82d50bce178c2f08465058e008400f8019128e21841a7818104da22fc27f8d28800b178c2f08465058e0b5c077880f0bce179438284b7026204e400286e5135a178c2f082d5058e00f40c088be842b17942f082d1058e01940318199042a158c31847058bc6178423282c705ae03bc40789c301a6279a371c0f30bc617842f2897307a2014424a85d708e61194118808f12d20f0429e893d0ad51a1e1a981890d0d1b560c488be8d0f178c2f0895500a222fc27185e30bc225542f388bf09fe) (ReplayFast.packedGroup 6 0x32416a82c703060b2c12e80210bca178c2f0846d08ca183425d8889111615ec44183ff000618c61be806900ee158a25dc60d0dca12ec0f5863102e606d45094631836a28fa25dc02909161b94306800501920b2c163825d0bce17942f185e108da11942b184bb0bfa1384493857b123a0ffc1be84548bfb124c2f285e108ee11cc2dcc0511256125418389008a1b18c42f385e11216138448744bb8bc217942b183990d860edc648831987e20dea064c2c7059609745498a2d0cde325430686cf0137122c2f285e108e611942b1850d037d00a616a82c70dca060c00284930596097419985e1092200a44e88771139100a60108347063e013c66a8002800b0b2c163825d0dca17842398465000a120c247848d150229e453e8a490b6e0944014809b041a0f044f383a71235026e2f085e5125611cc23280e1037e150c03383c1123500a61288a35005201d60f581b4805317842f28a7d14f216dc495802108e6119407086210a8600a448d40058dca001423f8a8111ea14ea002c2d5058e1b940c182cb04ba0ccc04d85b90192120425d853b05960b1c12e80210bc217f446c8075144a16dc12880050632248c1f88a1f00d60e0c6a581bc80eb17f419a802102e6333403a8a6e8193178453c88f514fa16dc06445b9945a2a5c540866f09021b3c2398465037e0b6c286c06700d60ef225dc02102d71e5418f409b85aa0b1c372818305960974199830f004217942f0847308ca0b4410b860d01361204384816b098217f42868a25142616dc49580e10a8607e448d89d900531d2c1dd400580a200142f385e309a600a425d8d2889830b1c16882170bce178c2f0888b11122214438857b11060c64269887f09761302286c5fd02e632d451f416b858e0b4410b85e1068617f40b58a250b6e18c448743438bce17942f088811116221c44288710a82137c547416b858e0b4410b85e70bae17f40b9816b147e07dc07088cf119216e41ac850d0c920d0a384c7091459026e16382d1042e23d404d88708ee309444d889cf02e616dc44546e586661dc437247078bce179438388f111a6125c46a477180420d2418f87710f2b334400147718692179c2f084ff02d218340a7474b80d2000a3a3c62b03ee07f44ee4709952e32d4521470581360452372c489090a11f416882c713861c143718487090a12244d8847d13861b5437247078bce1794414882b092a2092372c9b9139e179c2f2847308ca26941e081fd074e23b437288ea8e0b26c44e789d10bce179416882cb058e09644da821703ee093446788d10dcb125c08946e3843a1b560108c9e8d9f07ac08a46c3944a27b451f86c1849a1a1e0fa81b48cdf2a4c0b98a2c8cdb16dc2754643874e07e446e42db8bca178416d46378bce179444f889d092a2232311ca5113da28fc1d3824d03f2232a310ca7913ce28d42db866c8c37253c270894a85b70b6c30d85410a7e21da30dc5e10bca0b6c07085431161182646788d1092e208a2feca8f02e628a22f5c9610afa258a260ca23150e07dc51b43c78b0215fc0024333866611b4232840105960b1c12e85e3078e130453382510c12296c2f586430cdd17ae53082d5058e060c08c848d0bfa17aa304ca6105aa0b1c241847f0306182453244c18a761302304c5b70cdd13062f385e30c1213045454609829e0f1c549846d08ca10042f385e505ae0b5416386090902123c2458a8103062a5c28188b300a222dc062853f0a821ef44558879014a03aa304ca930bca178423b847308ca0b54163834d1a4e13a42818a81090611fc0c18a97113e228c44d853f0a82031444c88730f6e02941e043c7878e14ec53343c788da119420083c70a7709440a743c78bce178c1e384c19a4213521e3c14f1516121c23e860d078e0fbc53a806b08ab008400143c799622964540847708e60c1c19282ff125d0cce0b482cb058e09742f385e3066611541e384d309aa0c84017862288ab11b4232840114ce298412881730c62286c31b84c0878f0ccc236846508020b2c163825d0bce11dc1e3845504a214ec0b9863109820d3430d83f3123914ee2f385e315061884432891d097a2482260c5e30bc22424487857b12190f1e0a883c708ab0ccc0b482cb058e097401085e713a22a4c5458173145a120c247863700062a04693804f0a0614ec306890a866705a42f385e30bc213fc19a833309a613540b1832106262812199c48708fa0b2c163825d08ee11b422a833308da119420085e308ee11cc18386090d0e1b0c3608a5b148e297417f8863098223fa360c6c102991b0e2f18029120a15ec48146c18bce17941f9891d123e23ec25f849514ed1a1e2398477060e299c5408a5915160c9417f88f88c130524128847308ee0c1c5338a8114b22a2c19282ff10cd11560a8814d02d2179c2f084ff066a09445338a8b004b0c941894021803200942f085e30b1e0904010860908aa298433cc175029d19be2f08005116a15fc445402580320092109c4df0d8600fc3de40258bce178c33c84d505960b1c12e82d5004200ec304818708aa19bc5308a6714ba05d4109825110ba009443f4679804200ec33c80190cdd19e600c82cb058e097416a8021007618240c3845514c2008c1094609804200ec00c844688ab008401d830f088e19e42f185e108aa26fc2c683e3062e0cfc19e8a25091e)))) (q (q (ReplayFast.packedGroup 6 0x1401d818101460324028812309260024010847708ca0d4c248839b0dfe0c7c318845480a30b541638005007606042f385e1090a13fc2238a29148218ac0288171152e093426040a388aa14f416382d10192085c00485e70bca178c2f082cb00d2188412b858f0c1a182203fc0d3008901d6034807e80bf11f465740518012178c2f083fb0b190026002803b05aa0b1c02f8487091e122c0c480090732048c028811f00ea0b6c0888a2880eb017c245848f05a20b1c371821680a3001402f848f090e048c004803b058e0b540c4848b09020b4403a80a300a205ac4df80d1152e085c3158a4103db09341a1416b80be1204247848b000a00ec16382d5090e0624004812300ea028c19980518bca17845108a29073607b402840d1814601d4002805f091e121c091803b058e0b540c4848b09020084068833314fa0e6c19f816b14c90e6e2f385e5102a227c24b889c866701d4002805f091e121c0918009073200ec16382d503120b6c0f58cba83db179c2f2853f09be22da068c5e50bc228845148a2d0b6e014602888bd092e2082051c00500be123c243812300120e6401d82c705aa0624245848105e6026c5108a7d0d9e0b6a03ac00500be123c243812300120e6401d82c705aa0624245802105a22a3c16d8217193e0872004c0050076017c24782c705aa121c0c4848b0042178c2f0847308ca0b2c091800301a2002417b83bf01461b5412b858f0c1a0d0a004c005091e121c091803b058e0b540c484810012001401d848f058e0b5424381890bc2048c45885e5115a179c455848b09020bcc4478495144229e453e85b7137e2a0202fc005007611dc239846505aa0b1c02f8483091212341dd8187066601d40f6817507360d0452a82db02360c1c04d439b800a017c244848d066607b40ba848300ea0b54163803b030e119423b835308e60c1c31b433388ca11b423b80050076017c2448353004211cc24683bb05aa0b1c0c383330dfe0c7c2f085e30736163c1ff439b819218aa199c48d0912120c2f385e50bc2252c4a7894d0c362a3c53c8541092e237408d884083e729241a08a7883db1c1c547405f8bc6178416582c700be32f416582c700be096400281ed090a048c01d82d50312119423b8353004211b430683ff11020c7c37f409b8bca026a0f6c05f000a00ec2f285e10bae11dc239846505aa0b4416383bb042e0ccc24883530312124c09182db14aa28a45208a71151e0d0444c88731146227c1cd839f03da07cc2fe856b0af219ec2df867d0d310cce02f82c705a2085c23984650776001401d85e30bc20b540c08447077218ac2c783c7077a0ccc0b882db0982093452043c78bc2178c02f862b0b1e0b1c168821708e611941dd85e50bc211b4232860d07fe246c48b88cb078e150454b43bd94b21c2454b43338f7a28a203aca4914fa0e84534405f88e6119403a805e85af285c1a08a2480bf00141998485024600ec16382d50312119423b835308fe17942f082d70ac607ac10780ef001204542dc8a16801300ec2f385e50bc20b5c23b82d5113222ac45888ad0f72137c01f8a790d7e0ef424a805f0012223a37fc7470dfe2942199c005007611dc23282d5058e1dc452a8a2903020ccc1a98a8f068226fc2fec5e3000a05c445085e111462a5c2be8a0e8667001401d83b9066a0bbc36a85fc8137026c199881d092a204a3b8c47308ca0eec002803b05aa0b1c0c0877102460b6c0f587e70e0e32ec3de47e785b607ac2328477000a00ec1a985e70bc2226445588b109be0454512412382e2048a3b8c6d50ee11ef650b83a1143d1e560b88a208ee3001401d83b9066a0b44163821d0ee226fc50b8ccd143d1dc625d82c7059609723a3c33f0682291a384c3a114e91c1e52883a114dd1bfe19e8a608053122c16382d1042e120424382f5076a188437f8707005118c62f285e10c6117ae2cc8584878f178c2f085eb078e246c2bd89188bd7178c2f085eb1225026e2f385e501351bfe5168a810e0e1b9652181f513f117f637285fc8c37179c2f0861b1131001606480048dcb0e841d389e2800b17842f18cbf000919be16d8a7c8c570b2c16382568c431d1c4ec862b03f2284a2feca71074627d22dcc9d90746287a1dec5e70bca19ba199c4970932224a04dc8b71036126c44840758daa0ef2014c62114f90016372833305960b1c12e80050052026c03a85fd04a2053c246848f0b7117f6246848f14a22a3c22a802119a201ac18f8a6f066a333203ac60d029e00a4246809b0c1a123c00282cb058e097403a85b98bfa124c2f285e108ee11cc52a85b70b7117f624985e708ee11cc2fe84e105fe0c1c47e40758c1a1b9451f80750dca00a4247848d01360b2c163825d0c461b0e03084548c472a3c23984650782188a04dc029000a1b9454980c9013519be4568819092e22aa25dc063037d03260108cd68137123c2468a9705960b1c12e860d148617f404d84e1029d026e2f385e5124a15040da402985960b1c12e86e50042178c2f082d5030600a406484bb04a2026c444888b0af61e54441409b8dca0014014848b019212ec16582c704ba026c128846505ae083c07585610bce178c46c866f02e617f44ec84e1124e24543ef857b0746023c48e8a1f0dfe33441c0807d037919be4f6845519a201ac64883f10746244a25dc6e50052) (q (ReplayFast.packedGroup 6 0x139c1ce8c9b043e2c22319c06b037d139e247839d01360c94189831507c619740a784e7048218e426f86330cae0e141cc83b50a9a07ac0fe81f7037e2d8a32ec313067e0cd40b48173160a328c557465780d201ac3168666873b026c2e0839d177a192e19d8024873b17041ce8621891e2e7a1cec5c1013605cc0a78241073a2c3464d811503ee126e0318bb0873b00ec65d865d03d607dc2d78bb0843f0cec18b83e3070a0e64318415584962b0a04dc21f02aa0e7410f809b178619bc0aa439d80d201ac5b6865b17690cde20e82ca860b2d9432d8bac8137123c04d42fd8882096213ac5930b1e0a84182421f8912026a10dc5950b1a09d416541fb84f20b2a0f7c23903d905be03581bc82ab026c2e08cec82a7087c160821a8137197c1928025062a0cd41f1809b073a0cf40a9865716260bec55e8059194600440b4809c82a7197c012839d067a0cdc04d8325062a0f8c212860d02a605540f78115022605bc23e80650af20e1424d8399140e28242a6854b0a3208bc34941ef85fa07ec0f781f70c4201ac325462183de07ec17e83e3064a0e141cc82ed05fe326c310464b93fa27ec1f381188c4326ac4d3811919c21014261439d8136197c192831507c600942128621178618340a981550c9611f45df839d09370e141c18399070e152c24d82e28c9728044ff81eb03f607bc0fe81f700ee2d945d6864b00d206fc1c18241070e283c171835706890e760358ca51759026e2e0865f17b600943108bbd067a2c3400b830f08fa2f5c04d82ff05da0e9c64f8b6885fb0bf41ce82ec8cdf193464d8b128ccf330c5b146658b2e1492330ca0f008b0314022465f8c422e6c2e08b9f0cbe326c3268b048cbf01a40358b611732196e0fc8ca48c43170432d8325004a0cd418a83e3090e2f6c32b82fb05f233941cc83b516da07f4310465d961a18bc5b4465b890e2e9232bc2e30c8b0e1c322439180ca0e441c1464d867a333c69a82ee8c8f0fd41fb847a8c8b01941c14641838206c231fc061193518f61f78378896f07b425b463b83fa025a2dcc3ef062d139e28184e7062a053c26185b507c609042dc46398986139c2cb85b50b2118de0ba814a8c6712045d0463186760bba24ec565093918be0b8862d83fa0452315c4550579189e0b8811485bf0ddc16f82ec8c470f8c1bd46218a96126e24d81128c3b05c450780a30229186e0b8814a8c2f0bfc176460d829a132412080748c13079c36545fd823e041a2f3c12d0209094e12981bc8bcb0fbc18a45ad8b2a164c2e685ad05b10f861f080848bc7064c12d45e180ce08340df45d7849616ca2eac5650a95174e0ec85390b2e16c426445d187160dda2e0c3ef194d141e2838153098d16fe331869c8b7b165c28084c28b73165c2c845678ace04622d9c1b3029a07042d8c151021516be03381be8b5311942d3c7d10735169607a8d0284271394109406d81ee01b22d1c0f50c5916862ed8cb88aef03d467140df8bc2037a2bac0f519d10d761e7835c84db019c13641278bb6049a2b9c5df120d15b62f28d1c8ad7179467e45698bba15b22b1c5dd0ad5146e2ec85be8a3317642e0450f8bb216f2286c5dd0ad1142e2ed85a280af03e402b44c18bbe143a05ac0f7016902ce07b80b28923176c2d244778bb616a2239c5db0b4111b62ed85a688cb177c285445d8cca190222ac6650c2d111e338864687ff19f432b43c78cfa19321dec67d0c5d0ee63448644873f199c22e439b8cc211721b0c65f08b90d4e32e845c8687196c22e42bd8c760af2199c6390579015607c805481c703cc071432386c20c8a182c5e1060906662f1819880a703e402942db8bbe34fa16bc23b19f103be07d80ee81d703ec07542d58bce146a168c5e70a310b2e2f185b2858f17942bb42598bc217520f9c5e50ae907b62f2857281d303ec07440ed81f603b20c5c5e10ba506162f085d08303178c2d8416b8bc616ba091c67d0c39046615e845d1a1218f2070c24b0299026e04d8baf03ee2f3c5e58cb5048203842a6837b0b6a0f8c2ca40e18742121c5dd409b99862ec45da809b01a30fbc1bd40c98c660af204dc3a1090e2eb203bc2bd0c7e18f201ac01700b200d203ac5970b2501460c282c3031500a634a8626804316dc2c34009874e0bba002c2d505a20b2c1638005007603240048487091e122c0c486c3042e1884664812304ae1834438400985960b1c0648cc904b2119423b80050076014424483530052046c08c848d0012008430683430a1a2a4c3a5862280a30324014811f000a00ec23b846505aa0b2c163818119920964361805100ee0d4c091807502220b5a03ac5e30bc2220445188a110e615f43728a2c80a3032466486c305960b1c12c848500a2183416382d1042e179423984650c420f0407088cb0a7e234202fc7cd007e1b1a014c45501920b541638005007600a4244818700ea0022014c009000a00ec16a82d1058e060404d80c91992017c2438481091600a409182170cdd017e16582c704b200140b5812308ca11dc01d835305aa06042f385e50bc218344408885110e222c0f980d109be150402f416b800a11f42428a210f2a1c12068c0050246045416b40a383d609040df409b85aa0b1c002803b03020b4416580a301920144091809b01a20bcc2458a29042e29044df825903da2a5a068c2d5058e) (ReplayFast.packedGroup 6 0x3b40b0c43d0709056e0b0815b05b105660ac815f05b121c6039803690df0d2418d486d90da21bc19f8341187921be628833d1889105e20b818090db2cdc596833b165d21ae0308b7290cf1b1c248486383ba218609a81088b13041c13b8108888b11142c4485d87f60e12221c33f062d03be11a885c814b0a7c052844301dd21760d2827305b120f64e989811067040407f812d001920be07e80ff00c633ba20fc10101fe003213cc4d509ae09e420f816a83470da427a81a305a9127e17f849e887f110c07443d787ae10fc23d482b87f60c72411c299087a03aa40ec2ed0a86044a0dcc1d90371155e2ab81ee8ad70f640f9452380d20edc1c044a5847e15aa115c22b0a46143220dc4a50a39068620a841b0705001600281a08c8f0014323447b800a11ea16cc00505b1206e2a2837a902b1f94403480f81821dba3fac889111615ec44147e7886a0a4c68b47b1852614623d7c7790fda02fc481470d8e1a1ec406187ae8fcb248405f87928f9b0fcc18a47bd9a0a0d823dcc3a506f51e563ed87c301221bba3b8c57b0fc91d1e1c983808e130cf41754707867a0c4a174c53f05d11c1629e851a8dff040c0b346e38cae119236ac17702211b1e30f83528d87018c0de468982e60452042cceb0109199e0b9814a8caf1f4434d460d8bf217bc05a45fd912e0af22dec019065a0c6a2c4c4fd04b1159e11c81f28a8f03e41cd83610bda17bc02a82b50169104e20984008a63018c67844c78a06131a283c33f02ea027a282c0690701130e65681bc897f05cc32b43e786760c4a1bfc11f02090cde650810685fb279c4f282d88487018c5fa41d18c3e343a0a4c3a506ed027e25f814a809f052424084830136013c04f84b90a7a090c3448325062a0f8c3068151020e04e40e88ade84871b542eb8bfb00d6000c3268017164907ee0b8865683e3010402a41498a7a026c04f804f097205240a6814f02a2041c0f8832506260c541f181fb03a301ac0e887050b120e1419b825505f907ee19a816915be04b46518bfb02e22cda0f8c09b0b66052629e809b013e013c0a484b90482092c2c48a39147a090c12383250a0e0c4c18a83e3084a0f9c0fd85950b26183463985b50b2e0544261810b0a0a14c41c1837f00d20e645c7854d0a8e07c42b345898a7a01ac382816f037e1b8c0f582750b6a1624699854c829305242eb8c6700d6000c00b8b55141e1934613848f1905052612084b90496319c03581d10e0a05bc0df86e304ea0a840a482ca8b5b07f408944a187320e1c1c0423b83ae05ba0a4c45f04b1013e23e804f013e026c0a4814b029e195c1208151013600142438489020e042c11d8325062a0f8c2ca859303f616d427c8597098616f4000806900d6055425085fd02661bfc4d785ac8bfb092c5fe41fb8aca07ea2dec38507060e641c38547092a0b8a0fdc5950b2616d42cb85470a4a0e641c3837e8293013c361804f090e1224192814f062a09041f186c709f21652027c09f0cce013c0b88169013612e41928025062a0cd41f185bd0c1a05440a4810b03ae17342da81fb03c6095c298838306fe00040348399196a12842a681fd15ed16c60a885fc866f163419b83828943172c2e684f7094106ce2d8814c809f05a404d84b9009e121c2448325004a0c5419a83e30b7a18342da85cd02a2042c0fd806b070a0e0c1cc83870a8e0b8c2b282ff1819013e0b4848709121c1437f8325004a0c5419a83e30c1a16f40a881490b96173408581c103c6095c2988383000201a40d980eb009e2c6a382c06b0c711bfe012833d0dcb175c5f8466782d2027c372809b09720c940128315066a0f8c3068151021616f42e6866703ae07ee0fd859304e2095a0fdc39103f5199e0f181d90ccd16f627f85bd0b19199e2da85cd04ae14c41c1837f00d20e64333854c8dcb05a424384890d8f301c012833d066a2c8c6518aca8d7f01a464d44a181d6013a0d0c27703420b6204fc4a10b82027c04d814b02a21afc3638c1e8d7f026c25085c1013e052c0a885ff15dd128604d84a1013e195a250c47d0b82027c04d86bf023e052c24481511836121c60282ff0942159466d8c208d7f027c35f46e38b2a163c20b81fa8dab120c60546cf8aca1282298c5310b251b1e04e81068caf027432b46c3813a1afe04d86579a42041a0e8c1d104a5027e0b4809f0906170423e86568d2b069c168468983ee1976089811f0cb919c609c81088cdf042408f81128cbb1904084463983b2139a04fc65d02d2026c2e086390d1219bc3388171004a1afc17f833505da1a5419282e3070e328c6618ad9002e018c0eb8085009e027c0dd46bf95460c9417f8cc305c60bb45988387074e2bec03181d7016e0212337c66f004a0cf45a746399902009419a833d0c722d4234ac335074e328c555466f95da19bc01246718d2612245908025066a19c2349c33d00491a260b48025066a12246028171167e328c572467d80c62e2233dc59f080a0462338cca3159119be19a8ca28ccf07f40fb8b8a8c770e9431d465f87420bb232ec1690b82121c2478657983e05c45a88025066a18e66518aee8c4b1a4c28c44e7821606f41cec1510c490c160ec81ba826f04dc0efc1df0211026e04d84e7073a18e40a58305097f0c4c25f84e8860b0cec19f8b09193601a403583048c730e74032809b02ea))) (q (ReplayFast.packedGroup 6 0x137407e81010d52067c07d872102f21d142228781007e014a0bcc3b3007a16b40bc436181fa01d43c9846f059216540c0422b88de0b240c085950403119c162847f112501d607d80fd0e420a14379826504021e4411883d500ea08aa16bc0d7016508ae2ed80fd02021aa407d87210492119c078847905a60b14544822b030a17a421a82d7092614743c7819f0a06189216bc0fb01fa1c8421a85db02021aa407882d70f1e067c1b2807702321a0c2ce856885af03ec07e8721086a176c08086a901e211e416982d109ba146434c869d0d3e341403b8569032216743a2866309ea0d6c3c0422b8bb603f408086a9049203ec07884790a7a08ac24985630cee1a0c1108077032e06440cf873b0e8a1e3c34a84f309ba143c2f4422b8a7a092454485db01fa0404354847501f603c423c846f05a6147453f878f0a06067c24b84bd00ee1ccc39d869f0d06143c28683cd045617a428f87870e9e0b5c1cb806b037e157c0a3420184ca176c2cb80fb01fa1c8414281010d521bcc1248475059e03c423c82d3040216442f48a8906c214740f982c714fe1e3c29e851f0a06067c28786970d3e187c03b8491045210243a783a98a5e1e1a1b0c249055f268408080ff055e12d400642af820203fc00742018b2e119c16282010b260612100c2650bb603ec07e8721050a040435486f3049203c423c82d301fe14f42a985510eae02b4046822513ee1714168878f033e092c064807b0401092623382c50af2136c0c282490aa61544157825101f603fc056846f059215e40c0810101e203f423c82d30fba1b3449087690dfa244c46685db082209bc04983c9085e089414589e90b3227bc2b7851d123a067c1b28118855f15e423382c5030a14f40c5846f0592060407d80f101fe0fa41f883eb055e1ba440785db0b3603043fa87950fb60f241b083ff0751166e07d80fd0e2a1d443b3808d044a0f241d486591a7202ca157c0fb01fa166a124c4db08de0b242bc818101f603f412482af0b370314061857f0e4d0abe2bc8467058a061429e818b020203f43b682af0b361fd406086a306ca0d6c3b584f10ec5166e37483d5046211bc16485790302203c2ed83eb07d2040407880fd08f20b4c3de866309261a0428e850d0b36046445880c10d46067c3b548b1820203ec358819f0fbd0abe23782c90af2060440786e908ce0b140c584dd030a14f445882ae8edb03ec07e87e101821db2407c0fb01fa203a458c10101fa1fd4060828f0d461cfc1b284f30ed51fd608080fb0d620d941ad87df09e21f5a374c0fb01fa03fc37480c10ddd0abe15582a9055e0fac1f480fb01e203f423c82d307aa1ef433184930d0219cc28e850d0b3211943ef80c10ed509262bc8467058a136c0c584dd030a14f423782c90302040407d80f108f20b4c07f87f50a3a22d412487dd0d9a248437e891f123a176c137823107aa067c1b288b11a7201dc06a80b28493040407d80f1048a092437980bf100a201c35b88b3100522d608080f101fa03fc3b487930f221aa4375878f048a0924459c5db04620f540cf836500ee22c634186750a1a166423247f58af2119c16284db030a14f40c5846f0592060424982510fe922b63c880bf1009227605f8411100d1bce07d80fd01fe1bcc05f86ea8f7b177411883d50f7a158a3fac4dd020203ec07880fd01fe1f7436689210ed21bf448f85db082208c41ea85630cfe1a043e88879123a13c4484843306b6198a26dc46f059215e40c0810101f603f423c82d301fe17a42ec8899112e1f7436689210ed21bf421a8411113a22b40cb819f0336064426d891d10621fd434a851d096212cc27a891f11f624241ea8363007e151a456c0fd0ed211bc164857903022484208826f01f61f7421a829301fe1bf408086cd0bb203c423c82d3115a0af403b869f0d06170c29e88b1123a147424988b3123e12bc47d836307a60462459c0fd0ed211bc16485790302248420880fb0fba10d407f86fd02021b342ec80f10a7e0f5448986630ad20d8c1ad859911f60ba448482f1149522c607880770cea03fc37e81010d9a11d4167836510f2046424983d503e6247a456c0fb0fba10d414980ff0dfa040436685d908ea0b3c078822d044a08c41148831119a247c46188ab123a0d9445681f309de14f42ac89110b86244c1e185be915b124c25a821511f619cc1e98662915711e416984b10a39227623782c90af2060407d80fd0bd2226444b8769124209bc3ee84350526040436685d908f20b4c26e82d1123a13840cf83650fea03fc37e81010d9a03ec3ee80f105a60b140c18187007618ac4668117106208b4199c0550bda0cca315c08d044a18ac071489981f603f42c0857d1029225e07d80fd0af6203e40787e28a430a9427c8189091a09621e6c3cd0a421432449c47d04b113be11e852f058d0f5e2d5859286d313bc1b482d481df0a5408580ef021106861b381a1070a0f5c1c1488f820203f401947f183b20422378c0fb01fe1bc404887f0911b040407d80488c5303ec07f80690c51222e1378490911311d4233848d091e0f02443c2ff131122160b1810a9103075c084487f943207f44f0487b8682334a43cc19f06ca085204cc23107aa02cc04c8054876700f414780e282c308c428640a580d602940df80e781ce0a6407683b302c10296035829f014a) (q (ReplayFast.packedGroup 6 0x17643ef85e904021472091c0fb005203f438a800b0dd211d416783cf07920f4c3ec87db0fa60a042f482fd1162048c0f982c709de156429587bf0f86203c1348229051a15da091c2fd116203ec3ef835d02021ac416982c5092612d43cf822d00ae17e411381230ce6049410a810d09ba13840c187b285fb11e416982fc86bb03ec08086b108f20b4c1b283630fbe1f4c17ec4af0a3905e600580fb01fa00a438a840701e2198c1cf868f1a72002c07d80fd00521c5420386e9049211d416781790a3e0abe163847f03d905e607d80fd0e2a0b24237888b0fc60b2c29687bf045202d2014c46f059200a40c081790b2900a617e810101fa002c06086a305ae1dac1b2819f01f605e42f485d9005210a4374824901e2203c2c8840515122a442818a7f055e1db411883d50232198c2cf86810ad10bf608080fd0016030435182d70ed60d940cf80fb02f217a42ec802908521ba41248475059e03c4164846f09ba146434d869d0fa2085424985950302203c202866307aa1db4163851f0d2e187c34e80f101fa1014248866304d20f3c3a6852f0ec90b5e23c82d305a105e607e800b018211e416982d702f21daa16bc0fd00160304374824908ea119c16780fb058a03fc1ae82d705fa1db428782810ea202b404689f70b8a136a17ec10101fa0304351873f007a0bf21f5c39f02ae015217ec0fd08ea040407d847908fa121c27b804d13821254183875e85af002c06080fd06ba1cfc01481010d4610a43748467059211bc162825905ae14f43b683d505fa10143b782cb0a3e05842ad855d0cee1d9c3a8861501260eca1aec029001610a406086e908ce03f4164846f05a60b1427c82590a7a0b5c3b683d505fa10143b782cb0a3e05842ad85210aba19dc3b3803b0ea2185404980e285fb002c37483d50462040407e80c10d460d940cf85df005210a407882c908de0b4c3de81190cc6125c340872d0a1a147c165880f0e7a09a437f874c85af119c1628259020203f406086a306ca067c2ef84290dd20b3c07d80f1059211bc16980ff0a1e0a043a880ad0ece023411289e9079227ac28182fd0ade0b2c4f7867b101d00a607e800b018203ec149828f051617a439f84450ea1002e014847905a6002c48e82d185a211f428e4075886a1ec2005c0ff00521bf403a891f07aa08c4080800b0d99036606c80d5013103760cf82bd044e24c402980d3016501b60cf83d5046209bc03680dd01ae17ca036c26f08220d940cf83d50462046406a806c80eb0b5c01480ff0dfa03f43b481010d9a03ec3ee824908ea0b3c07882c908de0fac03a822d044a08a441888cd118622ac287891d0bd20d9421a835d059607b425287e50a7a23ec20883d30fcd0d7607f86fd01fa1da407d87dd01e2147c297852d12221f9420583cf10cd0b5e01480fb01fa11e416985df0bb224742f4817989da0b4203ac02907fe0fac03a80ff0dfa03f43b481010d9a03ec3ee824908ea0b3c07882bd1a1e089c498822b0c3e23ec16b883106ba24440bc82c7095e23bc48e42d780520ffc1f5807502021b3412488ab05ae0d9448e43ff81f61f7407e8293051617a428788cc87d703f4014876901f61f74164846f04ce09bc46185630fc90b5e07f86fd01fa1da407d87dd08ea03c415e8d0f1262187c11588fb094a05e4488840b079e0b5c08c422b92620f4c05a41798a3e14ac3f28411092101d608086cd0336067c41888ab123900a6124810101f603c407e86f3005202fc13186b700ea112c22b8451079e0f241e983d50ff620043f4880502f20a042f4828306c201dc0cd819f0f5208ac401436188ea03ec11682290f521f0429784a4850711d416780fb0d3e1a4428d853d03da147c29583ea850311d423382cf058a154426d417981f603f414082870f9e04c628785e880eb03ec01480bf02021adc13186f301fa01d43d4819b045a05e42f482830262200a141c10101f61adc078847905a60b4427883ff0fe601343dd835b0a120a0c4ba833282f31bcc116810101f602fc35b826301e21764143817880eb03ec01480bf02021adc379824901e203f4164846f00ea0d841548225046208a43e788050f8222ac40183650a1e17a42a9853d0ab22004216851b0d3a198c44e85638a5a0b2a2a9c0fb01fa02fc28785e902021adc1b2826308ea0b3c078816d03e607bc44e88070b22124c28f8a9509221a3434787d10cc616ec43c450f88ea119c16782c50aa6136e44981f286c3091c1b044bd85a60b140c1444588ce0b1427c855d04b10ffe23c82d309e60b421b0c029017e01d408080fb0d6e092407880fd059211e423782d306c206440cf87bb10060b4411584dd09ea13cc3f487f30bd216541b184310302146444e85be87d71244403436181e200a405f807504c6096c2f780b50de508ae23c82d30966147203ac0fb0bbe177440188ab100900a607e82c908de03fc03a8793059600a4044c52d0a5602220bcc19b0bf900a623782c901fa01d43c982cb0a3e03ec390828502021aa4379847905a61e4411883d5045614743c7819f06ca0d84014826104be1cec3a781790e66125c2b4867f079b17b402b417985920b4c37f402981fa04043548365033e0f5411885dd0a3e03c403b80c9057a1a0c30a8029044e15a40b0849702f203f408086a901f61c8406d805482f3119c162853d04b2) (ReplayFast.packedGroup 6 0xa4c06e891d086a01bc25c835b007e0ccc0cb8865099a14bc20886630d1e11da02bc0ff0dfa005429083d50bba02c413381010d9a03ec3ee80f100ae24740cf836501b2037202bc0fb0fba119c07e847905a60b1402b8293051e17a444184f302f20b5202bc0ff0dfa005429083d50bba02c4037826702021b3400584b901e203f423c82d3064e124c16a83ff00ee015c3488039099614bc207c41108ed0ffe07f86fd002a14841ea85dd00de099c08086cd01f61f7400584b901e203f40cb819110ca220c20784cf09e614bc48185e9082211dc1af84350d8d0c9e2ee84b90b4215a44908683099a01dc0cb8864802b02c4037826702021b3407f800b097211d416780f107fe0c9c4bd82c7092616a448e856d095e00544cc432787fe02c4037826702021b3407f86fd01f61f7400584b901e203f41eb81ef0bd21764193891d033e037403b8451079e1a4448884770a562482193c0fb01fa002c1eb81ef0b3617a2058c06f04ce03fc37e800b09720adc11882290a42230c058852d0b4614ba058c0ff0dfa08c429082250a3a11d42ab406f81fe1bf423a851f00de0894118851d0aae1482037c1010d9a01bc432819704ce03fc37e80f1064e115c22883d50162148430983ff05790c9e08086cd00de21940cb80ff0dfa0c9c2298d46864f03fc37e82671a7901be28f826702021b3407f86fd01f61f740058475059e103c29785db0822015c15a819b033e20c448e856d099e148448183d506be01bc2d2860f01ae01b62f780b280af103c297841102021b3407d87dd001612e4233847900ae2474267890306be01b42f6844700aa0c9c01d803d007e0c3c441890909ea0d42036c1010d9a002c207852f00ae2474267890304ce184405e40578bb6040436680ff0dfa03ec3ee800b097211d416780f100da0d9429082c709260b6c339822700ad103e133800b099a134448e8903081e16ec308806e8b7704043668365033e002c25c846708f217b422387d100a60c9c232803b067e0c3c26e83511211099e00582b1056609ac133826f10ca230c49084cd123a0404366836501fe1bf400584b908ea015c6a38227079e0f5433989110a42130424984ee8b5b11dc1af86c68b53067c1b286048b4f03f408086a90ed2002c0cb819f0e7613342bb45638996225a2a8c3650b4e0b6a1dcc35f06a60ee419340898b52002c1eb851f097203ec07e80ff0aa217a404480fb01fa1c54149842902021a8c23a82cf01fe203c44b840508e61a1434682210fa2146c28c853d09ba07cc24982db0ac61daa2d4c00b07ae147c25c8475059e040407d80fd01fe030c06286a10aa217a42c08427050e167c39382650a161a1434682210fa2146c28c853d09ba07cc24982db0ac61c8a2cfc0ff01fa02220e4c0fb01fa002c1eb85510bd21c8414286f30a3e03c41228899049e14b43a782291a1e34040e4457781f603f43c780bf1005061607d80fd08ce0b140c285770bd1167607d80fd0e6602fc3d4459b8aba15de23a82cf03e6040407f800b0a22158e25884af002a26844ce85b7132d157623c82d30ade156e24282d48aa3119c162854f03091486290891e8a5f03ec07e88148a4303ec07e88ac8a3b03ec07e88cd0f8603043a8450d8b2a119c162848d09120962284c10101f61fcc36b803d113513e6242818289db0d2418f449185a60b146834445833e119220dc19f06ca16a2106c06b0c660e14106888885af16dc2a642cb80320cb418e424983b61b0a0ccc06b02de06641c141ef88ce0b140c0c18b090a0612091c139020d024619f8312805300a42bf857d101100a63b887dc801711d4167810101f603c407e82c908de03fc124800b0052031406186e70d420b5c39185df033e0d94091809109ba07bc2f48595050e060428c87270d2e1a6c110840504ca187c3e88343092208541ea851f09260b1c39241ef812203f40058029018a03ec06182d70e4603f408080fb0d4211d4167847d090e122424284f909ee07cc387804d0e361c9402089cd136e27044d78495092e2072048c0fb01fa002c01480c501860b5c39180ff0dce119c16281ef04b2156c23f855d015a1c7c389809113d627a428189e483df07bc28f80fd001600a4062810101f6030c35082d70e46067c2ef80ff0dce092407882c908de17a42ca828703022a2454887270a061014132849114fe1a442418077145608b4112811283df048c07e800b0052031408080fb01861a8416b872306ca067c2ef80ff0dce092423a82cf059211bc165841b0e4e164c2f4840504ca2a2454882870a0607bc53f83d508fe07b439241ef81f603fc07e86e708ea03c41a1811904420894118851b0e261c9429e81ee883711bc16482cb08ce0b14134c5930315048e0058029018a03f407d80c308ce0b1421184270e3e17a417e80fd001600a406180c501f6109438d842709ee17a2014c10101f611e416980290d62048c1b283630fbe106c3e9412381f600a400586e901fa1c54091876d04620f54134840701e211142f4842709c3136c1cf444584d2002c37481230eda0f5407d80fd00521c5420380f1088a0e7c11884db9a7202d2222c00b01f600a421184250fb61f5c1aec4f708ce0b1417ec55b04b105e623f8258824709a407d8029001603f41ae812302f2108c21387db050217a2134c0fb005203f423c82d30bbe))))) (q (q (q (ReplayFast.packedGroup 6 0x3c407e80ff007a030420380c30d621bbc3f0808901321294163856d0fa6124c03a87df07a6177c16d86730456198c11284270262147204cc089002a00f406080fb01861f84203800b097203f423c82d30a3e0f5c0f7859f0bd2203c213889704de11dc342822101320aac45885190962137416a40998a3e00f400a80c3018203ec3f0859f101e09bc203800b097211dc34687d10d0a088407e83d703de17a444b8427011204043588475059e0264154851b0a7a07cc24984b100ea13043ef40998a3e00f400a80c3018203ec3f0859f101e09bc203800b097211dc348868f01fa0f5c0f785e90bb20224078807701320a3428e40998bb203ec07f86ef08ea0b3c07882d3058a08ac03b87d3052212d43d981f3022e13e2044c015007a030407d80c30fc2002c07e808907ae07bc2cf85e9112e107c4d04089802a00f406180fb01821f8423a82cf055d01d61b283630fbe12bc3e9403d802a01d4044803d059e11d423f82c6811f183402a407581f603f43b680c50e4900f600a8475059e02240f6401588ea0b3c08080fd002a1da4354803d0336067c399857700ea14842b684b10aba07ca03ac015007a03f408086a903361ccc0c88745056a03ec39080ff0dd60b3c16283d500ea02cc045808d011e1d5c3c681170ac2087203ac015007a169c29780fd02021aa40cb873b00161da40cf8577099e1de420682b30972180c30f80bf08d9015e06980db005500f607d80fd002a1c8407f86eb02021aa43b48075013200ec069803d007e1d143c08181017a0ac412f874f016214841ea80b3001603f400a8075013200ec07d872102021aa401e8745007e1e040c08769017a097c3a780b10a42098439d84cd0aee17a406e80db00ae0a1425c86010c0e08843e8816d0982125c2ce40bd81f603f400a8075013200ec39081010d5200f43a2803f0f0206042f485d901ba036c0698769050a03fc3758475059e03c406c8521017a032412d82210bde146c059853d079e07b4295878683030b4c16284fd030d05b607e82d3058a146c28c854109ba1d5c08b818881bb03f400a80fb0e42026406980750ed20a1407f86eb01e20b242378579048a05ac0f785e90bb2072429080d987aa08c42f9409980ea015c07e80150ed203ec390828501fe1bac08086a901e20b2423780990af209140b581ef0bd217640e480dc813301d402b80fd002a1da407d8721050a0404354800b08ea0b3c0788055044e036404c852103da02f40b683d70e9e25f412f82bc813303f408080150d52015c07d872101fe1bac23a8467059e0b1404c808b011a023c3ab878d0432087410683be81b303f408080150d52015c02a85f50442089c3b480fb0e420a1407f86eb0a7a03642908099011a023c06b87570f1a146c2af85e881b301d407e80150ed203ec390828501e202f406c82bd04be1d3c2a780b081b303f407d85d90a9e17a205ec0ff01fa0054375822504521d5c3a7850f016101d602b80fd002a1da407d8721050a040435480bd089203640c085e900ea01542fa818504421c120c2c0d901fa00543b4852f04ca176c07d8721050a03fc375800b097211d416780f10bee089c30f82bd0a1608c428f81ed0a4101d607d80fd002a1c8408086a905a60b1401d803d0e8a061c00a80fd01f61c8408086a9007e1e0401e8745030217a406c80570ed2002c25c84dd09ea01d43718576830303f407d80150e4204043548467058a06143c08181007a1d1427e84bd0a1a062a0c0c01501fa14bc05e80fb08921da413285db00ae1c8414280ff0dd6040435480f10301061607e80150a5e02f407d84490ed209942ed80570e420a1407f86eb02021aa4078803f030318ac3ab850f01bb1484118833281b303f400a82510ed102f629780bd017f15e423382c501f603f429780150ed215f40c085e8817b03f400a876904ca176c02b80fb0e420a1407f86eb001612e423a82cf01e211b4342868f0d22088403b8225046208a43ab85210e9e143c2f484350a36198c29e83cf075207b202bc0fd002a1da407d8721050a03fc37581010d52002c25c80f105a61164229835f06ca0d6c3d785770f02133c265852f0e7a015c236869100ee08b411887330a4212c41b4405788ce03ec07e82c50af215f4014c5e909e2062a00ac015005202f41238056817b040407d8015017e002c07e85df0bb615dc40384cb099a00e2014c10101f6005405f86b70016119c07e82c5032e06440cf870d0f7615dc266802909e609a2014c10101f6005405f86b7033e15dc00580fd032e1c3426787ed099a22742978263097200a4093868f0c2602f202bc0fb002a02fc13186f301e203f4164846f00ae112c22883c9079e0f541e988010ff614843f4828106c217a403b82830af22264295816a80af03ec00a80bf0de6002c25c80fd00ae089411882290f9e14843e0850f0bd202c4297889d0b222264093868f0d0a088406c842d100215640c285530aed036608080fb002a02fc35b80f10cc60d9428d85770a7a0612058c2c908de14b4037c59502d5015e00a82630de603c42fe40158016040407d80f101fa0b4c07f87dd0dfa1b34133806f0162005429085dd07aa015c1eb81ef0bd20a4c06e891d064e124c06c83691211036607880fb0fba040436680ff0dfa005429085dd07aa02c413380fd0016015c1eb81ef0bd2) (q (ReplayFast.packedGroup 6 0x1f320b0c43d01d1050e07f80fd010105060b2815d05b104c60b9862c824f01ac0dd411987420dda08bc069075e0e3c1c040f185de037619a80db8c460c7a06cc2ff0cbd03261fd882b03420c7a062c3e3028d030e1d1861681830fb41bc40bf87c6191205ec01907f620ac165832b043502c619a85bc8133177c2a84057833e015a005c193001502260a182cd028101de20881268053019c014407587ba13ba037c06b070101b60ec81b9048206ca02bc36500aa1944222403d874e0bb2014c20f037500560b181068017138c10a400781f603f401485e9002a001c06280c3007a002c212871b08460d7438f403d8af207ba005c007048e03ec07e80290bd200f400a8007018603fc06286e704620f5408086a10bba002c25c847508ce03c423c82c500da19d4037870d04c2065c02b8453080a100c393871909961c8c2d484650926125426e871704b2122c18340578d2212e407d80f101fa0e7c23680570e4d01be07e810101f61a84078806f073e0d7c1b28719099e1c8a037c0fb01fa01d2036c03d002a001c06180fb01fe03f406286e70462040435085dd001603c4037870d00da01d620284030e4e134438c406d81fa03ec00a8007018a03c401e85dd0186040435080ff0dce08c4037870d005217a41ea800b0972119c16782d3058a01b4393805707361f442668723033e106c2a880bd02321374249870b04be09643888103091a04fa037c261032e01da036c03d002a001c06180fb01fe03f406286e704620f5408086a10bba002c25c80f104ca11b403b868f033e065c33187230e1a0d7c2678718805300f400a8007018603ec07f80fd018a1b9c11883d502021a842ee800b097203c42c08427050e00a4393840504ca11b434786910cc601dc1af8365032e1c6439184cf0e1900a60038287002a109c2c0803d018603ec07f80fd018a1b9c11881010d42177400584b908ea03c423c802908061c6426584d10e461c340cf82610b5201dc24984950d3e1c5c28c851b09be14fc183871b05e21c7a014c00b002a001c06180c500ae0a1c21385810b6a00f407d80ff01fa1b9c11883d50bba0b3c07882c9058a0d0c1cf82211a72146c29e85410a7e1c4c38f806d0166022c014406d81f603fc07e86e708ea119c1df808b0165015e07e810101f61a841af83650e32132c3914029843216540cc4007807a177400a800b020203ec07880fd0dd20f54118800707ae00a406084070d6207bc2f484270162005407d80fd0016001c1eb8029018207bc2f4842702021ac4203851f007a1ba41ea85dd097203c43e9805706be0ee433183f306221a043eb816105d20bcc52b4057802a00a406080fb01fa002c00383d703de17a42138407007a1ba411883d50bba1f5406480fb02021ac407880990fbd00a607d80fd0016001c1eb81ef0bd2005438a842902021a8c28f803d0dd208c41ea85dd097203c4014806d0ed6015c15981970e72133c26687610b5a203a02bc0fd01e21ba408086a301f61c54214806d0ed60a4c02b835f00ea158c3b0406d833e0d9402b40298016001c1eb801507d20f940578a72800f005403780c101fa040435180290ed60d940cf803d0dd208c41ea800701a602cc1e68606800f040407e86a306ca067c0034029802a01bc0608429007a1ba41ea85dd001603c406d8029073e34e4374823107aa02d2014c01500de030407e80290e5a0404351803d0dd208c42ee800b01f60d7c1ad83630ec21d8c3af84cf09661ce404481970bd20a4c05f80748053002c00a80c101b6040407e86a3085200f4374823107aa177423380fb01e20b1406c835f06b61d843b184cb101e01b42bc857b005101b606080fd02021a8c07886e90852036c06c835f0ec2132c40784cf0e7a066c25c807508da0354036868a81b703f42028403101e132c3b040d98336015e02b83ea80eb040407e86a3097203c4229835f0ec2133c265873d101e01dc348846c80df00f400a86e904620f54005810101f603f43588715080e01d4037835f06ca1f543ef80c9899e182c386407581f601d43cf81010d6200f400a800b08ce0b14064835f06ca1fd43ea87df0316132c2c940c98dd203ec08086b101fa1c54203823107aa177425c846701e20b1426d8675073e10943eb80bd0fbe02242788178817b125c16d407581f60404358800b01fa11e416980751162065c0c8870d0f66133c3ea835f00de129c27982d480eb005407d80fd0e2a101c08086b1007a1ba411883d50bba002c25c80f100ea17a421380b10fa602f405f806f06be0d941ad87d50fbe1f5c26784cb03461c3440787b304d611b414881d080df005407d80fd0bd202fc2138715080e00f437483d50bba002c25c80f1059211bc331868f024e01bc40740bf859211bc2bc816b112d02f607d81010d6203c424984b3017902c61b184e080eb005407d80fd0e2a101c08086b1007a1ba411883d50bba002c25c80f100ea02c424984a7017b15443ef40b181f6040435880f108f20b4c05887df05aa1fd427040b181e202661b284e080eb03ec00a86e9007a002c25c8467058a113421284230fae1f6c03a80890fbe0bf407d81010d6208c41ea84dd088a136c33a408988f20b4c27882d480eb03ec22684b9092601d426084a70fbd01d607d86e9046219cc11584ad0fa500f600a800b097211d4167810101f6) (ReplayFast.packedGroup 6 0xc2606980fb0de21f22157c10101fa00040194007804e0b4c0a88475059e040407e847901fe00cc00b80070612003c157800c8613124423a846708f20c341848365069e0d744d44309891e121c1b0413d820203ec2fd8508800f009c08080fd0066005c09e847d000e0f8c240898d132e0c5c100c33b067e26da0b3c3fd069504f608080ff001e12b4006400785a60b240b3847d08ce0b3c003847f09060804140813d0b1a133418442af8c6a04fa12bc257055d0bbe1a082ee86c326143338996861311d4167847906110d7608080fb06c10c26240847f061212da013c02706ba058c1bd8ce706ee11d4080847901fe0144007800d14d604e404a8306800f001c16482c504b90dee013835d19ce0ddc028898e86ef11d407e846f01fe050c04181e7072d0d96443899086c31ed41b086bd00861aca1b0c10101f60f421aec35d05920b4c0b3832d140505f6233810101f611e4023804902fa0d321afc9eb0122268a1a5c2c9058a0d2a1aec15106420534120800707c60c521adc70707ce271a1a5c257000d0d1e11f8343834a0512180c3db07be0e02097c12f02110ae658f8b2506762c72074c1030a7102ae14f80ab01d10ab61738300842b116c15c82ad089e137c10a86570a310cc614a821c826704cc0834189853e0622193c019198109e628a8278840f081c0e681ba838f071c1f983f11795090e1218c2507e6304a121c3f104850c7603583828623075c01440ad8a460edc107802900fa02b2154c0b7015109f626b84d304fa10740b5429387c214da11cc233047214d2139c1e70211026607c8098848b176c6a0400b86b2002a0c8c18b048a123c0c842458bae09141168aae848b06440288d1905622e740fa8231034204545e78b0b02d209120c8c18503220ac41258d13091a31f20c8c185045a0ac46014185803201b206bc27304ad03562d5858c80db000c028c05101aa123408d806d05be061206ac051023601b406b8191097e035416f831c832700041884191823601b40c8405180a201b408d806300c22e120c3c12d0029046e08d82df00da175c1498485091a092c0c38c950325091e16182568237014403685d700c22d92036c18b00a20cc415483270716096c12383430fe2046c03643438c122b52193c2a9091a0cc40288149064d0aa619882a900a2018c5f843318662014432d85d7178d0cce320853886630aa4028848d05e50aa6028822d04b612fc1988051090a0c9c0fe814907160aa4123433180c63112195c5ab09b10c9e0318c4885bf0e8416f431d890a0612179c5d717350b2e1f88cca856b15bc29942a382720052028c37500a1034619084d880a3018c245848f090e0ad406d8095063a014415880d105461ee41f182ca85472ffc25f82a281a32fcc0988c5480a3121c247848b012a0c74045815317f631d40fe83a501a23144179803b02e216f402882f710ed0c766358bf9026231ba179cc510b7a31441a38b36856b121c06d80d5091e035c25f8190856714d443082b481b7036c159848f090e0bcc13582fc8623058c442832d10e10bf61188bda85e7175c5cf42b381b6175c0e44189846a085a06dc2f30bae122c243810d062207d40c483a5056608c40008bcf05fa0d1c06d431199860a4a17ec62716250bce17985d70916123c1258d1317510bce2eb848f03250bc60a884d6850316ac14083d685d316ac29c42bd83ee189a15ac3dd03e50ace1d280d085630fbc2f282e106f10abe1fe8006855707d43444265823e005201ac163006909861f68cca84870fbc60c422984a2283a04ac0950916123c2438229032209841518131045f018c5cc4229812a122c2478487049606d40c481f703f2064e0308b6083132fa41188ba8830b018c0308b92812b090c04a848f091612042eb84bf030a035c1d280010b8205241bd838b07c6018c5fe8bf717e6336c0c9831c830b018c5ff40d780c621aa06ac06100c62e3a04ac243090e123c2eb82ab0b82122c1578001012a0ddc1bc83a507c608a418f8335068e099405ac1710cc10256243848f0bae0aac24582af04860e240c283a50c7607f418c854d0a96035406b80950226146411780b51a721a7a0c2c24307160e1c24385d7030a0b842e98188855f018c63a42ab80c62fea154c1e70cdd0a8e0318bb6852701845b742918b86038c2f8869e850b348466d422980c608a2130c0631769090e0328285091e175c12184bf090e0982142c0650392126c11686208507034c06342818b1a0a6c12c41e383c6042a135c1f50cb909a611e856a84cf15ac29b419382a20c8426341918326019c0c8426580c22bf212fc33f04bd098e125867884c3018c62e416d865e05b212fc1771a19096e0318bac848f018c62342458696328a118c24b192908b61258686845707d465d41b980ca06e2114c061170d086e030806516f10836126814e839301940e441ef871618f20ccc0d3033107260308b688373018433e4125824a353c33a41b386fe044a0d1c3a70c2d03ae00080eb063d06860b88d2283330e9c04b419780ca2f5a0c9c06316c506160318184832301845b1418b87460b7a0c4c061171d061e0308b6c830b01845c840eb80020164075843d009103ae00080ea83030e8c17740eb80b2328c02482a301d505e61d182ec82db0cc423d40cf81fa040401840378662033c01b4165864a))) (q (ReplayFast.packedGroup 6 0x1f2c43a815911b50c5613b823d014e09fc28f802d062a1d5412288e6862b024c11186b50e3a1ffc3fe819f0ae90c2e18a8849104e1e94049830a862b0c3428d86970d3a187c22a82fb10a620b43d6805f108a024c0df430d90aa216c42388590e6e0f0c2ed817d86b205f2185c84f0f4a205c0ac883e85c70ba42d58533035209dc11e82e3014e17242d5858f073a06a2184c3c305b10c161e5817c85f7102423942d98bb6102416c42e382ba06a2161c2c305c50bc62c9858f08760ff4234846b082a07cc26985c5034e0b52171c1db01ad0b661a9861f08e50b1607c83c505890a9622f841505010a26049800a83ff088c087828903fd09661528004824b088c087812483cb035420a8cf483ab105421b80ce822b03541eb85cf022906a617481db03ca06a419585ab09aa0dac29981d5082a033c1ec824791820cb41fe41d585d207942d584d50a6608f406a83d70536029c28a854f04b106a619585ab09aa0dac29982e9047a11840ea80d50b9e06a428b80a683ab118419585ab09aa0dac29982e9047a10ec2c784a303e6091c2ad4049868201220e7c1cf03aa029a169c1770c59011619f804508850b460ba820c8247054409142cf80fa003a0c9c0190326000a10dcb6104362dec44281d70bae2dca10dc2d10436326c57a8d19059e2dda168c05105a234645bb42d180a2326c57a82cf864a1c1c2838b75090e2df2043c1e7010d0b261f68cce858f16ac26a42c586c60d4a15fc7550f0a15143c541a98b8e172c0f982cd05a905661478158827f06a409f41f1831e07c215dc5d90c490ade215842d108d0abe408828d05122082154cba105fe2e6a0d5c37103560b4203ac3dd00ea159c0dd425383ce336c13983470a6d074e0e982528523076c014425783b606ea0dec1db037a0904507420f83ae221208dc11b041e120c000828b04ae175c56d42578522046c000820f05160aa412b8233091e2b52154c5d7041d0a4608d8001041e00642eb828b15ad099e1c982670e8d0a2e0eb84e6841f120c55c820f091e2aca107c11b00322ad400b82331531046e107800300c6019408d425799362a72119c2ff0e1108660318638841f339c001806300a2175c56c420388720d9c06740c9803203220f4c233042e0afc0f441b7836e09d2100c0b7002600341b7830683eb0cec17540ad814a02b207bc223021e080a015c0f7081600aa092c323093204920acc43500861394148400b8016010c147815883db0d64271800b0c920d120dfc28b0866038a059c22507a602ca029c8790ca2014a047c547056e0aec04741a5872623020c1c26f081d05f607a84110d8e01da065c433019505b62ef85e281130b1c0448145034a336a0b3c3ed0629056e2bf814c82372ac408d8ab682b31fbc071414383f207d456840ed96ea2e041d08b78815702ac0764141816e007c0064023800202dc011808080c30184154413d85fe0b8a08ac271014d001e003816c8193001c0644103800e0502080c00702b103fe003815a81df001c0774005800e001207ec0070c8d03ee0038d1e819f001c23d40a7800e0b62048c20f037d023600d84ec81071404178402790ba0fec000831e800f001c4c1882f0bae261a003c0070642040407e80ff004e000400782fb01060e1c171404780ca346201cc01b10dd001e08080fd0072011c003405f903e211402187ac806707ac1208632804f040407e80cf004e00ca023c019111d001e023848d000e005c0238007091e05f2024c1750cd9001e08a805f000e1d2c0534007808e123c248847508ce11e41a78007008e20cc241830b09120124046847508ce0f0423c834f058a0b3c10c89bb134626cc4e689c70402190a024c46708f20d3c16282cf043228bc4db8a5313be293c02481f902ea21ca02fc04700be20f407f80fb000202a4023847508ce024424783ba8123011c0038491090620cc23384790c520d3c0488833090618a407f80fb000202a41cc847508f20c2c1b2835d0c2e2702048c47508f20c2c4db808d86ca0d7202fc007008e20cc16782c5011608644c38007008e20cc02f865b008e123c529405f811611d4233810101f611e4172834f078225fc046833d14c607e41d3805e811b11d4045846705ca0f041844047800e011c08a800102a2040407f8143020600340708986809301245228201149d012619e834114bd011e0468091020203ec02384fb009102360a8808d1376186c50c408d800e023409e8151029a092c41789b2827b054409e833d0c36285209ec3130642223a048c10101fa00cc190846708f202341a6888d02a202445278a5f0e0e271a048c13d01220d6c4db413d943226ec0bb814a811b0454243808d02a2038451d408d822a023416982c509ba060c08080fb02ce011c09e4167811a054400b8667135d04f64d78231136504564178006811b122c04640a788ce11bc0b3408d88f2137416980a7011a120416a40a788ce11e426e803b06a20b4c162818301f603fc31481ed014e07ac12b813d02ea045450c83ef1439095e233846f07f9084e0ba8d2083db119c164846f058a019c12b408d858a119c26e825902ea11e401d835105a6060c0038475059e03ec07f821d04261be43db88a310e602344f0835f13e6275c190854103ee227c4ed82af060a07b2109c2cf058a087408080fb067e084c531887f10f9) (q (ReplayFast.packedGroup 6 0x2f7203cc05100ca2e7c661807780a2126a038c051032d017e128828280af0fbc221405586421792029c5350a720f742b3404d80c60a2a021c2ff027a12841764041872a0a4a01fc23f011100ee0318206805f018c0e9402d80ce0242015cc4907463182005c0ed0016303c1d18c2280170e941d38c04800f03f41c240058b5614cc0d48005034e001c2518368800f06a400282e904ee16ac299823d034e029c00585110b9a035424281f304d211a42308006801706a400282e904ee16ac299823d034e029c25182d508d6118c23881f30b92155406a8007918216f41fe40058b5614cc07184d30ae200140798006800b038c23e85ab056a010c00280d508820a02002c0430b5614cc174823d035209dc26980e30ae20ad404c804d000a00b4241847d02fa12a424084ab0056124c25c851f0af2075421b858b005e0d541dd83c106ea0df4045800b007601e4020840b007e0284029838d0ca6193c0ab87d100be1b840f888b880a70f3c1e58702808324d44ad88e70dba0494453403f81ea147c205803f033a02cc3398071071a0f2c44a80410da500fe40589370dc222e44b8828f007e0f2c2ec80ca8077022c25c841100ee1a14345868d0c2a01ec1e387d10076017c029838d08960f2c368889107661faa029c9490ffa239402986da8077022c25c80a10532029c0c684c101ae06b401d88a503fe239201dc38d079e0f2c380400b8116147c00580a10532039c053803b031a01543c187970f321dd435587890dda10c41e58409011d015626086690ce619ac11082270c3e015417d805700f1015602a86a480af1e6c3ad828d0862137c28c400b8a3e015c00580790d5a1e5c0208748801711cc17d84490f121df43a0800b0e39015e342868d0c2a1f4402b805f833a130202bc7830eb21c8c3558053807e06fa021c5ab09a60cbc2d5853305d208f40d484d301c615c415a8099009a00140168053090611f40be84a9095600ac25c851f0af2033c210805700be10ec017810302ba09fc06f81590126010a06fc2450bb60afc17d840900861a3430f816d0fa20c8c16286aa80bf16ac269853301c615c415a809905d208f40d4805f019d015e23e80df087a0352029c2e90b5614cc11e81a9000a038c15a848308fa05f425484d30ae2026402684ab005612e402b80788083138c020805280f324cc46f88a10db204944a9405781c616ac29984a909a615c415a8099009a12ac015849300ae24dc370896512b622e41e5835703360104156807900a9015e2d582e90a6608f407182b5090611f40be84a90902134c2b88099009a12ac01584930972015c36986df0d921b14173810f09c6302a02bc19d016619cc22e835900ae229c457889507860ab202bc4e30082015a079c5930876163a059c3590981026623e82a4809b0d9c10180fb01a900ae2d5853301c615c415a849309a60ba40d48277047a12e428f8579009a120423e8483095205f415280f30b1e0354002802f03aa10dc1aa836d0782022c04c80a10532029c0c680b301ee213442d883b105a1cd437b85d9079608944228431005503de17d81830e6102ce345868d0bde1f4426088390dea02cc41440f3892612e42bc80df04b2110406783c106aa0db4045802f0133026422480f30cd6187c239884508661eb2079c0f308661aec16d884281e71eac2b9879c813303cc39788350d76210c41f884508220f2c04c40f381ee03cc42b881f00161eb207bc7a5102e002c42540f381e60bec16c8685079618543d0881307661ae2026c0e30b5614cc25485ab0a66038c2b882b509a606a4174823d08fa0a940268329019e0fe402fc11505860f5a026c5ab05d214cc11e80e3056a120c23e817d0926134c0d484b90a3e15e40cf804d06aa0db40c7825901e6017c42087a7106e2124429843301ed017e02f842b085e1e8a02fc0f90612211442b883b103e017c17381ec81f3209c3d28817107e0a2442540f381e603e4357418f809a0d54071847d033e16ac1748533047a0ad4241817d0926134c0d484b90a3e15e42c78005005e0abc0c782b7061606dc2ed81d10a8a1cac4128305104d0746186884e831f210442a88371092214c4288215086203de1e582d8809b038c23e819f031e16ac26982b5054a0ba4299823d090605f42408571092606a425c851f0af2033c210843b0b1e00bc00282af0616040c0168255009a074442087a71032214443680f7001507460db82450e6e151439541b790b61514416418f8b560ba4299823d035203540c783d6833f038c2d584d301be163c06a81e50a0a208a0bec1b704ea0a5410b4005852e0012071c5ab09a60ba429982e304d2038c19682e90b5614cc11e81a902fa063e14d810282fb0ba40d485ab0a6608f446082f082db1d4c2a2877681ef07e419940e38b5614cc174823d05c607cc13484d301aa1184234824681270f0c17d86850442185403d86550a3605b40be80f30126038c16c83ab01ee0ce4451417d8bb61ca4406817d0fed05b62ed88e10eba05f44794125833e0492021c2fb048a1a343bf87430d4e1c7c3b985ed0086063c1b1805482b309dc11e80a704fe147c0ac83150ff225644ab88e30f0a03cc2ed8183033a088c13781d082b3056411183450a361e2c454895f12ba09bc07b83bd01ea05b21a2c6970d32187c1de80f70e8201dc453415991d2) (ReplayFast.packedGroup 6 0x19c056c0070351019e15880668157079c59c40678156019c0038b31000e123c0fd8bf48047008c66040ab8bae019e24082b1000e2f5c090862080830194020405d80ca235a003c0f5000d00861288c94800f019468c80ab0042001c0338021000e2cbc0108007091e330c58f40218156001c010805d0916069c62a4021890e0084077800700ba008415e8c5102fa16c431b40ab81de0082051c175029e090411d405d804203bc0038021091e175c5f940218042017404bc06b1a310086243805d00d6001c04b80ad0c32123c1f18bcf16162f4c5ce80ab17aa00840518cba8157001c55a806b0155025e0038bcf1616025c2458bd2812f2d9c24782d31739019e2458b4a80bf01a468c405d80ca34642478007175e2e74245800f99862f4a003c487000e03bc02f4007891e001c54c848b001e18641f1801388862af2007caaf154e2af41698abe800f017c0778487091e001c02f80a5036e122c009831d028e0e441c7809707620bd4067805d001d004e1f1801300ce2c1458b81311625019e02f806b0c3a019a04bc06b017601f40dd833102dd019e2218ba48027086c0098b0315fa06c45804013818a2dba003c05f014a06dc24580ed091e001c1d683b1019e0c0c00981d700be02940db848b01da123c00383b1075a033c181801300ba003c03e80670639001e035848b00de0e3c003830300ba0b3c009406789020f8c02f848f014a06dc24583ad05ee0bd407e801300ba0734008813f19620dca02fc48b00be019c05c80ff091e1204243809715ee2cec59b81311635025e04b821b171e0cfc0a080251719025e04b81710c5a31a463a825f0daa0994637409797f60cfc03fc17500fd017e03380b901fe123c0a9805f090e025c0638b011986086a063c24b1a260634594409780ca031c04b81a70435025e243824b012e19e45078c34812f034c076806503f2025c1c288c107ee0e3c067830305f21f141b382dd0f8d025e0fc8399012d031e21f8161070902e6033848701722c1c2478189176e2e645da82d316c502e62478067090e062405c8b0519862c5a05cc0b904360af45b740b9817208ac15e8be88173098c5d24067818e019c2eb8a9c80cf031c02f811b0172019c5548ac315c2046c06f862c80cf0684033811b0285068608d8ad10436055468941438286189a063c0c71531017e245805f03da03fc02f81a103db07b454e85d7153107b602f81ed01fe123c0f981a715c6037c29d41f383da07c62eb8ac283db017c06381a1891e062603483b5036e1bec0d281890039031e2478aaf15620af455f405f80be031c57b8b031602123c0848af4818f031c02f848f034209ac59d8b3d03fa0fcc653811304ca2cd20d0cb2b1652055c58d40c780be123c5828b071632042458b405f818e07ec02f4067857a2ab202fc05f091e086a02fc067091e017c114862f18f1017e60083f300bd019e0d08066838b0e4c129406780ce123c32d8c3a80cf055c24783f3090e019a063c0c716c6071404c8b70838b123c5b040c7890e031c0d08bb505a62eda063c0c7038a123c60041c5818e121c1f9848f08862fea063c487018e098c5f540c781a6093c1f980c681730ed4034861907ee02a41c08481017104261268cb4817302ac05c807d0211050613286d4821304241a1810a818b2db40628b70826f01ac30e40c5867e05dc336406780ce2ca2042c141020d019e2218c34806700cc1cc80c5088501060f3813707260104042405b80ce016a03ac06300e9070e0318256837b018c0de403385ae00cc33c41b184a20082090c1f117b607b458681770089023e0fb81b1036a17540478113038a070c143842d02420aea0f8c487177a07b41198b0c83db326c028807703da2ef424382fc83db01dc17e81c9090a068c5ee41e9976e019c5b7408389d20c8404141e588fa31720eac63f1719074e11c821c83a30b1c28084e8815718641da80b7036e0fdc05541b7876a0182045c33b0b710116022814e80b702dc136805b011505b60ac818502da092c0db41bf82da092c15e8bdd090a19e45ed41b7996a2f7424282fc8353036c64d41a78496283a078c3a101e1066e0ed84c282db05b40c28bb082e705cc0cd419f890a2eda0cec0510c39066e34480a3029d065e1058255097503ae0758c9a831f018c30e418d967608c45ac418380a2326a03ac481091601d20bec173022105b600c8cd682cf07ac0dd415d81b634620acc065019101d62d5800500ea32720abc1f90ef504f61d0863082770cec0c0412b84da0972094c16705c20302092c3930a45045e19d8173029e0c5c2c084ea80b7016c09d800c822b17442a180f8810304b42418092803b02dc66086fb001a07a400e8080821f10f403040ef83ae049c077816e8027049c0b78295043a08d411b801281ff0ed424786fb00c20a7c4318216815302ac05440fb84960944638409580a2025406d8c5a81f30e2c29340f780320c6a07ac065193503ce1258251189503b61fa839081cf135c07f829d054213fa071c34105d5037e54e81711585035e094812b014d035608f809281970e640d240b387420c62050c33d199902661268a0e8127045c1004039865a00e2048cca10061023e2b2854880130cec004408b805e029c0e68205037502262418ba480f704645d4407988fe2daa038c05100e211fc241807900ca)))) (q (q (ReplayFast.packedGroup 6 0x2e6c2438ba502ea14ec5d5401380f6004c000806701162f0c0b68bbb0106141c5e0408b800201ec00981bd0141019e0de8067175901ee03d8487002605b40de8073157a05dc046833f0106027c55d407b802601ec0de822917aa022c5dc407b890e004c18781bd00e62b040598abc80270004009807b02da2eec0588057178502c60008013031e02865d68485057a2f1a009c07b02da004c0ce808d80e62ad2009c07b02da121c0c7807307de004a03dc07b045207bc5f6407b808a06145e8838b0169019e04c8bc88003011401c807b00022e7c0338b9f01be06f45d8400180720004050808d0011028601c8001173a0c9c0c58b608003028403d800102da0304000816d00ee045a000c2e5007202c406e8000818306f45d740b180ee03fa03dc009008a00e4058807b0181019e033800880f7034c01c807a81bb11f4004407b974e0e2c03b807a81a7034c050c00900ee11f419e80a101b9034e058816d17a20e2c03b811917a503065cf806782da2f2c23e8066811b028404640b1808a00e405881150072034c5d58ba7071606140608b9c81a702c4022818501a504565cf80df81322f7a069c09917aa0cf40e383168163002424280b0816b071c1bc40b180120b9401c80b1061e01c2058c045016a034c0048bcb067a11f466980b081a7002423e80de816b2f745e982c917dd02c60508bd680e311f40004045800e00e4038800917862e6c0ba8009000e2f0c00380b1179205b40228bba8163019400380b080e300e42428070816305c4106861d175901c6003807117362f1c15e8137175901c606980b1022a01c40b680b5022e2eba05ac0b5057a1a4c5f340b58d262eca038cba91746026c5ce80b500e2032208ac0d3022a05c407f853b1771045605880d317562e645d48ba3049a1a4c6898b9d00be2d82058c0b108fa04540b6800701b6000408bc2bd17a504565d080b599a6185c19a833d0732009c5ce40b188fa02d4003800101fe02c2088c501093903fe0b882bd041a2fba058c00705522e7405882ea816b11f419e8007062e1c2405a82a881a711f40d6800700020cf409b80d281ef2da40038b6481e311f458740df8142037a076c463078103766698be280ef1214004403980ee00e206dc0650c99033e280849e812f12345ae408b800e0572044cb2d0c6e3112041c33f02ea084c0e840398912123c5848083177600e45e14083891e34640328051177901fe64d806500d3123c244818300d101e628184c480ef1224004406980122ef202dc0091785012e19a804a807701a404b403982ea002428380831781003e160800e80530fcc42f400f859a081401c4009801201940048029001201dc0048051007608c4007403b80a22f7432d802f80a20722014c05117b5003e2468b9e80130024007802919362c4c0648bcf005b0cf418982dd0e1100a6007802919362c4c06d800f19362c4c68c8bcf067a334c0674029801e2ed464d8b131a322f3c19e8b1317d6334c5f080990111003e007821f0011003e0078d1916ce326c585834100fd003e1728d19156a326c58586790482092c1288baf17aa016c2f080008013002400782b117b5003e0048d19179d0026007802d16d201e40148009173e04c45ee803b022e2f7c033802f032e029c1f38321064a2f64081851709ad00a65b48bb100520aac5cf4029805201e668c8bca805b003c016808b02760cec6698078811704ec09e8b6e805b062c68c8b66801f003c68c8bcb06760f9c16e82ea80530cec2418cd317ad003e04580dd05ca003c0d68d1901da00040788029005a09c402d80b7025503c60768b9d17a60e842e8819b17a103b6246848317a6037e06c8bcc8073073c0dd400f9a322ebc125800f091a32545ce400f97a6003c1d08b9d0c2e00e206ecabd01ba022c55b40dd956a061455b40db8c3a2e92067c48317c1025e1db83848013002404b40b387da110a04bc48d17b900e62418bcc800300045dd825b1a31000604b8001175e2f340598bcb05fe197c01c40b3973a01ac64d861d161500e62428bd2800300e4000819f173205b40598bb88003000401c82a90cbe02362428ba8800300e406784850002023407881e8819f187406788d7161d033e06c8485162e006c64f8b6f011b0e8c06e8180807300e45cc8bb1011a0174583408d82da08a45dc4039819e2f5c5d0816d17ca04dc587808d07c60d2400d82510a76161c0b485b5009613fc01c81aa819f033c5cf82a900d6036c17540cf819e01ac66980db80860cd419080f6819f06fc66c8b0c812f033c04b80db175e2f3c028817281b7061404bc09717762ebc5e68bcf1796331c43d8b0a812f033c04b8bad177a331c09b8b08812f025c5eb8bdb05fe036c0718b0c81b733645d84097819e025c0b68bb900422ed2067c0cf1739034e6698ba0819f08bc68c40c783f62cba062c48100cd020e19f863701060c4a04ac243199501ce2458031012a31542478bf3012a00c40398051018a326c59740c5975e28c45198a0f02e2189c30d8111032a06bc142811518a502ee0da881b0b0d025601880070176036c2eb8094817700c424780b98bae2e7204ac24b141e326c5854073890e00c40038c8d189a123c1188c1280cf04845eb4031800e02e403380bb012a000402c8163110a01cc01840bb9936019a05cc067030602e40038bb08173) (q (ReplayFast.packedGroup 6 0x304c1198617164218fc00540a1811a02442448487180a11f460d82ff090a308c01e832716f10246046809108fa12240508c2905fe1214244865f186d0286242847d09120e2c050811918550286242848905fe05e406c8099970218fc1938b290466305a048c48908fa02342438485180e303c6068565071602446088b9b009a2fc42d9837904820f8c3328592812312240468487090a303c23e8c07173630341c5856501f207042928599110a3022046c0870117022c243848500362ef400d800117ba326c0d181c88117006c23e8bd7010f014400d806881072ca401e8af480e3304c6028c1d0d262c82035c21f163d019e032821e800b0e1c60680051821015600d8077001e001c5d8805100d1003e00d8071175a01ac5de800f19b20002007c01b1776020c02881ef178a021c0338291001e2f1c04d8bc102060154195408780362eec0f78bc50106014408681c303b6092414a85c109862f0402d85ab090a074a041c01b179209845e28001002e070c1248ab3052a090402c8091019a0972035c01b00e201ac5d6407180360434004807100ee006c1588bb101ea000203bc01b00ed01ae0358068807f01d408081e3007d01d609a81de80df00641fd80bd09ee0c7a033c255041216ba021c5990a51010657e83a716b100fe05381010265006e00d80ef007d00ee193803a807f175c00d80651936001c04685d7007e006c020803700ca326c0378075002a047c09c81fb00ce2ccc24282ff008501d62eb803f003601d40328c9b018e07ec59e8165166901d6023801a80cf12fc59b40438d9e2cea01dc03b0a460edc08784128083043400d80750082175c01f8067002a22140b181dd023e04340be8adf08fa010a033c0670bae00fc5718add02ca2b5a033c01b00ca235c03340418082071203ac63f00cf175c0fd8a9c806f0e4c66d8273015e069403a80e904f610dc20c84170326100200dc04d00ce00dc04185d7010e006c66084bf18ba0d24075408780ce022a041c06715b2019c04180370036330401f8af10d822aaa041c067007e2a8c04c8af080df31dc1148b3880cf061401bc0370432019c01f803719b6058c0a885d7189a318c62d8325194e056c2644067807e00dc66d816302a2186c2eb8067029a170407d406783062cba01bc06701520284043808300fe00fc0fd8b31002e01bc62d8163006e05ac06887cc8153020c052c24d0b65028604385d71899021e0418129010e175c62940878596020e041803f0bae318a041c083007e07bc2eb8c76810700fc2eb8c5680ff07840af810a808709e40a2403f807e056401f804303ae049c0f5823b0482028203ac0650726021a021c03f00ca001c02185d719360232021c10d007e01d423e8485014a175c05480750bae00fc23e848500ca07ec05580b105fe185c0218cd3007a0e641908325066a23041c2838f01fa01fc0ea851302c6135a03fc07f153a020c289886301ce1bea058cc9b166502ae64d8b3a815311f42428c5318aa313c0d18b8705fe001c56b8093023e1b3a052c065072606940f3853704a60a9c2b5407580ea03d401f407583f612fc2eb8b36807f01342eb8075007e12fc62e80a500360d2466080eb15b1029601f808b8bae022a03ac03f0bae01d461f807315b101d601f85d7097e31740528c5919a607ec19a8b3115b2218c03a8ca2814b00fc2eb84bf03c900fe01f81d70a62090402880a4807f02ac2eb8183007e02c2030c07315ad00fe086848b007e014408681fb16722cec54e838b0ba20524431839915ee1bec05b8061042e039405440b180a202c446b807315ae170456e40b180a207ec04f8a9c8157013415881830bae02ac0fd8b33165a2cbc061832715ed02ae2eb81fb165a11fc59d83a1153a19c42e880aa814b06ec0f580a1829a05440d9409f9a3201ca01fc481007d02760808106807f09cc0f385ab000a14d41ca82b3007d023e2eb8000811b07ec596408b83f62cc2041c1fb15ed01fe0fd8b3480f718fc00040778396000203ac16902fe05ec053809d0b1101be62f8c4d04a20fcc2f5406999360002033c06303ae220408f81670225011601c8b048043004c5cf401d80fe00e2009c069007100060008013161a001c5848009004200040098b0d003a001c584800908fa2c3c58a8039160a15e426e89a7008a2c1c242808f162d01160008013161a02940008013161a001c584800908fa2c3c30b8399153212140308b1703462bca00ec001003a004c586800716120024010c47d161e032c30b401d807200045828013161a001c5848b19162a00240328021160e09343438af308fa2c3c30b82ff0732121458b86cf023e007454c40218002004c586800716122c6458a8009004211f4587861700860bfc1cc832100de121413e8111162d008600080211616000400980471619008600081651621004e0008013161200240108b170742185c07840218002004c03b8b088027000401c8b05002605b40108073153100860008063090e2c4c01c800102e62c12009c001163200e4582848700422c4a000c0450002004c5de8039173e019c0b680c51795019e022801317be004c022803904522e7a009c067000200e4009807b01062e6c187807500e62aba03acb9b00ea2e8c04d848b175101ee009803900f6020e0c28b9c80f7004c01c81ef174d019e00980390002) (ReplayFast.packedGroup 6 0x940e5803a804b0074001802f000e0154605808300d2028c02e401d805e007401f802504c60112012c003001e001c6428c0b091a3224027815918f500760018007003a322c5a0824d004a00e40148ae8804b08a4605401d80060074126800710d20b440e08c95029a006400081510bce2a7a00ec041001e001c6438b450a0e0c9c63f4003803a01ac004801d0006009c00d802f184e00641688341004605640128052803b000c0138055003a309c028864b00a5007600e8003004e0134633802f166601442838c4e801701545fd40038012009c03380f505fe000c02880750016038c0318aea80eb1a4c0054003804e019c001811a80cf03d400d80190d2601960288064804f00240778009001e009c2eb8c64804f0024013800f00ce31ac017887b1669019e020800900c6046a013c01b001e2fe46168067004e008a033c01b001e30b401782d1003100f602980db0079003e0078020806700cc6638018801f03bc03a8007001e019c0418021003602946084067808e0072014c12d066d003e014800f00820074042811a8053003c010801b00ea0294011400f800e003c0148b9900f2019c0324079800e003c0148193173100a600e8029030e122456f4029803a061c03a8ae300f200a456b40798326007203ac021009a008403a81870042006c0c9802f00a6011400d800701b61b9203ac0210236006c0f8401f803e006c004401f805e120c00c8009008206b403a8acd02aa19e2008c1590045003606b809c800704b40018483000e1b2c2ff848d003e0044006807900fa0c1c07688c08083175c00e80510082001c04382f280830104116805300cf036c03840418042006c10d804100ce12240288b9480cf023426e85d7001101060458489091a023403382ff0c2e07d4384802f0081019e0458489090602340338b96811b0234035821a811b0dd400d80f68117086c043c01b004102162418063825a018a041c00700b100f6017803c80d3001c01e8b2c8043008403440818042027a03cc021060101de01088d680eb04e40428cc080470084011800718220144029864d00e300bc00c4023984a2eac569807100460012038c0211a320dd404a40238042336c31c81e7180206440118b8280df006c10d40658036014a031c007012501460108d1880070084001402f8042326a015c0131735008602880650041009e30b8cd307320cd419d802700a5008601780210bae00aa017c02b045a00ba015c063005601545fa402b890612340158c8f00c6120c62c865b005d00ae037848d005e123c00980630c2e0e9c2eb802a80df004c247806300db175c61f402f80da175c017406d80a206e2035c5d70039015e18781ad00e6121c56680ad00ae006202fc02100bb001c5cd405980aa2fc2002c015186600145d38015186603bc5fe805900a6121402f806f186e2dfc0ab8c3880b3019464d8019000e303400a8c33067a11f46698c28806b18fc00c4015974e00540298059184200d402e801880b300540c28052806b19e41258058802b2b3c00a806d00d60c8401a406b80d60f9c606406d80d630343258c2e802b2b3c00a8c0d00d701340184015959e01ac1908325185e0a8c00a81631852047c06784d680d71c1c00c4059809a2ff2029c053182602e45f980ef1739014e02980591805014e029806305162e7202cc2e500b2326c00c806d16ee0b7c60b8b9d06222fcc125867900d501b6601801905be305c1d182ef00d7121460a405980ca0144609405380e62b1a025cc0505fe306a023c187023500de096811a803300dc0258b2100320ac458f4037809601b4590400b8002002c00d84890095002e022804700a6002c3258b5a8017011c0298001006e002c02c83f3049e17aa02cc03d008a2cf40148b3680a700f40228b2f169a2d24127805900161664000801b10d2012c0e08053020a04bc0a88079168d016601e8b2f006e00e40258687196a2be40928b4a807b01dc025803b809a00e201bc045006d002e01d800b091e2d0a005c00b007e1234593400b801600ee01f8b268017002c5a98b5d090603645ab400b8002002c57f801b164e00ec5ab82ff007a025a01dc01b09062c9a005c2e50016006c59380810235002e01c8b27008a2d7c0058b5d00762a92025c04b01de0002025c08f16350116003804b008a00e402685d71659012e022848d008a120c022804b00b201ac0338b5480d700e4003849319a6185c19d811b008204b4049405982b2011401c80071696120c5508b47025a024c17f803d15f1014e01c812d1541012e244804580ca00fc02280c9163d011601f804500962c8a022c30f007e01140038b1d19a600fc003848505710116022804b807e001c58e847d019201ac5924045800e00fc58e8b291646011459382ff0d9e020c06a8a9a808b00fc0228a9b00ea079c133403f8036000200bc12d1101002e0848054800b002c04580048017021c002c00500160b7c242847d091230ac0618098800b002c2438489090a303c23e808d000a0fc412880bb17e216140ed81c30b2e014a002c00b011a1224243851f000a0614601400587de17041bc80051811002e2448487180a11f460d8485002e0064660800b0c2d005e2448c13090e02340108ac919b600fc0b18c1d00e20c9402c801702fe012c189408d890e121423e8489011a02446028c1b0142))) (q (ReplayFast.packedGroup 4 0xc00b8012800b00c402b8ac2800700bc000801b000a000c004805100a6002c017801909ba001c19280db181e1f34027802280170024002801b001e00bc00c8007181230c406d8053004a2fe40eb812703d60c9c0cc806e8013121400140058912000e0018483000a007c00a801d0079001600e800f004e30b400480050022002c00f8127038218cc1208043017e17aa004c00b003e049c00a81d90011009e005801f0c66090433c8070803f000c2418027005e011400a8009003a000c00f8bfb02ea052c0918ac2804f00740018015003e120c5fd8023005e0064024847f17fd007600a8003003e0152005c015001203bc0058027000604e400d8003002a007c561400b8006009c0838151002a007c00d800b003a054c31b8034802b000c2418014804f120c0014015800e0054605801b00b5005600a801b00aa01ec0204015802a001c0078c0900a6009c04180410a0e00d2013c01d000e303c00a8053004e30440078007181203bc04d4027800e00cc6074015800e00740078159004e30240118c0f0b6e00a400a859904a2160a014c3750052020c10c805e8053010416886bf0031009e02a8025864e010200ec47f0007000c003801d004a31040038c45001e310c281802f00d205d4013815910da13a2013c02f00d2001c0798678804b) (q (ReplayFast.packedGroup 3 0x175c598400980061a4c0358c4c800f123c000400580420194010801b009a001c0028001005a01c2003c0510006006c5648053000e013403940078006006c56480030002006c01780190e121a4c02582a318390006043800b000600040368009000e003a000c0010022175c0268c3c802317040088009041e001c57340118b82175c0048c43030e2b52000c30f0002003e00d811b1589002e001802a8003002c007801b00ee0002007c00b00362eea005c0030016014c009812d020e054400780e11879003e005800700a5002e001800b0026005c001801300ee17fc244815101c20222005cb9b0013175c0268058800f) (ReplayFast.packedGroup 2 0xa0084023804d00d600bc02880070006046c040800103162e3457b8693170d001e028848d0906000c003816900120a142e081ef18d900266278c5501b20184000400799e601fc0068211006e0472001c007005e000c004806b18b5002600180510012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23647 : (runProg 6 (evenMask 217) (s23647,get4 s23647 0) p23647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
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
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  intro h3 h9 h13 h21 h34 h50 h51 h53 h57 h67 h70 h74 h85 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have u77 := (R u13 Z618 13)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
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
  have u129 := (R Z3325 u201 201)
  have u2 := (R (R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33) u129 129)
  have u4 := (R u34 (R u2 (R u1 Z39 1) 2) 34)
  have u18 := (R u34 (R u2 (R u1 Z45 1) 2) 34)
  have good : Claims4 f s23647 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z5298,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1383,(R Z6367 u18 18),Z1383,Z1383⟩,⟨(R Z2345 u77 77),Z7587,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3432⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5534,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1573 32),Z6672,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u115 (R u113 Z2604 113) 115),Z7778,(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩,Z3863⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5716,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1843 u4 4),Z7066,(R Z1843 u4 4),(R Z1843 u4 4)⟩,Z2840,Z5017⟩,⟨⟨(R Z1195 u85 85),(R Z5966 u4 4),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2133 u97 97) u121 121),Z7330,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3121,Z5167⟩⟩,⟨⟨⟨(R u70 Z277 70),Z5339,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u32 Z1414 32),Z6428,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2401,Z7615,Z2401,Z2401⟩,Z3514⟩,⟨⟨Z545,Z5564,Z545,Z545⟩,⟨(R u96 Z1605 96),(R Z6740 u4 4),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z4751⟩,⟨⟨Z996,Z5745,Z996,Z996⟩,⟨Z1924,Z7100,Z1924,Z1924⟩,Z2958,Z5068⟩,⟨⟨(R u96 Z1229 96),(R Z6026 u4 4),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2203,(R Z7495 u18 18),Z2203,Z2203⟩,Z3179,Z5198⟩⟩,⟨⟨⟨Z310,Z5391,Z310,Z310⟩,⟨Z1466,Z6528,Z1466,Z1466⟩,⟨(R u112 Z2433 112),Z7699,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3658⟩,⟨⟨(R u13 Z622 13),Z5597,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u96 Z1644 96),(R (R Z6805 u4 4) u18 18),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2754,Z4821⟩,⟨⟨Z1038,Z5810,Z1038,Z1038⟩,⟨Z1996,Z7141,Z1996,Z1996⟩,Z3006,Z5108⟩,⟨⟨Z1307,Z6146,Z1307,Z1307⟩,⟨Z2240,(R Z7534 u18 18),Z2240,Z2240⟩,Z3235,Z5242⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),Z5453,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u32 Z1521 32),Z6616,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2473 112),Z7716,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3761⟩,⟨⟨Z743,Z5686,Z743,Z743⟩,⟨(R u34 (R u2 Z1730 2) 34),(R Z6837 u4 4),(R u34 (R u2 Z1730 2) 34),(R u34 (R u2 Z1730 2) 34)⟩,Z2796,Z4899⟩,⟨⟨Z1139,Z5855,Z1139,Z1139⟩,⟨(R u48 Z2047 48),(R Z7307 u18 18),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u115 Z3045 115),Z5139⟩,⟨⟨(R u74 Z1350 74),Z6262,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2287 112),(R Z7553 u18 18),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u112 (R u96 Z3300 96) 112),Z5265⟩⟩⟩,⟨⟨⟨⟨Z186,Z5306,Z186,Z186⟩,⟨Z1398,(R Z6379 u18 18),Z1398,Z1398⟩,⟨(R u48 Z2360 48),Z7600,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3437⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5540,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1577 32),Z6686,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u115 (R u113 Z2614 113) 115),Z7792,(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,Z3875⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5727,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R Z1866 u98 98),(R Z7086 u18 18),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z2862,Z5056⟩,⟨⟨Z1199,(R Z5994 u4 4),Z1199,Z1199⟩,⟨(R u34 Z2138 34),Z7346,(R u34 Z2138 34),(R u34 Z2138 34)⟩,Z3134,Z5174⟩⟩,⟨⟨⟨(R u70 Z287 70),Z5359,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u32 Z1425 32),Z6444,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2405 48),Z7620,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3564⟩,⟨⟨(R Z560 u67 67),Z5571,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1628 32),(R Z6768 u4 4),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u115 Z2662 115),Z4763⟩,⟨⟨Z1016,Z5749,Z1016,Z1016⟩,⟨Z1953,Z7105,Z1953,Z1953⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z5072⟩,⟨⟨(R u96 Z1245 96),(R Z6114 u18 18),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2212,(R Z7499 u18 18),Z2212,Z2212⟩,Z3184,Z5203⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5397,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u13 Z1482 13),Z6580,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨(R u48 Z2456 48),Z7703,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3680⟩,⟨⟨Z671,Z5655,Z671,Z671⟩,⟨(R u96 Z1650 96),(R Z6811 u4 4),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R (R Z2759 u50 50) u53 53) u182 182),Z4847⟩,⟨⟨(R u21 Z1044 21),Z5819,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2019,Z7148,Z2019,Z2019⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5113⟩,⟨⟨(R Z1330 u10 10),Z6156,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2249 48),(R Z7538 u18 18),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3250,Z5250⟩⟩,⟨⟨⟨(R u65 Z447 65),Z5480,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1532 32),Z6632,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2477 112),Z7721,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3826⟩,⟨⟨(R Z772 u77 77),Z5692,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z6852 u4 4),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z4910⟩,⟨⟨Z1148,Z5862,Z1148,Z1148⟩,⟨(R u112 Z2064 112),(R Z7313 u18 18),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3075,Z5143⟩,⟨⟨Z1355,Z6274,Z1355,Z1355⟩,⟨(R u13 Z2305 13),(R Z7562 u18 18),(R u13 Z2305 13),(R u13 Z2305 13)⟩,Z3331,Z5272⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5328,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1403,(R Z6392 u18 18),Z1403,Z1403⟩,⟨(R u48 Z2364 48),Z7604,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3455⟩,⟨⟨Z522,Z5547,Z522,Z522⟩,⟨(R u32 Z1581 32),Z6698,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u115 Z2626 115),Z3879⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5733,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1873,(R Z7090 u18 18),Z1873,Z1873⟩,Z2867,Z5060⟩,⟨⟨(R u32 Z1209 32),(R Z6006 u4 4),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u74 Z2169 74),Z7350,(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R Z3155 u117 117),Z5184⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z5368,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨(R u32 Z1432 32),Z6501,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2409 48),Z7625,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3579⟩,⟨⟨(R Z588 u10 10),Z5576,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1632 32),(R (R Z6795 u4 4) u18 18),(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2672,Z4773⟩,⟨⟨Z1025,Z5760,Z1025,Z1025⟩,⟨(R u70 Z1970 70),Z7121,(R u70 Z1970 70),(R u70 Z1970 70)⟩,Z2991,Z5081⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6120,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2226,(R Z7515 u18 18),Z2226,Z2226⟩,Z3208,Z5217⟩⟩,⟨⟨⟨(R (R Z374 u4 4) u6 6),Z5404,(R (R Z374 u4 4) u6 6),(R (R Z374 u4 4) u6 6)⟩,⟨(R u21 (R u13 Z1486 13) 21),Z6588,(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,⟨(R u48 Z2461 48),Z7708,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3713⟩,⟨⟨Z724,Z5660,Z724,Z724⟩,⟨(R u96 Z1654 96),(R Z6816 u4 4),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2780,Z4864⟩,⟨⟨Z1095,Z5832,Z1095,Z1095⟩,⟨Z2027,Z7154,Z2027,Z2027⟩,Z3031,Z5127⟩,⟨⟨Z1338,Z6168,Z1338,Z1338⟩,⟨(R u48 Z2259 48),(R Z7543 u18 18),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3260,Z5257⟩⟩,⟨⟨⟨(R u74 Z489 74),Z5521,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u96 Z1546 96),Z6648,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2481 112),Z7726,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3830⟩,⟨⟨Z777,Z5702,Z777,Z777⟩,⟨Z1796,(R Z6868 u4 4),Z1796,Z1796⟩,Z2821,Z4929⟩,⟨⟨(R u21 Z1160 21),Z5871,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2076 112),(R Z7319 u18 18),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3092,Z5147⟩,⟨⟨Z1370,Z6284,Z1370,Z1370⟩,⟨(R u13 Z2314 13),Z7579,(R u13 Z2314 13),(R u13 Z2314 13)⟩,Z3339,Z5286⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z5334,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1409,Z6418,Z1409,Z1409⟩,⟨(R u112 Z2378 112),Z7611,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3467⟩,⟨⟨Z539,Z5560,Z539,Z539⟩,⟨(R u96 Z1601 96),(R (R Z6734 u4 4) u18 18),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2647,Z3883⟩,⟨⟨(R u115 Z969 115),Z5741,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨Z1899,(R Z7094 u18 18),Z1899,Z1899⟩,Z2890,Z5064⟩,⟨⟨(R u32 Z1216 32),(R Z6018 u4 4),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2189,(R Z7490 u18 18),Z2189,Z2189⟩,Z3163,Z5189⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z5378,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨(R u96 Z1446 96),Z6517,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2429 112),Z7631,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3617⟩,⟨⟨(R u74 Z594 74),Z5582,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1639 32),(R (R Z6800 u4 4) u18 18),(R u32 Z1639 32),(R u32 Z1639 32)⟩,Z2734,Z4789⟩,⟨⟨Z1031,Z5785,Z1031,Z1031⟩,⟨Z1984,Z7125,Z1984,Z1984⟩,(R (R Z2997 u114 114) u121 121),Z5091⟩,⟨⟨(R (R Z1302 u81 81) u121 121),Z6136,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2235,(R Z7521 u18 18),Z2235,Z2235⟩,Z3223,Z5229⟩⟩,⟨⟨⟨(R u70 Z380 70),Z5414,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1514 u85 85),Z6600,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2468 48),Z7712,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3724⟩,⟨⟨(R u13 Z738 13),Z5679,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u96 Z1658 96),(R Z6832 u4 4),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z2785 u114 114) u117 117),Z4881⟩,⟨⟨(R u70 Z1133 70),Z5841,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u48 Z2038 48),Z7168,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3035,Z5134⟩,⟨⟨Z1342,Z6244,Z1342,Z1342⟩,⟨(R u112 Z2274 112),(R Z7547 u18 18),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u48 (R u32 Z3274 32) 48),Z5261⟩⟩,⟨⟨⟨(R u74 Z497 74),Z5528,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1558 96),Z6660,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2485 112),Z7732,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3859⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5708,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1813 u67 67) u97 97),Z7060,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R u115 Z2831 115),Z4971⟩,⟨⟨Z1173,Z5942,Z1173,Z1173⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7325,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z3105,Z5160⟩,⟨⟨Z1376,Z6292,Z1376,Z1376⟩,⟨Z2335,Z7583,Z2335,Z2335⟩,Z3394,Z5292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z5303,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1385,(R Z6370 u18 18),Z1385,Z1385⟩,⟨(R u48 Z2350 48),Z7597,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3433⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5537,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u32 Z1574 32),Z6676,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u115 (R u113 Z2605 113) 115),Z7783,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,Z3864⟩,⟨⟨Z920,Z5720,Z920,Z920⟩,⟨Z1851,Z7067,Z1851,Z1851⟩,Z2841,Z5019⟩,⟨⟨(R Z1196 u85 85),(R (R Z5974 u4 4) u18 18),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2134 u97 97) u121 121),Z7331,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,(R (R (R Z3127 u53 53) u57 57) u189 189),Z5168⟩⟩,⟨⟨⟨(R u70 Z281 70),Z5352,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u32 Z1418 32),Z6432,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2402 48),Z7616,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3515⟩,⟨⟨Z554,Z5565,Z554,Z554⟩,⟨(R u96 Z1606 96),(R Z6741 u4 4),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u115 Z2659 115),Z4757⟩,⟨⟨(R (R Z1010 u4 4) u18 18),Z5746,(R (R Z1010 u4 4) u18 18),(R (R Z1010 u4 4) u18 18)⟩,⟨(R u34 Z1929 34),Z7101,(R u34 Z1929 34),(R u34 Z1929 34)⟩,Z2959,Z5069⟩,⟨⟨(R u96 Z1236 96),Z6106,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2204,(R Z7496 u18 18),Z2204,Z2204⟩,Z3180,Z5200⟩⟩,⟨⟨⟨Z320,Z5393,Z320,Z320⟩,⟨(R u21 (R u13 Z1474 13) 21),Z6532,(R u21 (R u13 Z1474 13) 21),(R u21 (R u13 Z1474 13) 21)⟩,⟨(R u112 Z2434 112),Z7700,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3660⟩,⟨⟨(R u13 Z628 13),Z5603,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u96 Z1645 96),(R Z6807 u4 4),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R (R Z2755 u50 50) u53 53) u182 182),Z4822⟩,⟨⟨Z1039,Z5813,Z1039,Z1039⟩,⟨Z2001,Z7142,Z2001,Z2001⟩,Z3009,Z5109⟩,⟨⟨Z1311,Z6148,Z1311,Z1311⟩,⟨(R u48 Z2243 48),(R Z7535 u18 18),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3236,Z5247⟩⟩,⟨⟨⟨(R u74 (R u65 Z440 65) 74),Z5454,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u32 Z1522 32),Z6622,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2474 112),Z7717,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3762⟩,⟨⟨Z749,Z5687,Z749,Z749⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),(R Z6838 u4 4),(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162)⟩,Z2797,Z4900⟩,⟨⟨(R u70 Z1140 70),Z5856,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u48 Z2048 48),(R Z7309 u18 18),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3048 u121 121),Z5140⟩,⟨⟨Z1351,Z6268,Z1351,Z1351⟩,⟨Z2295,(R Z7555 u18 18),Z2295,Z2295⟩,(R u112 (R u96 Z3306 96) 112),Z5266⟩⟩⟩,⟨⟨⟨⟨Z187,Z5308,Z187,Z187⟩,⟨Z1399,(R Z6380 u18 18),Z1399,Z1399⟩,⟨(R u48 Z2361 48),Z7601,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3439⟩,⟨⟨Z512,Z5541,Z512,Z512⟩,⟨(R u32 Z1578 32),Z6688,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u115 (R u113 Z2615 113) 115),Z7793,(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,Z3876⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5728,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1869,(R Z7087 u18 18),Z1869,Z1869⟩,Z2864,Z5057⟩,⟨⟨(R Z1200 u85 85),(R Z5996 u4 4),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u34 Z2144 34),Z7347,(R u34 Z2144 34),(R u34 Z2144 34)⟩,Z3147,Z5177⟩⟩,⟨⟨⟨(R u70 Z288 70),Z5360,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u32 Z1426 32),Z6446,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2406 48),Z7621,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3566⟩,⟨⟨(R Z562 u67 67),Z5573,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1629 32),(R Z6772 u4 4),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u115 Z2663 115),Z4764⟩,⟨⟨Z1017,Z5751,Z1017,Z1017⟩,⟨(R u70 Z1959 70),Z7106,(R u70 Z1959 70),(R u70 Z1959 70)⟩,Z2984,Z5076⟩,⟨⟨(R u96 Z1247 96),(R Z6115 u18 18),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2214,(R Z7500 u18 18),Z2214,Z2214⟩,Z3189,Z5204⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5399,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u21 (R u13 Z1483 13) 21),Z6582,(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,⟨(R u48 Z2457 48),Z7704,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3688⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z5657,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u96 Z1651 96),(R Z6812 u4 4),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2774,Z4848⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5824,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z2022,Z7150,Z2022,Z2022⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5114⟩,⟨⟨(R (R Z1333 u10 10) u18 18),Z6160,(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨(R u48 Z2253 48),(R Z7539 u18 18),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3251,Z5251⟩⟩,⟨⟨⟨(R u65 Z452 65),Z5501,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1533 32),Z6634,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2478 112),Z7723,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3827⟩,⟨⟨(R Z773 u77 77),Z5694,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z6859 u4 4),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z4916⟩,⟨⟨(R u21 Z1149 21),Z5865,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u112 Z2070 112),(R Z7314 u18 18),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3077,Z5144⟩,⟨⟨Z1360,Z6278,Z1360,Z1360⟩,⟨(R u13 Z2311 13),(R Z7563 u18 18),(R u13 Z2311 13),(R u13 Z2311 13)⟩,Z3333,Z5273⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5330,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1406,Z6408,Z1406,Z1406⟩,⟨(R u112 Z2375 112),Z7605,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3456⟩,⟨⟨Z531,Z5548,Z531,Z531⟩,⟨(R u32 Z1582 32),Z6700,(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2628,Z3880⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5738,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7091 u18 18),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,Z2869,Z5061⟩,⟨⟨(R u32 Z1210 32),(R Z6008 u4 4),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u74 Z2172 74),Z7351,(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R (R Z3156 u117 117) u121 121),Z5185⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z5372,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨(R u96 Z1440 96),Z6503,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2410 48),Z7627,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3614⟩,⟨⟨(R Z590 u4 4),Z5577,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1633 32),(R (R Z6797 u4 4) u18 18),(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z2673,Z4774⟩,⟨⟨Z1027,Z5766,Z1027,Z1027⟩,⟨(R Z1971 u98 98),Z7122,(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R (R Z2993 u114 114) u121 121),Z5083⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z6126,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2228,(R Z7517 u18 18),Z2228,Z2228⟩,Z3210,Z5224⟩⟩,⟨⟨⟨(R Z377 u6 6),Z5406,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1499,Z6594,Z1499,Z1499⟩,⟨(R u48 Z2462 48),Z7709,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3715⟩,⟨⟨(R u13 Z735 13),Z5668,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u96 Z1655 96),(R Z6817 u4 4),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R Z2781 u114 114) u117 117),Z4866⟩,⟨⟨(R u21 Z1099 21),Z5833,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2028,Z7155,Z2028,Z2028⟩,Z3032,Z5128⟩,⟨⟨(R u74 Z1339 74),(R Z6238 u18 18),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2260 48),(R Z7544 u18 18),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3261,Z5258⟩⟩,⟨⟨⟨(R u74 Z491 74),Z5524,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1547 96),Z6650,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2482 112),Z7727,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3831⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5704,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u115 Z1797 115),(R Z7054 u18 18),(R u115 Z1797 115),(R u115 Z1797 115)⟩,Z2822,Z4932⟩,⟨⟨(R u21 Z1161 21),Z5872,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2079,Z7321,Z2079,Z2079⟩,Z3101,Z5151⟩,⟨⟨Z1371,Z6286,Z1371,Z1371⟩,⟨(R u13 Z2315 13),Z7580,(R u13 Z2315 13),(R u13 Z2315 13)⟩,Z3341,Z5287⟩⟩⟩,⟨⟨⟨⟨(R u65 Z233 65),Z5336,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1410,Z6420,Z1410,Z1410⟩,⟨(R u112 Z2385 112),Z7612,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3509⟩,⟨⟨Z541,Z5561,Z541,Z541⟩,⟨(R u96 Z1602 96),(R Z6735 u4 4),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2648,Z3884⟩,⟨⟨(R u115 Z971 115),Z5742,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R (R Z1920 u97 97) u117 117),Z7096,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,Z2891,Z5065⟩,⟨⟨(R u32 Z1218 32),(R Z6020 u4 4),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2191,(R Z7492 u18 18),Z2191,Z2191⟩,Z3165,Z5192⟩⟩,⟨⟨⟨Z300,Z5380,Z300,Z300⟩,⟨(R u96 Z1450 96),Z6518,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2430 112),Z7632,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3618⟩,⟨⟨(R u74 Z605 74),Z5583,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1640 32),(R (R Z6801 u4 4) u18 18),(R u32 Z1640 32),(R u32 Z1640 32)⟩,Z2748,Z4791⟩,⟨⟨Z1034,Z5788,Z1034,Z1034⟩,⟨Z1989,Z7126,Z1989,Z1989⟩,(R Z2998 u114 114),Z5097⟩,⟨⟨(R (R Z1304 u81 81) u121 121),Z6138,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2236,(R Z7531 u18 18),Z2236,Z2236⟩,Z3228,Z5230⟩⟩,⟨⟨⟨(R u70 Z391 70),Z5417,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R Z1515 u77 77),Z6608,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u48 Z2469 48),Z7713,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3758⟩,⟨⟨(R u13 Z739 13),Z5680,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u34 Z1723 34),(R Z6833 u4 4),(R u34 Z1723 34),(R u34 Z1723 34)⟩,(R Z2786 u114 114),Z4885⟩,⟨⟨Z1134,Z5848,Z1134,Z1134⟩,⟨(R u48 Z2039 48),Z7169,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u115 Z3042 115),Z5136⟩,⟨⟨(R u74 Z1343 74),Z6250,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2275 112),(R Z7548 u18 18),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u48 (R u32 Z3280 32) 48),Z5262⟩⟩,⟨⟨⟨(R u74 Z498 74),Z5529,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1559 96),Z6664,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2487 112),Z7772,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3860⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5712,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1818,Z7061,Z1818,Z1818⟩,(R u115 Z2832 115),Z5001⟩,⟨⟨Z1184,Z5943,Z1184,Z1184⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7327,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z3108,Z5164⟩,⟨⟨Z1378,(R Z6357 u18 18),Z1378,Z1378⟩,⟨Z2338,Z7584,Z2338,Z2338⟩,Z3395,Z5293⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z184,Z5304,Z184,Z184⟩,⟨Z1389,(R Z6372 u18 18),Z1389,Z1389⟩,⟨(R u48 Z2351 48),Z7598,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3434⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5538,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1575 32),Z6680,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u115 (R u113 Z2612 113) 115),Z7787,(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,Z3873⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5723,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1854,(R Z7082 u18 18),Z1854,Z1854⟩,Z2852,Z5028⟩,⟨⟨(R Z1197 u85 85),(R Z5978 u4 4),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2135 u97 97) u121 121),Z7344,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5172⟩⟩,⟨⟨⟨(R u70 Z282 70),Z5353,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R u32 Z1419 32),Z6436,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2403 48),Z7617,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3528⟩,⟨⟨Z557,Z5568,Z557,Z557⟩,⟨(R u96 Z1607 96),(R Z6745 u4 4),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u115 Z2660 115),Z4761⟩,⟨⟨(R Z1014 u4 4),Z5747,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u34 Z1930 34),Z7103,(R u34 Z1930 34),(R u34 Z1930 34)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z5070⟩,⟨⟨(R u96 Z1238 96),Z6108,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2205,(R Z7497 u18 18),Z2205,Z2205⟩,Z3181,Z5201⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5395,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u13 Z1476 13),Z6570,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨(R u112 Z2435 112),Z7701,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3672⟩,⟨⟨(R u13 Z634 13),Z5624,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u96 Z1646 96),(R Z6809 u4 4),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R (R Z2756 u50 50) u53 53) u182 182),Z4824⟩,⟨⟨Z1040,Z5815,Z1040,Z1040⟩,⟨Z2002,Z7144,Z2002,Z2002⟩,Z3018,Z5110⟩,⟨⟨Z1314,Z6152,Z1314,Z1314⟩,⟨(R u48 Z2247 48),(R Z7536 u18 18),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3248,Z5248⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),Z5459,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 Z1523 32),Z6624,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2475 112),Z7718,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3763⟩,⟨⟨Z769,Z5689,Z769,Z769⟩,⟨Z1765,(R Z6849 u4 4),Z1765,Z1765⟩,Z2807,Z4903⟩,⟨⟨(R u70 Z1141 70),Z5858,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u48 Z2050 48),(R Z7311 u18 18),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3054,Z5141⟩,⟨⟨(R u74 Z1352 74),Z6270,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u13 Z2302 13),(R Z7556 u18 18),(R u13 Z2302 13),(R u13 Z2302 13)⟩,(R u112 (R u96 Z3309 96) 112),Z5267⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5309,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1400,(R Z6384 u18 18),Z1400,Z1400⟩,⟨(R u48 Z2362 48),Z7602,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3452⟩,⟨⟨Z518,Z5543,Z518,Z518⟩,⟨(R u32 Z1579 32),Z6692,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u115 (R u113 Z2616 113) 115),Z7799,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,Z3877⟩,⟨⟨Z936,Z5730,Z936,Z936⟩,⟨(R Z1870 u98 98),(R Z7088 u18 18),(R Z1870 u98 98),(R Z1870 u98 98)⟩,Z2865,Z5058⟩,⟨⟨Z1201,(R Z5998 u4 4),Z1201,Z1201⟩,⟨(R Z2159 u10 10),Z7348,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R (R Z3152 u117 117) u121 121),Z5178⟩⟩,⟨⟨⟨(R u70 Z289 70),Z5361,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u32 Z1430 32),Z6448,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2407 48),Z7623,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3572⟩,⟨⟨(R Z563 u67 67),Z5574,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1630 32),(R Z6777 u4 4),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R u115 Z2664 115),Z4766⟩,⟨⟨Z1018,Z5752,Z1018,Z1018⟩,⟨(R u70 Z1960 70),Z7119,(R u70 Z1960 70),(R u70 Z1960 70)⟩,Z2985,Z5077⟩,⟨⟨Z1254,(R Z6116 u18 18),Z1254,Z1254⟩,⟨Z2217,(R Z7513 u18 18),Z2217,Z2217⟩,Z3191,Z5206⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5401,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u21 Z1484 21),Z6584,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2458 48),Z7705,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3710⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z5658,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨(R u96 Z1652 96),(R Z6814 u4 4),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2775,Z4854⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5825,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z2024,Z7151,Z2024,Z2024⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5116⟩,⟨⟨(R u74 Z1336 74),Z6162,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2254 48),(R Z7540 u18 18),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3252,Z5252⟩⟩,⟨⟨⟨(R u74 Z486 74),Z5505,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u32 Z1534 32),Z6636,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2479 112),Z7724,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3828⟩,⟨⟨(R Z774 u77 77),Z5695,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R Z6863 u4 4),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,(R u115 Z2818 115),Z4917⟩,⟨⟨Z1155,Z5868,Z1155,Z1155⟩,⟨(R u112 Z2071 112),(R Z7316 u18 18),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3078,Z5145⟩,⟨⟨Z1362,Z6280,Z1362,Z1362⟩,⟨Z2312,(R Z7565 u18 18),Z2312,Z2312⟩,Z3335,Z5280⟩⟩⟩,⟨⟨⟨⟨(R Z192 u67 67),Z5332,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1407,Z6414,Z1407,Z1407⟩,⟨(R u112 Z2376 112),Z7608,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3460⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5549,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1599 96),Z6710,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2645,Z3881⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5739,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z7092 u18 18),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,Z2870,Z5062⟩,⟨⟨(R u32 Z1212 32),(R Z6012 u4 4),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u74 Z2178 74),Z7373,(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R (R Z3157 u117 117) u121 121),Z5186⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z5374,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨(R u96 Z1444 96),Z6512,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2411 48),Z7628,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3615⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z5580,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R u32 Z1636 32),(R (R Z6798 u4 4) u18 18),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2674,Z4777⟩,⟨⟨Z1029,Z5772,Z1029,Z1029⟩,⟨Z1977,Z7123,Z1977,Z1977⟩,(R (R Z2994 u114 114) u121 121),Z5086⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z6128,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2230,(R Z7518 u18 18),Z2230,Z2230⟩,Z3211,Z5225⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5407,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1505,Z6596,Z1505,Z1505⟩,⟨(R u48 Z2465 48),Z7710,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3716⟩,⟨⟨(R u13 Z736 13),Z5669,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R u96 Z1656 96),(R Z6830 u4 4),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z2782 u114 114) u117 117),Z4875⟩,⟨⟨(R u21 Z1104 21),Z5837,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2030,Z7159,Z2030,Z2030⟩,(R u115 Z3033 115),Z5131⟩,⟨⟨Z1340,(R Z6240 u18 18),Z1340,Z1340⟩,⟨(R u48 Z2261 48),(R Z7545 u18 18),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3262,Z5259⟩⟩,⟨⟨⟨(R u74 Z492 74),Z5525,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u96 Z1549 96),Z6652,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2483 112),Z7728,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3832⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5706,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u115 Z1799 115),Z7055,(R u115 Z1799 115),(R u115 Z1799 115)⟩,Z2823,Z4948⟩,⟨⟨(R u21 Z1164 21),Z5883,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2083,Z7323,Z2083,Z2083⟩,Z3103,Z5153⟩,⟨⟨Z1374,Z6288,Z1374,Z1374⟩,⟨Z2327,Z7581,Z2327,Z2327⟩,Z3392,Z5288⟩⟩⟩,⟨⟨⟨⟨(R u70 Z275 70),Z5337,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1411,Z6422,Z1411,Z1411⟩,⟨(R u112 Z2386 112),Z7613,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3510⟩,⟨⟨Z542,Z5562,Z542,Z542⟩,⟨(R u96 Z1603 96),(R Z6737 u4 4),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z3885⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5743,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1922 u97 97) u117 117),Z7098,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,Z2892,Z5066⟩,⟨⟨(R u32 Z1219 32),(R Z6022 u4 4),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2197,(R Z7493 u18 18),Z2197,Z2197⟩,Z3175,Z5194⟩⟩,⟨⟨⟨Z308,Z5389,Z308,Z308⟩,⟨(R u96 Z1452 96),Z6519,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2431 112),Z7697,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3619⟩,⟨⟨Z616,Z5585,Z616,Z616⟩,⟨(R u32 Z1642 32),(R (R Z6802 u4 4) u18 18),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2749,Z4816⟩,⟨⟨Z1036,Z5801,Z1036,Z1036⟩,⟨Z1990,Z7127,Z1990,Z1990⟩,Z2999,Z5100⟩,⟨⟨(R (R Z1305 u81 81) u121 121),Z6140,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2237,(R Z7532 u18 18),Z2237,Z2237⟩,Z3233,Z5231⟩⟩,⟨⟨⟨(R u70 Z392 70),Z5427,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R (R Z1516 u77 77) u85 85),Z6612,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2471 48),Z7714,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3759⟩,⟨⟨(R u13 Z740 13),Z5681,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R u34 (R u2 Z1725 2) 34),(R Z6834 u4 4),(R u34 (R u2 Z1725 2) 34),(R u34 (R u2 Z1725 2) 34)⟩,Z2787,Z4887⟩,⟨⟨(R u70 Z1137 70),Z5849,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u48 Z2044 48),Z7170,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u115 Z3043 115),Z5137⟩,⟨⟨(R u74 Z1347 74),Z6252,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2280 112),(R Z7550 u18 18),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u48 (R u32 Z3283 32) 48),Z5263⟩⟩,⟨⟨⟨(R u74 Z501 74),Z5531,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1560 96),Z6668,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u115 (R u113 Z2602 113) 115),Z7774,(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,Z3861⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5713,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u34 Z1820 34),Z7064,(R u34 Z1820 34),(R u34 Z1820 34)⟩,Z2833,Z5007⟩,⟨⟨Z1193,Z5951,Z1193,Z1193⟩,⟨Z2122,Z7328,Z2122,Z2122⟩,Z3109,Z5165⟩,⟨⟨Z1380,(R Z6359 u18 18),Z1380,Z1380⟩,⟨(R Z2343 u77 77),Z7585,(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3397,Z5294⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z185,Z5305,Z185,Z185⟩,⟨Z1390,(R Z6377 u18 18),Z1390,Z1390⟩,⟨(R u48 Z2352 48),Z7599,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3436⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5539,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u32 Z1576 32),Z6684,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u115 (R u113 Z2613 113) 115),Z7790,(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩,Z3874⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5724,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R Z1865 u98 98),(R Z7084 u18 18),(R Z1865 u98 98),(R Z1865 u98 98)⟩,Z2853,Z5053⟩,⟨⟨(R Z1198 u85 85),(R Z5986 u4 4),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2136,Z7345,Z2136,Z2136⟩,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5173⟩⟩,⟨⟨⟨(R u70 Z283 70),Z5356,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u32 Z1420 32),Z6440,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2404 48),Z7619,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3536⟩,⟨⟨(R Z559 u67 67),Z5570,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1608 96),(R (R Z6765 u4 4) u18 18),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u115 Z2661 115),Z4762⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z5748,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨(R Z1948 u6 6),Z7104,(R Z1948 u6 6),(R Z1948 u6 6)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z5071⟩,⟨⟨(R u96 Z1242 96),(R Z6113 u18 18),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2209,(R Z7498 u18 18),Z2209,Z2209⟩,Z3182,Z5202⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5396,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u21 (R u13 Z1480 13) 21),Z6572,(R u21 (R u13 Z1480 13) 21),(R u21 (R u13 Z1480 13) 21)⟩,⟨(R u112 Z2437 112),Z7702,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3675⟩,⟨⟨(R (R u13 (R (R Z644 u5 5) u9 9) 13) u141 141),Z5649,(R (R u13 (R (R Z644 u5 5) u9 9) 13) u141 141),(R (R u13 (R (R Z644 u5 5) u9 9) 13) u141 141)⟩,⟨(R u96 Z1647 96),(R Z6810 u4 4),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z4843⟩,⟨⟨Z1041,Z5816,Z1041,Z1041⟩,⟨Z2016,Z7146,Z2016,Z2016⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5111⟩,⟨⟨(R (R Z1328 u10 10) u18 18),Z6154,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R u48 Z2248 48),(R Z7537 u18 18),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3249,Z5249⟩⟩,⟨⟨⟨(R u65 Z446 65),Z5464,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1531 32),Z6628,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2476 112),Z7719,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3764⟩,⟨⟨(R Z771 u77 77),Z5691,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1770,(R Z6851 u4 4),Z1770,Z1770⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z4904⟩,⟨⟨(R Z1143 u85 85),Z5859,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u112 Z2058 112),(R Z7312 u18 18),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3060,Z5142⟩,⟨⟨(R u74 Z1353 74),Z6272,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u13 Z2304 13),(R Z7559 u18 18),(R u13 Z2304 13),(R u13 Z2304 13)⟩,(R u112 (R u96 Z3310 96) 112),Z5269⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5312,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1402,(R Z6388 u18 18),Z1402,Z1402⟩,⟨(R u48 Z2363 48),Z7603,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3454⟩,⟨⟨Z519,Z5545,Z519,Z519⟩,⟨(R u32 Z1580 32),Z6696,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u115 (R u113 Z2617 113) 115),Z7821,(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,Z3878⟩,⟨⟨Z941,Z5731,Z941,Z941⟩,⟨Z1871,(R Z7089 u18 18),Z1871,Z1871⟩,Z2866,Z5059⟩,⟨⟨(R u32 Z1206 32),(R Z6002 u4 4),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u74 Z2166 74),Z7349,(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R (R Z3153 u117 117) u121 121),Z5183⟩⟩,⟨⟨⟨(R u70 Z293 70),Z5362,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u32 Z1431 32),Z6498,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2408 48),Z7624,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3575⟩,⟨⟨Z565,Z5575,Z565,Z565⟩,⟨(R u32 Z1631 32),(R (R Z6793 u4 4) u18 18),(R u32 Z1631 32),(R u32 Z1631 32)⟩,Z2671,Z4768⟩,⟨⟨Z1019,Z5756,Z1019,Z1019⟩,⟨(R u70 Z1966 70),Z7120,(R u70 Z1966 70),(R u70 Z1966 70)⟩,Z2988,Z5080⟩,⟨⟨Z1255,Z6118,Z1255,Z1255⟩,⟨Z2219,(R Z7514 u18 18),Z2219,Z2219⟩,Z3207,Z5211⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5402,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u13 Z1485 13),Z6586,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨(R u48 Z2460 48),Z7706,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3712⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z5659,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨(R u96 Z1653 96),(R Z6815 u4 4),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2776,Z4860⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5827,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z2025,Z7152,Z2025,Z2025⟩,(R u115 Z3030 115),Z5122⟩,⟨⟨Z1337,Z6164,Z1337,Z1337⟩,⟨(R u48 Z2255 48),(R Z7542 u18 18),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3253,Z5253⟩⟩,⟨⟨⟨(R u74 Z488 74),Z5508,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u32 Z1535 32),Z6640,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2480 112),Z7725,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3829⟩,⟨⟨Z775,Z5697,Z775,Z775⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z6865 u4 4),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,(R u115 Z2819 115),Z4926⟩,⟨⟨(R u21 Z1159 21),Z5870,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u112 Z2074 112),(R Z7318 u18 18),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3080,Z5146⟩,⟨⟨Z1369,Z6282,Z1369,Z1369⟩,⟨(R u13 Z2313 13),(R Z7566 u18 18),(R u13 Z2313 13),(R u13 Z2313 13)⟩,Z3337,Z5284⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z5333,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1408,Z6416,Z1408,Z1408⟩,⟨(R u112 Z2377 112),Z7610,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3465⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5558,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1600 96),Z6712,(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2646,Z3882⟩,⟨⟨Z967,Z5740,Z967,Z967⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z7093 u18 18),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,Z2879,Z5063⟩,⟨⟨(R u32 Z1215 32),(R Z6014 u4 4),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2183 u98 98),Z7384,(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3158,Z5188⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z5376,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨(R u96 Z1445 96),Z6516,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2428 112),Z7630,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3616⟩,⟨⟨(R u74 Z593 74),Z5581,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1638 32),(R (R Z6799 u4 4) u18 18),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R Z2680 u114 114),Z4779⟩,⟨⟨Z1030,Z5784,Z1030,Z1030⟩,⟨Z1978,Z7124,Z1978,Z1978⟩,(R (R Z2996 u114 114) u121 121),Z5087⟩,⟨⟨Z1281,Z6134,Z1281,Z1281⟩,⟨Z2231,(R Z7520 u18 18),Z2231,Z2231⟩,Z3222,Z5227⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u6 6),Z5413,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨(R (R Z1513 u77 77) u85 85),Z6598,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨(R u48 Z2466 48),Z7711,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3719⟩,⟨⟨(R u13 Z737 13),Z5671,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u96 Z1657 96),(R Z6831 u4 4),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z2783 u114 114) u117 117),Z4878⟩,⟨⟨(R (R Z1121 u6 6) u18 18),Z5839,(R (R Z1121 u6 6) u18 18),(R (R Z1121 u6 6) u18 18)⟩,⟨(R u48 Z2035 48),Z7160,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u115 Z3034 115),Z5133⟩,⟨⟨(R u74 Z1341 74),Z6242,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u112 Z2269 112),(R Z7546 u18 18),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3264,Z5260⟩⟩,⟨⟨⟨(R u74 Z495 74),Z5526,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u96 Z1556 96),Z6656,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2484 112),Z7731,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3858⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5707,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u115 Z1808 115),Z7057,(R u115 Z1808 115),(R u115 Z1808 115)⟩,(R u115 Z2830 115),Z4950⟩,⟨⟨Z1167,Z5934,Z1167,Z1167⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z7324,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,Z3104,Z5156⟩,⟨⟨Z1375,Z6290,Z1375,Z1375⟩,⟨Z2333,Z7582,Z2333,Z2333⟩,Z3393,Z5291⟩⟩⟩,⟨⟨⟨⟨(R u70 Z276 70),Z5338,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1412,Z6424,Z1412,Z1412⟩,⟨(R u112 Z2388 112),Z7614,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3512⟩,⟨⟨Z544,Z5563,Z544,Z544⟩,⟨(R u96 Z1604 96),(R Z6739 u4 4),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z3886⟩,⟨⟨Z989,Z5744,Z989,Z989⟩,⟨(R (R Z1923 u97 97) u117 117),Z7099,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z2946,Z5067⟩,⟨⟨(R u32 Z1221 32),(R Z6024 u4 4),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2200,(R Z7494 u18 18),Z2200,Z2200⟩,Z3176,Z5197⟩⟩,⟨⟨⟨Z309,Z5390,Z309,Z309⟩,⟨(R u96 Z1457 96),Z6520,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2432 112),Z7698,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3620⟩,⟨⟨(R u13 Z621 13),Z5586,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u96 Z1643 96),(R (R Z6804 u4 4) u18 18),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2750,Z4820⟩,⟨⟨Z1037,Z5806,Z1037,Z1037⟩,⟨Z1993,Z7138,Z1993,Z1993⟩,Z3005,Z5104⟩,⟨⟨(R (R Z1306 u81 81) u121 121),Z6144,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2238,(R Z7533 u18 18),Z2238,Z2238⟩,Z3234,Z5236⟩⟩,⟨⟨⟨Z404,Z5429,Z404,Z404⟩,⟨(R u32 Z1520 32),Z6614,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2472 112),Z7715,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3760⟩,⟨⟨Z741,Z5685,Z741,Z741⟩,⟨(R u34 (R u2 Z1727 2) 34),(R Z6835 u4 4),(R u34 (R u2 Z1727 2) 34),(R u34 (R u2 Z1727 2) 34)⟩,Z2795,Z4892⟩,⟨⟨(R u70 Z1138 70),Z5852,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u48 Z2045 48),Z7171,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3044,Z5138⟩,⟨⟨Z1348,Z6258,Z1348,Z1348⟩,⟨(R u112 Z2281 112),(R Z7551 u18 18),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u48 (R u32 Z3284 32) 48),Z5264⟩⟩,⟨⟨⟨(R u74 Z504 74),Z5533,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1572,Z6670,Z1572,Z1572⟩,⟨(R u115 (R u113 Z2603 113) 115),Z7775,(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,Z3862⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5715,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u34 Z1821 34),Z7065,(R u34 Z1821 34),(R u34 Z1821 34)⟩,(R Z2837 u117 117),Z5008⟩,⟨⟨Z1194,(R Z5958 u4 4),Z1194,Z1194⟩,⟨(R (R Z2130 u97 97) u121 121),Z7329,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3115,Z5166⟩,⟨⟨Z1381,(R Z6365 u18 18),Z1381,Z1381⟩,⟨(R Z2344 u77 77),Z7586,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3399,Z5296⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23647 ok23647)
