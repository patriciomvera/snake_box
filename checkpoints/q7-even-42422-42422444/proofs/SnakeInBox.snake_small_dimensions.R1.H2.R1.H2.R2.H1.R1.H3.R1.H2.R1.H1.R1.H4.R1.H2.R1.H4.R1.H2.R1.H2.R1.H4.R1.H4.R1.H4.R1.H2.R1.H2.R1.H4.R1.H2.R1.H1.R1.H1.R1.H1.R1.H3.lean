import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s24408 : Store4 := (node (node (node (node (node (node (lf 1335429) (lf 963886879429279828) (lf 1335429) (lf 1335429)) (node (lf 7583703087) (lf 8707745985290935238668) (lf 7583703087) (lf 7583703087)) (node (lf 135804116164807) (lf 9224263839749136498724) (lf 135804116164807) (lf 135804116164807)) (lf 3350935)) (node (node (lf 113811198828687) (lf 7822338307344378200092) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622839) (lf 945833992576712718) (lf 16711622839) (lf 16711622839)) (node (lf 1990851) (lf 1107993268392067114) (lf 1990851) (lf 1990851)) (lf 3383707)) (node (node (lf 102815008792731) (lf 1098968476816801825) (lf 102815008792731) (lf 102815008792731)) (node (lf 401441) (lf 81371242840084) (lf 401441) (lf 401441)) (node (lf 139104933028053) (lf 9224317900536851087428) (lf 139104933028053) (lf 139104933028053)) (lf 878294296917508126)) (node (node (lf 22542605918217) (lf 9076689871766028861448) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 1098962979258777626) (lf 112713566560397) (lf 112713566560397)) (lf 17114816759) (lf 954858789453594670))) (node (node (node (lf 40133852274697) (lf 1135026963804553306) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686353) (lf 1062926485256241164) (lf 16174686353) (lf 16174686353)) (node (lf 1794139) (lf 891803990382428198) (lf 1794139) (lf 1794139)) (lf 3195211)) (node (node (lf 96766755176584) (lf 9372062974519473537064) (lf 96766755176584) (lf 96766755176584)) (node (lf 138001528610971) (lf 9224263827654508593166) (lf 138001528610971) (lf 138001528610971)) (node (lf 16107765928) (lf 129749754937386) (lf 16107765928) (lf 16107765928)) (lf 837759150552727568)) (node (node (lf 846763051944411276) (lf 945864778902454305) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 178125984563269) (lf 7748542319452104507412) (lf 178125984563269) (lf 178125984563269)) (node (lf 140204444672183) (lf 9076743949046417866822) (lf 140204444672183) (lf 140204444672183)) (lf 981874339568369694)) (node (node (lf 101716168319113) (lf 7748272099076415275020) (lf 101716168319113) (lf 101716168319113)) (node (lf 113813078204559) (lf 9224281848650087874586) (lf 113813078204559) (lf 113813078204559)) (lf 3293449) (lf 981891933230809140))) (node (node (node (lf 900812294115631236) (lf 9297843639466133225488) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 134702591025317) (lf 9076491716680959082510) (lf 134702591025317) (lf 134702591025317)) (node (lf 138003407855771) (lf 8707745999584586399782) (lf 138003407855771) (lf 138003407855771)) (lf 3473755)) (node (node (lf 117108525703317) (lf 9372062999808240975958) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685107373) (lf 7748326146669990330388) (lf 12685107373) (lf 12685107373)) (node (lf 132507057627309) (lf 1098987168514752562) (lf 132507057627309) (lf 132507057627309)) (lf 878296495538143256)) (node (node (lf 12819095695) (lf 6124958618387998687240) (lf 12819095695) (lf 12819095695)) (node (lf 117661570228418) (lf 9224480003735157653524) (lf 117661570228418) (lf 117661570228418)) (node (lf 69827377979451) (lf 9076861049233799479378) (lf 69827377979451) (lf 69827377979451)) (lf 963862690173468712)) (node (node (lf 59926403915789) (lf 8707556834106585333772) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107619411) (lf 7231871364596804927524) (lf 6107619411) (lf 6107619411)) (lf 3490077) (lf 981886984287633466))) (node (node (node (lf 112711552966797) (lf 7600761203478323494936) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819292327) (lf 7748380186566983991310) (lf 12819292327) (lf 12819292327)) (node (lf 1794207) (lf 9224317884044176670758) (lf 1794207) (lf 1794207)) (lf 3506545)) (node (node (lf 14362787992) (lf 945837291111456788) (lf 14362787992) (lf 14362787992)) (node (lf 4228243487) (lf 747678909386244116) (lf 4228243487) (lf 4228243487)) (node (lf 13577380161132188794928) (lf 134148204118066) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 878288799225069596)) (node (node (lf 99517145063557) (lf 7305658325498614562824) (lf 99517145063557) (lf 99517145063557)) (node (lf 8634058124478226456770) (lf 84665751126042) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 114852675792889672121417788) (lf 954857689941966892)) (node (node (lf 25841409253391) (lf 76969169731596) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704470319301) (lf 945846087204618276) (lf 134704470319301) (lf 134704470319301)) (lf 3162411) (lf 954875282128011340)))) (node (node (node (node (lf 10000343173) (lf 1080980471888609364) (lf 10000343173) (lf 10000343173)) (node (lf 3288670225) (lf 7748524300655548481548) (lf 3288670225) (lf 3288670225)) (node (lf 1761479) (lf 8707809048879858073636) (lf 1761479) (lf 1761479)) (lf 3506497)) (node (node (lf 113261375897743) (lf 6862945487022662680606) (lf 113261375897743) (lf 113261375897743)) (node (lf 12416524441) (lf 1107963581577969678) (lf 12416524441) (lf 12416524441)) (node (lf 974959) (lf 1062958370958917674) (lf 974959) (lf 974959)) (lf 3506559)) (node (node (lf 119857371906203) (lf 107756703268897) (lf 119857371906203) (lf 119857371906203)) (node (lf 1564857) (lf 7748515297854340235284) (lf 1564857) (lf 1564857)) (node (lf 1135043461982863572) (lf 1126007667170328644) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 878297595452440606)) (node (node (lf 10920724719606218145800) (lf 945830695921139720) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 112713499443340) (lf 7748515301152875118618) (lf 112713499443340) (lf 112713499443340)) (lf 1056893) (lf 1116988376039227438))) (node (node (node (lf 1188989886728896521) (lf 1135043456478969976) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3959857203) (lf 666610812995141646) (lf 3959857203) (lf 3959857203)) (node (lf 67626072694811) (lf 882796790993535014) (lf 67626072694811) (lf 67626072694811)) (lf 3342667)) (node (node (lf 417819) (lf 7527082324569524437036) (lf 417819) (lf 417819)) (node (lf 137451705688218) (lf 945833994456023054) (lf 137451705688218) (lf 137451705688218)) (node (lf 16846250187) (lf 1108019656671526954) (lf 16846250187) (lf 16846250187)) (lf 927848735286345744)) (node (node (lf 103364630315148) (lf 1062960569982205985) (lf 103364630315148) (lf 103364630315148)) (node (lf 7822338331541218279556) (lf 945837292990906388) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1144050661371822262) (lf 1126008766681956422) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 1134996726899245086)) (node (node (lf 12416524425) (lf 6051198665889813790732) (lf 12416524425) (lf 12416524425)) (node (lf 5436465229) (lf 9076743924857162055706) (lf 5436465229) (lf 5436465229)) (lf 3326221) (lf 1144013272338382900))) (node (node (node (lf 24740957921293) (lf 6420178585559972954128) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702859460757) (lf 738668407570071566) (lf 134702859460757) (lf 134702859460757)) (node (lf 6241869901) (lf 7748524314949199642662) (lf 6241869901) (lf 6241869901)) (lf 3408225)) (node (node (lf 117110136348821) (lf 882782497342234636) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058205) (lf 738671706104954900) (lf 12685058205) (lf 12685058205)) (node (lf 1080994218401956012) (lf 1062960569982206002) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 837759151089598488)) (node (node (lf 270365) (lf 6124985639985762959368) (lf 270365) (lf 270365)) (node (lf 48933166948361) (lf 7748371185964799000602) (lf 48933166948361) (lf 48933166948361)) (node (lf 1702429936633724986) (lf 1126015363751723090) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 1116985077504344104)) (node (node (lf 103915460010125) (lf 7305649320498383061004) (lf 103915460010125) (lf 103915460010125)) (node (lf 1089990970954113218) (lf 747687705479266340) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3440927) (lf 1135009371618508858))) (node (node (node (lf 918828892453707908) (lf 6420178589958019465240) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1107989974287311014) (lf 9076545759876487626766) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 2089167) (lf 1125991174495911974) (lf 2089167) (lf 2089167)) (lf 3187075)) (node (node (lf 84628054252200188107194376) (lf 891797397272313882) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325103) (lf 891794094777778196) (lf 12819325103) (lf 12819325103)) (node (lf 16846332147) (lf 7748524331441874059332) (lf 16846332147) (lf 16846332147)) (lf 810737553593761820)) (node (node (lf 810740302977712260) (lf 74774173007880) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1053962173398212802) (lf 945840589646413850) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 139105067180221) (lf 981891932693938220)) (node (node (lf 61026049777679) (lf 1107962482066276364) (lf 61026049777679) (lf 61026049777679)) (node (lf 134154714497220) (lf 1107975676205875236) (lf 134154714497220) (lf 134154714497220)) (lf 3326251) (lf 1135019267223158860)))) (node (node (node (node (lf 11074117765) (lf 1135023667417153620) (lf 11074117765) (lf 11074117765)) (node (lf 11879702697) (lf 9076689873965052117004) (lf 11879702697) (lf 11879702697)) (node (lf 5973401673) (lf 1062939679395774500) (lf 5973401673) (lf 5973401673)) (lf 3227973)) (node (node (lf 82209907429036952849072136) (lf 6641602572536254922782) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 34638576115755) (lf 8707745986390446866446) (lf 34638576115755) (lf 34638576115755)) (node (lf 974887) (lf 945866977925742634) (lf 974887) (lf 974887)) (lf 734172510832263184)) (node (node (lf 1286173) (lf 7382319137) (lf 1286173) (lf 1286173)) (node (lf 1515697) (lf 9076680871163843870740) (lf 1515697) (lf 1515697)) (node (lf 2023543) (lf 7748542346939895201862) (lf 2023543) (lf 2023543)) (lf 878304192522305566)) (node (node (lf 11342766245) (lf 1107960283043577864) (lf 11342766245) (lf 11342766245)) (node (lf 1695823) (lf 7748524308352129875994) (lf 1695823) (lf 1695823)) (lf 3252619) (lf 837768497676632116))) (node (node (node (lf 110510650499205) (lf 5756068777307456864272) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538661834789) (lf 666610817558544398) (lf 33538661834789) (lf 33538661834789)) (node (lf 14698569931) (lf 1062940778772709414) (lf 14698569931) (lf 14698569931)) (lf 3391829)) (node (node (lf 1946361877) (lf 8043591158634331406380) (lf 1946361877) (lf 1946361877)) (node (lf 4094124061) (lf 1062927584767868942) (lf 4094124061) (lf 4094124061)) (node (lf 62129722466349) (lf 1062957271447273522) (lf 62129722466349) (lf 62129722466349)) (lf 1134996725959720976)) (node (node (lf 10551816850933027127310) (lf 135247849963553) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1630279) (lf 1062930883302752276) (lf 1630279) (lf 1630279)) (node (lf 13872528070710259515448) (lf 945866979804856394) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 810740302842593320)) (node (node (lf 163831125213227) (lf 7305577262904345001996) (lf 163831125213227) (lf 163831125213227)) (node (lf 5436448841) (lf 1098962979259269146) (lf 5436448841) (lf 5436448841)) (lf 3457297) (lf 1080963977066709046))) (node (node (node (lf 1206988891270283277) (lf 9297870661063897497616) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1098979476296204436) (lf 7748371179367729233934) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8389369941) (lf 9224263840848648126502) (lf 8389369941) (lf 8389369941)) (lf 3514795)) (node (node (lf 954862087250813060) (lf 78073982959630) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16980091037) (lf 8707601874500905631764) (lf 16980091037) (lf 16980091037)) (node (lf 69826572574767) (lf 1062964968028782642) (lf 69826572574767) (lf 69826572574767)) (lf 927831143637172248)) (node (node (lf 1368227) (lf 9002677715489687502856) (lf 1368227) (lf 1368227)) (node (lf 13490495625) (lf 747682203357724698) (lf 13490495625) (lf 13490495625)) (node (lf 9372081034555501134042) (lf 1108015258624966764) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 810742501865848876)) (node (node (lf 846773498580074636) (lf 9076536751577721241612) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 64327135158341) (lf 945846087204552740) (lf 64327135158341) (lf 64327135158341)) (lf 3178789) (lf 927851487487967304))) (node (node (node (lf 43433863553039) (lf 7600770210677578252312) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655833) (lf 909805195020812302) (lf 3825655833) (lf 3825655833)) (node (lf 761945) (lf 115454224252970) (lf 761945) (lf 761945)) (lf 3342715)) (node (node (lf 1269787) (lf 84669777584154) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 1098959680723828756) (lf 12819292319) (lf 12819292319)) (node (lf 16846315731) (lf 9076689904751377694788) (lf 16846315731) (lf 16846315731)) (lf 927848736091652124)) (node (node (lf 3154452519) (lf 909801896485994504) (lf 3154452519) (lf 3154452519)) (node (lf 42336231399437) (lf 1107970178647670810) (lf 42336231399437) (lf 42336231399437)) (lf 139105000128700) (lf 1144008874291871788)) (node (node (lf 855780697969049742) (lf 909804095509250060) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 134154714382484) (lf 9002893903664964468772) (lf 134154714382484) (lf 134154714382484)) (lf 3277107) (lf 963883580894396494)))) (node (node (node (node (lf 13221798021) (lf 1135024764781297750) (lf 13221798021) (lf 13221798021)) (node (lf 11879686289) (lf 945832894944395276) (lf 11879686289) (lf 11879686289)) (node (lf 8120901717) (lf 1125990074984284196) (lf 8120901717) (lf 8120901717)) (lf 3211591)) (node (node (lf 792713258540826760) (lf 7600869293167915466782) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 67623924883483) (lf 8707754993589701623822) (lf 67623924883483) (lf 67623924883483)) (node (lf 16174882985) (lf 115456103563306) (lf 16174882985) (lf 16174882985)) (lf 774708755769425936)) (node (node (lf 86322065875085) (lf 7382384673) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663171) (lf 891794097462362132) (lf 1663171) (lf 1663171)) (node (lf 66528440148023) (lf 9224281872839343685702) (lf 66528440148023) (lf 66528440148023)) (lf 927848736225869854)) (node (node (lf 12416524455) (lf 6124958620587021942796) (lf 12416524455) (lf 12416524455)) (node (lf 61028197556239) (lf 9224263834251578359834) (lf 61028197556239) (lf 61028197556239)) (lf 3514795) (lf 927848737702264884))) (node (node (node (lf 110512261177481) (lf 6420151563962208682000) (lf 110512261177481) (lf 110512261177481)) (node (lf 64325524299813) (lf 693632410759413774) (lf 64325524299813) (lf 64325524299813)) (node (lf 14698504347) (lf 1125991174495420454) (lf 14698504347) (lf 14698504347)) (lf 3424599)) (node (node (lf 46731190542357) (lf 9371756731943835041836) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009373) (lf 9076897040647423164430) (lf 4094009373) (lf 4094009373)) (node (lf 132507057873069) (lf 909835981346619442) (lf 132507057873069) (lf 132507057873069)) (lf 734173610880778264)) (node (node (lf 1302683) (lf 630578717978099720) (lf 1302683) (lf 1302683)) (node (lf 1468220762757857351) (lf 1098959680724385812) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16712114361) (lf 1107996566927294538) (lf 16712114361) (lf 16712114361)) (lf 918826693899681832)) (node (node (lf 24741897609229) (lf 9076464693983683182604) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965201) (lf 9224470999834437779482) (lf 7583965201) (lf 7583965201)) (lf 3424537) (lf 900822190994817082))) (node (node (node (lf 95118293082253) (lf 9371720687753653223440) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424633258023) (lf 747675606824828942) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369885) (lf 8707809049979369701414) (lf 8389369885) (lf 8389369885)) (lf 3285391)) (node (node (lf 14429905049) (lf 738671705165406228) (lf 14429905049) (lf 14429905049)) (node (lf 4228341791) (lf 747678905359712276) (lf 4228341791) (lf 4228341791)) (node (lf 13577380161132323242064) (lf 129749754937394) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 981891931351760920)) (node (node (lf 160531650773029) (lf 738665108498317320) (lf 160531650773029) (lf 160531650773029)) (node (lf 181424653697099) (lf 7748380193164053757978) (lf 181424653697099) (lf 181424653697099)) (lf 2072701) (lf 900814494413422636)) (node (node (lf 1062952877763625100) (lf 7305658327697637818380) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327672045637) (lf 1125990074983727140) (lf 64327672045637) (lf 64327672045637)) (lf 3211559) (lf 1080973872671359048))) (node (node (node (lf 1216014783430656015) (lf 6641539521041959993372) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8120639513) (lf 1098956382188945422) (lf 8120639513) (lf 8120639513)) (node (lf 12987084339227268874272) (lf 891820483057057834) (lf 12987084339227268874272) (lf 12987084339227268874272)) (lf 3441021)) (node (node (lf 50031738724379) (lf 882795691481792545) (lf 50031738724379) (lf 50031738724379)) (node (lf 516129) (lf 891794094777843732) (lf 516129) (lf 516129)) (node (lf 68727597867061) (lf 8707809066472044118084) (lf 68727597867061) (lf 68727597867061)) (lf 1080953531236483100)) (node (node (lf 95668787273890) (lf 7748515291257270468616) (lf 95668787273890) (lf 95668787273890)) (node (lf 59928551661581) (lf 909811792090644506) (lf 59928551661581) (lf 59928551661581)) (lf 115457138711704186634747966) (lf 900815593925050414)) (node (node (lf 104465350049934) (lf 1107962482066341900) (lf 104465350049934) (lf 104465350049934)) (node (lf 1540295949653041234) (lf 8707755005684329529380) (lf 1540295949653041234) (lf 1540295949653041234)) (lf 3359035) (lf 1117005968225271886))))) (node (node (node (node (node (lf 1597573) (lf 981901277938794580) (lf 1597573) (lf 1597573)) (node (lf 3288703017) (lf 882782500161093644) (lf 3288703017) (lf 3288703017)) (node (lf 14430134471) (lf 7748542328248197529636) (lf 14430134471) (lf 14430134471)) (lf 3375425)) (node (node (lf 95668115996815) (lf 9298077833243826683932) (lf 95668115996815) (lf 95668115996815)) (node (lf 12416622761) (lf 1062927584633176078) (lf 12416622761) (lf 12416622761)) (node (lf 1990819) (lf 1126007667169984554) (lf 1990819) (lf 1990819)) (lf 3408255)) (node (node (lf 120407194837147) (lf 1125990074983677985) (lf 120407194837147) (lf 120407194837147)) (node (lf 1056817) (lf 1107966880112853012) (lf 1056817) (lf 1056817)) (node (lf 139104933028021) (lf 9003074065242245660740) (lf 139104933028021) (lf 139104933028021)) (lf 774708756708950046)) (node (node (lf 26940786663433) (lf 9224263824355973709832) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886871693) (lf 1107970178647736346) (lf 130305886871693) (lf 130305886871693)) (lf 17114816703) (lf 963865988708352046))) (node (node (node (lf 40134926016521) (lf 1144034163059310682) (lf 40134926016521) (lf 40134926016521)) (node (lf 8855234388183685070992) (lf 1107962482066833420) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 51133398278219) (lf 945847186716180518) (lf 51133398278219) (lf 51133398278219)) (lf 3244363)) (node (node (lf 221205) (lf 6715425585324827770924) (lf 221205) (lf 221205)) (node (lf 104466222637210) (lf 7748542316153569624078) (lf 104466222637210) (lf 104466222637210)) (node (lf 16644636840) (lf 1126029657402867754) (lf 16644636840) (lf 16644636840)) (lf 900809545336029200)) (node (node (lf 86321998758028) (lf 945864782056669254) (lf 86321998758028) (lf 86321998758028)) (node (lf 178126521434181) (lf 8707773011286746021908) (lf 178126521434181) (lf 178126521434181)) (node (lf 136905775308983) (lf 9224317901636362715206) (lf 136905775308983) (lf 136905775308983)) (lf 981891931754414110)) (node (node (lf 12416524453) (lf 8707502790911056789516) (lf 12416524453) (lf 12416524453)) (node (lf 13893197967) (lf 8707809043382299934746) (lf 13893197967) (lf 13893197967)) (lf 3178765) (lf 1080962877555081268))) (node (node (node (lf 900812294652502148) (lf 5829873768000938803216) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 134702591025301) (lf 9224065669270903930894) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003407790235) (lf 882796793812254758) (lf 138003407790235) (lf 138003407790235)) (lf 3539291)) (node (node (lf 117108257235077) (lf 9372026973210245202010) (lf 117108257235077) (lf 117108257235077)) (node (lf 12685107357) (lf 693635713857699860) (lf 12685107357) (lf 12685107357)) (node (lf 139104127393965) (lf 1107994367903711282) (lf 139104127393965) (lf 139104127393965)) (lf 783715955561054232)) (node (node (lf 1302671) (lf 639585917232857096) (lf 1302671) (lf 1302671)) (node (lf 1646665) (lf 738675004102967322) (lf 1646665) (lf 1646665)) (node (lf 68727731871803) (lf 9224435001823744327762) (lf 68727731871803) (lf 68727731871803)) (lf 981877088682983464)) (node (node (lf 97318390243469) (lf 9224065668171392303116) (lf 97318390243469) (lf 97318390243469)) (node (lf 981902380739748034) (lf 7305658340891777351716) (lf 981902380739748034) (lf 981902380739748034)) (lf 3522845) (lf 981891933633462330))) (node (node (node (lf 774704907479523460) (lf 7895909108658213191704) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 135802505322663) (lf 8707610878401625505806) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761487) (lf 1062940778907402278) (lf 1761487) (lf 1761487)) (lf 3252619)) (node (node (lf 14362787998) (lf 1098959680723755028) (lf 14362787998) (lf 14362787998)) (node (lf 8523341871) (lf 9002758786880050085908) (lf 8523341871) (lf 8523341871)) (node (lf 16175177905) (lf 135247849963570) (lf 16175177905) (lf 16175177905)) (lf 774708756574732316)) (node (node (lf 6641602578041397330052) (lf 7748380183268449107976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 981897982156300482) (lf 882790193923702810) (lf 981897982156300482) (lf 981897982156300482)) (lf 114852675792886373586534460) (lf 954870334929666092)) (node (node (lf 61026049810471) (lf 891789696731267084) (lf 61026049810471) (lf 61026049810471)) (node (lf 117112149942421) (lf 1062939679261081636) (lf 117112149942421) (lf 117112149942421)) (lf 3195179) (lf 954875284275494988)))) (node (node (node (node (lf 11074084997) (lf 1117009266760155220) (lf 11074084997) (lf 11074084997)) (node (lf 7583703081) (lf 8707754992490189996044) (lf 7583703081) (lf 7583703081)) (node (lf 2023639) (lf 945846089083928612) (lf 2023639) (lf 2023639)) (lf 3547567)) (node (node (lf 1187857) (lf 7379454321087469649950) (lf 1187857) (lf 1187857)) (node (lf 16711622809) (lf 7305793436785970806798) (lf 16711622809) (lf 16711622809)) (node (lf 909383) (lf 108859033698346) (lf 909383) (lf 909383)) (lf 3539327)) (node (node (lf 981886983952629915) (lf 108856349114401) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564849) (lf 8707745989688981749780) (lf 1564849) (lf 1564849)) (node (lf 1135043461982863540) (lf 9076897070334237114436) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 810737553727979550)) (node (node (lf 97318121824421) (lf 9002956938666584981512) (lf 97318121824421) (lf 97318121824421)) (node (lf 129756131049612) (lf 882790196742488090) (lf 129756131049612) (lf 129756131049612)) (lf 1056889) (lf 1135002774548742190))) (node (node (node (lf 1188989886728962057) (lf 1135043458626453624) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1378133375436881971) (lf 666610813532012558) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 67626072629275) (lf 891803990382493734) (lf 67626072629275) (lf 67626072629275)) (lf 3391821)) (node (node (lf 679963) (lf 7600869300864496861228) (lf 679963) (lf 679963)) (node (lf 1548349) (lf 9002956941965119864846) (lf 1548349) (lf 1548349)) (node (lf 1941613) (lf 891820483057057842) (lf 1941613) (lf 1941613)) (lf 954852740864573456)) (node (node (lf 1302559) (lf 115456103563297) (lf 1302559) (lf 1302559)) (node (lf 918844288368394372) (lf 9002956945263654748180) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1117028513516011702) (lf 9076897071433748742214) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 1135014319085289502)) (node (node (lf 6789194545579406164104) (lf 666609713483513868) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465225) (lf 9224317877447106904090) (lf 5436465225) (lf 5436465225)) (lf 3211535) (lf 837769597188259894))) (node (node (node (lf 42333143965709) (lf 6641539514444890226704) (lf 42333143965709) (lf 42333143965709)) (node (lf 846777897163456660) (lf 7231862345302922264590) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8389369947) (lf 891803993067012134) (lf 8389369947) (lf 8389369947)) (lf 3440993)) (node (node (lf 810733705035423876) (lf 891789696731193356) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 16980091061) (lf 7231862348601457147924) (lf 16980091061) (lf 16980091061)) (node (lf 1135037413930401964) (lf 111058056986674) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 878304192119652376)) (node (node (lf 270361) (lf 7305577260705321746440) (lf 270361) (lf 270361)) (node (lf 12101460473106039095304) (lf 738675008666370074) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 140204713140411) (lf 9076897078030818508882) (lf 140204713140411) (lf 140204713140411)) (lf 1134999476013858856)) (node (node (lf 130304812884133) (lf 7748371178268217606156) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 9076545771971115532324) (lf 1744981) (lf 1744981)) (lf 3473695) (lf 1144016570873266234))) (node (node (node (lf 1171471) (lf 6641539518842936737816) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 78068681359374) (lf 1515577) (lf 1515577)) (node (lf 1695903) (lf 107756703334442) (lf 1695903) (lf 1695903)) (lf 3219847)) (node (node (lf 10268876937) (lf 909811795781828634) (lf 10268876937) (lf 10268876937)) (node (lf 12819325087) (lf 945837291111530516) (lf 12819325087) (lf 12819325087)) (node (lf 16443662547) (lf 8707755023276515573828) (lf 16443662547) (lf 16443662547)) (lf 900809546141335580)) (node (node (lf 810742502000967812) (lf 1107960283043020808) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1679437) (lf 1062934181702877210) (lf 1679437) (lf 1679437)) (lf 139104664527037) (lf 1080958479508570156)) (node (node (lf 91277957943850287122169870) (lf 1125976880844193804) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 117112082825364) (lf 1125990074983792676) (lf 117112082825364) (lf 117112082825364)) (lf 3457327) (lf 1144026466477916236)))) (node (node (node (node (lf 13221601413) (lf 1144030864524427348) (lf 13221601413) (lf 13221601413)) (node (lf 11879702673) (lf 9224263826554996965388) (lf 11879702673) (lf 11879702673)) (node (lf 8120901719) (lf 9076861023945032040484) (lf 8120901719) (lf 8120901719)) (lf 3293509)) (node (node (lf 82209907429036952849055752) (lf 6641611579735509680158) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 32439015923739) (lf 882783599672721422) (lf 32439015923739) (lf 32439015923739)) (node (lf 581671) (lf 111058056986666) (lf 581671) (lf 581671)) (lf 734173610343907344)) (node (node (lf 85837127663781805736280084) (lf 134148203560993) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 104466222612656) (lf 7453376399873705295892) (lf 104466222612656) (lf 104466222612656)) (node (lf 69827109511255) (lf 909835983762571334) (lf 69827109511255) (lf 69827109511255)) (lf 900809546275553310)) (node (node (lf 97318121824393) (lf 9076897037348888281096) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535523106831) (lf 8707755000186771390490) (lf 44535523106831) (lf 44535523106831)) (lf 3350935) (lf 900818892459933748))) (node (node (node (lf 92919001325701) (lf 5829855753602429288464) (lf 92919001325701) (lf 92919001325701)) (node (lf 29140480991253) (lf 9002677718788222386190) (lf 29140480991253) (lf 29140480991253)) (node (lf 16846119123) (lf 91266847490086) (lf 16846119123) (lf 16846119123)) (lf 3490133)) (node (node (lf 5704491029) (lf 8855247897879028072492) (lf 5704491029) (lf 5704491029)) (node (lf 8389107771) (lf 1098956382189502478) (lf 8389107771) (lf 8389107771)) (node (lf 68726792233005) (lf 107759522054194) (lf 68726792233005) (lf 68726792233005)) (lf 1144003925214478352)) (node (node (lf 1288063580436160526) (lf 135248588226670) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 47834058006599) (lf 9003074038853966594068) (lf 47834058006599) (lf 47834058006599)) (node (lf 113643749955258445950812216) (lf 9076743951245441122378) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 819747502097350696)) (node (node (lf 163831125229611) (lf 7748299120674179547148) (lf 163831125229611) (lf 163831125229611)) (node (lf 7583965261) (lf 1107970178648227866) (lf 7583965261) (lf 7583965261)) (lf 3490065) (lf 1116992774085738550))) (node (node (node (lf 1207006484530069517) (lf 6641602564839673528336) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1098981675319459988) (lf 8707601871202370748430) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6241820701) (lf 7748542329347709157414) (lf 6241820701) (lf 6241820701)) (lf 3539297)) (node (node (lf 954862087519248516) (lf 78073983025166) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9298010295745849426076) (lf 738671710131486740) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 62129856700463) (lf 115456103563314) (lf 62129856700463) (lf 62129856700463)) (lf 927848735823216664)) (node (node (lf 1351717) (lf 9076464691784659927048) (lf 1351717) (lf 1351717)) (node (lf 110514207752328) (lf 747682203894595610) (lf 110514207752328) (lf 110514207752328)) (node (lf 9372081034555501134010) (lf 1108019656671527022) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 878300894926897196)) (node (node (lf 1062952877965025444) (lf 747674506776330252) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 46734814781461) (lf 90167335796772) (lf 46734814781461) (lf 46734814781461)) (lf 3227941) (lf 954873083104755784))) (node (node (node (lf 43433863667727) (lf 7895918115857467949080) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825639465) (lf 945833992576647182) (lf 3825639465) (lf 3825639465)) (node (lf 761937) (lf 129749620244522) (lf 761937) (lf 761937)) (lf 3375485)) (node (node (lf 2080612379) (lf 84671053283354) (lf 2080612379) (lf 2080612379)) (node (lf 17114325175) (lf 1107966880112787476) (lf 17114325175) (lf 17114325175)) (node (lf 1126035163149394130) (lf 9224263857341322543172) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 954852741669879836)) (node (node (lf 1324087980348211239) (lf 945830694041829384) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 59928551710733) (lf 1125984577425588250) (lf 59928551710733) (lf 59928551710733)) (lf 139105000063164) (lf 810743601377476654)) (node (node (lf 104465417232550) (lf 945832893065084940) (lf 104465417232550) (lf 104465417232550)) (node (lf 1761367) (lf 9076680879959936892964) (lf 1761367) (lf 1761367)) (lf 3309875) (lf 981897979403911246)))) (node (node (node (node (lf 7231862348606289805445) (lf 1144031964036055126) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16174686381) (lf 9002956940865608237068) (lf 16174686381) (lf 16174686381)) (node (lf 8120901705) (lf 9224471005331995918372) (lf 8120901705) (lf 8120901705)) (lf 3293511)) (node (node (lf 79724123619464) (lf 7896017198347805163550) (lf 79724123619464) (lf 79724123619464)) (node (lf 94905178124558541550665754) (lf 891790798927478798) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711753897) (lf 1098993765584617514) (lf 16711753897) (lf 16711753897)) (lf 783715955024183312)) (node (node (lf 103914386186389) (lf 8657944626) (lf 103914386186389) (lf 103914386186389)) (node (lf 1728707) (lf 9002902902068126203924) (lf 1728707) (lf 1728707)) (node (lf 8523800631) (lf 8707809067571555745862) (lf 8523800631) (lf 8523800631)) (lf 954852741804097566)) (node (node (lf 11342766217) (lf 639588115719241740) (lf 11342766217) (lf 11342766217)) (node (lf 61028197523471) (lf 7748542322750639390746) (lf 61028197523471) (lf 61028197523471)) (lf 3547567) (lf 954862087988478004))) (node (node (node (lf 110512261243017) (lf 6641512492847125954576) (lf 110512261243017) (lf 110512261243017)) (node (lf 64324987297813) (lf 7305604285601620901902) (lf 64324987297813) (lf 64324987297813)) (node (lf 16846119067) (lf 7305793449980110340134) (lf 16846119067) (lf 16846119067)) (lf 3359067)) (node (node (lf 46732801155093) (lf 7600977387255553949740) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107757) (lf 693635709294297108) (lf 8389107757) (lf 8389107757)) (node (lf 139104127639757) (lf 945864778902454322) (lf 139104127639757) (lf 139104127639757)) (lf 878288798956634136)) (node (node (lf 105014032031887) (lf 7748263089678137262088) (lf 105014032031887) (lf 105014032031887)) (node (lf 963883583378350274) (lf 1107966880113344532) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 136905708437688) (lf 9224480033421971603530) (lf 136905708437688) (lf 136905708437688)) (lf 927833893154439208)) (node (node (lf 59926403964965) (lf 693631311247785996) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 9224480007033692536858) (lf 1728595) (lf 1728595)) (lf 3473689) (lf 918836589504331834))) (node (node (node (lf 112710479126669) (lf 9371729694952907980816) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639143) (lf 7231871352502177021966) (lf 12416639143) (lf 12416639143)) (node (lf 1794263) (lf 945847188595556390) (lf 1794263) (lf 1794263)) (lf 3375473)) (node (node (lf 14429905055) (lf 81366679298068) (lf 14429905055) (lf 14429905055)) (node (lf 8523341883) (lf 7231871355800711905300) (lf 8523341883) (lf 8523341883)) (node (lf 13577380161132323242032) (lf 1099008059235991602) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 1080953530968047640)) (node (node (lf 160532187643941) (lf 747672307753074696) (lf 160532187643941) (lf 160532187643941)) (node (lf 181425459003467) (lf 747682207921127450) (lf 181425459003467) (lf 181425459003467)) (lf 68727732084845) (lf 918828892922937388)) (node (node (lf 1433647) (lf 7748380185467472363532) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 882795691481907236) (lf 64327135043605) (lf 64327135043605)) (lf 3408169) (lf 1135017068199903304))) (node (node (node (lf 96217938927759) (lf 6641602571436743295004) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639157) (lf 1125977980355821582) (lf 12416639157) (lf 12416639157)) (node (lf 1990891) (lf 945863679390810154) (lf 1990891) (lf 1990891)) (lf 3473789)) (node (node (lf 3959676955) (lf 891802890870751265) (lf 3959676955) (lf 3959676955)) (node (lf 499761) (lf 909808493555761172) (lf 499761) (lf 499761)) (node (lf 66528305913909) (lf 945863681269973060) (lf 66528305913909) (lf 66528305913909)) (lf 1135014318951071772)) (node (node (lf 100066833784994) (lf 7453376393276635529224) (lf 100066833784994) (lf 100066833784994)) (node (lf 100344827939109294114947140) (lf 945840589646479386) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 14093889002893577470014) (lf 918829992434565166)) (node (node (lf 1450033) (lf 1125976880844259340) (lf 1450033) (lf 1450033)) (node (lf 1540295949653041222) (lf 891802893555384356) (lf 1540295949653041222) (lf 1540295949653041222)) (lf 3391803) (lf 1135020366734786638))))) (node (node (node (node (node (lf 13020446852) (lf 981901280086278228) (lf 13020446852) (lf 13020446852)) (node (lf 3288702993) (lf 9076680866765797359628) (lf 3288702993) (lf 3288702993)) (node (lf 16577650899) (lf 909817292064899108) (lf 16577650899) (lf 16577650899)) (lf 3408193)) (node (node (lf 113260302041231) (lf 9298113862040845713436) (lf 113260302041231) (lf 113260302041231)) (node (lf 12416622745) (lf 78072707956750) (lf 12416622745) (lf 12416622745)) (node (lf 1597603) (lf 909835981346619434) (lf 1597603) (lf 1597603)) (lf 3441023)) (node (node (lf 120409073885339) (lf 91266847391777) (lf 120409073885339) (lf 120409073885339)) (node (lf 96718788214909369626001440) (lf 7305793440084505690132) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 136905641074869) (lf 9076861041537218084932) (lf 136905641074869) (lf 136905641074869)) (lf 878296495940796446)) (node (node (lf 31338833174537) (lf 7748542312855034740744) (lf 31338833174537) (lf 31338833174537)) (node (lf 130305886822541) (lf 1125984577425653786) (lf 130305886822541) (lf 130305886822541)) (lf 140204511772862) (lf 981880387217866798))) (node (node (node (lf 40134926082057) (lf 1135039058432458864) (lf 40134926082057) (lf 40134926082057)) (node (lf 32439284441139) (lf 9076897039547911536652) (lf 32439284441139) (lf 32439284441139)) (node (lf 67626072694859) (lf 91266847424550) (lf 67626072694859) (lf 67626072694859)) (lf 3260747)) (node (node (lf 417813) (lf 6862999537914772619308) (lf 417813) (lf 417813)) (node (lf 137451705696443) (lf 8707773007988211138574) (lf 137451705696443) (lf 137451705696443)) (node (lf 16846266603) (lf 135247849963562) (lf 16846266603) (lf 16846266603)) (lf 918823943845543952)) (node (node (lf 103364630364308) (lf 108859033698337) (lf 103364630364308) (lf 103364630364308)) (node (lf 178126521466949) (lf 909808495971876884) (lf 178126521466949) (lf 178126521466949)) (node (lf 140204310192311) (lf 1098987168515080262) (lf 140204310192311) (lf 140204310192311)) (lf 1080953531370700830)) (node (node (lf 11342749833) (lf 639588120282644492) (lf 11342749833) (lf 11342749833)) (node (lf 13893165199) (lf 945840591525789722) (lf 13893165199) (lf 13893165199)) (lf 3244301) (lf 1116991674574110772))) (node (node (node (lf 900812294652559497) (lf 6198817656675055681552) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 103915996881045) (lf 6125057700878335901710) (lf 103915996881045) (lf 103915996881045)) (node (lf 1126020317460381850) (lf 9002893904764476096550) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3318163)) (node (node (lf 117110136316053) (lf 74769609531400) (lf 117110136316053) (lf 117110136316053)) (node (lf 16980091067) (lf 9224065672569438814228) (lf 16980091067) (lf 16980091067)) (node (lf 1135039063399416012) (lf 1126008766681628722) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 878297595049787416)) (node (node (lf 1564831) (lf 7748272096877392019464) (lf 1564831) (lf 1564831)) (node (lf 48933166964805) (lf 738675004639838234) (lf 48933166964805) (lf 48933166964805)) (node (lf 69827243499579) (lf 1098993765584846930) (lf 69827243499579) (lf 69827243499579)) (lf 981891932425502760)) (node (node (lf 130304007577765) (lf 6125057699778824273932) (lf 130304007577765) (lf 130304007577765)) (node (lf 1089988771796639938) (lf 7453232293481722200100) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 3359007) (lf 1080966176089964602))) (node (node (node (lf 918820095555379332) (lf 6198817661073102192664) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16577454263) (lf 747675610851360782) (lf 16577454263) (lf 16577454263)) (node (lf 2089175) (lf 1098969576329035814) (lf 2089175) (lf 2089175)) (lf 3424633)) (node (node (lf 1253401) (lf 738675003700289562) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 81367216242708) (lf 8523341855) (lf 8523341855)) (node (lf 16175169712) (lf 137447141654578) (lf 16175169712) (lf 16175169712)) (lf 783715955829489692)) (node (node (lf 810742502202319010) (lf 74770146476040) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1053955576194228418) (lf 891797393312661530) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 139105067245805) (lf 963864889196724268)) (node (node (lf 34637770743823) (lf 945832893065019404) (lf 34637770743823) (lf 34637770743823)) (node (lf 134704470319253) (lf 90167335862308) (lf 134704470319253) (lf 134704470319253)) (lf 3244331) (lf 981896882039767116)))) (node (node (node (node (lf 13221568645) (lf 1117009268907638868) (lf 13221568645) (lf 13221568645)) (node (lf 7583703057) (lf 891789699415851020) (lf 7583703057) (lf 7583703057)) (node (lf 16577650887) (lf 9002956954059747770404) (lf 16577650887) (lf 16577650887)) (lf 3178821)) (node (node (lf 9346855575561) (lf 7600815249972386922526) (lf 9346855575561) (lf 9346855575561)) (node (lf 9150418326558640242840) (lf 7453367389375915655182) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 909351) (lf 1107994367903711274) (lf 909351) (lf 909351)) (lf 734170311808974864)) (node (node (lf 119859250954395) (lf 115454224187425) (lf 119859250954395) (lf 119859250954395)) (node (lf 1548473) (lf 882786898207604756) (lf 1548473) (lf 1548473)) (node (lf 1117027414004367540) (lf 9224471022924181962820) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 819744752982736926)) (node (node (lf 101716168335525) (lf 9076743914961557405704) (lf 101716168335525) (lf 101716168335525)) (node (lf 1062962225558880396) (lf 9224254827052323602458) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1056881) (lf 1144009973803499566))) (node (node (node (lf 84122371432581) (lf 1144050655733727352) (lf 84122371432581) (lf 84122371432581)) (node (lf 1482805) (lf 7305577264003856629774) (lf 1482805) (lf 1482805)) (node (lf 12765696388745191374874) (lf 909818389160411174) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3457357)) (node (node (lf 679987) (lf 7822230229749414133804) (lf 679987) (lf 679987)) (node (lf 4094124085) (lf 9076743918260092289038) (lf 4094124085) (lf 4094124085)) (node (lf 68727060930637) (lf 909834881834975282) (lf 68727060930637) (lf 68727060930637)) (lf 981891930814890000)) (node (node (lf 1288047087694594062) (lf 115457378861138) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 954873085387358340) (lf 9076743921558627172372) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1144050661371592886) (lf 9224480031222948347974) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 1144003926154002462)) (node (node (lf 32438747504683) (lf 666609714020384780) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583965263) (lf 1062934181837635610) (lf 7583965263) (lf 7583965263)) (lf 3293455) (lf 927841589735833654))) (node (node (node (lf 42334217707533) (lf 6862900443329807499280) (lf 42334217707533) (lf 42334217707533)) (node (lf 1098981675520925860) (lf 7305649321597894688782) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6241869853) (lf 9002902911963730853926) (lf 6241869853) (lf 6241869853)) (lf 3473761)) (node (node (lf 954848893111279748) (lf 891789700690919436) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12684992669) (lf 7305649324896429572116) (lf 12684992669) (lf 12684992669)) (node (lf 7584210991) (lf 1107996566926999602) (lf 7584210991) (lf 7584210991)) (lf 900809545872900120)) (node (node (lf 270353) (lf 7453151213295266594824) (lf 270353) (lf 270353)) (node (lf 13490512069) (lf 9076536759274302636058) (lf 13490512069) (lf 13490512069)) (node (lf 139105067163867) (lf 9224471030620763357266) (lf 139105067163867) (lf 139105067163867)) (lf 1144006675268616232)) (node (node (lf 130303739076749) (lf 8707601870102859120652) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972369477) (lf 90163309264932) (lf 48933972369477) (lf 48933972369477)) (lf 3490079) (lf 918844286085726280))) (node (node (node (lf 25840603766799) (lf 6862900447727854010392) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655861) (lf 882783596853936142) (lf 3825655861) (lf 3825655861)) (node (lf 2089119) (lf 108856349179946) (lf 2089119) (lf 2089119)) (lf 3277179)) (node (node (lf 12416393353) (lf 945840589646340122) (lf 12416393353) (lf 12416393353)) (node (lf 17114325179) (lf 1062930883167993876) (lf 17114325179) (lf 17114325179)) (node (lf 16846348531) (lf 891820485741428804) (lf 16846348531) (lf 16846348531)) (lf 918823944650850332)) (node (node (lf 1368103) (lf 882780298319118344) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 84669777657882) (lf 44535388921925) (lf 44535388921925)) (lf 139105000128748) (lf 1116987276527599660)) (node (node (lf 97318524477583) (lf 882782497342373900) (lf 97318524477583) (lf 97318524477583)) (node (lf 134154714497172) (lf 7305793448880598712356) (lf 134154714497172) (lf 134154714497172)) (lf 3162419) (lf 954876381639639118)))) (node (node (node (node (lf 11074183301) (lf 1080981569252753494) (lf 11074183301) (lf 11074183301)) (node (lf 16174686383) (lf 7748542315054057996300) (lf 16174686383) (lf 16174686383)) (node (lf 5973401625) (lf 1098968476817408036) (lf 5973401625) (lf 5973401625)) (lf 3342661)) (node (node (lf 79724190736521) (lf 6862999530218191224862) (lf 79724190736521) (lf 79724190736521)) (node (lf 67623924949035) (lf 7453376396575170412558) (lf 67623924949035) (lf 67623924949035)) (node (lf 16712081609) (lf 1126010965704917034) (lf 16712081609) (lf 16712081609)) (lf 878288798419763216)) (node (node (lf 85837127663781805736280076) (lf 108856349179937) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 7748524305053594992660) (lf 1614019) (lf 1614019)) (node (lf 69827109511223) (lf 9002920943954426413126) (lf 69827109511223) (lf 69827109511223)) (lf 918823944785068062)) (node (node (lf 11879653543) (lf 9224479997138087886856) (lf 11879653543) (lf 11879653543)) (node (lf 61028197556295) (lf 891797395997245466) (lf 61028197556295) (lf 61028197556295)) (lf 3449251) (lf 918833290969448500))) (node (node (node (lf 92919001391241) (lf 6198790635077291409424) (lf 92919001391241) (lf 92919001391241)) (node (lf 64324987412517) (lf 9076464695083194810382) (lf 64324987412517) (lf 64324987412517)) (node (lf 14698569883) (lf 1098969576328544294) (lf 14698569883) (lf 14698569883)) (lf 3539285)) (node (node (lf 5704687637) (lf 9150395803058917769260) (lf 5704687637) (lf 5704687637)) (node (lf 4094074925) (lf 1107963581578461198) (lf 4094074925) (lf 4094074925)) (node (lf 1639371844329504812) (lf 1107993268392067122) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 734172511369134104)) (node (node (lf 10671579279) (lf 5460866824533992112136) (lf 10671579279) (lf 10671579279)) (node (lf 5302198343) (lf 9076861015148939018260) (lf 5302198343) (lf 5302198343)) (node (lf 16712130805) (lf 9224317903835385970762) (lf 16712130805) (lf 16712130805)) (lf 837761900606865448)) (node (node (lf 1417261) (lf 8707529812508821061644) (lf 1417261) (lf 1417261)) (node (lf 7583965257) (lf 1125984577426145306) (lf 7583965257) (lf 7583965257)) (lf 3522833) (lf 1135007172595253302))) (node (node (node (lf 1207006484530167821) (lf 6862963493724590800912) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1499191) (lf 738668411596603406) (lf 1499191) (lf 1499191)) (node (lf 8389369933) (lf 909818391576526886) (lf 8389369933) (lf 8389369933)) (lf 3178861)) (node (node (lf 12282224793) (lf 78072707817486) (lf 12282224793) (lf 12282224793)) (node (lf 1564735) (lf 9002749779680795328532) (lf 1564735) (lf 1564735)) (node (lf 8523735087) (lf 1108000964973576242) (lf 8523735087) (lf 8523735087)) (lf 954852741401444376)) (node (node (lf 29140078370853) (lf 7748326140072920563720) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 7305658335394219212826) (lf 1663051) (lf 1663051)) (node (lf 9298289549712696230074) (lf 1126035154961088622) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 819749701120606252)) (node (node (lf 1062946280693858444) (lf 747674507313201164) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 64327135158293) (lf 1098968476816850980) (lf 64327135158293) (lf 64327135158293)) (lf 3309861) (lf 963880282359513160))) (node (node (node (lf 1215997190170869775) (lf 6641602569237720039448) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 8120639541) (lf 1062927584633110542) (lf 8120639541) (lf 8120639541)) (node (lf 761889) (lf 7382384682) (lf 761889) (lf 761889)) (lf 3391869)) (node (node (lf 32437673631771) (lf 90162772344865) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819226783) (lf 1125981278890704916) (lf 12819226783) (lf 12819226783)) (node (lf 2007157) (lf 7748542345840383574084) (lf 2007157) (lf 2007157)) (lf 954870333855924252)) (node (node (lf 100617059377319) (lf 74774173073416) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388872717) (lf 882790193923768346) (lf 44535388872717) (lf 44535388872717)) (lf 139104597409980) (lf 819750800632234030)) (node (node (lf 96768768655502) (lf 1062926485121548300) (lf 96768768655502) (lf 96768768655502)) (node (lf 65426915254355) (lf 7453376408669798318116) (lf 65426915254355) (lf 65426915254355)) (lf 3391797) (lf 981897981551394894)))) (node (node (node (node (lf 1122313) (lf 1080983770423492698) (lf 1122313) (lf 1122313)) (node (lf 11879653521) (lf 9076743917160580661260) (lf 11879653521) (lf 11879653521)) (node (lf 5973286937) (lf 91262820892710) (lf 5973286937) (lf 5973286937)) (lf 3457353)) (node (node (lf 96766755192972) (lf 8043591150937750011934) (lf 96766755192972) (lf 96766755192972)) (node (lf 94905178124558541550600218) (lf 9002902898769591320590) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16644964552) (lf 1108000964973576234) (lf 16644964552) (lf 16644964552)) (lf 810737552788455440)) (node (node (lf 103914386186381) (lf 945863679390810145) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 9076689878363098628116) (lf 1613893) (lf 1613893)) (node (lf 69826975031351) (lf 945864780781600838) (lf 69826975031351) (lf 69826975031351)) (lf 954870333990141982)) (node (node (lf 97318121808009) (lf 639588116256112652) (lf 97318121808009) (lf 97318121808009)) (node (lf 12322785372643846045710) (lf 909811794506760218) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 3383707) (lf 954870335466537012))) (node (node (node (lf 756688309946753156) (lf 6862873421732043227152) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 93091568025198314593222676) (lf 7453178238191565750286) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 138003407855819) (lf 7453367402570055188518) (lf 138003407855819) (lf 138003407855819)) (lf 3391835)) (node (node (lf 46732801187861) (lf 8043618184630142189620) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107741) (lf 693635709831168020) (lf 8389107741) (lf 8389107741)) (node (lf 139104396091597) (lf 1062958370958917682) (lf 139104396091597) (lf 139104396091597)) (lf 756694357796782104)) (node (node (lf 10671579279) (lf 8707493781512778776584) (lf 10671579279) (lf 10671579279)) (node (lf 113263121064130) (lf 1125981278891261972) (lf 113263121064130) (lf 113263121064130)) (node (lf 2056315) (lf 1062964968163213394) (lf 2056315) (lf 2056315)) (lf 954855490918711336)) (node (node (lf 59926403964941) (lf 693631311784656908) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033618231379) (lf 747687700915863588) (lf 50033618231379) (lf 50033618231379)) (lf 3375389) (lf 927843788759089210))) (node (node (node (lf 112711552868493) (lf 5829873772398985314328) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802102669479) (lf 7305658328797149446158) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794255) (lf 9002956955159259398182) (lf 1794255) (lf 1794255)) (lf 3457393)) (node (node (lf 12215107736) (lf 882786895388745748) (lf 12215107736) (lf 12215107736)) (node (lf 4228309039) (lf 7305658332095684329492) (lf 4228309039) (lf 4228309039)) (node (lf 111225898279995991998988336) (lf 1108015258624950322) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 1135014318682636312)) (node (node (lf 160532187676709) (lf 747672308289945608) (lf 160532187676709) (lf 160532187676709)) (node (lf 181425459019851) (lf 9076545766473557393434) (lf 181425459019851) (lf 181425459019851)) (lf 114852675792889672658419804) (lf 927836092177694764)) (node (node (lf 26941189349415) (lf 8707610877302113878028) (lf 26941189349415) (lf 26941189349415)) (node (lf 102762974726248130400632852) (lf 891802890870865956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3424553) (lf 1144024267454660680))) (node (node (node (lf 113810124972175) (lf 6862999529118679597084) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639145) (lf 891790796242960398) (lf 12416639145) (lf 12416639145)) (node (lf 1925315) (lf 107759522054186) (lf 1925315) (lf 1925315)) (lf 3506557)) (node (node (lf 50031738740763) (lf 945846087204503585) (lf 50031738740763) (lf 50031738740763)) (node (lf 499745) (lf 945837291111596052) (lf 499745) (lf 499745)) (node (lf 68727329169461) (lf 9002956971651933814852) (lf 68727329169461) (lf 68727329169461)) (lf 1144003926019784732)) (node (node (lf 100067236438178) (lf 7748524298456525225992) (lf 100067236438178) (lf 100067236438178)) (node (lf 100344827939109294114897932) (lf 1062934181702942746) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 14093889002893577404478) (lf 927837191689322542)) (node (node (lf 3288719405) (lf 7305793435686459179020) (lf 3288719405) (lf 3288719405)) (node (lf 14430134471) (lf 9002902910864219226148) (lf 14430134471) (lf 14430134471)) (lf 3506491) (lf 1135020368882270286))))) (node (node (node (node (node (lf 9463472261) (lf 1080980469741125716) (lf 9463472261) (lf 9463472261)) (node (lf 7583703085) (lf 7453376395475658784780) (lf 7583703085) (lf 7583703085)) (node (lf 16577650887) (lf 9076707901557701165092) (lf 16577650887) (lf 16577650887)) (lf 3440961)) (node (node (lf 113261375783055) (lf 6420223629252828135454) (lf 113261375783055) (lf 113261375783055)) (node (lf 16711622837) (lf 1098956382189010958) (lf 16711622837) (lf 16711622837)) (node (lf 133056612024482) (lf 945864778902454314) (lf 133056612024482) (lf 133056612024482)) (lf 3473791)) (node (node (lf 102265185861787) (lf 3355787297) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564861) (lf 7453367392674450538516) (lf 1564861) (lf 1564861)) (node (lf 139104664330421) (lf 1107993268392411204) (lf 139104664330421) (lf 139104664330421)) (lf 783715955963707422)) (node (node (lf 89462576903014139050622984) (lf 8707809033486695284744) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 129756131049668) (lf 7305793443383040573466) (lf 129756131049668) (lf 129756131049668)) (lf 1056895) (lf 1080959579020197934))) (node (node (node (lf 1188989885655154697) (lf 1144046257687216240) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 3691421747) (lf 6124985643284297842702) (lf 3691421747) (lf 3691421747)) (node (lf 50033349713947) (lf 1107976775717437478) (lf 50033349713947) (lf 50033349713947)) (lf 3293515)) (node (node (lf 679957) (lf 7379508371979579588652) (lf 679957) (lf 679957)) (node (lf 137451571470490) (lf 909805197436993550) (lf 137451571470490) (lf 137451571470490)) (node (lf 15906726091) (lf 137447141654570) (lf 15906726091) (lf 15906726091)) (lf 927831143100301328)) (node (node (lf 103364630364300) (lf 108860309094470) (lf 103364630364300) (lf 103364630364300)) (node (lf 117111747322053) (lf 8707809040083765051412) (lf 117111747322053) (lf 117111747322053)) (node (lf 1144050661371822294) (lf 1107994367904038982) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 1116982328389730334)) (node (node (lf 11879653513) (lf 9076437672385918910476) (lf 11879653513) (lf 11879653513)) (node (lf 113813011087502) (lf 9002956948562189631514) (lf 113813011087502) (lf 113813011087502)) (lf 3293453) (lf 1135006073083625524))) (node (node (node (lf 1155085) (lf 6346391609265000529936) (lf 1155085) (lf 1155085)) (node (lf 134702859460773) (lf 738668407033200654) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241869909) (lf 7453376409769309945894) (lf 6241869909) (lf 6241869909)) (lf 3375457)) (node (node (lf 117108525670533) (lf 738667307118895116) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685058221) (lf 6125057704176870785044) (lf 12685058221) (lf 12685058221)) (node (lf 1135039063399415980) (lf 945866977925742642) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 810737553325326360)) (node (node (lf 270367) (lf 639585921259388936) (lf 270367) (lf 270367)) (node (lf 40136939708425) (lf 7305649328194964455450) (lf 40136939708425) (lf 40136939708425)) (node (lf 1702428837122097210) (lf 1108000964973805650) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 1080956280485314600)) (node (node (lf 130304007577741) (lf 738667308058443788) (lf 130304007577741) (lf 130304007577741)) (node (lf 1089990970819895490) (lf 7748380198661611896868) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 3408159) (lf 1116994973108994106))) (node (node (node (lf 918828891648401540) (lf 6346391613663047041048) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16577388711) (lf 9002758783581515202574) (lf 16577388711) (lf 16577388711)) (node (lf 1761439) (lf 1107976775717994534) (lf 1761439) (lf 1761439)) (lf 3449251)) (node (node (lf 10330573028833030774804) (lf 891797393312587802) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819325111) (lf 882786895388819476) (lf 12819325111) (lf 12819325111)) (node (lf 16577896691) (lf 1126035154961088562) (lf 16577896691) (lf 16577896691)) (lf 878297595318222876)) (node (node (lf 774711505958748292) (lf 945830694041763848) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1053962173263995074) (lf 909811792090578970) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 139105067245757) (lf 981879287706239020)) (node (node (lf 61026049810447) (lf 76973196263436) (lf 61026049810447) (lf 61026049810447)) (node (lf 134704470204565) (lf 1098968476816916516) (lf 134704470204565) (lf 134704470204565)) (lf 3309867) (lf 1080976071694614604)))) (node (node (node (node (lf 10000375941) (lf 1135023665269669972) (lf 10000375941) (lf 10000375941)) (node (lf 11879702701) (lf 9002902897670079692812) (lf 11879702701) (lf 11879702701)) (node (lf 5973401685) (lf 9076743930354720194596) (lf 5973401685) (lf 5973401685)) (lf 3195205)) (node (node (lf 82209907429036952849072140) (lf 7895963155152276619294) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1531963) (lf 7748515294555805351950) (lf 1531963) (lf 1531963)) (node (lf 974919) (lf 1126008766681628714) (lf 974919) (lf 974919)) (lf 878285499884830736)) (node (node (lf 119859250970779) (lf 115457378631722) (lf 119859250970779) (lf 119859250970779)) (node (lf 1548465) (lf 9002893894868871446548) (lf 1548465) (lf 1548465)) (node (lf 1135041812513849524) (lf 9224480030123436720196) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 837759151492251678)) (node (node (lf 92919941079177) (lf 9224317867551502254088) (lf 92919941079177) (lf 92919941079177)) (node (lf 129756131000460) (lf 7453376403172240179226) (lf 129756131000460) (lf 129756131000460)) (lf 3187075) (lf 819754099167117364))) (node (node (node (lf 92918464454789) (lf 1144052854756982908) (lf 92918464454789) (lf 92918464454789)) (node (lf 31339638579237) (lf 7748299121773691174926) (lf 31339638579237) (lf 31339638579237)) (node (lf 12765696388745191309338) (lf 945847186716246054) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3457359)) (node (node (lf 1220629) (lf 7896017206044386557996) (lf 1220629) (lf 1220629)) (node (lf 4094124077) (lf 9224317870850037137422) (lf 4094124077) (lf 4094124077)) (node (lf 68727060930605) (lf 945863679390810162) (lf 68727060930605) (lf 68727060930605)) (lf 1080953530431176720)) (node (node (lf 1288063580436160538) (lf 1098993765584617505) (lf 1288063580436160538) (lf 1288063580436160538)) (node (lf 954875284410613892) (lf 9224317874148572020756) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1144050111280234678) (lf 8707809069770579001418) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 783718705078321192)) (node (node (lf 163830319906859) (lf 7231790286609372577804) (lf 163830319906859) (lf 163830319906859)) (node (lf 5436465169) (lf 9224434971037418749978) (lf 5436465169) (lf 5436465169)) (lf 3440913) (lf 963870386754863158))) (node (node (node (lf 42334217805837) (lf 7822131135164449013776) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098981675520925844) (lf 7453223274187839537166) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 6241820749) (lf 9076689888258703278118) (lf 6241820749) (lf 6241820749)) (lf 3490145)) (node (node (lf 954862087519273109) (lf 738668412871671822) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16980091053) (lf 7748371182666264117268) (lf 16980091053) (lf 16980091053)) (node (lf 69826572574799) (lf 1126010965704917042) (lf 69826572574799) (lf 69826572574799)) (lf 918841536568459288)) (node (node (lf 1351843) (lf 7748299118475156291592) (lf 1351843) (lf 1351843)) (node (lf 13490512009) (lf 9224110711864247484442) (lf 13490512009) (lf 13490512009)) (node (lf 139105067032763) (lf 9224480037820018114642) (lf 139105067032763) (lf 139105067032763)) (lf 783720904101576748)) (node (node (lf 130304812884109) (lf 738667312084975628) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132995625029) (lf 891802890870800420) (lf 51132995625029) (lf 51132995625029)) (lf 3522847) (lf 918844288233209928))) (node (node (node (lf 43432789811215) (lf 7379409281792660979736) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655849) (lf 891790796242894862) (lf 3825655849) (lf 3825655849)) (node (lf 1144034166482518174) (lf 111055640870954) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3309947)) (node (node (lf 101165338624136) (lf 945840592800858138) (lf 101165338624136) (lf 101165338624136)) (node (lf 12819292335) (lf 81371242774548) (lf 12819292335) (lf 12819292335)) (node (lf 16577880275) (lf 9002902928456405270596) (lf 16577880275) (lf 16577880275)) (lf 927831143905607708)) (node (node (lf 30239724216359) (lf 891787497708077064) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551710789) (lf 1098962979258712090) (lf 59928551710789) (lf 59928551710789)) (lf 1139548161054703804) (lf 1135001675037114412)) (node (node (lf 105015105872015) (lf 891789696731332620) (lf 105015105872015) (lf 105015105872015)) (node (lf 1098995421161226388) (lf 7748515306650433257508) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3227955) (lf 954876383787122766)))) (node (node (node (node (lf 13221666949) (lf 1117010366271782998) (lf 13221666949) (lf 13221666949)) (node (lf 11879686313) (lf 8707809035685718540300) (lf 11879686313) (lf 11879686313)) (node (lf 5973385289) (lf 1107975676206366756) (lf 5973385289) (lf 5973385289)) (lf 3162439)) (node (node (lf 97316510998665) (lf 7379508364282998194206) (lf 97316510998665) (lf 97316510998665)) (node (lf 67623924949019) (lf 7748524301755060109326) (lf 67623924949019) (lf 67623924949019)) (node (lf 16712081577) (lf 1062964968028782634) (lf 16712081577) (lf 16712081577)) (lf 756694357259911184)) (node (node (lf 85837127663781805736230924) (lf 108860308766770) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630403) (lf 8707754996888236507156) (lf 1630403) (lf 1630403)) (node (lf 8121147447) (lf 9076707920249398837318) (lf 8121147447) (lf 8121147447)) (lf 927831144039825438)) (node (node (lf 101716168335497) (lf 6051171644292049518604) (lf 101716168335497) (lf 101716168335497)) (node (lf 43435743043599) (lf 9076689881661633511450) (lf 43435743043599) (lf 43435743043599)) (lf 3482023) (lf 927840490224205876))) (node (node (node (lf 110511187435657) (lf 6346364587667236257808) (lf 110511187435657) (lf 110511187435657)) (node (lf 64324987412501) (lf 6125012664882062114830) (lf 64324987412501) (lf 64324987412501)) (node (lf 16846119115) (lf 1107976775717503014) (lf 16846119115) (lf 16846119115)) (lf 3359063)) (node (node (lf 29139004497941) (lf 9297969755648862617644) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107765) (lf 1125977980356378638) (lf 8389107765) (lf 8389107765)) (node (lf 1639378441399271468) (lf 1126007667169984562) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 878287699444989976)) (node (node (lf 12819095707) (lf 6124949611188743929864) (lf 12819095707) (lf 12819095707)) (node (lf 5839118407) (lf 9224434967738883866644) (lf 5839118407) (lf 5839118407)) (node (lf 16712130745) (lf 9076861044835752968266) (lf 16712130745) (lf 16712130745)) (lf 900812295390167080)) (node (node (lf 33538124898341) (lf 666609718046916620) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436416017) (lf 9076897047244492931098) (lf 5436416017) (lf 5436416017)) (lf 3408153) (lf 1144014371850010678))) (node (node (node (lf 112709673787525) (lf 9297933711458680799248) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339772796967) (lf 9002749776382260445198) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241755165) (lf 9224281855247157641254) (lf 6241755165) (lf 6241755165)) (lf 3244397)) (node (node (lf 14429708441) (lf 1098956383061966862) (lf 14429708441) (lf 14429708441)) (node (lf 4228341807) (lf 747678904822841364) (lf 4228341807) (lf 4228341807)) (node (lf 69826438094895) (lf 1126015363751493682) (lf 69826438094895) (lf 69826438094895)) (lf 954870333587488792)) (node (node (lf 1315079681447624741) (lf 6125057697579801018376) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 50033081294923) (lf 7453232287984164061210) (lf 50033081294923) (lf 50033081294923)) (lf 9372076526007534436538) (lf 837764099630121004)) (node (node (lf 1062952877965025420) (lf 7231871351402665394188) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 64327403610181) (lf 1107975676205809700) (lf 64327403610181) (lf 64327403610181)) (lf 3326245) (lf 981894683016511560))) (node (node (node (lf 1216014782356914191) (lf 7822194189957278826520) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 3825541145) (lf 78072707891214) (lf 3825541145) (lf 3825541145)) (node (lf 663585) (lf 135247849472042) (lf 663585) (lf 663585)) (lf 3416479)) (node (node (lf 50029859676187) (lf 90163309215777) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325151) (lf 882786895388885012) (lf 17114325151) (lf 17114325151)) (node (lf 68727597867093) (lf 9076707919149887209540) (lf 68727597867093) (lf 68727597867093)) (lf 963859940924637212)) (node (node (lf 819750800968704162) (lf 1107960283043086344) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 59929625468997) (lf 891797393312727066) (lf 59929625468997) (lf 59929625468997)) (lf 69827243729007) (lf 837765199141748782)) (node (node (lf 104465417232526) (lf 76973196328972) (lf 104465417232526) (lf 104465417232526)) (node (lf 65426781003847) (lf 7748524313849688014884) (lf 65426781003847) (lf 65426781003847)) (lf 3424565) (lf 1080977171206242382)))) (node (node (node (node (lf 22541666230281) (lf 1117012567442522202) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686377) (lf 9224317869750525509644) (lf 16174686377) (lf 16174686377)) (node (lf 8120901657) (lf 882796790993469478) (lf 8120901657) (lf 8120901657)) (lf 3162443)) (node (node (lf 96766755192968) (lf 6641602578033813061672) (lf 96766755192968) (lf 96766755192968)) (node (lf 138001394393243) (lf 9076689875064563744782) (lf 138001394393243) (lf 138001394393243)) (node (lf 16644964520) (lf 1126015363751493674) (lf 16644964520) (lf 16644964520)) (lf 819744752043212816)) (node (node (lf 103914386137229) (lf 1098986069003108385) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734412161093) (lf 9224263830953043476500) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986667575) (lf 9002956972751445442630) (lf 7986667575) (lf 7986667575)) (lf 963859941058854942)) (node (node (lf 11879653541) (lf 7305550241306580729868) (lf 11879653541) (lf 11879653541)) (node (lf 13893198023) (lf 9076707896060143026202) (lf 13893198023) (lf 13893198023)) (lf 3211529) (lf 963869287243235380))) (node (node (node (lf 900803498022609028) (lf 8043465042451602014224) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 101716973625493) (lf 693632415322816526) (lf 101716973625493) (lf 101716973625493)) (node (lf 120410684874907) (lf 7748515307749944885286) (lf 120410684874907) (lf 120410684874907)) (lf 3440987)) (node (node (lf 99516339658901) (lf 9298113888429124780108) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685107381) (lf 7305604288900155785236) (lf 12685107381) (lf 12685107381)) (node (lf 139104396091565) (lf 108859033698354) (lf 139104396091565) (lf 139104396091565)) (lf 774708756306296856)) (node (node (lf 12819095707) (lf 630578722004631560) (lf 12819095707) (lf 12819095707)) (node (lf 117661167575234) (lf 9076897043945958047764) (lf 117661167575234) (lf 117661167575234)) (node (lf 69827377979483) (lf 9003074072938827055186) (lf 69827377979483) (lf 69827377979483)) (lf 954870334661230632)) (node (node (lf 33538124849165) (lf 7305604284502109274124) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107603027) (lf 747687701452734500) (lf 6107603027) (lf 6107603027)) (lf 3391773) (lf 963872585778118714))) (node (node (node (lf 112710479093893) (lf 7379400274593406222360) (lf 112710479093893) (lf 112710479093893)) (node (lf 16577405111) (lf 7453232281387094294542) (lf 16577405111) (lf 16577405111)) (node (lf 2089179) (lf 9076743931454231822374) (lf 2089179) (lf 2089179)) (lf 3482023)) (node (node (lf 14362591384) (lf 891794094777704468) (lf 14362591384) (lf 14362591384)) (node (lf 4228309023) (lf 7748380189865518874644) (lf 4228309023) (lf 4228309023)) (node (lf 13577380161132323012656) (lf 1126029657402867762) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 734173611149213724)) (node (node (lf 99517413531813) (lf 7231871349203642138632) (lf 99517413531813) (lf 99517413531813)) (node (lf 120410416455883) (lf 9224119719063502241818) (lf 120410416455883) (lf 120410416455883)) (lf 114852675792889672658288700) (lf 927848737165393964)) (node (node (lf 34637770743847) (lf 747674511339733004) (lf 34637770743847) (lf 34637770743847)) (node (lf 102762974726248130400518164) (lf 909817289648783396) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3457321) (lf 927853686511222860))) (node (node (node (lf 113811198713999) (lf 8043591149838238384156) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639129) (lf 909805195020877838) (lf 12416639129) (lf 12416639129)) (node (lf 1925283) (lf 1098986069003108394) (lf 1925283) (lf 1925283)) (lf 3359103)) (node (node (lf 6107389979) (lf 1062939679260966945) (lf 6107389979) (lf 6107389979)) (node (lf 466977) (lf 1062930883168059412) (lf 466977) (lf 466977)) (node (lf 139104664576213) (lf 9076743947946906239044) (lf 139104664576213) (lf 139104664576213)) (lf 756694358199435294)) (node (node (lf 1384489) (lf 891787500392595464) (lf 1384489) (lf 1384489)) (node (lf 130305886871749) (lf 84669777723418) (lf 130305886871749) (lf 130305886871749)) (lf 14093889002893308969022) (lf 927848737299611694)) (node (node (lf 3288719401) (lf 7748515293456293724172) (lf 3288719401) (lf 3288719401)) (node (lf 1761491) (lf 9076689887159191650340) (lf 1761491) (lf 1761491)) (lf 3522875) (lf 1144027565989544014))))))
set_option maxRecDepth 524288 in
private def p24408 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39461a6833c9c9f06040ac4e4d83ce06ba725c00d065939162478e449c931224723c0ad186539162448c4a9c87173418245fd8b9a17f2720c0a7135938fe1a6833e9c7b02b44ea4e3b846a057271cc2691c6f09fc06f4e35815a32ca719c0a7160138c612a817f02f538be0c781629c5b0bbc1894e2b826a020a714c29f1c511876120818d1ba50d2e325861d069538a615083129c4f0b440944e25831605e2711c3731c4302340294e1f815a2f92564c0a7159138760568bdc9c370dbc1e983249c330c846e3c6110c2a356c2eb8dc69c2f169c2f34e15859e15d2709c17d02f6076c0bf8e0e9c230d0c1c8833c9c1f06bc706cd7702b1382e2ea85e71b8d38261b78d699ad20d62703c1bb06de381670083589c07184432684b69c03187c31485d11bcf164c6e3c1591b1b06bc6bfc17f03b605e2340c64f0d1119de0a78dc68cd7053c6d4466782320432331c37306b1197e08c800f01a5195e26e86538cba192a328c037013d19161f38dd88b8b051c2e2460b829235fa073c14b01cd0df6227837c8c030a0c6c645318b1614c208ac1490229044e0a48112822f052408b457b8b0e15ea2bec5870af915e62c385788a67162c2994093829a024a047c14d011d136e2c684da89b3163426c44e18b1a1382074c14b01d1157e2c4855e8ac716242b1455d8b1215722b0c5890ac113762c684dc8bff182c2ff45c38c16170a2e6c6510b9916a630085a88b4f19142d345a18c8a1682317c65f0c5d18b632f862c8bd7197c2f546398cce18e231ec6770c7918ae33b862a8bf719dc2fd463b8d0218ea326c6630cad169633185a48b3f19ac2cf44798ca611e2325c64d08f1192632584788c8f192423c46098c8e11e2182c6090609378e18a8d72825b051c096412f828e04ba098c147026102460a680908267051c0994169829e05a26d3c2c11b4d0ade15b8de69ba305346f145cf889a173a6e1c58d1b850cae18a832a86cb0c641b24329862a0ca2197c315065d0f1618d83c487870c6c1e14d578b1a355a19fc317067d0cf618b833c878f0c6c1e3436186320d821b4c31906d105e60a8817886c70c641b1436786320d9a0bdc15102f505f60a8817c82ef05440bb4167829e059a0b1c14f02c505960a7816482d7053c0b54d9b862a3742303c2cd1b3506260c483050c0e177633385dc9bff02b45df4603860a0a6c2fc86028cdf180c1824627826a02120fcc09500cd07d60fa830b03f10f2618d83c88a930d742a4866f0c4d37f609a810e8cdb0f4419145ad8c8a16b232cc6590cd937ee00280c301bd37e60dd81b09bef00cc0704df588560d72338c13501c517a62f485490c0219c26f9c1350111186e30d81b09be3086404e4def8442027a6f6c0070012048a26fc58d09bd37ae28385709ba300346e84de9892a125c020437d863e0ec41be45b188f216c409945cf82920ac407c81128b8b04bc21685c50b9d039e20a80e682d300540b44de78b12114427e85629bcb13ac18d83e5078d16fe2df83228b67198432885b29bc708341dc808e9bc3005c0024ddb801200126bfc4591bb617042b1467d829e35fa2e0c67d0ca217026efc4e7090d377618b84868bbf0c9c1c7459b8b36173a2dbc14901d216dc08945bb830e16ec32f85de9baf052c6eb45b98cce16e2319c32707e116be0a580e9012616e433385ae8b3316643194ddb857a045a2d8c5a30c8d165e2cb85b08b8b166c32145a38d0217122cec4790c8e16742e2812e8b1f187c2c785a300a9376618a8017065d375e07485b7022d375607580e09b7b36f41914dd3829e05a26e8c3510655373e1928dcd9b7a056a2dac59b0b69372e00380049b930c842dfcdbd02b116de2df86770b6d19762cb865c8c3b197c30e4dc78022001230bc3230c1a185a6e2c0c30009370e10683b909c119d633b86749b830c946dfc6150bae05726dec5d50c2719143094dbb89d6121a6dcc00f000936de09a81089ad70dc46b54db588060d026d9c23b02b90d0618b83409b5f11e46d7857a9b6311e42bf8daf8c0a191a33fc67f0d0219ca6d6c2c31b570b9c1894d5986220c246ac4da989d2121a6d3c20f03ad369619383529b470c9c1c4432d862a0cb26cccd99060936860a781510355367e18b8004914313b429346658b0e162c45045958b2a19926cec4790b7e19dc3244d9b80c2049a318c6770c61193e2cc864f08f1366630186058d0219fa2fac23d060a17d433b86049b2f0a5c6354d95894a132a6c9c217058e057c0e845f78cce17da6c8c4ed090d363e163824c9b1b0b1c10b83129b1712942434d8985ce0a8a6c2c3151b09359e1ac8d67036119be322866e8bf31a042fc433b862e0cea2bfc5870afd361e33b85be9b0b0f8c1e3466988f218ec34086468c6f1a0431b46558cd2195230dcd6706b51796322861a8b2316442f245938b2617a26c1c5e90642164c30a4d8186ba359c0d945ab8cd616aa6bfc0150009188e33186228baf164c2eb4d7d8632004c1c0832e9af706ec6bcc15d1aef17442f04d7583c606ba6b9c0130009174633485d09ae319a42d145f18cb217c26b7c095010d35b66b2835c9ad70d6c6b4cd5f0641359e2f38d658c8a189a6b1c35b1ac30c946afc61f0c1b19a43064d5d86de0c9230cc66b0c3117962f281b09ab7198c2f245d98cd617626acc15103e1355e1da820b09bd) (q (ReplayFast.packedGroup 6 0x63e0c7800b1ca6374c7458ebe94ff29fc789cf1307320e6c65c4f1399960e5c65f416182c205e253fca8514fa0e5453f4f1183220a040bd407f842601fc04e4f0f88b60d02786c59f0c1e0c8a785c16b0506059a784c00b0342059a783c00b0342374a782c19102f538be0058e2e9e0700d40774f01868e0c8277fc28901b93bf622e846307913bee21e86529df3066c0bc4ef787320d7277ac38909913bce10b82c106253bc60c884a29ddf0dac1924eed86de0d62291c5231cc53bae20284ef07893ba622c804f096604542e085609d4b0dfc7524ee7859e130c2b94ee5851603ba25cc4b909c93b8e00480070251047e08f8ee1801e032a76fc1bd1cca385c0d74927870a249a154c06900ca086404f42a7833209740bd4253854e0c1c154425184a60c341284edd8632001276dcea909bd37366e683229b5f0b946d74ed985ca15f276bc0071c353b560f98df29da705440024ed18376384a767c42b05323602766c1bd1b8d07e600381f89d97046403444b58c9a12d2764c5ad0ba93b1e21f83669d7f002c75f4ec58b7a3b0e2d1812e9d830a540d94ebf831e059a6d9c1b91b65371e6e383589d7b05446c84ebb88060f226dfcdbf064117a62f481b29d731e3426787869d6f0c5c0a884869d6b053c2434e0d9c1a06c2759c031014137466e185b31ba135b66b685e69d6308d41154eaf881a0d02756c40d067d35ce0a88d729d5705446f14ea98cba1a1a335c4a50cd53a9e253838306c93a9625383649d470b0c0934ea1842a139274fc03b051203ba32ac4f10ca93a761778e9b84fe09a274cc089010a3a5e10980a09d270e541ac413b827607bc04445a98b5218a26cec4890c8319046ce848f136f198465f4641892202d47498019002a00446ce848f0c82029458c4641815213c41dd853d1d2e0dbc72289b7037a19040d7861103b60c9472983cb0caa2d6a4dbc0a5136d3a5e0528b0c8c8319343118d5b037a0dcc1ac864106b53a5672281b08c8306bc25b84b5089608041d6842d09be19743204e93816a36740a78e1a9ce311043294e2d814a2b726abc36f1aad196e220865a9c370c6c0024d9d816a39c470d8e2d1b393a46163820f062538b60c88e93091e34747488e2d19f53a4e0da81bd02ce004450c4e919ca606440bd82ef003239e40b3820f03ed39de58a80a5197538d60de81ae9c5b0dbc72281ae9c3739c4248848f016a38b400880151c6a06f470d4e35814e26da70dc0b51c5a005473b81af0bce184c70d8e931c6938b673b814f1d220c5c716819118860dbc72280a7035e2b840de8db913bd38b673b81671ba606d40d78e2d1d270dbc7224e2d858e310c729817b041e38b273bc4ab003239dc2478e9198963a3e0c88e8d9ca6059c6e98e8b82f6083c1638e2d84f638b2744c0ad1d0f029c57c4e85814e2bda571c3d115c53a0e10d84e49d03029458446698cd210b273fc0a3165139f605489f29cf70e5c1ac4e1b99da386c58c4e79874a394273bc14f06aa00641a6832b1bc60e2a6cccd990af939d60558b8a848309046e94e738c3e18346ae4e7183b602d472984911c8f391c62d4e6f815a2b660538ad89ccb06f40294e53832205e2725c1bd1c41371e7298628816b122405a434986a2392a05ac0b50692123c3308bfa816b0d2405a848f037613c43308e6519da0dbc700835b08420f1c1e58dc7064939962478e6507c62c640528cbe9ccb13c47324e6d880638fa735c55508be154a731c2810a7538167318064869302d41a48e05181539a60548be09c0b06ec7028cfb06de123c68e8e451c0e06bc1c881db067a05e41a1817f1b9138162478d1d03760d3419e83911c0a0dac1b9832b0026005c733c9f3014a26ca2c8c5910ba5399621983c69cc70b340e94e4997ba02945664d5786b624962108924816b124405a4925878e0f2c19246618866196e2018652816b02d45e4465588820f1a2ccc403067d02d61a48925092214f40dd836f016a17542e986131aca356c3268321064a0d641ad81b1035e12d41d584470402137c32d863b01fe10b205ac1bb06de05740ac8e490bce17843098d650caa0c84192835b096e12d420b80b5088e13f46ab83dd0b321982724c1bb036205741148c329c8b179c708c6131aca0c8470883589c3f12447224925892224947224e19891e12446244925924a0d242018d9d8922316a493c0130655249671f84911885194e27883c88b9f02b45a244238b3e009a1e7c19904b605ea1e6c11d020d0d262448e1f091239240dd8653091e386470080ab19da249c4928b9506de029c70383cf079a0d6c58c828f035e1084211866703b628340bc817f033605644bf85d50b4e184c02a80530642173c1d783491b3939860ca81789c33392432981bb1cc238041ac8391067a0d0c70c8e349cc30dbc1b98e490ca6054418b80ad014e2bdc6dc89ec9c8316b42f346539c92194c0dd848f1c82397e0568cbe9c830d3419e83911c09194e724836b06e6123c7208151062a194a720c34d0656004c00b80ad1c81194e6b986529cbb02ac72dc0ad16ed194e05689ee879b0dbc2f385e10c2635942e88655064a0c841e68358879f0dbc0dd81b11ace179c2f086130ba219541928321079b056425a83cd079e0eac3298d569cb3014c72bc5a90c2939561a0833f07220d0c6b44e4989223922729c593035d) (ReplayFast.packedGroup 6 0x315e62b8b5e988b13047414ae395c630fc62283d515b52b8e8398ae315bd41ce1ed83d318b941c615682730cdd41be05f8124a0db088404e506b85de085418944b98322059425c8e52a0d303bc06e50678a120b2c12550658fd23cd425787e6a0c70dc41ad506185e209a282fc46906d1417613d82810a15416e15282eb0211415e08c8108a09f11942ab4b5182a2307482b8151183a413c0a88c1d09060f2421a80a916a1416622f83c8a0af02b41ff8c22a0ab11741e45053878a116c1e347938f261e5c199879ea0a3041c230810ca09f02b4611504d984602b460e504b87020caa824cc7d03d2307a823c1e103ce316a822c7870e9e12bc3c54fd787a23f5a821c1e103d231d2820c3a11c1540fe08c8f9484e30b7c13850218022408232bc58d0cad36be2c38daea03705446ef4fe786323f9a21ec4a90879182e2c4860a9daf124c80d4ea582a23b5a100c3ad040117d62538ea4830b001c04a8040830706140c185f4a07b0464083503b850a093281cc4430ccd40de21c83689d6f13a42528eb6a06b0b0415150338aca1542818c31902a212a46d4502f833605ea69dc4271a7540b618b8dda9fef0d3c7fb502b80063a3a814c1511db9409e1d083409e53139c7944d958aca36527e2c4a91f89382e2548e0aa04b122468b428d83520a32811cccd19ba3a9c4fc50219ba605ac0c681c2a03f098c0f7817ca03b139c29a8508a03712342488d26a033129c2725017884e325280acd13091a311a809c4291a3140462b284c4a01f087404f45e98aee17a2806c27d04d1402e2b2850ea01306440b34ca3852e328a803c3710372186a802c425052a360231bc63707f5315e2138c56a0070e847575001846622727ffcfff091a12446524fff984a12246134ffd892212346a34b5d9ffa12342448b5c9ffb2ecc2488b5a9ff708d47b54ff988d2149a25bc22d096d3fde29a8f5109463fd610f84e49fe714d42944ff1884a3fbe14a861a9fcb139c7f24fed8afe3fae0998fe98b361a2a7f3c4a91b213f9629a850c9fc714d42934fe1852a2d7a7efcf231d213f062548fc097b30a4c14b8bd897fb08dc5fe4fdd84b628f27edcfd519053f660dd81ae9ce739cc7764fd787b62baa7eac36f1c2118d62e186349fa73edc0ae4fd1874a0d027e7c3991a393f360ae8fcb9c2217527e4c44307053f1e18581d29f8b110c1b34fc397f612345e14fc1886e3efe1cf83689f7b0bbc0f84fbb852e323a7dcc3a11e1d3ede2d385d49f6b06f40d84cdb86f2070402a423b8476336a7d9c1b91c253ec61338e129f5f027401e4fad87a63eb26c6c1b91b1a3d327d6c3d115e1055e2e881568aab110c2aa4e0b88860da225bc559096d320e0dd8e0a971b320c5c68293196d3eae1198f6a9f53122c62144b5896a18427d3c21306253e9609280629f4704640664fa1843608840334f9f88b60da27cec2c703a53dde7bb8a609f37093416480cc9f33099c7684f97861e0b241638f95813e018a2d0c5a10ba93e3e15f824c9ecb3c8c1264f5d950a19360568aa8896f057425b864d0ba522f619a8358913b0a4c6fc487f870e01a243ecf5d1ec921e61738f8e81ef03dc43e887901f2227243ec0fd10fd03de43e88bd01ee22527c9c2c302493e462318368947702a451d4eff84b63bfc0bd4f8f85d205f251ec19702f528ee51e8a3f072a28ea7c6ca85046a2aca7c5c26702f52a1e109809e945728ac5198233150d3e2630a832482ef05fc12a81769f0f123c5444f85839e071c1894f8389163e062478ab4945708d411d8a2a9eff29942458a5c9ef33de45224f7d868e0c8a7bdc1e314e53de62468a549eef12345544f758646357c1ae4f679ece2982015c0e5005529a62478a689e1f3c3c1b4443d887a194c1b44f7381522a027b8c1af02e205627b7c34f067d3db611a815a9ed70a546fc4f69852a06c26fcc1bb1af237e27b3c0ad14b13d9651783db15553d8e10a81f09ebb0f441e98a3284e3052c1384657829a195a6d7c1471b5d3d1e1d58f468c170af4305420184023d7278ec27d1e393a961bf8ea49e6b053c79a4ee985763ba226ec3b909b93c9622c8f249e87129c7a14ecb801e3b2a25cc20f09713d161668f449ec3099c0be4f5f802207340b34f5d89a6137a7adc21105de05d40f84f599b9602722b1c4590ac5112e225855c90ff03d443f4f578b9a04ba7aac4ef080a0f2226ec20d09b9195e10683b90cad0e0e253838306cd3d4e321859b025d3d4629a849c9e9f14d424f4e438732079c6e34bf18cea1582324c64915ab18e41fc427184e2390c0994acb95962b541e98bf095970f441ea8aca9e9b06e40ac4f4b850a03140774f4985a203040944f47882211e27a2c06102513d0e1bf83669e830b1c1254f3f859e3cf610781d09e7713b425285568c2f185c19c4f39894a13a42b285549e6f0f8c6ec4f3583aa1d6a799c47b07913cc61c083628ca7118c3294ea59d4a17f622e8366853b0b6414e85fd02613cbe0c884a09e5b07040ac4f2b87420212794c5350a153b1676281129e4f0b940984f25857a157a791c28304f605ea790c011039a05aa78fc129020d07661a7833c83ab075418781d89e3b09ec6e94f1b841a0ee426f4f1980da0b840994f17862a0c642b283869e2b072c0e283128387070c0e483129bd70b2c6f54ebf8cea176a745c26102f9))) (q (ReplayFast.packedGroup 6 0xbc018906d094101f60a4814b00fe1ad40a68831028e217435b807d10c2036c09a8ddb000a218c018885f06760ccc46f407f80fe0bc408082c904f60c4c09085dd043223d483f86950296040c362412182421a5403f82c90296053447a907f05e209ec18986cf12261b02090c2c904f6040e00580090495040634a812300fe23d423a830105fe0bf40a5814d003a1afc090816d02a238bc08082c305a21b2c2fc868f107620dc41e8835108217dc0aa8103030e20fc2ed854317e117e62fc8101058601fc09a86728d97040416181210d7e1a5447a814b029a05d436545f982020b44161830f0d7e0484717815102da1a5447a814b029a17e47ad86cb8d8200bc36245f980fe1a5409188f508ea0c0417f82fd0296053400e8faf0006040c04e883b106e20f441f8835108217dc0aa85430e21048634a812300fe17e409085f90d2a01fc0a5814d058604d4339868f0d1a238a339c6bf0d2a01fc47a814b00f637b436245f98d7e1a5409188f502960534080830f05863ef404e86c0820301fc36586bf0d2a048c17888f5029604041898ee30bf219cc10986cf842200f2365c695024601fc188830d04fa04847718fae824304d4090800920e904060808ea28d8b17e4339c6730d8a0012360c839106e06b441e46bf8d2a048c03f82f1059a1afc48982cd1dc51afe18881d100163c7234ac0d500fd058e18c847d062a0e24265412380fe0354003814b029a058c04a812282c7001c03f82f111ea052c0b18059012e016c83f86cb06260b44230846b0bf20d8c36088e71da61afc7de86948d83052c23e86cf0db21b0436e86d3099612cc1ab89288d9723d403f8163012e41fc02c800705e2052c2fc86cb000a19cc12d81f08d973564362c6bf0d2b06b436146738d8206b436245f98d921b2c0024163800e052c0a681238d1e1a34002407f8296058c0a3807f000e17e203fc07f001619ca03fc8f50246058c0a3814b0d2a1aec433807f0bf11aee16681d080ff051c0a5814d106600bc432803110de3b8c16182c910da043c43581ad02aa21a403f887108b621cc19d833311f51a561878ee30ce7051c0a581630bf31aec35c800482c703ac0b145dd85de3e9a0b1c7091c4e058c34a802d0e12051c09482cd0e09148610c81d082c71a5401a802d04fe06d40b182c902ce092a0b1c1b50d2a00dc01a802d0e12036413f812311ea051c00e81630bba0b0c2908897113622540d6889300fe226419d871c8bbb1c240944521828e1484394872b0009148616181b502c6051c290888902aa236405288f68a430b0c18381b502c617dc078847506020bfc17e82f9035a1c042b086730cf217e42ee829b108a055446c88ff1206061c11b84a502da240413484e90a1614842a94845828e222c443888f00fe0cec446871d8666232c0dc88fa8e0306d40b18147052a23dc0aa86ff0e02001234ac70901b2048c47a814d028e04a416682c305a20b24423884d10961a54464800d001600cc1f588451ce20554481829511ed1c460c38ebf0ac11a560a3814d0d2a1a4c0028147029a212c428884f09fa00340058033109221140aa88d912020f4c47e84eb0a1d1c2600388c9024609fc472871d023a23d40a380971b5a0c4c1778df10e2206b43844df1828e23d40038dcb11ba06b4383471d800e1c72472c14d028e016434986951b95231e016800486530b2483741238652048c00380951191048e09188c6919305340a386930d2a0012463c14702961aec35c88e2909323240dc88f88bef06ec0de88c6824703ac091423d8cf217dc11e43299be203ac6f88849005a420c47a8123012e0ca413f8dad028e1c740d688dd8e1e1c44002471d828e1c12194c8490246025c6f8802d0e3a0b2419447058e061c1400243299092048c6f8802d012e0ca438ec27f028e0c4c177871c865337c4424802d0246016c04b8037028e0c1c16883290e3b1c243838004865307c40a88329000a0cac18d83ea8653051c19488e520fa237438e8ed2a0fb0c6c76948e59da612042874849a10623d40a68147108e23948428121060e0c3c161884d035a07dc42448e5829a051c472907d109942160758df091cb420c0038df111ea03ac0a3814d108e06b44248f5b108a0494164884b02c62392841c14d028e0b347ac86930d2a372c0934df1829605340a388331be23d661668059024d37c60a68147029620cc47a886720fa21b40d6886905de24be10981f691cb0554472829311ed247e16182a2923b01646f848e7812a025c7ac41038206238e6f6800491c3016c1c548df91be028c47348dd91ba247447083db125d237647188dd07aa247a471c3d107a6238a840c2c904954036178900c92270b341898217122523d647a9061121941fe080907d85863622830c0ad120d244e10c803c91eb241c83e907f20c2241c18d800901d603441f28913046a19f447a507fa0c2241c18d814b014a236c07586c71bb54186483906120fb029446d507b880a39c2830c31b0296052400e80af01d6418406486b520f54186075827b0012052c0a38eeb1c36054483086b89087052c0a4814d028e21740168842819f0364067507b91b6376c462507985c204c26d5c27b1b5538960f68e24a0ef06447c55075824e032a6d3cf151b4d41ce6348b5b0856315262bcc5718c22d642158c5298af315c214842516ad) (q (ReplayFast.packedGroup 6 0x177c45782c5114a0b64168887b01ea0c3415583ff1fad3ede25e84e48bbf0b3c16282cb114a0b64168887b01ea162c0a482ab061e104c09785c70b46166c6c38f57022a3d1c3048047114e0ebc1d683a910a622cc45480a11f6e12f42ef4f57859e0b2c168887b089a22c416782c50596229416c82d110f603d422d845f115e22e420985131fbe15fc7ab86889fbf0b3c16282cb05a221ec2c58149061e133c45984e5097a22a422b83a90c12168c7d643938726224407a82d9025e17242e686390d123ffc4558fdf07760ffc45783c908260fe422f851311713ffe234845d08c622e445888af0a8a3fa6289857a9fbf04bc2e686891fae1134458845b08be22bc45c85130afe133c27288b29faf04bc2e38d870b46162c0a48ec5022a02bc1f58fd70c12106c20f88a710ea0c9c07788a9006e012c4294fd787560ea4453832711510e4e2c58149028604e4230846d08d6119c07c88b1117222ac457844d05b61514209851314862eec2bd8eaf0d122e641c9864e918f140429d40f981ea03e4448846111611d8616782cb017a1d4c1e5887705a21d84057830d118e03ba7dbc4bd06920e3a7d6c8a505b203d40974fa78762191c6c38115008e012c04e885290ef21dc43a80b9115921de05e80b710ed09d620c82749f1b051c1d7806f0b613dd61de86489e6b118c07148e186560104825892711c10a2e145853a9e3b14742bd4c8986660fea430c3b910c127264e48f1d191207044f149c997f227240de8bce9e3b06ec0dc8a0a9dc7118406f4a6194c2411c6114ecd83d2078c53d4ebf857e0ba41894b8185de3f7a366c0ad01562e02346c28105163712012c0250d9a1a32754c20b04061daa751c77d0fee13443ff4e9d86220c240f9401f8d86007c34d4e9b8e8e1a5c39d8151029e1d3426781f30e5e021c0388f8d14a91cde01087368d9b008c3664e9986d6000423f814f036a055402684b300ce132c4e64025803e00943514e3b88ca1542717c72f02aa1d3a6fac6eb0dee0ccc3774df1817602dc3794ded856203d47624dcf88120d026e2c0e108ce0372148c29105260a5469bc12f1fd215ea299c58d041619ba13ac4fb04ea14ca63fc14f017e092a568cd3708d6118c0718d3708ba11a4235846318fe120c1e48ad11b8a078c0568d469b8b120c0a8847f01be2b2413f826905ce1ddc087855705260a545dd4c7f82a231fc6dec0e301be0b9c74d4d3797e2050c69b8bf11592022263fc48308fe155c0878c7e9a6f10241ff8d37015a35b62498cc29a6f124c6904d2784a60ba44214bf182a207d45f84c7f95a2339c4738b8297e32fc42498c7f08122a7a63fcbf109262b440f0877d073210246934bf189262b441a08a9f03c22fac3be83991a4d2fae0a881f495a305447ff4acb89263232564c15101be3a7407149fb8906414a4e0c483107d26a682a8340905336f40ae46b5817a02ec35a47618ec21d42407c829101e13ec3d349298906053c128828520cd244e10b8da0920704f40848089020e10ec17482c5054924063e584d70eed23fe5648be08243053c09048fd95a206f44d44121824223f21edcacb17de30341ed8ace91fb053c5f58bd9169d2396000814f03aa0b0447248fb815a326a47bc0ad15d523d625581c106e63cd2473c42b11cd1d863b080bd0dc5239e14c87c091cb019410c81d291c7123466548df891a32ca46cc48d18e923260538c7091373f5c63d83d515cd22667d68c7e912f02945954895814a044a449c14f0582074225fc2cf029e12fc10d81d28477224c119823a91272bfc11a8b32911f000423f84cb00d227d2446c48d1601222e0d885e10ba238ea444c1e12089221e80b8c9e90e72d9c2128b688b831704792487184421392437c86d13f60a4c4e1486d85320a544de486b826a041a41ac83516d121a643481c103722daa434c9c1037626ea01dc03b1b41219e024804b0eb5219623f814f03aa131410d81d090c70ea403f4861841a024242fc30f0622093a42ec3e320a521462478d36909f054418d8267080a3bac6e280e0909b18542eb86111ab63632425c45d06811c2606f870901c5212609a80de908f0d1c1cb8f74908b06e471d484382120b0c152484186e20d6241fcdb508ba3aea296c267081a0d0419f817b093611a4296483d81d6037a0cbc193032e0c4a1f0c4eb07c2414a41dc31b09e2362a41cc34f008120de0568b60906b2eac14a8b7a906702b45ba483189523ee23e7c7cd0f9e121a395c2bf06251c7609e8e988e2304d433880df0e1309fc077470587fe10d41e4470182ba1b867db8e208da7129475e46cf880239c2365c3951be91b1620f85ae8b2306e42c88f4c8d83002406646bf80123b4a35bc3e7065d1a560f0874e8d1f18a41ac467f887e0422339c5d51c9d17e60dc8d668bef0dcc0f08ecc8bb713b42afc4a51d69150e6b681ae89bf033411683cb1b9d11de08482a288eb06340bd42ff85f205f417a831285fb0dc46b142f982f608440be4187832607b40bc4123843a0282090c299052a2d12081c5410af619fc2af410182022e3c8098d1082030404691842b172104062138425173101fe1ab84490c8e18f4217402f805e035403f88430292051c36f86e1000901f623b830105f2133c018c4df1d5215f2017c07f00fa05240a5802f0d6a1adc002402f8292052c0a68831000e) (ReplayFast.packedGroup 6 0x3a2a45cc2e705e2041a45acebf05ea041a0cfc19f02cd22ce214842b192122c60558aa8915f0c4c71483cc860b10044d442b784060ad4182423d857e36aa05ec4fd056e02f411e48ad9ede118c0ec48ab869a100419f48a9829e40ac24348a785ce05ac6e9827d1de5229618a800d1da5228e1c28d9a913f0c1c18781f0912b043c0848891858604a243dc3791e0121de0dc81ae90830e64420487584f609a4183824c90db02341b98ede90c3120c346825f0a55214e1b88d688ec3101477d41238246020a3a9ce8b04c20bd406e468b89262e42340c22702b5190e5aa8491172d18ee7cd80d08bff06e47b4444d8c2611322efc4211ac5170e24789928b7b0c3c188824c8b6f099c7d945b58c26359445e83208b6739542068c0e8b433ecc643459b86f2166a2cec2950b21166e0e08dbe8adb16840ad456b86d63f122b1cd45046a302a2afcbf7046a347a2a2cb2b1bb6262a1c9c393007913661f1865488f30dac765447387ca1952226cd651aad107610f827d0625075e0eb855f03a1106e03984d71fd9105614481aa822b116415e811487eb0c1c18781f68727084c04e43619ca2118c71f434b937621b44e14303898a3cfc264410b89262e4a07cc2c50625000e18d831500060fa406940f79e3616cc430407f88d6118c06f405789d60f941e2404b857a158a010c2cb059e1d44168887b058a22943a9830d061e0084239845308ae113445688a91162012c45c82db00ae22d428088c708ba14444558fb71166133c2bf86870cba1364255856d0a9a364202bc2cf05960b4443d8021089a22c43b084611121012e16782cb05a221ec010844d08be22c2010c2cf0596012c45382d110f60b1445282ab061e03e401088a900fe015c2c68587116622e4236846908be22ac458810b06ae23ac80c836080ff0b3c165830d082e106c20888ad116a22bc20588c680af0ec407c81491f4e11e4035859b208e2244230846d08d622c445c88ab0a8a01fa010c2cb059e0b1445282d110f603e402588a702920aac187802110a6015c44882d901ee1a2c181834b08f20ed47ab434b85960b3c16288a505a221ec07c88a70b0e22e4234845f08ca22ac08588af06660cec4744303859e0b1416588a5061a105c20d8411115a22d445788c708b6119428888b1117215142bd40f785560c3c2e1859b022a411c023806b0139015e07c814908c211b42358467116222e445588af0a8a161c16d8f470bfe170c44a829a80430b2c16782c5114a0b4443d80f90096229c0a4830d05560edc010805710ea107407b889108da11ac23388b9115622bc2c38333069503de16c80f700de22ac23488b90b0e167207bc1310b96168c2cb86090606024202bc2ab05a20b3c165887b058a229402588a7061a00841db814901ee22447d680570b963f5c2cb88b510c202444598209092e227a07bc46108da119c06a88b1117222bc45185450b0e0b6c20886811e39015e1db814900de3eb445585a308d2118c45c88af0b0e10443044021914a21ec07c801d004221d407780af01ee044a025c2d1059e0b2c43d82c5114a0c34155805710a603e41c98113022a02bc023804b11520fd400e80ef10ee0c9c1f8856b071d0fd615582cb059e0b1445282d110f6015c42980f90726044c08a804b1152105418783f5117211b444882d90262172c2cb85b687eb0aac16582cf058a2294168887b00ae214c07c83930226045402588a9082a0fd4230845d112222ac79385df0b9622d42cb8861092a22ca1fac2ab05960b3c16288a505a221ec02b885301f20e4c0898115009622a420a8047116215142da842d085e0fd41aa88af0716368c233856b0ad222b408583d5177116d616782cb061e190c2da85b790c23d5a20ac047082a2244230846d08ce22c445c88af05b615141fa86430bfe029414d441585b201bc455846308d2117445788b9116215147a983f5885a10bc1de83551b4622b21c9c8a510f603e407bc5bd0c0a168c31d839307ea03dc44843f588c211b423588b1117222ac16d8f8c872716f431d85a30c0a170c452887b01f2052482588af208e2244230846d08d622c445c88ab0b0e0b6c2a2857b075e10b41fa847880af0b2c16787530ea2404c43a82d110f60b14155830f00ae0274050806b003a00e444f8277082a02bc1c98876882b229443d80f90b6e044c20a85bd115e168c8254393861e015c050839309ff3f7c1f8439385960b1416882cf10f6229418682ab061e159c2b5850109fe0e4c45a501787d63f7e1938d9a80af0b2c16787530ea2372c02b40f785b204ba02bc2cb059e1d4c3a8901305a20b1418682ab061e027c80b806b0ea221ec3a980051bc6015c1a98fd11152119c22d83fd209603dc1f585c71b0e3f7a7e8cfd106a5412e452846708b6224407b904785b204c280bc2cb05a23b82809c30d061e00dc0508db901dd3ffe20183c29fbf0454089804b015e21dc429803701dd3f5e16782cb0bbe22ac16288a505b217343448ffe9eaf3edc4594761859e0b2c2ef88ab05a221ec226845d1161177e16782c50596229416c82d110f603d42ef88af1eae1d842de86050b4618ec09882cf058a0b2c45282d905a221ec07a845b1162119445c8f8d8a8a15f41cc842e8ec30b2c16782c5114a0b64168887b01ea162c15581131fae22b420c87611f1a214a7ebc2cb059e)))) (q (q (ReplayFast.packedGroup 6 0x14bc346855305ce037c180845d0a22206c396882f0ffe051c2c4843b054640d418782ab057e0b0c3b887a90dfa11641d887dd007610cc3a6827302aa138405e8813064e3f8c1f444e1895e125441343b188220ccc1d586370c110c06241852f11421a3423f855305ce1544288853d0aba0c0418782a301e2041427083b109661dc437e8ee9105d138638a87eb09670b9469b4301860211fc450868d0906154c2a8852f05ce1574265815103e6139422e84dc896312c42598824876b0ed43bd44dd9d46113e75c84d709a6209a180c47f090615442198300876b1cbc3b9874f0d363a643c54377829e3e3a180c47f11421a3424185530aa214bc173855d0996037c288800102a2053c180832b065e160c24d83ed0bfa366c06080c508ba10ec03482a3061e07cc05080830c963a6c05c8c1114aa2f244448bd28603120c7f1853d114211fc24185530a5e0b9c34685510aba0ddc1da84cb01be1444000815107d217f42dc830f05560afc16181f301a63b9418084a1006e1174227864b0e061ca437f8e990d250c06346849b1e060c02227c1471dca0fa4288853d09420f6c01b82e508ba192c74d82731d5218b21dac68d090611fc0a787cf0e2a1d6c3f482bb09c213d424d8f8f09b90dde2418fe306ed0ec638187291dd21b7a1bbc34300020cac23f84830aa20ddc21983e886ef2284241852f0d1a11fc2a982e701be00041a1832b0aa2157426585110a7a0f142fe84a102ea18047148dad1b42113c01a860706ee1f9c1da83b08c0f39d467d4377863e0ddc40982e30f011806000814f061e16f40d382a31dca041406945fd89ca0c3c2dcc43b05450f6e0a7874d10261dc41ed87a88b07120c7f1455da06a0b0408288651f0a2392270c7eb0fd20b9476c86830d1219d42e68f25025e1bb4078891e89bb1c543f587390f2a1d6c0a382e504e6080c31643b18fc21c546d787ea86ef0ec418f88010d561c6c4038813082205342e08d990d0e0ddc32e84dc86031f343ac87d30d461bac3ea87d908a6103c2588656832b11fc2fe83a6809713a42b28e510a120a1c0ca82c70096086c395831281cf12942b284e91cd5012e78684e9094a121c2b284a5098a13a42848f0d203a1d0472881950b060c041638287095613d40a88f3f0cd602bc7358e9101ce021c7b4804b0ff6209435887b50f1601c4225c16f09a62992073c14f00ba1482025c53d009619ec32e80e70d4e370c3fb40e78a7a012c33d865d0cf216e407384e10416112a270c6f9102a1abc4038149075e191a073c2c70c0e31fc71481fb08961b6c40a827701cd112e1d684e08097112c2ae804b10063d4c37945838aca129426282c7050e12ac27484f50c02121c3358d93015e011c02e80610b06154c748874b0c161b9434886ef0e8e1be23a5c7fb104a1ac43c5874780e237423a0c45d0e7b11a46d543019e7e3c342748565094a12ac27a853d090e1cec3a0874b0e7a1d1c1d686470aba0c0433d865d09c13da67358f5785ce09a2748c2e91d213d4e08286068c8f103c3234daf882e36ba7a8c6fd0dca106c377455d88a21572323c58908a2191a7a3cfeb0af1191e32386750ab93c362748565094a39ac0ca8f0d0aca394416384e90a120a1c10d831305da0bac11e8f271b553c362b284a5098a13a428483150632065472882871e8e1cae27485650a12129472882871e7e0c2c39585830aa608f47864f479f0a0e2279fc45b1d153afe044808504263afa78ecc0d04951cae6d58f390b061caa0cac4a50aca131c27485091ca23c746d58495032a1184793c45b01c53c762b284e90a12394422f84a50aca131c1438f39057e0bb427183129e37054462f8bf11a653c3623080e28cd719ac1254195894a159427481950876117c2a982bf1b1106561438dab1e720bcc2c0823d04d2138c0ca84a084c7081c1da84e084bb098c12e831294a7002470d4997932e06f45294f0189de0f22779c66306e6023430f8d711cc905d610882ef02ea07ca711c21b1e9d303608c8062917f02b453948858aca0e2a441c1c11c4508de606823717c12206342863907f511561cb9004889f113c22a845108a6220a22ac44f1102116445f444f889e115422b88849b63124c0804d998b0e36c2281c2cb0a05226e25e83868c971ea43cb870b08361dca05cce2f02aa1c0c3b8841b0eb902de05b80b90f3518b62c38d9886fb113c20b864b0c5a0df220dc2e30835217e0b38165002a217a44cc89b1132326a595cacf165608d457e43db82aa0f6a25dc4bb0ae5140e143850304991706172857a822b170408a4ee180323a3a745c4651b5539562498b51090d3946274900a9c7f117423080888187099c29580e101863b9210fc5351ea2128c10f81aa9b5713a42529032860b13bc1824b9390ba005c2418edc921b14ac484c4650a51231615f887905f2231246dc1191dc123167918312805f123c4b54027972624444859061121a009c42583c2804f236c1a18dab121200bc462814b029a0f2c01348db9222242c5c9833e805f2e4c0178dd511b536ae5c989111c7e242a6d1c4f110b92e4e488890b20c2100c48649c3868e0ce41ae83f308420c8c1e583c29223122c488490781d60372448cdb7112237f246dc8db014a241a4d4c4351ea9264e0708ee50a55009e786802691d73e5c12648e9a03e0be418948bd83de) (q (ReplayFast.packedGroup 6 0x1ea208bc0e308fe120c08b8553004e01f40a8853d01be09fc13488c705aa02a409641498f961ddc0f181e11e8d04b6259812f103620b42e484130c720aaa08bc07d0171041611782310c59009e013871b0e5a1c7c03e848302a211fc29e8ac901c6037c383827f05c602f42a988c70e4e144c2098fe90d0a18e41fc80ad186e31dc0f18ce2804f01f4241847f020a009c05c8556820b01f4241847f0172154a05ec1511ead02e60a88dbc804f1c7c207872d0b0e000429e854f11ba0b6c01387270a263fa434186850d12361c318859504ea1c2c06f82cb0796053c4948285015e02fc12686df09ea15940a482b108a6193c08b83df008e0dd418e838f0e29009e39680010a9e237416d848307960f142c3871f00fa05440a7868d0a061c2c15680b90a3a1c341348ac901be0c1c1858707051613d42b281d30e0606b4013810501d602f46388bd104662baa05ec3f7017904165a8868d02a2053c0d58ee50dfe02bc0aa818312b102f61e58f6f069203ac63c83d315d102e6071853d0e5a00042a788dd05b615ec343865d029e140c385868d00fa05441348ac901be0c1c18587070516159422e81d30e2e1c0c08284d7035a1bfc05c8bd280fb120c288852f017a01f4096871f04121c6c22e840f090611fc29e85570e420b1417382a3088e0ef4078842d15aa18fa104c07d017a2284241852f08fe140422e85571e020b1417382a307da042406080de825b01f422e8511090614bc450868d017a01f409682ef01be0adc105847f0a7a155c78082c5054603c408484b304110ade177848308fe14f422e8557058a0a8c2ee906b01e212cc41383b90d65082e241852f11421a3409682ef028e02f4288847f0a7a082c2ab82c5054641ac07884b31036208c413840f088e16347ba420b88ba01f2096c07d017a120c23f812d058a0652096c07d017a228434684830a5e144429e812d056e153c17382a3062603c408480df03f6082c25988230f1a1d34170841d043a04bc41380830d66171c2e583a700da0ee431e859706aa023c2178047088e3d2440942b780fa120c23f8194825b120c7f1812c832b11742ab412d80fa082c45080bd032a020c035814f0a061a34241852f0a2214f42ba82d9057a051c17382a3062603c410c84b3025a1ea43c688270ee2173413982e10b1a0ada16cc22106260b9c15ec45d1e75082e03e80bd1142120c297851108fe14f419889c108ba155c17382a301e2042406f84b310361e34170812f0b9218e41fd840f0413204c28080c107d9065645080bd00fa065423f83a7041210dc1b34209828e01f40a788a1017a140c241852f0a2211fc29e835f0aae0b9c15180f1021212cc3d4878d104e09cc170858d025e173415b8771098601840ea41958a6a12542ba833f097a065203ec07d08dd08060c08a6480fb120c297826500f9041624b82010e4902463b9872f057a082c1018787097e1d3a03ec0bd0a9e053c45085030d1a120c297851102a214f4048807d028e0414104858705ca170434486050b9a04cc03581f51ea2192c168831303f60af420d87bd20e21cea15ec77720e21cba104c511029e1f2c3ff87a90dfa1d3416c82ad05a209cc10484bf20d61dc43c68089017201cc0d68a4684131ffc0a38151104e14cc2d1813300d601cc0fa878c820b01f405e88a10d1a120c297853d04121f2c3ff86fd05a20c4c20e8217042213743b8878d011201cc0824209890614bc346851105ca170434386890cba1734099806b1eb63d441688313083a07ec10e84dd0a6a15d425584db0d5e01bc3fb407d829e228405e85030d1a120c2978511000214f446e872d0dbe1c5c38582db05a215ec189860500fa1bfc20e821704220874381808909ba1c1c3498071020b06b453b407d83f6161c16d9071029a01f434982210e49024645080df017a153c0a785030a22000429e81110292041415e858704120e2c46e82db0af61a1c302859701220c04069438b8a22054429e82e50b8203d434487bd0b9a106c099877700d607d2180c0c50936125438586ff0e4a082c83842098a7a144408280df0682228400084b311ba0ac416d857b0d061a1c6c38597012202bc41e811308ae114c38a8da50e35024638b81511dca3a7c00e80370dfe1a4c04283af041207d404880710e0d0af628880bd0a9e228429e810501be206c39687cb05b20ac407a82bd08e2103c7628813015e140427f8ee4857b153c3e580f505b214f4158881b025e171c2fd829b0b9218e428882ab815a0fe2082c10510361cb43e587ff0fba0b6407a8333082204bc1fd86390b91041615e81050f720aac38942bd8e3e1efc155c0f5096504160008411020a237438b82db066622042bd4105882212cc2e080f50d0a1ef431c8c88817b2284241852f0a2211fc29e85530aa20b9c180845d017a0414155838b057a1f6c40c87290ff6104419988810b810e2e36f86f71bea1bac2e0841111010416082891e857b228423f84830aa6154429782e70d1a037c180845d02220aac22c82bd029202f42c385110a7a0e2c25982e50b821a0c34486750b9a158409980f1054640d4187806b095605440a78fbd09ca4114250841b00da06ac01a86a687171c7c38b83b10e250aae22e843b086e0a8c81a830f0002054423f8495098e07cc1c5838701120c9c1a48f94817b11fc24185511142) (ReplayFast.packedGroup 6 0x19a117c2e30112009c241805b08b6045c1e38f5c824b022409281490c6627ec11783df022d08be4588a3e829302240008069013a045c02689a4825f0b8c013848308fe0524097821900b208bc231845b08ca075c2ab8109059e0a8c6c482e901120f7e04f83b7806e0372195c70d0f5a01cc3ba422f829204bc1178095000201741958059004e120c23f814f07be128424e803508c6116c23281d717d6155c26e850311ca032c2b283f1016e27ec58080ad16510ac653f803b0ef908be15883fb12260edc184822e87f712841efc4bf03ad0ac609783df05610fe639d80730dfd0f7e171802707ab118c04442b19bde0ac21dbc3b712250f4e0f18a6c878b291c0f18a4480fb29e40f18a66807700ec03e412f804e118c09743bd815a302a15bcb7f0156334a097c1d7059e12fc1718151029e02140fa8117077a137452a8a65150a0f1415b81d31c2a0c4410b8f4f04d22ad412c869f0f6204bc39943c585c6054404281f5022e075c25f83bd09ba2a140a78a550292011c00084ab0aca130c5598065046a02a41ba8a3f023209421dec465004d0ec676c85790e4e145438641498292053c0ea84c303ad0ac6158849c83af009c241847f08b638ea0a4c48308fe052425f821b112639aa0a4c14f03aa0b8c0138485090611fc262814906060b3c1d881d701060c2c10b846308b611942ab84dd054604241de8f4913f63d7408bc1170e2e1a9c036877c877b127c29180dc840308044a343b78d1a12721d8c14f059e14821c5c49316310dd634e8dd10f450d7e0a88999133a09644d342e1800212fc25e806685631a34158404f829e07540a889a513ce013c34a89de816f0b8405b86e8829b1cec332814c85e71eb43ba84d70f6d08260f481e716a102ee0a881f504121fe4368877d09f602ec1798af103ce28ca104c14f14fe082410582eb05e60f5411a8ad285d7053c1cd83951456293a05bc2e1016e1b1a013c02705c7120c23f846108da0b8c2a882eb058a04e4151433f82a2319c5f88d38804b009434b87370d790c0625e849e85e7053c59c8ce104663052171c48308fe1184236855685c31ad46f886d484c7000403187510dd21cc43d187a70d3a0124257826285b702b410442d9829e40ea15ec30f03e50ade0a783071f8d013e0a789cf13ce06ec510404d809a013c3ad42b1922612820a4c47f202104b60a4812d102d05260a4881b0a2a1eba0a6c7490d2e1af439c8743083e0532027c04d009e1b8a13acaa515220dc44d1404d809a012413a404d8d22013437642ad91fa06e40dd89b485571a7c11286a0829b0534431429b874e1fdc3d887c50f46089453f4275809e1a920c1c4b10305098e0a8814f13ba27340c0893c846f0d5c3b3404f90ce013c34c41ab82a2053c10e8035035508be0a8821503e5060e3b584ad0edd04be0c080f6822f045c38380710d25045e039806f0d3502e60008de8804f009c071409382a207cc0fa82130109009e71b802705e605442c082688077024c0a8803b14b1024e0a881e103ce30ca03ecb51208629aa01dc1e31509009e04980270076206c172811700fa120c23f853d1592038c06f878304fe02f42a987bf052606b409787650b9a12fc344881509a215f2049c0270076206c17280b9022e01f4241847f16a209643d780df04fe02f42a987bf012608a43cf409382a209fc1348307017a1efc0a7887518fe092c28386f7015e20042298dec81231f2c28987c6807702e401d849116a100ee08b80b9004e01f4241815108fe053c29e8ac901c6037c13f80bd04d2154c16a8307061608bc2b281d3030608dc048850300761e42048c237028e08b401d87770eae07f415a80911db218b434482730b9a1cd478c8da1006a1a82048c77709a213943e2403b8b0e051c149812f0b96168c2e685970cba1a242be827501221d3c6d0803b006a125c00e87790d361e1c1318205076e06f40494275835a1344272876a846f1f2c3c681ad0ee1060e0c182370a261f2c0d6878c846f1f1c0d68788845f054403e80e301be09fc134830b05aa02f456481170172009c0a3814f051621d40ca822f035609d42c385130f8e1e243a48293046d09d60a387cb0f1a20b43a682930b1608de0ff8ec320e108be05c807d01be0a2c0718151029e21d40ca827f08fe120c05e85571096045c41e843304120fdc105c20b046608d458d420b97fa2b32104c14f165608dc0a78233165506563d485130f49045e05c848f022d060e3b885130ed9052628985190f6d04b6416851d0f65045e08b80b900fa120c0a8847f029e2b2407180df04fe02f413485530aae0c1c185884b18da2f74096878d0a261e241458565197a074c0dd874e825b0544096411780fa120c0a8847f022e2b2407180df0f0609fc05e8557109604b66368c2b03c632fa08bc07d090611fc08b80e301be09fc05e84370aad045e03e8ac9004e045c3c18331025a01cc1d387f0825b206c17281510a7a29ac52c81e31fd63b6208bc07d090611fc56480e301be022413f80bd032903ee14183768173038c03e80b918ee054461b80270a7a2b2406f827f017a09a416a811701f6052208bc15101be09fc134830705aa02f45c184b3025e041c3e585c718fe17ec3d482ad053502e603e80b90906045c1e2802700fa14f405280a9015a2cb45d484b3020e1f2c06f8229017e))) (q (ReplayFast.packedGroup 6 0xe4018801f025e009c23f828308b611940eb812700923e446d58105017613745538ab114ee06ec3ae82370eb502ee0138465003e116c6d58049025e0004272830b1f4202ec07d86b702510416147801f1b560b8c0ed8089025e120c000814f0a7a22141c38157064e041426e84e506160c44110849505463c74286410582a229940b8810482af000419681258a02128a027c14f148e29c453a88f5133500e6104806b003e04bc013815108fe00e40f0846308b611947c88dab18aa055c63184071b3a0cfa01cc03116a206dc10481db003e04bc171802708c6116c23281271b560fe40b78181065625a401c870300e61d7201cc11700d604940278155045e025c11e4031803e04bc1718027090a120c23f853d02fe00c40ed846308b6119409380891f2236ac1478ff509ba041408b821d013e00e419e81571caa322a0abc1b702a207846318c55189606ec1cb875c820b00ec0a88283156229dc53288d50376077c0ee81b10ee217840828156836f08240a8814f036d03ee0ed828301f607ac0fe875b04ea0dcc1bc8a8c83fb06e40e08a7481f72ac455388f5009d00c617180fb0e0e04bc3a7801f004e14f4231845b08ca1df46d5878d05ca3fd43c384dd040e0eb401840fb82a2084407d81f2829b053440784f70f49053627e880e81770b8c0a680268093075c1628126803f075c102831102a20c240f9804904fe09f4186802708ca07f4291812f05c6000423f801f0402118c0448365024e027c04e82a31b360764034811907e227ec1ed826b045e02ec3c0871b00e61fb2135c2b11eba0b6c113c79709ae1dca100c15103e60b8c01384630112027402d814d88b611dc093401f840a0c342ba804904fa009c291830105c608141888151061207cc041804904fa09fc000803d061a009c23281fd0a4614f4231811708b6049c15180f1029a089c00f828300fa080426a87a8844f05444a3848d12810816013804902a2089c1858204844f0124113831305ce049a113c049004e05441838205881609a20fec0270906054423f814f0b7a09ec43a823d049a1494165855283d70544104899903c6266a0dfc463004d06de5e981e1179104960e081b919410126013846305c6012404980fb85d2049a024c12f05c6053c044812501e203ec0db81bf0e9e1c1c3be87750d36051c16f83af040a04c42e585a30b2e023c02486e501ba089c3b982b504da19bc46b88d3046a233a0dfc1b701f6049407882e3011204bc29e803b050601f40f5829f01ba0b643cb870b0f1e1d4434e814705be07f41d790790b96168c2cb808f037206fc5a888d104ae19ba0f5c089050601f4078810703d6089c06e41eb8f221c2c0f58750844f0b2416c41b7836e049a112c3d3152507ae15781ad053906de171812501f603c414f822504d61a340f58227036d07ae171808901f605440a78f79044a1a3407d812505c60224097807d0e9e1c1c3ba83b10f1238bc15a858b051209c4361407d807608d403e41b785c6022409787730f2e1c2c3c787510f4a0a0c0a382df03fa162c83c85cb0b4617ac33782bb036e1e9c0f5854b09ae1ea2112c0fb024a03c41718089025e05441bb8e29043a0884112826f00fa0a0c11a87a30f2e1e3c2258730850705440a783c514a901f60a8807d156509be3a787070eea1dcc3978787028e0b7c13682b50a66168c0984225829e292401d8e2f0ee503ee0928e0b05c602240978027022e0cac112803b05621c1c3be82df08ca075c0938eaf058a15d41d880fb095609bc1bb8e29045e0884136844f059d09be17180890076009c08b84650f1a1c1c16f877d062209ac346809d059e1e2402383990a2a408a112c2e30656045c09280890002053c137828f044a041c11782510b7a0b2416c824d02320a0c7d7809884df0b8c1958117024a0224097826f0e0e1ddc16f829f06be0ec407d82cf04d609b41bb822e81f71d3c15a82dd01f608ba1d8c12f0e9e07ec10182071c521cbc3c381a91bdd0d7e3be87770736075c17181170112053c2a7854b09ba37bc836905703b20944105822e85bb1d3c08b80890002053c15c82b50dca08bc12885bd05b2027c08c8fae859f0b8c3838147004e14f431684650f1909be171832b024a04bc0138151029e14f410482dd059e0d7c38181fd07621bfc0b7826f16a224145e481b70c5a0eda1d8c12f05c61c0c08b80270a7a0874714826b0d1a0a2414187270d7208bc2c5814b056a19bc30283b1076f1194396435f85c60cac08b8125011204bc039875d06be0edc714868d093e052404f43b78412045c0a8814f043a16f439d822f02de05545e4435f85c637bc1108e290d1a06a41db84a2859f0b3c3874125824a049a167c0730f79089e16c80dc829300d406e4127804e120c23f845b209d04960a4812505c604bc013846503ae0b141518309024e102c29d412789ba0bcc0448483000214a41138f93024e019c6f780eb1b89089e044800100d241b408b804d06bd0526092802708ca075c26e82c5097a15d2092c02708fe3e7c092833d05c6022415881490656075c044833d0562052416282a306120ddc113822f8ee61e5c039870a829302a451f4125824a0b140eb4125804e0b8c09782a306120c2c1bb8125045e052419383ff07d10526171812f0292030406e422f85c60224097800101a60344093822f0ca2) (q (ReplayFast.packedGroup 6 0x2d4400f8b731d9a03f43c244d18076007c0a88293052a2e845af8a4303c612de1cc877c866f00ec00f833705260a545da44b3803e094c3de8777120201cc51f8aa7156e239c53b44b1815200ea242c29714710cde01d801f16da0a5c6534333803e0ccc4398b72866722cc00f8886856f02b441a41ff803e111401d825302a2315c5a887c105263f82097c47f06d23e7c7714091815a317a01dc091007602440ed8e3f03fd02460ff845b03fe117400f8253066e12143e581ff012204bc3de8333086212543e284cf056d12760dd81b913e90cce19b801f04a61ef409787bf03fe212c3dc833316ee02ac2188cba812307fc22f801f04a60cdc3df81ff0906149c048845d02a230dc1a08d6c866f127425984b1066d12d640d83330fb912c60ff846109610cde00f849d09660d04225877d066e1e0a259c45d03fd127622d81fe890b117c0ff43678ef61e0418f877885031df43c183330ef107fe097849d003e094c242848308fe134425a82810f8207fc14c8e5483ff007c12982810f8212dc097847f06ce12745b081ff0ece3b9c410854120be208a140c49d025e134425a828102a212cc0a88429092630ba0ffc01f037206ec0ff838308e1134623f8fbe896b04bc140849d003e094c5bb844b197610a43e04281890611fc7c883c8825f04bc22e84d10502127400f82530906054423183c9096a1f0422583a5007607d43c244d1850232e44e084d0850304bc2418efd003e1114268849309f904be00f812f088a134427e84930501134600f844504a62de426882050f810a0624e801f04a612d43e08dcf089504be24e801f04a604bc14084db09fe1f0421589c116ed13fe00f89c1089513f624e801f04a605445a988e716a1136e2418ebb19710a06097848305021344242847f1caa127400f825302a2239c25944d1893a2de414c8c6e850304bc00f82530f82124c24e8151185a10ac5a9412f82a2117c230845b138227ec0978c2d092632e2097c49d003e094c140881b0f7e112c2a0881909b604bc24784d085030a0409784db003e094c24e84e102a20cdc27dcc2b09ef123465f44e18f7a1ffc2a087fa89b7007c0a88571060e0c3c0f9808902e10a0624e801f04a6134426d87bd0ffe150428e85130ff61eb43fc8281118d136e0a88337092230aa268c15115a230da261cc2f01562d4a25bc01f029e04845e644b5884a10ac5bd44b389262d4a258c0e3095f0bbc049449d803e054461c848d19c911de7c88f0088e311c423b8ca316d511de14a8293175d11c66398cdf05322df221bc4371d8d11667998ec683d329840f48f7a88a70ffc0a1870886770ff482a833a8897112c6368fbb16c9112e229844b05323312229cb77052a2e62227c3c9078613ac1f8444b852e0a4c647443788f60f1a219c433142e06e46044433837a0f7c4e5442f955202344c4442d88b63efa213c01f1b511076253839f06c9106e65b85771965104e00f883a882300146f9808504263aca207ceeb080a0f2c2ef8f0084e318a4138440789de2172135c18104d50fee05483f981462bf21d6c37907590f361bc83cc87bf07040dd89e487a7327c2ad8c9a879b12d419043c5971a0f1414c829516e90f166cb8b62876f02a463843b1814e02b40558abc875f029c57f43ad9b0638d20cfc19f06250dde055883286bf02ac2e741fd86be31c205dc0bb133607f4523435f81522da21a8c18b031a0c4a1a5c24706250cae0dc85d71bcd0c9e0dc8371004621da180cfe5096e4072011c5e70bc2169c30985d100a60c84011815885c713a42b3850a85bf002c0b342dd8922284216dc0eb0d810b66204884a859f0e440ed8df2859702944da42bb9aba0dbc70142b5868e19b2159c3d7068a0c8a158c5d50bce3632157cd7f10ed0a761b88fcb1e9909d60038edc84e7003c81f42718c2a355a07cc2e901f109be7b081df026a0f32136c50f09960f2c777426b86f207043708f2c84730e640f38d80846f11b422f810e844b00842b742179c8201e2102c20519ae10ac6634205884e10a466742018402089452d4201a09207840f38c4283ff21bc1a589e1052e27aa0fdc9a1037229420f5c20f04263e920efc1ed04ba23a20eec26701c5075e29a8353094506fe18588b48027004c47041038566040a03ec07d050505c61d382b0829b0f2c0a6416f85d2369a099c2e50265055e18c86768263003c606412f89ce3f8a093c9111215049629a84e70a120b2c7f2410583aa085c7024049862a378201cc1bb0baa179c0ac815d036206bc13981ff046a08e416b8602806308cc52a40278382393a00fc01f025e009c6ca8039037e012403582e3024e00c44388116806305440824027807206fc024806b0062007c171802702a211fc22d8f9103ae049c44d804f1bde041408b404f86920d440924039837e01240358039006204bc171802702a214f423281f50e5e1c1c3be878709ba1e3475483ad1db63b62024c02708c600e400f812f05c6009c024845b08ca049c6d5804f011f02241748092809f05440a781f50e9e137452a8ab1037629da024c039003e04bc171802708fe053c22d846503ae049c0248f911b563a84272874f0e0e02243be878d061607ec11082e505461a6c07883af0262172c2cb808f008e221405d804e820b0ba47b140bb932e06e40dd89a280730b8c0ed81bf0112) (ReplayFast.packedGroup 6 0xc4c0c28106844300ec00f8461027e0a94189810d030b025c09440f7869e007401d8037027207a4113868d01ea007c0a8847f029e06141c4825706060c2c0b88117054a09a42c2829b09ba03dc155869c830b07a4113868d0076007c0a880470cbe061410ec2a504d23c9c0874185895603d40a8814f052207d426e8171022e00c41ba4025804a060c2808001065a03d419e801f029a15cc255814f0a061a3401d821d056e01042508221097e12f4189813f05220614836890301d604a20c2c22713f603d419e803b02a2011c32f818503ea05c416b81b705c3029451841b781ea054411781b7046638bc57781e115c106de00f814f180a06dc5fd8c19181611545e942d780020cb407a814f01fa0b5c104878d0ef20d9c3bd87811c5e1df42c388f907520df216bc001065a053c16b828306ce292a16bc151046638bc51481e3144d0a46148803a856f089c255868d01ea00ec0a8814f006a125c0d381e9062604fc0fa811702e2095c023865f06ea00c426e829185da08da018c0311461095e23f814f03a23bd2113c0f5007611fc81b421d83061404012814f0a0603d401d8ee50cbe1c7404d80f500761c7409c833d02a207d408b821d1536123452e421d81ea00ec38e81510916124c532402581ea007c0a68573030614040a785030d1a00ec00080d1004a04a40ff821d035a125c11080430626027c09f80d701b9087600f85730002054401f82e10942368418582691b8907fe29a818283d303d4313803a835b11fc02d805909910096000814d0d1a00ec0128043034e0c4c09f8195821202de22d80de804b00ec07a814f0a06060c28080b712061a3400080d1065a007c0a6857308fe00946d0821d092e244c185806309920a941c484390219009600084a11bde12fc25e8065009a00920a6c14d0075060e01d801f0ae2053616882c520a10096012893481eb118c07a814d0586060a062c14f03aa03144da80a5111d060e01d813908ba04220a6c03b003e04e407a80e305ce0a92090c14d02421e6a0a3c79b0f221dcc3a881ad113104ce421810e825f0c2c18782a48243053440784f91015040e3cf87910f361dcc0ca87a90f4e053416b8451020503d601d845d08d6043a062c47f0992060c8324073803e0c2418682a4807701cc090803b018a007c1d280f4824300ec062801f1b9e03d207ec2270f5100ee062803b16a20a4c07e40c580e6050c062812101c601cc0a180d68243007c12980c500e6120c1d183a508ba41540ff8db10f8104060a88e3881af12bc04440c588b611fc7c880c507fe07fa062c01f04a611943e5807300d6000423388dd0266173434485cb0c5e17242ca85c70c56118c062877701260c2c3de80d7099e1f1427284ab05de1eac2c3830705ca051c22d87c10076096412b857b0a7e1f242b88fb709ea1eec29883a906ae11243e3839d06f616c424a83450f71035e00f8253018a1ddc231846701260bbc3d5830908ca1f2c00088dd05ca116c23f8f9100e601ac26886890b9a04ca062c07303b6031406d83d4818b076c039801f04a6031436480d707a903160728dc480e712c45f5807316a212345b64073896201cc0808121018a07a2090c01f04a605443bb81e104122d6a080c4b10076007c1298151148628dc14a877703c628fa07ec03b003e05447f08b5081eb124c22540c589063bf2039c03b003e053c097807302020a440628bd905260a5c07e844508c227ec38b80f50dde0ca4060879704662bd2062c2910202007c0628121088a0ccc3f94121803e2dcc0a78b430076094c24189fb02421e5c6f584e107fe4162090c233046a2aec1f28b6e818b0a44039801f025e00ec0a882950242290c5af81e10efa227c6ac82b7106a27ec19b80c507ca1e5c11a8bb8866f00ec00f814f04962b141198796856f02b401d429180e6007c6e7844b020200ec14882b7052a290c1cb8ba0856f28e41cb8b668523007c1498297192a0e5c53d41e98076007c15b40fd8fe60404039812f00760a4c07e8333096e1c5a080c10108fe0da4039803b003e0544218845f08c2116c3ff871706821fc42258beb0efa0cdc0f4820907ee0a442428a7a820311fc1b4836500e604bc00f848302a2116c1a0843108be118422580e304fe2fac19b84dd073631140808499092a149c134830b09ca3edc2fa83c506a620f41f589290a120f6c43e84d70f01040625a84d7050101ce00f82530f7a040423f836917d61ddc01d80010862117c230890111ba01cc326410197d610a400f845b1096094c000810111ba1ef401d877700e628ea214c42908ca007c1298001020212cc46e44d1803e094c3e0803b090605442be857f0a7e144412c85150f92315c3e388c7078d12ce5f584b2885305440fa801f04a6120c1e487c1066607fc3bb81e309f9040600f825308c21f0409784b7066611b43e587bd0906035c06a83410f7e14bc3d581010a3a13442148d3b1a9d13465208397173d10a647384291a6512de24180d7079104be00f82530002054409784db09a22fac25b87bd11ba1ddc48084610f8241cc27e8ca7192610ac5b644fd803e094c0f08a3f154e239c55b44b7825e12dc19b44d188da119406f44b78076007c2688b5109fa0a5c64a8a7b1d9a12da26dc12f007604ac06f845b08ca2fac259833709a2136c14b84fd96ce28e410484b689b7))))) (q (q (q (ReplayFast.packedGroup 6 0x607a808f009e2fac0098341006202dc113817100760354237843501d609fc012848302a2053c13485270002041c03e801f013a143c1a48073028e01341058117050206ac10481b6813b053c8404093811e03d4009834117d600c405b822702e203ac170401f80fa02dc06a803b0002041c0098483009e054413f82690a4e03d40478beb068200c4113817101d611fc012801f029e3d147a0891d0a1e045c05c822109ba131451580d680fb02dc06a803b0026120c027815104fe09a429380f5006211bc21a80eb00f900060098483009e054405b827f04d2149c07a803100760354237843501d6007c12b8dad047a0a94160800100fb14d41f640018026120c027852701ea023c5f58341006202dc113817100760354237843501d609fc012814f0a1e0d2403980010356013411781b704160824140404d806202dc11380eb01ea013c0478beb00260d041108a2b0f2603f454d4001806202dc11380eb004a000423f8de900c6131c1c4804d018901ce07a808f009e2fac0098341006202dc113817101aa11fc012801f029e125401b84dd098e045c52a8ab714ee2acc7fd8ab0809f02dc13f803b01aa117c087810904ae36b2018c03101ea004c1a0808f016e00ec00f848300022184039804f01de089c096809301c640f4087811b04ca0614210845f0626149c5f5811702e201f4196832f093612541b584dd04462adc53b8aa7036a3fba03ec08f004a11fc0a7838910ca132c05d80fb0e9d013e12b8073002600c443080b7000204b407780e3009e36b40694073802600c443080f50682023c05b80250076007c241815108fe053c7a580ef0182089c096821d01260424071825708be0b9c7de8415013e05c429382a5022e0b04110807306a6369424a83e7076a132c03e826280e7054405b814f082a00c404780731c5e14d403e407381ea004c1a0808f0f2602b454b4031802602dc01d80310272038c384827f017a030404940318026120c04780b7004a03d401d8151029e04e456480e30e1209fc05e8101207a024c11b8307061606140e8803118fe105408b85090242040c52b807d1c5d00c605b802509063b9414580bf0a1d004e05b80250076120c0a8814f08ce116c087810900e6095c1618c7f01f2004c2878031082a102c29d84a28063004c205809c8027023c07a80f9067a02dc232845b08ce007c01d810f1a4e089c0098117044205c408482c304ae053c060812907fe0fac49384e509ba00c406bcab714ee3dac558409d811e03d407c833d08b6119c00f803b021e349c1138013022e088412b8073021236b448380d6802702dc113808f08b6119c00f803b021e349c07a847f08ca03e419e817100e604241618c7f04ae00940a7809f013a03dc0d5801320ae016c265840b07fe13941f584dd036e035c52a40f9816e116c233801f0076043c6938257011e03d407c8651022d03e605b8227011e116c233801f0076043c6938465081205c4205807302120b0c63f82571b5a00942418151044204f407790570182224c07c850f051604845338259157104f604780b70812116c233801f0076043c693822704420ffc20580eb202e035e01d80b708ce116c087807302120b0c63f80f508ca007c693808f004a120c287828b1456048407e8ab2811f03d401d801f011e119c22d80891a4e043a047c0f50076023c09e810f0112117c56480f50906035c2974257803e04ba047c0f5007604f4047422181ea053c52a8283149e29341ca877c843b26a401d41ff803e053c5f38c1b052a2f520f4c0ad112d02de09680b6835b2c6c0cac48f167d03de0a782cd00b2148205bc03b003e02dc084810f058603da0c2c0f501363a5c04440f7854a0b9c06e4093a0a200ea012c093004a11b422f80f68307313c2458c66829b124c58e4137814e2c0a012c025025b04e401d4025812603dc012848308b6149c08080e281ef00ec00f8109021e0b4415240938076024c07b80df08b6043c1738dc481f303d41798755134a06e453b40f7826e00ea049c03b026e007c18385710ae6009401d8093025a03dc07c8107021e04a421a88a307d503e609680f7003e0c1c2b9803b05ce038c1ff845b07d60424451812881ef04b4113801f060e15c4185830901ea00ec24180c107ca240c083810901f20b9c07b412d844e007c183857106160c2407a803b090614344fd8929017e06fc4818107021208f407bc2ed08b614ac09683411e3602b40b8409386160c2401d848301de013c28680c1020e042422d82e701c5013e01d80bf020e042411e8f26804b03d401d801f02a2053c3468503030614040a68573004a12544fd822703fe013c049865f0e3a026c09c80f706160a4412b81f506c2376426e811702e20dac4d28a7714aa2adc5548aa703723fc207bc03b0272007c0a8821c8127013c012801f029a15cc0c1850101ea00ec000809308c2119c09f8341054a0d4c086832f070a04a2049c14d003e15cc012849b092a1a3407a803b01ee0a9418981070252024c7c281ad044503de01281ff044e125407a815106160a4407b81e903ea045c26e8a6509220cfa07bc04f004a125400f814d0ae603d401d809f014206b4481404f804a1a340ff814f0a06060c280814d003e15cc24d8227092a00ec000804f01ee034401e8221030a0c2c12b81ad0329061601d801f054a) (q (ReplayFast.packedGroup 6 0xd72135c0ab094a03bc18b822106d1009e0558f73015609ac06980ef115a0aec73e83a506e6009c16b43a58152331a135c0ab04d60d141b4c0a90651098e2468262868b13b4080426b84d60da2168c491143909ae05480ab15020d1405480ab062e0b44135439d89222cb21cac4911a650d1605480ab06890df61f480d0868b129418b834486f70c946af884086eb0de46e44369815603ba1b3c0ab01462c521b2c49317ed0d5e2498349891a3472013c1c10dc2009a1a2c2210653124466a421f814a2baa069c49301a6382c1cf832901a6110c7058653043e045a140c48d193105462468cd281a7034c194815109520c640b682210c85054614081508653124c194433f86323f14221805f800a017c6db43299f820ca219bc0ad066712345f2432f88862242194c48d1cbd0c8e2468c8a860b3b2403c43038bce35d2180c0a711190bce2468c0a85d702fc4c442e583c2179c7ec42e181522bf216bc0a912e50b4605480ab014602fc57e40d38926034a15dc0a919a1034e05580d2856f002402042ab83c23f6214dc00f044d0a4605f8b0484d727cc6688caf04d625ca140c3fd1df5034e24680d2820706e4081815c81a7034c131c0a919a5045e2488d2081df02a465d40d389523bec2168efb092202a42028cc2811f101454f407d87ca012a039c017000900ee03e807301a6023c7c58f61017205fc0ed80ef0076045c13180ad17563b042f085d1014a2b040948f6d174d098e296825516ed045e2968f6103b62d3c5a48b47168a40141ca8b4a807714b413384ed020200ec14880ad1da22e8a01dc03b168d03be069807d017220dc5b4407d80fa03bc140407d81de01f206ac11701a903be1b0807381de098c03942919f322df2131c0ad04ab122c5bf40ef80e603bc06980ad0a5a2dda07bc1ed1cc103be03980d5091203ba039c07304aa2e240698b4904c60a2c5bd8b69175603dc11a8275174d098e04784ed16d2098c145cb910507122c5d24263862e3f6c1058ba284ab01cc05c80d2833335944e140b9880a02e20b8c44d190501ce03980fd80fa0a02060c5d50be6056c718822a80fb12242478b9480e705c406980c101fa01cc5dd807d176e2e0c11a8b7101ef0a5407b8255045617b42f785d11ab6056c6bf8ec081ef05ec0be817f03b6056c6bb8ec080e701cc2448b8a80e703f406980c1011e01f42448b6d01ee2dfc6da859907220d0c03985f3176a2ec414a8eb080e7184c6b2832300e60d7207bc25502f6066429d851f0a36145c2018db508d22302060c263018203dc5d440c181820a065cb848b17650306209808f09120302131c66102e32ea42448ba481fb2d2c2448b4c81a703f406980fd16b22d7407e830516aa042e2458b5a801b0c54006800481fb03f45ae810b092602ec72d4129862a074432283e7024a12ec80e410b81fa2d74246826311562e9205ec8ad069a02f207ec171106605c40858b5d011e0a0409480fd084a3abc756839106860d7430f860d0cda1b32140c26304eb139c29a8eaf081a3fe20b8cb5d02e2098e2468493172905c618281508217042c0b8883284b3003c0274171821605c42e741ab87a206aa000c0010821095e0008dba8093000402442378002294a117c0010a89089e0008edc844300046c8421f80023f9a10ec0011b95082e0008d8a8413000470d41ff800237ea0e8c0011bbd06de0008db8835b00046f141858002121a0b8cb5d02e2023c246853d036e2db4246818507a206b20dbcb6d03262eb20d6cbad11e223cc0d5cd5d0073184c01c4193837604f20c2c48d176105c600084ed094a3774094c4931cb504862058dd482172d74090810b17122d245d3868b000213b404783171b1604a45d14151891a2e920a7c36f0072184c6b28d5d06423bb41ad83d707b20eac334412991de23b429e8b691faa00e2085c00116ba20ec330810b0252023c0a3c36f081d04b60f08d8082432d740908b49025a1a2a09ec36f06020f2c15d8dc10ab208b4794412d800213b418b8d8b17462e947fb8b6903c625540dd8fd91aee393a090cb5d0cc204b4249812116ed04b6000831b1b220f946f2854d203904a62498b868243029455f4117815a123c5bb41039aee35d2080c001062a362a07ec0ad170903ee1b78e7a81f3001c02740f7891e2e4207ac1591faa1752077c0ad16fd035e00084a51b5103560568b8281a702b45a940c5815a26f2060cbad016a2db2015c0e102fe00aa05fc0011bb502f62738535043e128c13e890c81770d34756409d800240b2047c08f015a2de2049c0011bb9023e04780931736027405cc4ef04ce3c0422f852e816f0d4c778408f973e023c2478b8e813b2e6c0478b8f080a123c5cf409396ae023c2498b8e811f2e6c0478305173d023e2448b9c80fb13ac41f4073879610847ff404f8002367a026c267205d00ee2458b4a8063000413a4025812e064c01e40058002001200fc0ad18b5004e0528ae0800300ec00980010272038a000c0f5009e023c5f580b704fe00c40098341004a00ec241814f01d603542378227086a05c4000830706160b9c132824b020e04a400f84dd01fa139445183eb0a1e0a2c105812105d606b43de823303fd007e05b80d500760004173810704fe00c4075814f060e092c07a808f009e2fac0098341044e05c423784350126045c07b81ab036d) (ReplayFast.packedGroup 6 0x15c4263442d894e3ee2201ce6d08060c5c6da845d1ffe11ac0ff844e885313bc0c24417887e379220ac53b093d10462448c76881b30142448c068813332c2448ccc847f0e441a1885282d308fc0b443738152053a038c66306e638d40388e64816f063c05b41eb861e07aa0dfc309037d100621f8458804b001c01242578636095a013c153004d0f5e1eb8c3287ab0f5465943fd97a612245eb43f79826122460843e7852a06e444543dd8a5a2fa42448be487b7135476743d7891230da1eac48919690d262448a88855f12244fc429d86e20a7472282ae867702a401d430185ca2242138c49309ed045e249811684c702b40528b1481f338cc669402784c6009c07c831b0882195413882e5800a031c6db4271892609c407c80a504c639c4330849105a10aee0dc83711b8109c607c8493057505460528b1281f303e418a807302a108c60568c8682a3054401380f90462124c0528e79162908c6056815181f20c540398150835705b4249901482a30c040a840f981f206ac11882e504e202b42468cfa84e3034c13880ad05020d5c0c08259053a123450c4271815a09c2172c0ad091a2622118c8df035603e4118833b0926060446c8491091a0d241728e4f0baa13dc12c8fd51c220dc44fa4349894a32fc18b825904420a744fc432986d60ea2172c1bb093a096465e4001826a0002118c231092625944b7825912720b761b881b91c2217542f38f708463034c4b841ab81f20b741728e8109260c0c05280d304e22c54575831703562c9c11881bb0ce50c0e052894e85cb0b7407c8263004e124c65d8711081a0ca216ec49301f2009c13180ad014e2be4388840d09222c0a07cc49305ba03e404e834885bb02b407c8493013a13da135c48b18e907660568cac820710ec6db40f989260b941ea810304d6029465d80f913e5040e02381d905ba31ec5848233020633ea16ec21f014a06e41b88b151c220c0c59441d9995e32ec63881d907220b721eac2e507aa02b405389ad01f22be21eac3d507ae029c2468b0c87af02b4053837103722be4708830316010f56053848d15dd0b9606983ab01a60b921d5cb21073b029466342e5814e02b457d426b962a03e44d9426389260b94330826b01a6098c01d42e581a600ec05484f685bb334c4f981e306e206e46e342d7834e388a135c0d301eb02ac01d40939296368c4be40278926009c0498361015a124405280f509da123468e885d1631056668d885d162d03d66908da3163901560528ae8804f124c02a80f51516034c013803b02b2196c54740f582b2024c02a80f5014a09ac089800f009e2a5a135ca2f0cc228b207ac15904d6034c013803b0126015416e82d701ea0b9433089a085cb06e41b88fcd04523a5207ac99f152e06e41b8865508e60f2c07a8a9c85af056406980270076024c02a82d7014a28bc367849114690b7616e849315290b76056865b154509ae02a8159092629bc3308a7282b302b404940f5846a370202ac49300aa0564069809301ea09ac05680a50756003c089804f19d109ae2498093092202940698027007609ac73881130cc20b462028b1c84d70294056826b001e013c155c0ad069109ae58a831703562c9c11882e483571294110839c81eb02b424980a503560aac0dd85e10ba2393c07a81131a2203e44c241ab814a09ac0898d2f1a2212940d5426b9646104c590415980aa05640494231964e3f5458a4159815a02942498158841311047458e7082b30564007804f0412321a089c00f041103d64a680f91625015604980a50926034c013803b0126044c118805504d602b407a89ff13fa39c42008413140a02d450040f581a6009c01d82dd0cc20c5c04e893b03020b4421980f5142d0b46252822105a10b765048e71080a0b721cac4ed041509ae1358493140d09ae05686611429015611881e10126034c013803b037202b413581af0bce17842d386131aca1744248805509260e547388661076b1014678439599fe33a42768eaf062e082c1c885f719f109ae04980ad0926034c1ca84f1091a09aa1cac0d304e312346984231812602b424980d3004e00ec191865b050106ae056831704420e52089c09301a6009c01d8113015a26cc7388405092226e2089c09301a6009c01d81ab03c202b413888770bce17842d386131aca17442488055161241ec588405583720dc4831815d00aa0c941908447046a08c408984170c6a0f721d5cb050cc22c22138cb2109e220fc2498b128357024c24980ad02b32ba43308aea817b124c63640938926024a05dce871975024e04980bb150a29f45358a8303c606ec7ec85e10ba2393c456894281770cec04980bb09ee02f40d5815902a106ae0d582ab037617842c985d11c9e0eac4b9896d09e209c21d5c2ab0bce0c5c0ec821d07223f542fb89ec8357198466840bd8cc231c205dc0270a7a0da427b88d9017a02ec24689191236336465981ab19c102f60b680bd091a33640c98cb2875335841ac4093892612941b484ed012613da1b4c491091a338a1a6cd7b1fb10cee06988e285af029451640278926009c05482bb891a26da135c83f1a250566278834d067503fe1b88f88804f124c0558f7301a602ac013826b01de0e941db81e10152334415581bb0bc217440ac8e4f02fe25cc00381d910720e4404580790b56178c31081b301fe))) (q (ReplayFast.packedGroup 6 0x1f0c054820481df0d7c1db80ef1cfa0a6422a85e71aca02a466986cb198d0d7e0548cd685c3000c06280d51cd200ea06ac0c5000600b416c8319036e0352145cd1d0912348206ac28b076e0a2c07785190b6e39f2062c00301ea0314016825905c2000c113842d0742409c004833d068603dc0508f2b01b605ec0bf835f01aa02ac4dd886906ea2daa06ac0ab10d2384a062c0c5000603d2062c02d00060ddc06a9029001e02ac41b85b70189035605580d486ef0ef470e42e1805a000c07a9029002e0dda136c34710a5000e136802d0092000c12c844f05860b3c6388cc7195e0a744f942cf8502324469a8d31142a0a542c8848902fe3e2c69942c3897a2f820efcbd117de272c1d68c088007000c170802c800700b402482c3084204d4136844f08ba37cc0ed839d03be40f414782cf0006184428c8d5b0366321a167cc7b19ea0b3c68044ff9976134e2458cd2889f00b418c80bf036e13fa208c4331c250b661de8bf684db09b416c82c2858b104463a426d805a113c0ef844f015a09b44fb8be50b6e31d2136c44f015a122c6368bdd0b6e27ba001c02d036e120423e83190232003c0248135117a40f415282bf05820b14001806904da0e1a227c0ad089e144c65f444f815a122c1d5c48919850e8e09a8267120d0b8609a82e083bf06dc2408119026a3bfc7b08267207a077c48682bf0a6a000a091c13502450e7622e871c86c7345c5088c8d064e2602170c2c303fb116c41e41dd88560a642bb83630bd20e4426981db067a146c461402d8a62077401682e1158100b6016853103ba0e8c1ce81fc8747334c605844f0a2210b4698439d805a14b427081dd005a14c41ce83ab050214821cec42d073a122466a8fab1a810e762938baa83bb00b4298839d15fa0a040ee8b20873b00b402783a3073a00b4298853f850214ce6698521891233521cec5310a420e72298c3b1005a013c1d180a7015a14be580852b89122c0a290c02d03bb0e846e7402d805a39dc1d881dd005a39dc01680a707f72c642448b1c805b00b4295852107f600ea295c02d0a4203d2294c48f15e5148629081dd0a310b0e09a82c31bf90b3e67f8cfb059e32ba290c52103bb04d420581dc8a43029c056851f891e2c0a1b3c095000e00f2016c02d0a3e14841b341d186320742293cb2f1a86400466b452599ca029459e4521805a0ec228fc02d0a3e122c73f8ba48a3f00b424580a701562b0a1b3c3671721125624a83df192d147605280a91581146e24c81788a33123c28bc48b1a8d0ab61568aed038226aa28ac0ad0a17029459443a3806613da016c02d06320e8c10e84f6874740a41d1802d009a006a1d1c02d001a13da016c50b005a397c68e402d8a2a00b41d18ea68a2b142c0968511015a144e2478ce28a232ca46698c991a7a3eac6a4450d967632946a88fab1aa9142e24585039d1239da27ec0ad026d00b6814813509fa00b427f450193e60cac63844ff87461c72016c3a30c4e00b422d884889fb043c161c109058621e415244f9821e36b408444f7826a099c77f906889c304b425a84031c9112f61408c02859f0a5425e82cf0bd11376253839f1e1d136e25f8040899f184c43d44bb863608742028135036e1c2223bc4351e010c0621f847685bf118c2358708825b122c5f2812d09160ef418084ce8413082416f4301897602a483d803a825b122c60c8bd3077a2f941808a5509b630141cb8295091e305c0528ad31eaa213c210812d1791136e2478c17097702a45a5843f1ea90c062458be5077a0c0425d831b0152029401d8ad303ff1014775813503fd12ee24584ce860312ec02fc05f060112fe20282671f1637dc061447b86aa10842208239052600ea0cbc4051ec23e2c0ee82f5032d0d8e2bb842b097d017e18d843f00bd030e277840501863baa180c31b087e0c041e183c708f63e4202fc05f07460d8a26bc13907fe07fc1e144d5891e2f2a17cc00901d640bc0cd8ef904c224bc01e403384ce3d847c584d505f200cc3a9813503ed074625381d089ab099c7c5803301b9065e1fa81968057099c0158f8a89a3213c26444cf891e305a1dec48b17ca122c1de44c989de099c2028992897f0a642a444bd852a15dc2a444bb81522d2a25bc4eb10b912d647f80a5015a2b3a243c11b020d0b760568280805315b4014423f9d5a08fc757428188060a0416e89cb06c22fbc1b885b30922100c1408bc7060714b460784891815048e091817885bb0a042018317014a06dc567428186c20a042438303096a12dc0c080270806123425d82dd0806286225dcd010b3a27fa25bc403187e276c1b881b9004606c41148fcc896b121c05284b50806123412c8b28896b100c18b81b715bd12ce0db8b26860722b4201831712c625e416e83028503121c2018c2308060a02257c1b715d5121e1b08487080612bc259829d0a5a28742448a188967100c2968cff0963122467d44af88060c5c0db80a50a5a128e596848916510c0e49d81b7060512560d68432890f100c228c52d08a112162448cfe890706e423fc3711c8511b618b85da88bf029456f4459815a2d6222ac1b903610ac61588d650cc5114664c8489193900963a980250625113e1aa833a889b33742448cd8888f27e421cc48913ed0f6e14c842b07b615221f8c46508d20d0216fc3f10ca906760ce82de8863) (q (ReplayFast.packedGroup 6 0x2a420d843d0abe28245c881b91f8a05741b586e0883710f44be437f86fe3f12206c97f09122602077cfc1015a100c140852d01dd10261bc8e4a87fb06e40118e4c87ab12244c6405580aa0f5463643f780922be21eac055073b0e742968c76877b14b4290423199e21224676405584620154052840311ed0ede1d3879906c73f3c54b42498492047a012c0eb1fba0092118c3630462028405680a916d20e7e1cf8e0a814302b4050423184620d8e1b18403087a32121b1c40306aa0d8c054803b1b46195463c8c8b079629bc1bdc37106f50d8e201811313c50cd600182a3817200820d7c4cf1905048e0528b368043000c20181d9004206bc1aa833b03ba000a010c0210546000a06ac48f16690086001840301aa0ca40d78355067603540d780210006100c18d833506c633b40528b19036e08dc0918a0d12fe076c1934363804206bc1aa800308060c6c2448cf1014a2c740db82370246076c1b1433588060124137c0a507f5035617081af06aa0cec0d7802100060c6c19a848b077a06dc11b812303b6123c06a826e866b0cd40108eab114a012409181db091614947608375091e17845118b3b0ba236ca19ac1af06aa0cec00181af07c20c6c1db829509160f540db82371bca048c21081db1b020cd4247826f1ad6288a1eac48b077b123c0528b3a876f122c2478d54875f0294576435f88aa28920eec3ff1ce106be0d7835e83b307640ee43859a5612246924375891e122c6a9435f8006100c18ec299204a344a0d7c003035e0a8e20182a303bb077466142a3880607662478489197d06be02f8403015203f2010c003080604b41534003804214b40018021106206bc29f80ee835f000c01081af063a20c44568317015600ec1518004835f008429681af00420b741af83d4835f000c0108831035e0dd41a281d8858b33d41408cae835f008429681ae84b302b45ef41af8006008441881af04b234bc16e8cd084b306bc00180211062028412c81af06be0084001883101de0a047ed8cae84b306bc001802110620b0a0d7c2c500420dd416e8c73058a00840d7835f06ea0b74658829d13ea09641d742c580420dd416e838505890e762448c74870b00840d7835f06ea0b7400180b51fb632d21bac003004220c40568408835f0fdc1fe8003004220c41af840d016a2fcc270836f04b227440de88ad06be2fcc01084e104b2000c418840d0006008441880ab1c8a00ec0d781db02450d7e1b0802086572f341ba8bde8653322c2448c8c854f2ffc2448bfa8527012c660426f8916123c683425d891e3272105c48f1a95061e2478d3281ef123c67f4021830e008427f4033809636541e583288043061c16c825d00420e141378ce91a22321c4908923000614f41058a090066347c1b98d1b038e000c252901f09da03dc15383130ad2131c1338f8b092e2432019c18704ba008416c8385190e09bc6748d11032600cc68d420b9a22000c19580a50c522c54831842104160cea137cc87000613b4755810113923ec212ec187040a0e140c382d900420e7413783bc839f0cac1b8868e838f06d40e381cf04ba384a137c3b708220d7c24585631ec23e2c0ed817f02b6174c6ad81b3051e0a4c153826f00750d7e2458a1906be0dc42da85d48823122c67d43b780660eda07fc32b01fd0ef60108187074500ce80f803300050ede001853d076e0e8c19d80f1091624b44958d3d19f6053c6a243b78746122c1d2cd3d032633ea1d1c48b1a610e760c382d9070a3aac00184ed020212547d84385830e0a2c0c3851886bf06e40ae848b0ac50cfe2478ccc830f02b40108003030e0cbc07a901f01ee0a9c02683131c520d7a197c3ab197d061e056833f004209ac00180e701ea122c0538b01065e099c7d989f681cf122c289403381ce00cc0c384f686ef123c66e437597c636745f4433f877a2f72171c48b1995058e0b18ae88417407c07b82a7062638a41054187a03e03dc1538535062609241714163962e02d458e4033830e0dd41d18033026a0cfc00281070d76389c0b14375853e38a412e8a3c86bf04d424384f6854703dc09a83cf117a38a418981070236047400d40e781ce0a8c2b480e7057e3ca219fc187026a3f7445e88ae865f03dc09a83cf1c5240f2170c48b091e329214cc48b091e34e206aca23064e2642010c0d509fe03540108d1d000612a418c84891d7a3482105c11b0219008606a82d9000612a418c8519091613b480f82a7193240c407b820b0626158c69e8df9113a06ec1478ba50042155206ac377205203540568c6d197e0a5c4f7800f1d0d0a5e0dc8e130912099c66140d581560ddc06a80ad00060a5c19f8254852f40a414b8009091631d45bf8975196627dc7e2834706560dac30a8320852f0cbc1d841df891e31da0eec48b19c503568148017076240a400b8eab065e000a062c3850c89021e20d8cb4805b123c64040038006031406a802d010d03be69884891a65021e01d8445014214b404340a198e20a04648408787e2021c1d2828119a6077466a40879a6a0a0466b402d81aa00b412c80c5044e10b41d09027002e002419e834301ee0284795808701b6076c0bd81df02fe10444f28c9718f60f7c1ba40d585c2000c06280d5007603bc016420589163262077c253088a03bc0db835f040a31c4648829708561f0a102c4450532) (ReplayFast.packedGroup 6 0x32140db8a07011a17fc0dc813d0bce08b411a85a71c26345402883e500ae044406740a1814a02841fd413d8bfe06e46bc41338cc616a444140938046011401c80a9015a098c01d8d230126321c09980eb0232236c01282bf20a104ce14a826301d600240568a09037238340bf83931df1024e0228039015a348c0118d11015200ec1318c870126282408ac11920a221e415282c1061e09ca049c0ad12fa098c2ff81b90bce178470985a70ba2099c710815d1a420dac1b8855f0c8a12c2011c0450046024c05480a5022a04cc275843f1bca0f2416884891631024e01180450072024c05480a5022a04cc21f8383027a044c58b8ffb15d104f614d8b1a82670a6c55f41158536098a07fc381087e10042318f3081fb0a6c1f68d7c8127029414d8b1e8047011405480a5015a008c04989bf1362105c50440938126036605480d91bca10fc077c0b901f9036607f826e812702b464381b91c26099c0774023815a02940548319008a008c4df89b1141210fc26b4023808a00e405280ad0126036418c802301fe1afc13380050186168207fc04d0141008e05480a5015a024c18c826f0d7e03bc19481b90bfe1034709823101fa0984011843f02660dac06d840081df02b414540d9814a02a4024826315d22c6c55f8ffb087e3d0c58b40a18992098a049cb1f1a46021e4278d2d091234a202ac1c106f2014a022c05502a2015420180d900aa011418b80a7036e14b42974045808a028402a80870a5a03bc14e8446810f015402280a10072100c04383610589021e0438361195a27b421281b91c023bdc659408786c232da022c05508060364050803900aa01140438093053603fa049c1150a5a04f44fb84dd012633642d38408827b0abc1fe848906d60de420e8cdc822b25d4244852d12ed021e0438361014e0a6c57b4087808a026c08a836113da32cc0dc808d03ce14b41f8808710b621641fa8f3c822b0d844b640ff9c66029c296852a81b30ef466940a1873a0156050805508060c5c01c80a5015a0a0459081b7059d015602a840300720364022811501fe02b44c480a516520a6c50c81b90bfe008c1b58379083a34f208ac403015a0d8467d40ff880602b46a440d9808a0364056852d014a12242018b2d131a0a6c50e83fd06d60de420e8d4081b302b4296840306c21212050c4030c9a100c05684890a5a2ab2047c4030141015620180ad08a101167b7819b205e0d3c06c8045094200c48364039811e00e45ee8a49062e015407f8115036e138208acbdf17b6100c5f089c7022a2f8c75b8be707a20dec5f24115895614b419540ff88062f84055839f1689015601c808f06c22f7201cc08f00aa045453e81591956064c65c8039197613c42098171197900e602a8115011e29f40ac8cab032632e407f89ef007232f46558a7d032629f46558293077632e478983a701560ea45bb836b027a076436987ef038e3b2c1f7413d8066071c0ec4039922a245c29e81bb06de02d4661813d19820f440558039064903fe0c98cb9067632f414980fe867706e40c98cb9016a0cec66183d1027a33020c9c193087a32ea0c9ccbf03ce40c4660831907a2064c2f38fd903b20e5465e41938c26064c192429387960f44149433b86f2213419241938ad639720acc08f022a29f402a831502b2064c65e86d3065d064e452896f19720c547898ef31ae627ba0acc08f022a10f465d80a707ed045608a835500aa100c18b808f02b20d841628fdb19a212940b1cebd0a6505662968115062e023c02a8361014e056465a8b03053a06dc4fc4159814e0c5c0ac81b709122c020acc159053a10e20acc4891965045604781150a5a100c29941518a5a0d245424115811e03bc047852d01560454244839f16fd04561cf8b8281df332c244852d1999024e641844c811f03bc04780ad17ee104c04780ef015a2fdc02a8a4d08362fd45fc84f117f613841cc847b078e36141e58e7317d9023e077809300aa106c54a80ad152e02a401d8e7108262a6405a808e8127106c0778055012602b40ac84e906760454452902f1df23a9467482ef1a22054468d856520ba3e141b1803282a302d40c98d20822b03c427a80470a7a054420980d70aca098c08c8d11074e0d8c37881150ff905460a880a502c60dcc05a8ed104ce34820acc0ad0126106c077805502a205640038ea5076a3b4a0acc0930836015407780ad02a205642098263036e0ed61d38d1d06c60ed40f383f50efd056629e81631d5605620b1c0a5022613240b141519a22044c0a843b58abe3d941db433b88360cea1b9cb1708e6346a049c41b01de015429e80ad01260ed45048a0713fa2334465841314160dcc2158a0e876b03bc04980ad00aa106c0dc80a9014a00ec22783b5082610b21dac1b9085a39c432a83cb01fe33ac05a83b4889f3444589831d909e0c72216cce908fe34720acc923124233a468f83731a35024e05680ef012628240528da31361024e056841b01de015405480a5007610b40498413062a1b4c1454093914a024c22784f11ce221740ac80b505a1113e68d83631de510b668884d9162510ae05a81931421106e077841b015a10f454b441b81de106c056843d17ed106e20d8427863212a4213441b815a03bc02a841b087a0c6435f82628837106c21e855f01522e447e48d1b1bf20a3c81c82628837)))) (q (q (ReplayFast.packedGroup 6 0x1754247815d037210cc3698a1c80e301c429e83970b5a35941ac835d089201dc04386d314320234247898c810f285c046898680ef01e403b81e50b8901c60dd80b5069a05740ed85d50ba6169c6b28d5b00e23d8450e4075862a2c844c281b7142a06e404681711a6101ce18a807303d100a618a8d7311f608d4011801b015a32441cb89e512ce02342478c9d1f163d840bf81db060a056a00dc045004601d4014843f087a021c00d8383012602947aa811301420352049c43f0706024c05280c701e6184c0898c831665031e0898950812710fc1c1843d1a1a340c7d58113161d006e043843f087a0c640498235019e3d54002801b018e03cc07e813d091624fa07ec48f1329033e11a8f55019e04f42458a02819f343c2448d088127021c21f83190126033c07986111ab63d54002801b018e08a4247835e819f3d542e140939eaa123c6854087887e02940438f55022614a2043c087046a029421f83190126033c07980fd094e0c0417040fd8c2a175c0ae82ad018e0012079c347087e3df419083cb06d610da063c6150c26175c060815b051e05fc086810f02f6031c06d83c2819f3d544b5848912d1024e7aa802c810f10fc7aa848f195100a603a8045004600a445f8087014a02b45178aab155e08d414d813d1341021e45f8fc506d602940568a2f151e25145558347046a0a6c0fd8dbe80530c640118087012600a405280ad019e122c04c40d9836e2cba067c2350916352409e8a18815724ec09e898e8053024c11a808700ea0c6401180a5015a31ec2578028813306dc5944029815a0c644f28967011a0d1c2cd8c97094e06142798f8b02fe00a2049c023015a122c6a24087808a0c640118443010e08d405580991f92024c05280ad096637e41478667091e2cb204cc2351f8a0dac2548319014a02b475e80cf013206e438040cf929e0f5417540ab89520c640568ebd04b9024e25483191d79021e0228fc506d601d401188fb010e024c7e480ad1a7d024e18c80a5015a08bc67e803914360c8404681b91cb1021e02280751f8a0c6404381b703d1021e255838e80eb011403a8b9304a2008c21e85f501fe021c11a80930142048c09e82ca81433fec26480a50137123c5a0409397260ebc11a80ff03aa2e4c21e80a5055a2bd4112855b116d021e5c980a50992065203ac075014a02b40248a2e80eb021c011804500ea02b404985f5013608d40508d43027a03f450b40a19ff602940248b2e8137008c0228075010e02b404985f51a9a34fc7b58fab00922caa049c3190952110c7e28f4306d60e042198093046a05742ea85a71d7a388404cc48f1439024e75e820a810f22fc2fa80ad192e011403a80870bea02b464d823507a603f40ea89e507be02341128857116e16f404c4087917e110c7a18fc507020dac0568c9713ca326c1ef8e21046a3f4a03ac0ad014a01244a74045808a01d412a802280eb0114011812b00ea024c02280230136021c05080d90156123c05c839719ce0f6c67140ab82b202d405580b9196902ae1cb83471c11021e022809b00ea024c01180ab014625cc6638caf15fa0e5c1a38d6906e20dac1b789f3010e003c2478cd51ec23e2c0e38211013e019a04dc0450046026c05180b90092147a04dc0450156134c0114075808a008c03a80f300ea0c6402280230662033c051809b0326129c0c281c189de07620c9c29b15fd026e0118045012601d405080cf0632056404d84a7030a13bc073409b84a612744fa81d508e2023404d885482b3104c05c8376819f008c02280750146033c05c829b0a3d033e022807502b2008c050848b032602e40674193811a32cc43d8e5700a905660118075008a028c5c980b90a3d01d60228159008a024c01180ab12e601d414d89f3011a06e466981718736079c10b8e4c812701140498b6082b302ac540412b81562a04079c0b91f0d03be2458a8481b302e419f40cf891e27e2050c0b9091e25da049c045004602ac63880b903bd021e0558cd080eb02ac1fc4051891625d2022c0230662011405480ee808b008c05480ad050500e64c5834719f900967da8e171c95008e012802317ba029456680ad17ee213c153402580460f742018023015a0c0a011c025010e044c011804518da27bc0dc8087004a29f465f80511972120c01c8e4280a3008c0228c6d13de06e453e8cbf1c9a179c2d385e30b56079c04380250636014404686bf12dd01460288075022204ac079867f16ed021e0118045004a021c264832e810f008c0228025197e065c1d5403986d63cdc6554025808a008c53e8039198a32ec72e80a715f231b40498cb9084a0284655808713de046408a80eb004a0b6c46d83cb058e11e46b140a19976331465c8425035a27bc0dc8cb9197e3c4c0f38542812731b40538af9053627bc14b8cbe810f109483181b91c01008e022803900462a8405280ad145a2a5c427831b036e2a7c4cf8a6f027a08d42448a9d01b205c454a40238126021c02280a500463a9405080cf02a30c6c35f40cf95d226c40068b0509062c62050c31b017e2c4a043c045004600e4049831b0142033c0438151052a05646f28421047206dc0b8cde5084212dc4278a0d052a401c11841598072011404980a1010e054418d81b702b208d409e884f142212245064159909e0e120a8c84f0651033e18d8d1912f6) (q (ReplayFast.packedGroup 6 0x161421a83ff027211ba014c52308ee14ea012c017015a029402682f90945006e01180170066029424582f9032e01c2004c029002e008c00d8025001232c4639802d19920e5c0e78ea513e900b66398031093a123c7d88cdc801300a4012801b002e008c01780450012320c2d386131aca03ec0168ea513e100b61bc805519b60c84192808b01660d0c57d819b056d0026637839706de03ec6b486210c3e066c77c83430b5635c430681db1aba01e404580410012001c572802d13c101166358cad072e0ac475289ec805f00a4012801b0046005c0188077066209ac24589f7033640bc77c81db05de07dc1d6821303b20d0c26d402d8166336a012c01b004600a400b8025005a00bc0528ea5008a0e5c0a88aed039e26d2022cb23109e2142017c02d06620e9c0528ea5071a0be40ea82ad09162c941cb836f117500b601680a51616213c2478d04805b0294752802f008a0e5c016884f091e2812016c2b1109e00b2022c84f091e33da017cae7160e00bc4d74025802e008c00d82f90916065c21e848f0a19006e00d8029002e008c0228057004a123c0268cdc804b01440dd8c831aca03ec0124051809a077a022c045195e3344638803113e60de40cd8ef90a02320c0ed86150b4e0eb476f832519b60d0c04580b30082002457e4045814e0c6435f804d0a3d00e6245848f009a338a00dc0230052005c00d80ad00720e5c022848f00a2381c0268d4080a3013464e404599f231ec0dd8074807301cc648401b802e0c6401180ad0d7e123c052821d15d62cb400d8fb08067005c01180ad06321afc245850a805f0e5c158402b87f22dea014c8a5002d006e1ef8433192d005e011801701de008c00b83310066008c0228017003600bc0148051072e01dc1a3802b10a6122c66989f7014e0454580402b868e0e5c01c804b09160f2c0158cd280730d1c1cb848b19a633841e8802b8c2e0f044234029808a00a40178023002e0b8c19884a706020762014c02f0036005c0118029010e00ac01c80e68057039c1a3848b19a6338415a860f0b3e102c0154087804601de2458cb280af31ac658848f03763ec465a403983a20b8a00dc0170036008c198803389a20762017c0170046123c2458cd919c63e6463a402980a2008a012cfb1067d006e01180170916334c0248e32802f005c011801b0071005e00b8045004600940148033072e13ac052848b091e00bc2398de507ca10841ae861f0c4a18a42e885f10cb2164c03b82951d82151c0ed85590a1e08b4115817702b500ce0528033072e122c247802f00ae37941f9842106ba188430c8339010e0d1c2688990810f122c63e407789a23552019c4eb10ba122c0528aee8053005c0128045004600a421f8de5014a122c247802f89a22cea014c4d1053100960118045005200940568397005e0294019848b1652104408a80768067008c00b8029004a00bc05280ad072e021c019829509162ca432280c506d617e450c4033891e00ca043c023002e00a4012802f014a02b41cb848f00660a540438d671c1a0dac0bf86450141021e0dd80868067353c0948b2e805f008c00b8029004a02b41cb80a5011a00bc245848f19f6351c03b81c7006500be052808d0916123c017408d862a035c18a83970916026469e898902662862017c3a50a2d00960148017008a008c0178024810f01245934025815a029404380251642045450a81b91c26123c1338d32804b02b418c8025094e406c28c4025863202b4052848b011a0a544c48cfb013234f450c837900490236680898f01b2350c0d78a1e810f02b4052848b00922ca2017c0ad0052008c00b8045010e00bc1d14087815a109c039cd2f1f32061a017c4430e7a382a014c023015a081200bc0170052008c00dc48b09a23e0200bc02300360e5c02280290636005c0178235014a01cc2458087011a123c26881b70126073c51140939a1e04f4502408d846a0e5c0528073091e13445a0895316220a5406085e50c260662043c023008a08d41cb848b010e101c1f181131bb2123c1b583590c3e17440ae81b91445021e11a80a500e6123c26881ad168204f44dc407386360eec078853d09e2122c0398da3091e061425284d11a0e35444998931029d01ce2688b3b08261904598402f804600a424580a51672213c1ba40178046006c1cb80290636029426880170a5206dc017848f190209b44f44017804600a400d80a5035a00bc039801707c63764196848f06d60d0c4f483cf1cf6023431d862101ca108a039c529004501c62478b3a8037008c014801b014a0cc4245831d164900a60118029007302b42458aa88053006c0228023005202940568071072e00e411a80730822122c049808681433e2c596409380460cc41d38b290132003c1e788eb0f31021e1cb8077839e286203ace1304ce03da039c235072e31ec039896700ea17540ae815b036a05fc5758131150e05e203ac34706621794309833905663df4190848f07b20db4093890f0c9101ce1cb8967068e214c4f24039804601c41cb8029015a01140f4803919fa35a4429836b1436046400782a880e302b400d83a3004500a6011801b008a03c418a8029014a02b403980751ae60e5c11a8315091601c405580770baa123c0ae815b037205fc7c58a1c80ef16b46b2835906ba112450c808d027a01da038c23500e2) (ReplayFast.packedGroup 6 0x52c13b858b05720622039c1f50636182c37380ad14c1019e378860b0ff9018618b8319074e051c01183150ebe066c6df80a0808b06d402c80cb019a08b41e58120807f01fc76580c0806702ec003803f007a126401980af00fe0c6c094831508fa0c64023801d09360184032806701fe04647c284c507d21594222804480c3001c01e803f0936069c05d849900660f2c0bf834300fe0c6c0948315062e0c64023836b07d20e1c124831300c2236c08c8131027e08b40df9051036a020c147819b021a008c0a385bf01410186057831b02520074039804586360c640778c57103a207c36c86ad041a0ee413c86c48067001c01e803f015e01fc18d812909020c64023801d0066033431d849b0a1201140308f17088a315c40e881f0db220143b486ad040e0ee4068404586360c6402380ff008a111462b87e5103a207c36c88050d5a0ecc10680d184f210642d740bb863604a474e80e1000e034405d40e19ade068c23180e081a30c6c18a82870a720df205dc1a900fe0c6c094802306220c5418c8007007a127c27281250176032c0688f5900b60fa46ca844518ae06ba05dc27b0175049646d803304860fa2090c829022f3ea461d40ed9cde035e22f8c2e81830c6c0948100817b1e7439f81550ec502ee0768dc480ff01fc07b8317017901fe05d809500fe030406b81171ade047e2358082822f0c6c0948007022e09940ba81f306ce03ac0f54117822e050420580e2822f0c6c094800703e604840f540d7812a0c6c0948e2b0c4e11740db8dfc81830c6c18b8027015a0d9203fc0bb012a0c6c09480c100fe03b406b80d9026a00aa06ccf35010901fe04a807e81af067c134407f828601fa060c095063604a4075836701b2119c03fc07f010902ee05d80d7015a0c6c18b81168037030400d40d7862e035a06ccdd5201a20f205dc48101b20c1c184826501760934125890705ee3fca05dc0d904ca054405d831b062a001c075837c81b306ec0e780d9023e070a06cc1bb06360c5406c8313038e09441f5812481b312040e840bb86360c5c06c80ba83a3097c0768537121203820e7c1bb039e12040e3831304be14dc48641c781d60c6c18a8007061a09241f4863a823f03ac08f831304be14dc14641c3863602ca0ddc1bb05ae025c0e18007034e071a0ddc1a7061e001c0e18097007a071c18a83111f0a086c075824d063206ec1c38064837705c418a856f06360fbc011806103760c5418d8899039f03dc06cc31701b1071e18a83190446019c2718386838705c418a847d0632001c0e1830f012e083c108821500ce3d3c218838683870c6c09481f083771e743f18811101212b411d41b785d20af415241af8f421d140aa8768834709fc13e8366833f0bbc1788082833b0c6c18b8319074e29843bf410d8336359c60f8dbf0219066e5e28dbf1879066670c8c5e832f123c61340e984ee375c07482fb0b75064e0c88f051ca641ac20a4009801206440c9817a832b0bfc8344193801205e417781f7038a217a0c3c18d1e4605920c1c0151d1d051e0a38f6682ef02b407b414788063dfa051c403028e028c004818f153612242688a9e828f028c0048f83031e1342051c17702e2051c5138e71014628da0bbc40502ed051e0b884f1028e217452d414782ee05c40a3876114bd051e0b8817706360e540a38a6282ef100c0b88a6914b905c60288027004505b62018c2e82bb0f2c0258ae28267096c099415b80061344010411b8ad2072c122811b05a5056614282891ba5054627385351219053e05f8962829b02b4624413384c23c52095c4030253063c0014127815a2572086c0031779023e24980510a7a04341aa808e824702b46164115815a30e2086c051179e009c647410595b230ba080c4c30152116207fc10500cd03f607e820f03e60c1c0e980fd870e07e207dce1f030503de1388317080603dc246836919a603e402a8ead04ea027465981b7068633844ba89f707a206040dc85be81ef014419940f38372383a078c49300a22f7200bc051002d03be6d582ed1e71035e2488d6c819f06841204051819e035c24680510a29035e246849301ae123402880f881cf02940568b2c81cb129418d84f11d69033e072840300a2033a072c493091a029406b40d9814a033a06bc403197d021e008808681ab0c642538eb4819f12341c540c789220532062c2e90626070c0ce40c1815a3a0205dc493017500ae1d8851d005502d60518b7a816702cc4648ae4816702b410f40ab863610a2028c03900a102861cb839919d9026600a8226812702b463a408d8232416c333408b86e224948314051811609c4028808b862e19f2043c1c302cd01e678a819e80ab0154201885d09de3b5a03ac493064501ce23081fc802f05b4248801717fd015e2488aca80ab0d84138805189260aaa026c4030585011625290108083054c16e4039863619f2019c00f1f4500c60018bc6805f0cd4004402180420022016c1a302d100a60a980088007000c0044023804600a400482f3178d00a619b80091bfd009627881008047100c004812d1f85005e24984d48013008c0968025002e065c01180091f0500960048025002e008c0268f86801300240118039002d006e7428cae8013006c0118331074e02a401d8017004a00240cd902f1df2104c17781f70622085424f80291e9e))) (q (q (ReplayFast.packedGroup 6 0x163c1ad4025822a318200ccc51091631a200ac15f02f62e040bc401388060a046174009802602b40048331094a0054016902b0442076200ac07500120cc40218012801301d40048015094a009418b822107ad005603a800900261294016902b0442064400c8e8d002a04da00cc3bb09123a3400a80f8802701d4252807d0026002403c902b0826058a009c41309a60cc403e8019094a004c81588a91d7a01042748059009e0cc4729807f031e3c14177871d03ed01fe0c783a71e0a118c7e88e631de101660208191031e00642218e0b1f8a01842608167002a0162009c33100ea1294009407d80ea12940168079066201f4009c013063210f4110819880fb00b403c8075007901e603a8025001205b203ac051004e034c03a804d03ba0b6203ac051004e034c12c802700a205dc0478bcc804b0094615407384b611d2027c1c50097062c42f404180220734804401380820024003848b0025010602080ad001203940274041894a010405689db063613c40c24041806a02b4004812d0032012c61f8371008200dc2da85d5108a4132025c00906621294055800e8083012c1e5800906e20c9417e86110842356c3118f391d260a3c22a8c2480131294020831704420022000c31700020cf2037c0ad13b500260208009080602b462f848918b50026037840300063adc18b80190cee0024820838880df100c00181830806000c2368eb7094a01bc0c384cb0ad2064a037c4030006072c095813302f606340ca404180820092030c3531e5d01662358894808300b40c18040805b000c18d802c8083098c00c8208804b053401280e51785009600c8c3b015a312421e8655006a0f2c6108025057627640038e2c804b08d402c807d006d006618a837f003200b4012806100de00d40398041062a0064016806f00c20d84615404180820532039c01900921382030c06100df006402a8027004a12d2030c315003200b41a2802500c2123c62f4061862a00640168345015a0182016c6d300410066012806f003200b421d8073023601e409f810e80e70a7c150807880df3b8402880ec80db0c1c17882fe80d313c442e806789162b82032cf11093d00fe201803e80bb031c56e405995ba08cc615404f8916316a019c0f71855003e76b80fa800f04640078131009e04e4019903d02121174097809f000e0ba40444007801e00cc098811902720424027903d025e027c089845d000e000c76a404f8876046409c8108801f0164183800f0cce0a84046400f801e044c0038003036a0a6c2108461207a0a3c032836b00ba013c0d5861b00e9017602e803480cb0164230903d05d211740198119001e37cc154405d8c36413202cc139001e013c0898007000601640da8119207a042414782c1054a10842218171006a01748264059823221ac16081030549001e08c80071b6e001c007846108ba40f402c816b1e163afa02cc461207a116c21d80070232072415288b90ce1001e0078119000e019403181cd035a0a6c1c340078536001c0d683871ebe00cc807400780b2027c00380be80c3123c61b405d828e06c42f38d6500c20d7202cc119001e019410c8eca808b100c8264043815a00fe615803d891630ca01bcc65186a00dc201848b189900de0568c5c806b048c6298403188e122c62a4033843a001e0038047003a0c5418d81290066054c0288035034205640b48f09019e3c1c01e805900ba0fbc57182870dea1b5c3f1873f101a115c20f80b101d100d60198069028a00d4033803300a20c6c0948073028e0c5418b8319000e00fc0a480dd120e059c01b805d07d6011403087d10fbe0c7c3f7403f8632051c18383170bba010a01ac067061611f40198051063604a418a84810632118c07180df107a117423482e7006a00dc1f5803f0aae01fc7af87d70f8620141c383c5063e1f92033c03300a20c6c0948073028e0c5c18c806701c60bbc1d38317063201b2033c4630066014418d8129028e120418b847d0632119422d806f00fe019c036c0610efe1aa4036871880ff155c0878c5680df1fd4391806f0d5901ce04a8141033e0362034c1a5010d019e019831b0252227c062404380860184056819c80870c5c18c8c1d185a30ac1cb8c3303ce1dfa01fc4f901c500ce18d8129062e0c640038033007e0e9c04a80430102019c0f581f3033e3cd2033c317063200fc1d380330086020418a831b025203f474e809500fe1384003806700c60474125845d07d6043c0db8e2902ba084405e4067862e0c6401f83a7062a0c6c094804301fa020474e8f8505d2016e22e810e80870c5c18c83a7012a047a01fc07f063604a40198317063200fc0a381f500c239bc0ce403f863604a400380951ade021417a81f30c4e07aa019c0eb00fe0c6c09483170632001c05d8033012e02540a3803f008605fc02d806180c2311c1cc8c4a80c30e6c1cb8c5480b7008c02281f5062e0c641d3819d0fa2016c1b5831f0fde018446d80f480c302bc02380c900d2363c7ce84f50a0e12ac033405b8fbe016c26f80ca808b07d418b8319074e051c18a8c3d040202843bf403f862e0c640198095074e01fc18d8129028e008c04b80bb015e0c540038047003a0d0c022803f06d6016c06580cd045a0f2c1c383e9095613d412485050a0e0c4c16a8061022e373410180671e2601cc36e882b0df6) (ReplayFast.packedGroup 6 0x641fa8f1f01b60212008c001015a099c297400b80423c14011400780460084039818f0002001c008824700160014015813505be0222008c00700e6000412782bf059221ac002802a800f00140c8816500e6394c00582cd000e05bc000886b0055001e00388bd2041001e0028073000200ac00a8e25002200a40438027000e009402c805b027500a6462817d00160b24031807b020d009e008801502ce38940ab8087004e04ec1a882c910fd009e008801502ce009c164846b020d009e1a8805900b5006e00080050035006609781911ca63c14174823d00320a92012c61d0695001e00881cd1e16001c790824f057e0b2482840238042008c000802100a239ba011c0050002014406b402180021382007c005000202ca006c00d000a003a00fc013003b0014000850280070014001819102f23a8479740198396059200bc0050032004c00085150a061224296801680330074002848d000201b2009c0130926006400ec001015a001422f4019800a004c24980010209004e002800320ee004a00bc00501cd004e002848f0002004c59680a519a9004e247800109f9003e00080d6801b39bc000c0050002060c0014001800a00340008051001e03dc00b88ad0026006401380ad0502261469a81810b39006607b8051015a013200bc001001e03dc246800d0026005c00280ad1ffa400c7bb4017800a03dc02881e1009e03cc0c080ad013a2622009c001001e123400280f7015202b450c80071749003e0028001091a024c64c4001800201140064001802e0034007801300020de4002807d015a137462c40018042003400b801d001e02740008147003230cc1fe895c8033001418b80ad003e0ff40a74013801a005c00e800f00420274000814702a600d4009812706e206e400c8e20800306e4000803506e2391422a828f10d637f408884210059000602383a1000100860028100803b0014057801d0202001c71e8024803b007400680170132008401a401986e216946b886110c3e0062010c005047e01d42448e46803f001400f401d977e0014056803080330c941df9062802f012400c80171851006602488df002f012400680ad000a30fc246806a801b005c0068493015a13ea00bc00506ae0036002800d0916010c62d400f800a003c03f89d4801f0014037800500fd00366108033029a0016007800d000a100c24581d9017230ca007c493001b003400780171e0a0082007c0b9002d003600b80b9002e003400783e1002e003400782570042100c00c8e831d4212e40b090088033063c030400f80420644032804b02ca09ec2728414801b003400b8403001a001405c832e801b001400c840301e200f4017804108060704017801d0916063c007840312ea27dc1a381d901aa064466581d71ad61084782800d0791007600780768033124c0a9802f09160014619400f800a003c0468493007a003e0078153054600a2007c00f1dc200ba00bc0050119003e0078005007d003e201800501e1003629180b6801707b40f78312800b003401c800d00a20294201800515ba003c00580c307f5003e0068051014a100c0028e8f15b90016052800d00a2019c052800d063600140c780c3091601c2006c0a90806003401d800f002e2d5401084bf044d005e201848d1729003e00680a9005e124c085400d814a100c00c800f001a008402e400d88060064052800f159a00747aa8421087e11045898b1f052a00345168239163100362018f55087e2c4c21084bb08a626c4803800c801f0c6c007801703fe008a00bc00f080e001c00e8019080600dc7758f5507960f94210843f088208dc00b805513fa33bc1f38cf280ab100c02a89d903c6283202ac2fd1a2a0f9c68c400f8042100c007401d803202942018ae9000e278c00e8c79006e308402b84031dd63d541e58421087e0bf46424037909e008200ec40300aa101c0108c208033124c00c802f014a01a200cc01d005e124c0ed80a500be029403c803703ba08d400c813d0916020a02fc31b00462b1c040805f1be6001c0248035072227141368bc080f313ac382401d8926007401780a50636020403c895b017e2b5a03cc0a5011601e44a488770bc21744422803707c23794239895f084210fc04790070069022e052823700cd020656380bf12ad00760968493005e029400e806995ae001c4e98069183e101c0cb406980d200d421f8f55032d01a61b8840f032d0076249801d005e0294045843d006a01a4040848b064e020a040c43d006a002432a844106362b6c620808105ca21b4051408b802e00bc245848f1352319a00bc15b011e06cc2f085d10bce359430985e30bb2100c00b8961091a25fa00bc0a508060c6c045809100462b340ff80168123060434081728117100c5e18add000e2764422803707c213ac6f28c3b011610fc01a408f852a023c00c802f014a100c0488183163d024605284d10306026a047c295014a014420184931306112c58f8c01000e06040798a12811b100c27d400d88060c6c0068290810f08f4453408585be0d02032c06503223a0c20a40659d060192041c9df000e2b8203cc079126d020656d800713ad01fe003810080cb0634032407d89ba30c203cc007129101d60488c36804b276c0038ade80330094201801880db145407c406b880633ea02cc30900d9013e0358022805b)) (q (ReplayFast.packedGroup 2 0x8400d8005000600440008009164e02946684009801200040088005002e2bf2004c0050002063c00880a5001202d2001c4ab002a0d0c0014015831e00440008015000a0c5c33b8e66802b003c00283ad002a06f41bc8321099a18442d2842f00a5005600781bd07990046053801080130c5c33b80091ca6) (ReplayFast.packedGroup 0 0xb800101ee003a000c00d005e054c009801d06c2007c011800b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24408 : (runProg 6 (evenMask 217) (s24408,get4 s24408 0) p24408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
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
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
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
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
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
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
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
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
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
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6693 := (m.poolC false [54, 58] [15] 0 0 (by decide))
  have Z6695 := (m.poolC false [54, 58] [63] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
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
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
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
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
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
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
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
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h67 h69 h75 h85 h89 h110 h111 h114 h116 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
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
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s24408 := ⟨⟨⟨⟨⟨⟨(R u65 Z22 65),Z4650,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1210 32),Z6996,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2229,Z7538,Z2229,Z2229⟩,Z3613⟩,⟨⟨Z346,Z5158,Z346,Z346⟩,⟨(R u96 Z1446 96),(R Z7121 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u113 Z2518 113),(R Z7650 u85 85),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3881⟩,⟨⟨Z647,Z6389,Z647,Z647⟩,⟨(R u32 Z1639 32),(R (R Z7244 u89 89) u119 119),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2984,Z7753,Z2984,Z2984⟩,Z4192⟩,⟨⟨Z992,Z6854,Z992,Z992⟩,⟨Z1957,(R Z7441 u89 89),Z1957,Z1957⟩,(R u111 Z3249 111),Z4394⟩⟩,⟨⟨⟨Z159,Z4702,Z159,Z159⟩,⟨(R u96 Z1247 96),(R Z7027 u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2295,(R Z7569 u85 85),Z2295,Z2295⟩,Z3663⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z5416,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1508,Z7144,Z1508,Z1508⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R Z7678 u85 85) u119 119),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z4006⟩,⟨⟨(R Z718 u80 80),Z6573,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7265,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z3032,Z7780,Z3032,Z3032⟩,Z4234⟩,⟨⟨Z1029,Z6894,Z1029,Z1029⟩,⟨Z2016,Z7467,Z2016,Z2016⟩,Z3357,Z4452⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4749,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1348,Z7080,Z1348,Z1348⟩,⟨Z2340,Z7592,Z2340,Z2340⟩,Z3738⟩,⟨⟨Z498,Z5861,Z498,Z498⟩,⟨(R u96 Z1547 96),Z7195,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2776,(R Z7702 u89 89),Z2776,Z2776⟩,Z4064⟩,⟨⟨(R u75 Z767 75),Z6735,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R Z1817 u67 67) u115 115),Z7292,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z3109,Z7825,Z3109,Z3109⟩,Z4290⟩,⟨⟨Z1114,Z6941,Z1114,Z1114⟩,⟨(R u9 Z2096 9),Z7491,(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3456,Z4534⟩⟩,⟨⟨⟨Z293,Z4913,Z293,Z293⟩,⟨(R u75 Z1403 75),Z7100,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 (R u111 Z2431 111) 112),Z7617,(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3831⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z6205,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1580 32),(R Z7223 u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2866 u52 52),(R (R Z7727 u89 89) u119 119),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z4124⟩,⟨⟨Z923,Z6809,Z923,Z923⟩,⟨Z1918,(R (R Z7423 u85 85) u89 89),Z1918,Z1918⟩,Z3182,Z4342⟩,⟨⟨Z1160,(R (R Z6971 u85 85) u89 89),Z1160,Z1160⟩,⟨Z2170,(R Z7515 u89 89),Z2170,Z2170⟩,Z3517,Z4594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4660,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u32 Z1218 32),Z7002,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u111 (R u75 Z2233 75) 111),Z7547,(R u111 (R u75 Z2233 75) 111),(R u111 (R u75 Z2233 75) 111)⟩,Z3618⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5197,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1456 96),(R Z7126 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7655 u85 85),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3885⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z6453 u85 85),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1644 96),Z7250,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2993 u114 114),(R Z7765 u119 119),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4200⟩,⟨⟨(R Z1014 u52 52),(R Z6865 u119 119),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1972 u104 104) u110 110),Z7446,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u48 (R u32 Z3280 32) 48),Z4410⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4722,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u9 Z1260 9),(R Z7041 u85 85),(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z2314,(R Z7578 u89 89),Z2314,Z2314⟩,Z3670⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5434,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7154 u119 119),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u113 Z2724 113),(R Z7685 u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4020⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z6609,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1760,(R Z7274 u119 119),Z1760,Z1760⟩,⟨(R Z3047 u115 115),(R Z7793 u119 119),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4246⟩,⟨⟨(R u116 Z1035 116),Z6903,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u48 Z2032 48),Z7472,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3380,Z4466⟩⟩,⟨⟨⟨Z261,Z4770,Z261,Z261⟩,⟨Z1352,(R Z7084 u89 89),Z1352,Z1352⟩,⟨(R u48 Z2350 48),Z7598,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3759⟩,⟨⟨Z504,Z6061,Z504,Z504⟩,⟨(R u96 Z1557 96),(R Z7204 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2783 u114 114),(R Z7707 u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z4078⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6751,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1833,Z7404,Z1833,Z1833⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7829 u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4302⟩,⟨⟨Z1138,Z6950,Z1138,Z1138⟩,⟨(R Z2135 u73 73),(R Z7497 u119 119),(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3463,Z4546⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4923,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1408 u89 89),Z7105,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z7629 u119 119),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3866⟩,⟨⟨Z591,Z6315,Z591,Z591⟩,⟨(R u96 Z1600 96),(R Z7229 u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2924 113),Z7734,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4138⟩,⟨⟨(R Z933 u114 114),(R (R Z6825 u85 85) u119 119),(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R Z1923 u69 69),(R Z7427 u85 85),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z3193,Z4352⟩,⟨⟨Z1167,(R Z6980 u85 85),Z1167,Z1167⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7520 u89 89),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3525,Z4614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4668,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1232 96),Z7007,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2247 48),(R Z7557 u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3635⟩,⟨⟨Z378,Z5209,Z378,Z378⟩,⟨Z1477,Z7132,Z1477,Z1477⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7660 u85 85),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3978⟩,⟨⟨Z671,(R (R Z6477 u85 85) u119 119),Z671,Z671⟩,⟨(R u96 Z1652 96),Z7255,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2999,Z7769,Z2999,Z2999⟩,Z4212⟩,⟨⟨(R u116 Z1019 116),(R Z6879 u119 119),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1977,Z7454,Z1977,Z1977⟩,Z3322,Z4426⟩⟩,⟨⟨⟨Z180,Z4733,Z180,Z180⟩,⟨Z1312,(R Z7049 u119 119),Z1312,Z1312⟩,⟨(R u111 Z2332 111),(R Z7583 u89 89),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3708⟩,⟨⟨(R u9 Z460 9),Z5438,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u32 Z1522 32),(R Z7163 u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2750,(R Z7692 u89 89),Z2750,Z2750⟩,Z4042⟩,⟨⟨(R Z748 u47 47),(R Z6693 u119 119),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1765,(R Z7283 u119 119),Z1765,Z1765⟩,⟨(R Z3074 u52 52),(R Z7799 u119 119),(R Z3074 u52 52),(R Z3074 u52 52)⟩,Z4262⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z6908,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2041 48),(R Z7483 u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3395,Z4498⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4782,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1357 u89 89),Z7088,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u48 Z2360 48),Z7604,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3763⟩,⟨⟨(R Z509 u73 73),(R Z6123 u85 85),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1561 96),Z7210,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2796,(R Z7713 u89 89),Z2796,Z2796⟩,Z4090⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6761,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u116 Z1860 116),(R Z7411 u85 85),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z3152,(R Z7844 u119 119),Z3152,Z3152⟩,Z4318⟩,⟨⟨(R Z1142 u85 85),Z6957,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2144,(R Z7505 u85 85),Z2144,Z2144⟩,Z3488,Z4560⟩⟩,⟨⟨⟨Z310,Z4929,Z310,Z310⟩,⟨(R u32 Z1419 32),(R Z7110 u85 85),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2461 48),(R (R Z7636 u85 85) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3872⟩,⟨⟨Z618,(R Z6333 u119 119),Z618,Z618⟩,⟨(R u96 Z1604 96),(R Z7235 u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2936 113),Z7739,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4160⟩,⟨⟨(R u51 Z943 51),(R Z6831 u89 89),(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1931,(R Z7432 u85 85),Z1931,Z1931⟩,(R (R Z3207 u110 110) u128 128),Z4366⟩,⟨⟨(R Z1195 u85 85),(R Z6984 u89 89),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2188 u108 108) u110 110),Z7528,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3559,Z4626⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4686,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1241 96),(R Z7018 u119 119),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2254 48),(R Z7563 u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3644⟩,⟨⟨(R Z400 u80 80),Z5239,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1486,Z7140,Z1486,Z1486⟩,⟨(R u116 Z2673 116),(R (R Z7669 u85 85) u119 119),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3990⟩,⟨⟨Z702,(R (R Z6517 u89 89) u119 119),Z702,Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7261 u119 119),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z3009,Z7775,Z3009,Z3009⟩,Z4224⟩,⟨⟨(R u116 Z1024 116),Z6888,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1993,Z7460,Z1993,Z1993⟩,Z3337,Z4440⟩⟩,⟨⟨⟨Z186,Z4737,Z186,Z186⟩,⟨Z1325,(R Z7070 u85 85),Z1325,Z1325⟩,⟨(R u111 Z2336 111),(R Z7587 u89 89),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3719⟩,⟨⟨Z472,Z5442,Z472,Z472⟩,⟨(R u32 Z1533 32),Z7170,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2764,(R Z7697 u89 89),Z2764,Z2764⟩,Z4054⟩,⟨⟨(R u111 (R u75 Z763 75) 111),(R Z6720 u89 89),(R u111 (R u75 Z763 75) 111),(R u111 (R u75 Z763 75) 111)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7287 u119 119),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u116 Z3093 116),(R Z7813 u119 119),(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z4278⟩,⟨⟨Z1101,Z6915,Z1101,Z1101⟩,⟨(R u48 Z2050 48),Z7487,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3434,Z4514⟩⟩,⟨⟨⟨Z287,Z4812,Z287,Z287⟩,⟨Z1375,(R Z7096 u89 89),Z1375,Z1375⟩,⟨(R u48 Z2364 48),Z7613,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3823⟩,⟨⟨(R u75 Z548 75),Z6177,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1575 32),(R Z7216 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2861 u52 52),(R (R Z7723 u89 89) u119 119),(R Z2861 u52 52),(R Z2861 u52 52)⟩,Z4104⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6794 u85 85),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7416,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z3158,Z4330⟩,⟨⟨(R Z1146 u85 85),Z6962,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2153,(R Z7511 u85 85),Z2153,Z2153⟩,Z3500,Z4574⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5060,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1432 32),(R Z7115 u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 (R Z2471 u47 47) 48),(R Z7643 u85 85),(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,Z3876⟩,⟨⟨Z628,Z6361,Z628,Z628⟩,⟨(R u32 Z1630 32),(R Z7239 u89 89),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2959,Z7749,Z2959,Z2959⟩,Z4174⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z6841,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1943,(R Z7436 u89 89),Z1943,Z1943⟩,Z3233,Z4382⟩,⟨⟨(R (R Z1200 u85 85) u119 119),(R Z6990 u89 89),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R (R Z2212 u11 11) u47 47),Z7534,(R (R Z2212 u11 11) u47 47),(R (R Z2212 u11 11) u47 47)⟩,Z3589,Z4638⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4654,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1212 32),(R Z6997 u119 119),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u75 Z2230 75),Z7539,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3614⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5163,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1450 96),(R Z7123 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u113 Z2519 113),(R Z7651 u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3882⟩,⟨⟨Z648,Z6397,Z648,Z648⟩,⟨(R u32 Z1640 32),(R Z7246 u89 89),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2985,Z7760,Z2985,Z2985⟩,Z4194⟩,⟨⟨Z995,Z6855,Z995,Z995⟩,⟨Z1960,(R Z7442 u89 89),Z1960,Z1960⟩,(R u111 Z3253 111),Z4398⟩⟩,⟨⟨⟨Z160,Z4706,Z160,Z160⟩,⟨Z1250,(R Z7032 u119 119),Z1250,Z1250⟩,⟨Z2300,(R Z7571 u85 85),Z2300,Z2300⟩,Z3665⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5431,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R (R Z1513 u85 85) u89 89),Z7145,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7681 u85 85),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z4010⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z6575,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7267,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z3035,Z7781,Z3035,Z3035⟩,Z4236⟩,⟨⟨(R u116 Z1030 116),Z6896,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u111 Z2018 111),Z7469,(R u111 Z2018 111),(R u111 Z2018 111)⟩,Z3372,Z4454⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4751,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1349,Z7081,Z1349,Z1349⟩,⟨Z2341,(R Z7593 u119 119),Z2341,Z2341⟩,Z3741⟩,⟨⟨Z500,Z5865,Z500,Z500⟩,⟨(R u96 Z1548 96),(R Z7198 u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2780,(R Z7703 u89 89),Z2780,Z2780⟩,Z4066⟩,⟨⟨(R u111 (R u75 Z768 75) 111),(R Z6737 u89 89),(R u111 (R u75 Z768 75) 111),(R u111 (R u75 Z768 75) 111)⟩,⟨Z1818,(R Z7399 u85 85),Z1818,Z1818⟩,⟨Z3115,Z7826,Z3115,Z3115⟩,Z4294⟩,⟨⟨Z1133,Z6945,Z1133,Z1133⟩,⟨(R Z2131 u73 73),Z7492,(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3458,Z4536⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4915,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1404,Z7102,Z1404,Z1404⟩,⟨(R u112 (R u111 Z2432 111) 112),(R Z7623 u119 119),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3854⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z6221,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1581 32),Z7224,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u116 Z2879 116),(R (R Z7728 u89 89) u119 119),(R u116 Z2879 116),(R u116 Z2879 116)⟩,Z4130⟩,⟨⟨Z930,Z6811,Z930,Z930⟩,⟨(R Z1919 u69 69),(R Z7424 u85 85),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z3184,Z4344⟩,⟨⟨Z1161,(R Z6973 u85 85),Z1161,Z1161⟩,⟨Z2171,(R Z7517 u89 89),Z2171,Z2171⟩,Z3519,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4662,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z1219 32),Z7004,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u111 (R u75 Z2234 75) 111),(R Z7548 u119 119),(R u111 (R u75 Z2234 75) 111),(R u111 (R u75 Z2234 75) 111)⟩,Z3620⟩,⟨⟨Z353,Z5198,Z353,Z353⟩,⟨(R u96 Z1458 96),Z7128,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u51 (R u49 Z2587 49) 51),(R (R Z7656 u85 85) u119 119),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3886⟩,⟨⟨(R Z667 u73 73),(R Z6457 u85 85),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1645 96),Z7252,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2994 u114 114),Z7766,(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4202⟩,⟨⟨Z1016,Z6866,Z1016,Z1016⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z7449 u119 119),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u48 (R u32 Z3283 32) 48),Z4414⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4724,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1276 u17 17) u57 57),(R Z7042 u89 89),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2315,(R Z7579 u89 89),Z2315,Z2315⟩,Z3672⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5435,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1519,Z7155,Z1519,Z1519⟩,⟨Z2734,(R Z7688 u89 89),Z2734,Z2734⟩,Z4022⟩,⟨⟨Z724,(R Z6637 u119 119),Z724,Z724⟩,⟨(R Z1761 u114 114),Z7275,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z3049 u115 115),Z7794,(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4248⟩,⟨⟨Z1036,(R Z6905 u85 85),Z1036,Z1036⟩,⟨(R u48 Z2035 48),Z7473,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3384,Z4470⟩⟩,⟨⟨⟨Z262,Z4771,Z262,Z262⟩,⟨(R Z1354 u89 89),Z7085,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u48 Z2351 48),(R Z7601 u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3760⟩,⟨⟨(R Z506 u73 73),Z6065,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1558 96),Z7205,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2785 u114 114),(R (R Z7708 u89 89) u119 119),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z4080⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6755,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1843 u52 52),(R Z7407 u119 119),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z3135,Z7830,Z3135,Z3135⟩,Z4306⟩,⟨⟨Z1139,Z6952,Z1139,Z1139⟩,⟨Z2136,Z7499,Z2136,Z2136⟩,Z3464,Z4550⟩⟩,⟨⟨⟨Z300,Z4924,Z300,Z300⟩,⟨Z1413,(R (R Z7107 u85 85) u89 89),Z1413,Z1413⟩,⟨(R u112 (R u111 Z2436 111) 112),(R (R Z7633 u85 85) u89 89),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3868⟩,⟨⟨(R u75 Z593 75),Z6319,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u96 Z1601 96),(R Z7231 u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2927 113),Z7736,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4150⟩,⟨⟨(R Z934 u114 114),(R Z6827 u85 85),(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1924,(R Z7429 u85 85),Z1924,Z1924⟩,Z3202,Z4354⟩,⟨⟨Z1172,(R Z6981 u85 85),Z1172,Z1172⟩,⟨(R (R Z2184 u108 108) u110 110),(R Z7521 u89 89),(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,Z3540,Z4618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4670,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1235 96),Z7008,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2248 48),Z7559,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3639⟩,⟨⟨Z379,Z5222,Z379,Z379⟩,⟨Z1483,(R Z7133 u119 119),Z1483,Z1483⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z7663 u85 85) u119 119),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3982⟩,⟨⟨Z694,(R Z6481 u85 85),Z694,Z694⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7257,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z3005,(R Z7772 u119 119),Z3005,Z3005⟩,Z4214⟩,⟨⟨Z1021,Z6881,Z1021,Z1021⟩,⟨Z1984,Z7456,Z1984,Z1984⟩,Z3328,Z4430⟩⟩,⟨⟨⟨Z181,Z4734,Z181,Z181⟩,⟨Z1315,Z7050,Z1315,Z1315⟩,⟨(R u111 Z2333 111),(R (R Z7584 u89 89) u119 119),(R u111 Z2333 111),(R u111 Z2333 111)⟩,Z3713⟩,⟨⟨(R u9 Z466 9),Z5439,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u32 Z1523 32),(R Z7167 u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2754,(R (R Z7693 u89 89) u119 119),Z2754,Z2754⟩,Z4046⟩,⟨⟨(R (R Z749 u11 11) u47 47),(R Z6695 u119 119),(R (R Z749 u11 11) u47 47),(R (R Z749 u11 11) u47 47)⟩,⟨Z1770,Z7284,Z1770,Z1770⟩,⟨Z3075,Z7801,Z3075,Z3075⟩,Z4266⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z6910,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2044 48),(R Z7484 u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3397,Z4502⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4800,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1358 u89 89),Z7090,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u48 Z2361 48),Z7605,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3764⟩,⟨⟨(R Z510 u73 73),(R Z6127 u89 89),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1570,(R Z7211 u119 119),Z1570,Z1570⟩,⟨Z2797,(R (R Z7714 u89 89) u119 119),Z2797,Z2797⟩,Z4092⟩,⟨⟨Z883,Z6762,Z883,Z883⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7412 u89 89),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z3153,(R Z7849 u119 119),Z3153,Z3153⟩,Z4320⟩,⟨⟨(R Z1143 u85 85),(R Z6959 u85 85),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2145,(R (R Z7508 u85 85) u119 119),Z2145,Z2145⟩,Z3491,Z4562⟩⟩,⟨⟨⟨Z320,Z4931,Z320,Z320⟩,⟨(R u32 Z1424 32),(R Z7111 u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2462 48),(R (R Z7638 u85 85) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3873⟩,⟨⟨(R u9 Z619 9),(R Z6335 u119 119),(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1605 96),(R Z7236 u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2942 u89 89),Z7740,(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z4162⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z6832 u89 89),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1934,(R Z7433 u85 85),Z1934,Z1934⟩,(R (R Z3208 u110 110) u128 128),Z4370⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R Z6985 u89 89),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2189,Z7529,Z2189,Z2189⟩,Z3560,Z4630⟩⟩⟩,⟨⟨⟨⟨Z87,Z4690,Z87,Z87⟩,⟨(R u96 Z1242 96),Z7019,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2259 48),Z7565,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3649⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5241,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1489,(R Z7141 u119 119),Z1489,Z1489⟩,⟨(R u116 Z2674 116),(R Z7670 u85 85),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3994⟩,⟨⟨Z703,(R (R Z6519 u89 89) u119 119),Z703,Z703⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7262,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u51 Z3017 51),Z7777,(R u51 Z3017 51),(R u51 Z3017 51)⟩,Z4226⟩,⟨⟨(R u116 Z1025 116),(R Z6889 u85 85),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1996,Z7461,Z1996,Z1996⟩,Z3339,Z4442⟩⟩,⟨⟨⟨Z187,Z4738,Z187,Z187⟩,⟨Z1327,Z7073,Z1327,Z1327⟩,⟨(R u111 Z2337 111),Z7588,(R u111 Z2337 111),(R u111 Z2337 111)⟩,Z3733⟩,⟨⟨Z475,Z5473,Z475,Z475⟩,⟨(R u32 Z1534 32),(R Z7190 u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2768,(R Z7698 u89 89),Z2768,Z2768⟩,Z4056⟩,⟨⟨Z764,Z6724,Z764,Z764⟩,⟨(R Z1812 u115 115),(R Z7288 u119 119),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7817,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4282⟩,⟨⟨Z1102,(R Z6934 u85 85),Z1102,Z1102⟩,⟨Z2083,Z7488,Z2083,Z2083⟩,Z3436,Z4518⟩⟩,⟨⟨⟨Z288,Z4825,Z288,Z288⟩,⟨(R u75 Z1394 75),Z7097,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 (R u111 Z2428 111) 112),(R Z7614 u119 119),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3826⟩,⟨⟨(R u75 Z557 75),(R Z6185 u85 85),(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1576 32),Z7217,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2862 u52 52),(R Z7724 u89 89),(R Z2862 u52 52),(R Z2862 u52 52)⟩,Z4106⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6806 u85 85),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7419 u119 119),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z3163,Z4334⟩,⟨⟨Z1148,Z6964,Z1148,Z1148⟩,⟨Z2156,(R Z7512 u89 89),Z2156,Z2156⟩,Z3509,Z4582⟩⟩,⟨⟨⟨Z334,Z5089,Z334,Z334⟩,⟨(R u96 Z1440 96),(R Z7117 u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u113 Z2515 113),(R Z7645 u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3877⟩,⟨⟨(R u9 Z630 9),Z6365,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1633 32),(R Z7240 u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2962,(R Z7750 u119 119),Z2962,Z2962⟩,Z4184⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z6848,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1945,(R Z7437 u89 89),Z1945,Z1945⟩,(R Z3234 u47 47),Z4386⟩,⟨⟨Z1201,(R Z6991 u89 89),Z1201,Z1201⟩,⟨(R (R Z2214 u11 11) u47 47),(R Z7535 u119 119),(R (R Z2214 u11 11) u47 47),(R (R Z2214 u11 11) u47 47)⟩,Z3591,Z4642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4656,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,⟨(R u32 Z1215 32),Z6999,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u75 Z2231 75),(R Z7542 u119 119),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3615⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5176,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1451 96),(R (R Z7124 u89 89) u119 119),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u113 Z2520 113),(R Z7652 u85 85),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3883⟩,⟨⟨Z654,(R Z6433 u119 119),Z654,Z654⟩,⟨(R u32 Z1642 32),Z7248,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2988,Z7761,Z2988,Z2988⟩,Z4196⟩,⟨⟨Z997,Z6856,Z997,Z997⟩,⟨Z1969,(R Z7443 u89 89),Z1969,Z1969⟩,(R (R Z3259 u119 119) u128 128),Z4402⟩⟩,⟨⟨⟨Z161,Z4714,Z161,Z161⟩,⟨Z1255,Z7034,Z1255,Z1255⟩,⟨Z2312,(R (R Z7574 u85 85) u119 119),Z2312,Z2312⟩,Z3666⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z5432,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R (R Z1514 u85 85) u89 89),Z7147,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u113 Z2712 113),(R (R Z7683 u85 85) u119 119),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4014⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R Z6585 u119 119),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7268 u119 119),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z3044,(R Z7791 u119 119),Z3044,Z3044⟩,Z4238⟩,⟨⟨(R u116 Z1031 116),(R Z6897 u119 119),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u111 Z2021 111),(R Z7470 u119 119),(R u111 Z2021 111),(R u111 Z2021 111)⟩,Z3375,Z4458⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4768,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1350,Z7082,Z1350,Z1350⟩,⟨(R Z2346 u110 110),Z7594,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3756⟩,⟨⟨Z501,(R Z5981 u85 85),Z501,Z501⟩,⟨(R u96 Z1549 96),Z7201,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2781 u114 114),(R Z7704 u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z4068⟩,⟨⟨(R u111 (R u75 Z769 75) 111),Z6741,(R u111 (R u75 Z769 75) 111),(R u111 (R u75 Z769 75) 111)⟩,⟨Z1820,(R Z7400 u89 89),Z1820,Z1820⟩,⟨Z3121,(R Z7827 u119 119),Z3121,Z3121⟩,Z4296⟩,⟨⟨Z1134,Z6946,Z1134,Z1134⟩,⟨(R Z2133 u73 73),Z7493,(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3460,Z4538⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4921,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u75 Z1405 75),(R Z7103 u119 119),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u112 (R u111 Z2433 111) 112),(R Z7627 u119 119),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3860⟩,⟨⟨Z565,Z6293,Z565,Z565⟩,⟨(R u32 Z1582 32),(R (R Z7227 u85 85) u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R (R Z2890 u104 104) u119 119) u128 128),(R (R Z7729 u89 89) u119 119),(R (R (R Z2890 u104 104) u119 119) u128 128),(R (R (R Z2890 u104 104) u119 119) u128 128)⟩,Z4134⟩,⟨⟨(R Z931 u114 114),(R (R Z6818 u85 85) u89 89),(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R Z1920 u69 69),(R Z7425 u85 85),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z3189,Z4346⟩,⟨⟨Z1162,(R Z6975 u85 85),Z1162,Z1162⟩,⟨Z2172,(R (R Z7518 u89 89) u119 119),Z2172,Z2172⟩,Z3521,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4664,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1221 32),(R Z7005 u119 119),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u75 Z2235 75),Z7549,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3632⟩,⟨⟨Z354,Z5200,Z354,Z354⟩,⟨Z1463,Z7129,Z1463,Z1463⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z7658 u85 85),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3974⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z6465 u85 85),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1648 96),(R Z7253 u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2996 u114 114),Z7767,(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4206⟩,⟨⟨Z1017,Z6867,Z1017,Z1017⟩,⟨(R Z1975 u110 110),Z7452,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u48 (R u32 Z3284 32) 48),Z4418⟩⟩,⟨⟨⟨Z178,Z4726,Z178,Z178⟩,⟨Z1307,Z7044,Z1307,Z1307⟩,⟨(R Z2318 u47 47),(R Z7580 u89 89),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3675⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z5436,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u32 Z1520 32),Z7156,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2748,(R Z7689 u89 89),Z2748,Z2748⟩,Z4032⟩,⟨⟨(R (R Z746 u11 11) u47 47),(R Z6639 u119 119),(R (R Z746 u11 11) u47 47),(R (R Z746 u11 11) u47 47)⟩,⟨(R Z1762 u114 114),Z7276,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z3050 u115 115),Z7796,(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4250⟩,⟨⟨Z1044,(R Z6906 u89 89),Z1044,Z1044⟩,⟨(R u48 Z2038 48),(R Z7479 u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3388,Z4482⟩⟩,⟨⟨⟨Z263,Z4773,Z263,Z263⟩,⟨(R Z1355 u89 89),Z7086,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2352 48),Z7602,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3761⟩,⟨⟨(R Z507 u73 73),Z6067,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1559 96),Z7206,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u51 Z2794 51),(R Z7710 u89 89),(R u51 Z2794 51),(R u51 Z2794 51)⟩,Z4082⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6756,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u116 Z1847 116),Z7409,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z3139,Z7831,Z3139,Z3139⟩,Z4310⟩,⟨⟨Z1140,Z6954,Z1140,Z1140⟩,⟨Z2138,(R (R Z7501 u85 85) u89 89),Z2138,Z2138⟩,Z3465,Z4554⟩⟩,⟨⟨⟨Z308,Z4926,Z308,Z308⟩,⟨(R u32 Z1414 32),(R Z7108 u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 (R u111 Z2437 111) 112),(R (R Z7634 u85 85) u89 89),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3870⟩,⟨⟨(R u75 Z599 75),Z6321,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1602 96),(R Z7233 u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2930 113),(R Z7737 u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4154⟩,⟨⟨Z936,(R Z6829 u89 89),Z936,Z936⟩,⟨Z1925,(R (R Z7430 u85 85) u119 119),Z1925,Z1925⟩,(R (R Z3205 u110 110) u128 128),Z4358⟩,⟨⟨Z1180,(R Z6982 u89 89),Z1180,Z1180⟩,⟨(R (R Z2185 u108 108) u110 110),Z7522,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3553,Z4622⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4678,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z1236 96),Z7009,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2249 48),(R Z7561 u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3641⟩,⟨⟨Z380,Z5236,Z380,Z380⟩,⟨Z1484,Z7137,Z1484,Z1484⟩,⟨(R u116 Z2671 116),(R Z7666 u85 85),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3984⟩,⟨⟨Z695,(R Z6497 u89 89),Z695,Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7258,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z3006,Z7773,Z3006,Z3006⟩,Z4218⟩,⟨⟨(R u116 Z1022 116),Z6883,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1989,(R Z7457 u119 119),Z1989,Z1989⟩,Z3333,Z4434⟩⟩,⟨⟨⟨Z184,Z4735,Z184,Z184⟩,⟨Z1316,Z7051,Z1316,Z1316⟩,⟨(R u111 Z2334 111),(R Z7585 u89 89),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3715⟩,⟨⟨(R u9 Z469 9),Z5440,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1530 32),(R Z7168 u119 119),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7695 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z4050⟩,⟨⟨(R u75 Z761 75),Z6714,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u51 Z1771 51),Z7285,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u116 Z3080 116),Z7802,(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z4270⟩,⟨⟨Z1095,Z6912,Z1095,Z1095⟩,⟨(R u48 Z2047 48),(R Z7485 u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3399,Z4506⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4802,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1360,(R Z7091 u119 119),Z1360,Z1360⟩,⟨(R u48 Z2362 48),(R Z7608 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3810⟩,⟨⟨(R u75 Z544 75),(R Z6153 u119 119),(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1572,Z7212,Z1572,Z1572⟩,⟨(R u51 Z2805 51),(R Z7716 u89 89),(R u51 Z2805 51),(R u51 Z2805 51)⟩,Z4094⟩,⟨⟨Z894,Z6786,Z894,Z894⟩,⟨Z1871,Z7414,Z1871,Z1871⟩,⟨Z3156,(R Z7851 u119 119),Z3156,Z3156⟩,Z4322⟩,⟨⟨(R Z1144 u85 85),(R Z6960 u89 89),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2146,(R Z7509 u85 85),Z2146,Z2146⟩,Z3495,Z4566⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4953,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1426 32),(R Z7113 u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2464 48),(R (R (R Z7639 u85 85) u89 89) u119 119),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3874⟩,⟨⟨Z621,(R Z6353 u85 85),Z621,Z621⟩,⟨(R u96 Z1606 96),(R Z7237 u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2946,Z7741,Z2946,Z2946⟩,Z4164⟩,⟨⟨Z967,(R (R Z6835 u89 89) u119 119),Z967,Z967⟩,⟨Z1937,(R Z7434 u89 89),Z1937,Z1937⟩,(R (R Z3210 u110 110) u128 128),Z4374⟩,⟨⟨(R (R Z1197 u85 85) u119 119),(R Z6987 u89 89),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2192,Z7531,Z2192,Z2192⟩,Z3564,Z4632⟩⟩⟩,⟨⟨⟨⟨Z141,Z4696,Z141,Z141⟩,⟨(R u96 Z1244 96),Z7020,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2260 48),(R (R Z7567 u85 85) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3656⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z5242,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1490,Z7142,Z1490,Z1490⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7671 u85 85),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3998⟩,⟨⟨Z705,Z6541,Z705,Z705⟩,⟨Z1712,Z7263,Z1712,Z1712⟩,⟨Z3018,(R Z7778 u119 119),Z3018,Z3018⟩,Z4228⟩,⟨⟨Z1027,(R Z6890 u89 89),Z1027,Z1027⟩,⟨(R Z1999 u47 47),(R Z7464 u119 119),(R Z1999 u47 47),(R Z1999 u47 47)⟩,Z3341,Z4444⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4740,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1333,Z7074,Z1333,Z1333⟩,⟨Z2338,Z7589,Z2338,Z2338⟩,Z3735⟩,⟨⟨Z478,Z5603,Z478,Z478⟩,⟨(R u32 Z1535 32),(R Z7191 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2774,(R Z7700 u89 89),Z2774,Z2774⟩,Z4058⟩,⟨⟨(R u111 Z765 111),Z6726,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7289 u119 119),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z3105,(R Z7823 u119 119),Z3105,Z3105⟩,Z4286⟩,⟨⟨Z1105,(R Z6935 u89 89),Z1105,Z1105⟩,⟨Z2084,(R Z7489 u85 85),Z2084,Z2084⟩,Z3451,Z4522⟩⟩,⟨⟨⟨Z289,Z4904,Z289,Z289⟩,⟨Z1395,Z7098,Z1395,Z1395⟩,⟨(R u112 (R u111 Z2429 111) 112),Z7615,(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3829⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z6193,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1577 32),Z7218,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2864,(R Z7725 u89 89),Z2864,Z2864⟩,Z4116⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6807 u89 89),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7421,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z3179,Z4338⟩,⟨⟨Z1149,Z6966,Z1149,Z1149⟩,⟨Z2159,(R Z7513 u89 89),Z2159,Z2159⟩,Z3510,Z4586⟩⟩,⟨⟨⟨Z335,Z5116,Z335,Z335⟩,⟨(R u96 Z1444 96),(R Z7119 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u113 Z2516 113),(R (R Z7648 u85 85) u119 119),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3878⟩,⟨⟨Z634,Z6373,Z634,Z634⟩,⟨(R u32 Z1634 32),(R Z7241 u89 89),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2965,Z7751,Z2965,Z2965⟩,Z4186⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z6849,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1950,(R Z7439 u89 89),Z1950,Z1950⟩,(R Z3235 u47 47),Z4390⟩,⟨⟨(R u32 Z1203 32),Z6992,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u111 Z2226 111),Z7536,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3595,Z4644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z4658,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1216 32),Z7001,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u111 Z2232 111),Z7544,(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3616⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5194,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1452 96),(R Z7125 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z7653 u85 85),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z3884⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z6449 u85 85) u89 89),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1643 96),Z7249,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2991,(R Z7764 u119 119),Z2991,Z2991⟩,Z4198⟩,⟨⟨Z1010,Z6864,Z1010,Z1010⟩,⟨(R (R Z1971 u104 104) u110 110),Z7444,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u48 (R u32 Z3274 32) 48),Z4406⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4718,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u9 Z1257 9),Z7040,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2313,(R Z7576 u85 85),Z2313,Z2313⟩,Z3668⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5433,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7148 u119 119),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u113 Z2713 113),(R (R Z7684 u85 85) u119 119),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4018⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z6587 u119 119),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1749,Z7273,Z1749,Z1749⟩,⟨(R Z3046 u115 115),(R Z7792 u119 119),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4242⟩,⟨⟨(R u116 Z1034 116),Z6899,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z2026 u104 104) u119 119),Z7471,(R (R Z2026 u104 104) u119 119),(R (R Z2026 u104 104) u119 119)⟩,Z3378,Z4462⟩⟩,⟨⟨⟨Z247,Z4769,Z247,Z247⟩,⟨Z1351,(R Z7083 u85 85),Z1351,Z1351⟩,⟨(R u48 Z2349 48),Z7597,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3758⟩,⟨⟨Z503,Z6045,Z503,Z503⟩,⟨(R u96 Z1556 96),Z7202,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2782 u114 114),(R Z7705 u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z4070⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6744 u119 119),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1822,Z7402,Z1822,Z1822⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7828 u119 119),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4298⟩,⟨⟨Z1137,(R Z6948 u89 89),Z1137,Z1137⟩,⟨(R Z2134 u73 73),Z7494,(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3462,Z4542⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4922,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u75 Z1406 75),Z7104,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 (R u111 Z2434 111) 112),(R Z7628 u119 119),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3861⟩,⟨⟨(R Z588 u11 11),Z6313,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1599 96),(R Z7228 u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2921 113),(R Z7732 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4136⟩,⟨⟨(R Z932 u114 114),(R Z6822 u85 85),(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R Z1922 u69 69),(R Z7426 u85 85),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3191,Z4350⟩,⟨⟨Z1164,(R (R Z6978 u85 85) u119 119),Z1164,Z1164⟩,⟨Z2182,(R Z7519 u89 89),Z2182,Z2182⟩,Z3524,Z4606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4666,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1229 96),Z7006,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2243 48),Z7550,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3633⟩,⟨⟨Z377,Z5202,Z377,Z377⟩,⟨Z1466,Z7130,Z1466,Z1466⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7659 u85 85),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3976⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z6467 u85 85),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1649 96),Z7254,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2997 u114 114),Z7768,(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4210⟩,⟨⟨Z1018,Z6868,Z1018,Z1018⟩,⟨(R (R Z1976 u104 104) u110 110),Z7453,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z3318,Z4422⟩⟩,⟨⟨⟨Z179,Z4730,Z179,Z179⟩,⟨Z1309,Z7046,Z1309,Z1309⟩,⟨(R Z2319 u47 47),(R Z7581 u89 89),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3684⟩,⟨⟨Z459,Z5437,Z459,Z459⟩,⟨(R u32 Z1521 32),Z7157,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2749,(R Z7690 u89 89),Z2749,Z2749⟩,Z4034⟩,⟨⟨(R (R Z747 u11 11) u47 47),Z6641,(R (R Z747 u11 11) u47 47),(R (R Z747 u11 11) u47 47)⟩,⟨(R Z1763 u114 114),Z7277,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z3051 u115 115),Z7798,(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4258⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z6907,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2039 48),Z7482,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3394,Z4490⟩⟩,⟨⟨⟨Z267,Z4777,Z267,Z267⟩,⟨(R Z1356 u89 89),Z7087,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u48 Z2359 48),Z7603,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3762⟩,⟨⟨(R Z508 u73 73),Z6115,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1560 96),Z7208,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2795,(R Z7711 u89 89),Z2795,Z2795⟩,Z4088⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6757,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u116 Z1854 116),Z7410,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z3141,Z7832,Z3141,Z3141⟩,Z4314⟩,⟨⟨Z1141,(R Z6955 u119 119),Z1141,Z1141⟩,⟨Z2141,(R Z7503 u85 85),Z2141,Z2141⟩,Z3467,Z4556⟩⟩,⟨⟨⟨Z309,Z4927,Z309,Z309⟩,⟨(R u32 Z1418 32),(R Z7109 u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u111 Z2453 111),(R (R Z7635 u85 85) u89 89),(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3871⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z6323,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u96 Z1603 96),(R (R Z7234 u85 85) u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2933 113),Z7738,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4158⟩,⟨⟨Z941,(R Z6830 u89 89),Z941,Z941⟩,⟨Z1930,(R Z7431 u85 85),Z1930,Z1930⟩,(R Z3206 u128 128),Z4362⟩,⟨⟨Z1191,(R Z6983 u89 89),Z1191,Z1191⟩,⟨(R Z2187 u110 110),Z7524,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3557,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4682,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z1238 96),Z7017,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2253 48),(R Z7562 u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3642⟩,⟨⟨Z391,Z5237,Z391,Z391⟩,⟨Z1485,Z7138,Z1485,Z1485⟩,⟨(R u116 Z2672 116),(R Z7668 u85 85),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3986⟩,⟨⟨Z697,(R Z6499 u89 89),Z697,Z697⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7260,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u51 Z3008 51),Z7774,(R u51 Z3008 51),(R u51 Z3008 51)⟩,Z4222⟩,⟨⟨Z1023,Z6887,Z1023,Z1023⟩,⟨Z1990,Z7459,Z1990,Z1990⟩,Z3335,Z4438⟩⟩,⟨⟨⟨Z185,Z4736,Z185,Z185⟩,⟨Z1317,Z7069,Z1317,Z1317⟩,⟨(R u111 Z2335 111),(R Z7586 u89 89),(R u111 Z2335 111),(R u111 Z2335 111)⟩,Z3716⟩,⟨⟨Z471,Z5441,Z471,Z471⟩,⟨(R u32 Z1532 32),(R Z7169 u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7696 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z4052⟩,⟨⟨(R u75 Z762 75),Z6718,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u51 Z1782 51),Z7286,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u116 Z3087 116),Z7810,(R u116 Z3087 116),(R u116 Z3087 116)⟩,Z4274⟩,⟨⟨Z1100,(R Z6913 u119 119),Z1100,Z1100⟩,⟨(R u48 Z2048 48),Z7486,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3433,Z4510⟩⟩,⟨⟨⟨Z286,Z4811,Z286,Z286⟩,⟨Z1362,Z7092,Z1362,Z1362⟩,⟨(R u48 Z2363 48),Z7611,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3813⟩,⟨⟨(R u75 Z545 75),Z6159,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1574 32),(R Z7215 u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2807,(R Z7717 u89 89),Z2807,Z2807⟩,Z4096⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z6793,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1873,Z7415,Z1873,Z1873⟩,Z3157,Z4326⟩,⟨⟨(R Z1145 u85 85),Z6961,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2150,(R Z7510 u85 85),Z2150,Z2150⟩,Z3496,Z4572⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4959,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1430 32),(R (R Z7114 u85 85) u119 119),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2469 48),(R (R Z7641 u85 85) u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3875⟩,⟨⟨Z622,(R Z6357 u89 89),Z622,Z622⟩,⟨(R u96 Z1608 96),(R Z7238 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2958,Z7746,Z2958,Z2958⟩,Z4166⟩,⟨⟨(R Z984 u115 115),(R Z6837 u89 89),(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1941,(R Z7435 u89 89),Z1941,Z1941⟩,Z3222,Z4378⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R (R Z6988 u89 89) u119 119),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2203,Z7532,Z2203,Z2203⟩,Z3566,Z4634⟩⟩⟩,⟨⟨⟨⟨Z158,Z4700,Z158,Z158⟩,⟨(R u96 Z1245 96),Z7021,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2261 48),(R Z7568 u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3661⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z5314,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1502,Z7143,Z1502,Z1502⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z7672 u85 85),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z4002⟩,⟨⟨Z714,Z6557,Z714,Z714⟩,⟨Z1723,Z7264,Z1723,Z1723⟩,⟨(R u51 Z3019 51),Z7779,(R u51 Z3019 51),(R u51 Z3019 51)⟩,Z4230⟩,⟨⟨(R u116 Z1028 116),Z6892,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u111 Z2014 111),Z7466,(R u111 Z2014 111),(R u111 Z2014 111)⟩,Z3352,Z4446⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4746,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1347,(R Z7078 u119 119),Z1347,Z1347⟩,⟨Z2339,Z7590,Z2339,Z2339⟩,Z3737⟩,⟨⟨Z497,Z5800,Z497,Z497⟩,⟨(R u96 Z1546 96),Z7193,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2775,(R (R Z7701 u89 89) u119 119),Z2775,Z2775⟩,Z4062⟩,⟨⟨(R u111 Z766 111),(R Z6727 u119 119),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R (R Z1815 u67 67) u115 115),Z7290,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z3108,Z7824,Z3108,Z3108⟩,Z4288⟩,⟨⟨Z1112,Z6937,Z1112,Z1112⟩,⟨(R u9 Z2090 9),(R Z7490 u89 89),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3452,Z4530⟩⟩,⟨⟨⟨Z291,Z4911,Z291,Z291⟩,⟨(R u75 Z1396 75),Z7099,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 (R u111 Z2430 111) 112),Z7616,(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3830⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z6197,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1578 32),Z7220,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2865 u52 52),(R Z7726 u89 89),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z4122⟩,⟨⟨Z920,Z6808,Z920,Z920⟩,⟨Z1899,Z7422,Z1899,Z1899⟩,Z3181,Z4340⟩,⟨⟨Z1159,(R Z6967 u119 119),Z1159,Z1159⟩,⟨Z2162,(R Z7514 u89 89),Z2162,Z2162⟩,Z3512,Z4592⟩⟩,⟨⟨⟨Z336,Z5122,Z336,Z336⟩,⟨(R u96 Z1445 96),(R Z7120 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u113 Z2517 113),(R Z7649 u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3880⟩,⟨⟨(R u9 Z637 9),Z6381,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1637 32),(R Z7243 u89 89),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2978,Z7752,Z2978,Z2978⟩,Z4190⟩,⟨⟨Z989,(R Z6852 u119 119),Z989,Z989⟩,⟨Z1956,(R (R Z7440 u89 89) u119 119),Z1956,Z1956⟩,(R Z3236 u47 47),Z4392⟩,⟨⟨(R u32 Z1206 32),Z6994,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u111 (R u75 Z2228 75) 111),Z7537,(R u111 (R u75 Z2228 75) 111),(R u111 (R u75 Z2228 75) 111)⟩,Z3596,Z4646⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24408 ok24408)
