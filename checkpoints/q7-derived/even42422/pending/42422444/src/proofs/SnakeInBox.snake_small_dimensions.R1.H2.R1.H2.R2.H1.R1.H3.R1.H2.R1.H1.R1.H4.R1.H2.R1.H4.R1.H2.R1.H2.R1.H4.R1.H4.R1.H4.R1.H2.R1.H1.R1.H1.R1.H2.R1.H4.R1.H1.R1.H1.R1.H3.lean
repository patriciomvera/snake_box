import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s29985 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 711647908310794256) (lf 548869) (lf 548869)) (node (lf 33538661834789) (lf 9150395803058917769260) (lf 33538661834789) (lf 33538661834789)) (node (lf 12544308438262711230532) (lf 747687700647411724) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 8121131065)) (node (node (lf 12080873624) (lf 981884780365135907) (lf 12080873624) (lf 12080873624)) (node (lf 11585104751533025091634) (lf 8855419053356566134862) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1126021967399051474) (lf 945863679390810126) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3162371)) (node (node (lf 122058542678175) (lf 7895918115857467949080) (lf 122058542678175) (lf 122058542678175)) (node (lf 1548473) (lf 88520753315862) (lf 1548473) (lf 1548473)) (node (lf 2105565) (lf 137449960325156) (lf 2105565) (lf 2105565)) (lf 3326245)) (node (node (lf 128655344124076) (lf 6862963501421172195358) (lf 128655344124076) (lf 128655344124076)) (node (lf 12249124504285802504260) (lf 1126029660020228204) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 9298240007368015970476) (lf 3424599))) (node (node (node (lf 9740205152083657170948) (lf 981868287690563608) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 30239992635415) (lf 9371765743541136310324) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384979) (lf 945853783786012684) (lf 14564384979) (lf 14564384979)) (lf 140204578791643)) (node (node (lf 118209782161559) (lf 1135019264605519907) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107765) (lf 9372063014101892137072) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 97866601611286) (lf 8389369885) (lf 8389369885)) (lf 3178761)) (node (node (lf 10773132748219717271556) (lf 7600770212876601507868) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 46734143692805) (lf 11007172644) (lf 46734143692805) (lf 46734143692805)) (node (lf 15906676901) (lf 8707755013380910923826) (lf 15906676901) (lf 15906676901)) (lf 3440943)) (node (node (lf 1062952877965025444) (lf 7896044219945569435678) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 61029271330831) (lf 6567716504954852261896) (lf 61029271330831) (lf 61029271330831)) (lf 140203773485263) (lf 3228003))) (node (node (node (lf 9887652997286160605188) (lf 1080950779503992862) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 105015642742935) (lf 8043699252721969889338) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 15972810764) (lf 1777753) (lf 1777753)) (lf 114852675792889672658288700)) (node (node (lf 14563877001) (lf 1135026961187029027) (lf 14563877001) (lf 14563877001)) (node (lf 4228341807) (lf 141297310679052) (lf 4228341807) (lf 4228341807)) (node (lf 6376054863) (lf 137449020801046) (lf 6376054863) (lf 6376054863)) (lf 3522833)) (node (node (lf 100067236446375) (lf 8855220867485170778140) (lf 100067236446375) (lf 100067236446375)) (node (lf 1468220762355195970) (lf 11946696754) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 16846266603) (lf 137452107808836) (lf 16846266603) (lf 16846266603)) (lf 3391803)) (node (node (lf 1450033) (lf 9371927861033094037534) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 8781451894593591590920) (lf 5436448841) (lf 5436448841)) (lf 9445818464107209818288) (lf 3408241))) (node (node (node (lf 44531361898505) (lf 927836086473162787) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416639145) (lf 9150512912042392404040) (lf 12416639145) (lf 12416639145)) (node (lf 16711885013) (lf 11006148622) (lf 16711885013) (lf 16711885013)) (lf 115457138711704186097745982)) (node (node (lf 10478164998020239958028) (lf 8043492064049366286352) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 17114325167) (lf 90170758299662) (lf 17114325167) (lf 17114325167)) (node (lf 778333) (lf 1062964968028782618) (lf 778333) (lf 778333)) (lf 3326235)) (node (node (lf 97318121824393) (lf 9371783744745506291740) (lf 97318121824393) (lf 97318121824393)) (node (lf 119310502125765) (lf 14094180434) (lf 119310502125765) (lf 119310502125765)) (node (lf 13429788191944845393964) (lf 15972860014) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3227975)) (node (node (lf 16174686377) (lf 8855392010868080934952) (lf 16174686377) (lf 16174686377)) (node (lf 1728595) (lf 107756703039500) (lf 1728595) (lf 1728595)) (lf 1675407238955171892) (lf 3219847)))) (node (node (node (node (lf 4630585349) (lf 783705504496336912) (lf 4630585349) (lf 4630585349)) (node (lf 11363716799950966136868) (lf 9371864818334892130348) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14832804051) (lf 11006148620) (lf 14832804051) (lf 14832804051)) (lf 69827377979483)) (node (node (lf 116560313417880) (lf 918844280247222307) (lf 116560313417880) (lf 116560313417880)) (node (lf 12819325107) (lf 9298239990318203011150) (lf 12819325107) (lf 12819325107)) (node (lf 137453719216338) (lf 15972810766) (lf 137453719216338) (lf 137453719216338)) (lf 3227907)) (node (node (lf 270365) (lf 8043618169236979400728) (lf 270365) (lf 270365)) (node (lf 1515697) (lf 90170758299674) (lf 1515697) (lf 1515697)) (node (lf 1777825) (lf 115459861659686) (lf 1777825) (lf 1777825)) (lf 3260711)) (node (node (lf 33538124849165) (lf 6862972508620426952734) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323589) (lf 675614712372756488) (lf 130306155323589) (lf 130306155323589)) (lf 69826572574827) (lf 3440987))) (node (node (node (lf 92369178460297) (lf 918820090991108124) (lf 92369178460297) (lf 92369178460297)) (node (lf 11437260579116744491030) (lf 9372026952319524274228) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14564384919) (lf 891820483057057804) (lf 14564384919) (lf 14564384919)) (lf 9372081034555501134042)) (node (node (lf 963870386419859607) (lf 981897974504865827) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685107381) (lf 10805583886) (lf 12685107381) (lf 12685107381)) (node (lf 14832853149) (lf 9224173760060007530518) (lf 14832853149) (lf 14832853149)) (lf 3326217)) (node (node (lf 125906229469349) (lf 8855148809891132719132) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953868503918561476612) (lf 141298250973220) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8121098281) (lf 115460666966066) (lf 8121098281) (lf 8121098281)) (lf 3195187)) (node (node (lf 61026049777679) (lf 9297996769550045495326) (lf 61026049777679) (lf 61026049777679)) (node (lf 131406606491847) (lf 801715503818293256) (lf 131406606491847) (lf 131406606491847)) (lf 1080995317913600174) (lf 3178857))) (node (node (node (lf 25840603766799) (lf 1144001175226703902) (lf 25840603766799) (lf 25840603766799)) (node (lf 7010591510958326464662) (lf 8043735281518988918842) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401625) (lf 1126015363751493644) (lf 5973401625) (lf 5973401625)) (lf 139105067049149)) (node (node (lf 50031738724379) (lf 1135039055815114787) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341879) (lf 91262015512588) (lf 8523341879) (lf 8523341879)) (node (lf 6375989279) (lf 891810587452260378) (lf 6375989279) (lf 6375989279)) (lf 3293463)) (node (node (lf 12215238823) (lf 6863008536317934354460) (lf 12215238823) (lf 12215238823)) (node (lf 117661570236615) (lf 891820489163980868) (lf 117661570236615) (lf 117661570236615)) (node (lf 2056427) (lf 129755660517446) (lf 2056427) (lf 2056427)) (lf 3440961)) (node (node (lf 7583703085) (lf 9371765736944066543656) (lf 7583703085) (lf 7583703085)) (node (lf 7583965201) (lf 9224254817156718952456) (lf 7583965201) (lf 7583965201)) (lf 1990867) (lf 3539313))) (node (node (node (lf 82209907429036952849072136) (lf 1135001672419213347) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622745) (lf 9372026963314640552008) (lf 12416622745) (lf 12416622745)) (node (lf 16711884953) (lf 1062940778772611086) (lf 16711884953) (lf 16711884953)) (lf 17114718431)) (node (node (lf 17044242358287) (lf 9371765723749927010320) (lf 17044242358287) (lf 17044242358287)) (node (lf 516145) (lf 270350) (lf 516145) (lf 516145)) (node (lf 761945) (lf 8781397866791225835556) (lf 761945) (lf 761945)) (lf 3473693)) (node (node (lf 828759099802173604) (lf 8043708243428550230044) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 114912455598217) (lf 17248911468) (lf 114912455598217) (lf 114912455598217)) (lf 139104127639725) (lf 3457357)) (node (node (lf 32439284441139) (lf 9298239969427482083368) (lf 32439284441139) (lf 32439284441139)) (node (lf 1522266157846519874) (lf 82465117093900) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 17114800311) (lf 3391869)))) (node (node (node (node (lf 1122313) (lf 963849490866397200) (lf 1122313) (lf 1122313)) (node (lf 12685058227) (lf 8043618181331607306286) (lf 12685058227) (lf 12685058227)) (node (lf 990910679573217476) (lf 882796790993436684) (lf 990910679573217476) (lf 990910679573217476)) (lf 69827243499579)) (node (node (lf 47832447000599) (lf 1080973869248479299) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126004373065261234) (lf 9372081013107238862932) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6241869901) (lf 1126015363751493646) (lf 6241869901) (lf 6241869901)) (lf 3318163)) (node (node (lf 1319069) (lf 6198817663272125448220) (lf 1319069) (lf 1319069)) (node (lf 2105521) (lf 1056794) (lf 2105521) (lf 2105521)) (node (lf 876611) (lf 137450094542886) (lf 876611) (lf 876611)) (lf 3424553)) (node (node (lf 11068532865974057410572) (lf 8043591150937750011934) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 129756332400836) (lf 882780298318807048) (lf 129756332400836) (lf 129756332400836)) (lf 69826572574767) (lf 3408225))) (node (node (node (lf 900812294652559497) (lf 1080949679992627228) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 101717107859607) (lf 9371846809433940754486) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134471) (lf 107759924707340) (lf 14430134471) (lf 14430134471)) (lf 9298289549712696230074)) (node (node (lf 10330573015638421454856) (lf 1144027563506122787) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12685058221) (lf 141296371073032) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 882787998121885718) (lf 16980353229) (lf 16980353229)) (lf 3293453)) (node (node (lf 125356406538405) (lf 6862945485923151052828) (lf 125356406538405) (lf 125356406538405)) (node (lf 1026937276964864197) (lf 17248337958) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 197919609782312) (lf 137450899849266) (lf 197919609782312) (lf 197919609782312)) (lf 3391797)) (node (node (lf 11879702695) (lf 8043708244528061857822) (lf 11879702695) (lf 11879702695)) (node (lf 130856783577295) (lf 7231862342004387381256) (lf 130856783577295) (lf 130856783577295)) (lf 7584211053) (lf 3359083))) (node (node (node (lf 1216014782356914191) (lf 900812289283219496) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 3825655833) (lf 9298140900131284402234) (lf 3825655833) (lf 3825655833)) (node (lf 8120901705) (lf 747680004065902606) (lf 8120901705) (lf 8120901705)) (lf 1153060609606779068)) (node (node (lf 1270064576834273307) (lf 1135043453861691459) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819325111) (lf 1318924) (lf 12819325111) (lf 12819325111)) (node (lf 17114587355) (lf 13153894426) (lf 17114587355) (lf 17114587355)) (lf 3424537)) (node (node (lf 2751782921) (lf 7527109337371195686940) (lf 2751782921) (lf 2751782921)) (node (lf 1646665) (lf 17248583748) (lf 1646665) (lf 1646665)) (node (lf 68726792478797) (lf 945864781184254022) (lf 68726792478797) (lf 68726792478797)) (lf 3547567)) (node (node (lf 11879702701) (lf 7600959370658021179432) (lf 11879702701) (lf 11879702701)) (node (lf 14027448465) (lf 130851011411976) (lf 14027448465) (lf 14027448465)) (lf 16309182643) (lf 3342709))) (node (node (node (lf 114359947894920) (lf 1080959575597105187) (lf 114359947894920) (lf 114359947894920)) (node (lf 16711622809) (lf 9298239989218691383372) (lf 16711622809) (lf 16711622809)) (node (lf 67626206978075) (lf 882803388063301646) (lf 67626206978075) (lf 67626206978075)) (lf 1056895)) (node (node (lf 52228882915343) (lf 8855337954478412857360) (lf 52228882915343) (lf 52228882915343)) (node (lf 466993) (lf 141303216979982) (lf 466993) (lf 466993)) (node (lf 106390194915959185433296928) (lf 97867541135396) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408159)) (node (node (lf 828759099802157192) (lf 9150566931048665137180) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 936859236700815496) (lf 1319028) (lf 936859236700815496) (lf 936859236700815496)) (lf 139104396091565) (lf 3195219)) (node (node (lf 102816619602099) (lf 6862999537914772619308) (lf 102816619602099) (lf 102816619602099)) (node (lf 133055538430163) (lf 10066509836) (lf 133055538430163) (lf 133055538430163)) (lf 17114521783) (lf 3506557)))) (node (node (node (node (lf 40134926016521) (lf 1080943082922860560) (lf 40134926016521) (lf 40134926016521)) (node (lf 846777897163571364) (lf 8043708253324154880046) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 47834326425623) (lf 91267250044940) (lf 47834326425623) (lf 47834326425623)) (lf 13946306040904549089338)) (node (node (lf 1252047979033067543) (lf 981896874993221667) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094124061) (lf 9372026973210245202010) (lf 4094124061) (lf 4094124061)) (node (lf 8389369941) (lf 6125057705276382412822) (lf 8389369941) (lf 8389369941)) (lf 3449251)) (node (node (lf 319523) (lf 6715326497336932417564) (lf 319523) (lf 319523)) (node (lf 581699) (lf 747687700647411745) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 7748515314347014651954) (lf 1990885) (lf 1990885)) (lf 3506477)) (node (node (lf 15906218149) (lf 9371765731446508404766) (lf 15906218149) (lf 15906218149)) (node (lf 1695823) (lf 1125974681820692488) (lf 1695823) (lf 1695823)) (lf 140203907735787) (lf 3514795))) (node (node (node (lf 42333143965709) (lf 837756396002107422) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015642841239) (lf 9372026953419035902006) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976533143) (lf 1062958370958917644) (lf 122609976533143) (lf 122609976533143)) (lf 68727732084829)) (node (node (lf 10268893321) (lf 1135024762163740707) (lf 10268893321) (lf 10268893321)) (node (lf 16980091053) (lf 17248092168) (lf 16980091053) (lf 16980091053)) (node (lf 6376087639) (lf 115458787917846) (lf 6376087639) (lf 6376087639)) (lf 3375377)) (node (node (lf 1324083581899038754) (lf 8043555121041219354652) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 125358554316997) (lf 1125991177113255974) (lf 125358554316997) (lf 125358554316997)) (node (lf 8255283307) (lf 115461874925636) (lf 8255283307) (lf 8255283307)) (lf 3424567)) (node (node (lf 16040452263) (lf 8043744273325080887326) (lf 16040452263) (lf 16040452263)) (node (lf 5436465229) (lf 7231925392399170682888) (lf 5436465229) (lf 5436465229)) (lf 132507192107185) (lf 3178861))) (node (node (node (lf 9346855575561) (lf 1080956277062393896) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639541) (lf 9298276008120105762874) (lf 8120639541) (lf 8120639541)) (node (lf 14564384969) (lf 91262015455246) (lf 14564384969) (lf 14564384969)) (lf 69827243663423)) (node (node (lf 51129237069837) (lf 6346391609265000529936) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819292335) (lf 141303082745868) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 15838576666) (lf 14967038111) (lf 14967038111)) (lf 3195163)) (node (node (lf 89462576903014139050622984) (lf 8043618171436002656284) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 5436416071) (lf 13288874054) (lf 5436416071) (lf 5436416071)) (node (lf 68727060930605) (lf 137453047332946) (lf 68727060930605) (lf 68727060930605)) (lf 3293509)) (node (node (lf 11879686313) (lf 9371864816135868874792) (lf 11879686313) (lf 11879686313)) (node (lf 16174948553) (lf 9224443968341068857352) (lf 16174948553) (lf 16174948553)) (lf 68727329169461) (lf 3449251))) (node (node (node (lf 12147990681) (lf 981883680853491747) (lf 12147990681) (lf 12147990681)) (node (lf 34638576115739) (lf 9372081008709192351820) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765570287955625000986) (lf 1071954575231434766) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 2105599)) (node (node (lf 86441664369572614550765582) (lf 5829873772398985314328) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564857) (lf 1157522970835828758) (lf 1564857) (lf 1564857)) (node (lf 2105567) (lf 115459727441956) (lf 2105567) (lf 2105567)) (lf 3195173)) (node (node (lf 15772115117) (lf 9372080982320913285148) (lf 15772115117) (lf 15772115117)) (node (lf 1679437) (lf 16778272890) (lf 1679437) (lf 1679437)) (lf 139104127393965) (lf 3342675)) (node (node (lf 133053390684339) (lf 7822230229749414133804) (lf 133053390684339) (lf 133053390684339)) (node (lf 64327135158341) (lf 107756703137804) (lf 64327135158341) (lf 64327135158341)) (lf 139654621479094) (lf 3408255))))) (node (node (node (node (node (lf 141841429446660) (lf 756683906732064784) (lf 141841429446660) (lf 141841429446660)) (node (lf 64324987412517) (lf 9371756731943835041836) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307530437) (lf 801730896981164044) (lf 119311307530437) (lf 119311307530437)) (lf 13872528070710125068344)) (node (node (lf 14228357272) (lf 1135007169977540662) (lf 14228357272) (lf 14228357272)) (node (lf 12685107379) (lf 9298140911126400680014) (lf 12685107379) (lf 12685107379)) (node (lf 122060556427474) (lf 13288128526) (lf 122060556427474) (lf 122060556427474)) (lf 3187075)) (node (node (lf 999903581619609750) (lf 8043492068447412797464) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1548465) (lf 141297311449110) (lf 1548465) (lf 1548465)) (node (lf 1810593) (lf 97867675353126) (lf 1810593) (lf 1810593)) (lf 3162407)) (node (node (lf 1417261) (lf 7527046288075924013086) (lf 1417261) (lf 1417261)) (node (lf 12249052440094493409292) (lf 141303217029230) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 9298226494919463764140) (lf 3539287))) (node (node (node (lf 110511187435657) (lf 1134990677303123992) (lf 110511187435657) (lf 110511187435657)) (node (lf 93694038668630720082395158) (lf 8043618184630142189620) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 1062947375842476044) (lf 119311441748119) (lf 119311441748119)) (lf 140204578791611)) (node (node (lf 118209782210711) (lf 1135019264605519939) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 9372081028500401651824) (lf 4094009373) (lf 4094009373)) (node (lf 14832853205) (lf 8707664925995200561174) (lf 14832853205) (lf 14832853205)) (lf 3211529)) (node (node (lf 10773132750418740527108) (lf 7822131141761518780444) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11953868503918762827842) (lf 11006910500) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 15369543845) (lf 8781541989675883348018) (lf 15369543845) (lf 15369543845)) (lf 3457327)) (node (node (lf 1433647) (lf 8043618172535514284062) (lf 1433647) (lf 1433647)) (node (lf 12322920488879407095878) (lf 7231799291609604079624) (lf 12322920488879407095878) (lf 12322920488879407095878)) (lf 140203773255855) (lf 3260771))) (node (node (node (lf 9887797112474236461060) (lf 1080950779504255006) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12819292327) (lf 8043708259921224646714) (lf 12819292327) (lf 12819292327)) (node (lf 5973401685) (lf 950284) (lf 5973401685) (lf 5973401685)) (lf 114852675792889672121417788)) (node (node (lf 7969822190145161576584) (lf 1135026961187029059) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228341791) (lf 10804740108) (lf 4228341791) (lf 4228341791)) (node (lf 8523604055) (lf 747687700647411738) (lf 8523604055) (lf 8523604055)) (lf 3211543)) (node (node (lf 100067236446375) (lf 9371729701549977747484) (lf 100067236446375) (lf 100067236446375)) (node (lf 1468220762757849154) (lf 17248436274) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1941739) (lf 8707809066472044118084) (lf 1941739) (lf 1941739)) (lf 3350935)) (node (node (lf 3288719377) (lf 9372026940224896368670) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 9224173752363426136072) (lf 5436448785) (lf 5436448785)) (lf 1153054011731607728) (lf 3457393))) (node (node (node (lf 26939175837705) (lf 981879282806915107) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639129) (lf 9371900862525073948744) (lf 12416639129) (lf 12416639129)) (node (lf 14564368537) (lf 1071946878649925646) (lf 14564368537) (lf 14564368537)) (lf 14093889002892771967038)) (node (node (lf 14832607389) (lf 9371657637358869921808) (lf 14832607389) (lf 14832607389)) (node (lf 17114325151) (lf 91268122460174) (lf 17114325151) (lf 17114325151)) (node (lf 778329) (lf 1126015363751493658) (lf 778329) (lf 778329)) (lf 3375389)) (node (node (lf 101716168335497) (lf 8043681221830785957916) (lf 101716168335497) (lf 101716168335497)) (node (lf 110514274869385) (lf 14093918290) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057873101) (lf 137454926381166) (lf 132507057873101) (lf 132507057873101)) (lf 3260743)) (node (node (lf 16174686353) (lf 9298140890235679752232) (lf 16174686353) (lf 16174686353)) (node (lf 50033618231379) (lf 108856348885004) (lf 50033618231379) (lf 50033618231379)) (lf 17114800371) (lf 3244411)))) (node (node (node (node (lf 2483134469) (lf 918813493921341456) (lf 2483134469) (lf 2483134469)) (node (lf 101716973740197) (lf 9372026947921477763116) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916741) (lf 945846087204503564) (lf 14295916741) (lf 14295916741)) (lf 69827377979451)) (node (node (lf 1237015) (lf 954873077803057219) (lf 1237015) (lf 1237015)) (node (lf 138001528610995) (lf 9372081009808703979598) (lf 138001528610995) (lf 138001528610995)) (node (lf 137453853434066) (lf 950286) (lf 137453853434066) (lf 137453853434066)) (lf 3252619)) (node (node (lf 270361) (lf 9371864807339775852568) (lf 270361) (lf 270361)) (node (lf 1515681) (lf 141298384551962) (lf 1515681) (lf 1515681)) (node (lf 2105553) (lf 129753513033766) (lf 2105553) (lf 2105553)) (lf 3309863)) (node (node (lf 59926403915789) (lf 7600842271570151194654) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 74768535617544) (lf 130306960629957) (lf 130306960629957)) (lf 62129856929871) (lf 3539291))) (node (node (node (lf 109961364504713) (lf 981870486713819164) (lf 109961364504713) (lf 109961364504713)) (node (lf 101717107957927) (lf 8043618185729653817398) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976631495) (lf 13153894412) (lf 122609976631495) (lf 122609976631495)) (lf 9372081034555501134010)) (node (node (lf 117659959230615) (lf 1080977167783411747) (lf 117659959230615) (lf 117659959230615)) (node (lf 12685107373) (lf 17247928353) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 107762206408726) (lf 14832804045) (lf 14832804045)) (lf 3178765)) (node (node (lf 125906229502117) (lf 9150296715071022415900) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 1157522971909570598) (lf 117111747322053) (lf 117111747322053)) (node (lf 7583899689) (lf 129754318340146) (lf 7583899689) (lf 7583899689)) (lf 3277107)) (node (node (lf 11142112670088899641358) (lf 9371783745845017919518) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1071978771065200838) (lf 882780298318921736) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 1144046262788145326) (lf 3211625))) (node (node (node (lf 43432789811215) (lf 1144001175226966046) (lf 43432789811215) (lf 43432789811215)) (node (lf 1515577) (lf 8043744288718243676218) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 129750157590540) (lf 5973385289) (lf 5973385289)) (lf 139104127525053)) (node (node (lf 50031738740763) (lf 1135039055815114819) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228243487) (lf 91268122460172) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 11945787418) (lf 8523603999) (lf 8523603999)) (lf 3326231)) (node (node (lf 1384489) (lf 8043600157037493141532) (lf 1384489) (lf 1384489)) (node (lf 13826064583) (lf 13153894433) (lf 13826064583) (lf 13826064583)) (node (lf 1941613) (lf 130855172161606) (lf 1941613) (lf 1941613)) (lf 3473729)) (node (node (lf 3288670225) (lf 8043618178033072422952) (lf 3288670225) (lf 3288670225)) (node (lf 14027448525) (lf 108860778528776) (lf 14027448525) (lf 14027448525)) (lf 1990835) (lf 3178869))) (node (node (node (lf 82209907429036952849055752) (lf 1135001672419401772) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622837) (lf 9372081006510169096264) (lf 16711622837) (lf 16711622837)) (node (lf 9150562459341049888920) (lf 1071947978161569806) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 17114718399)) (node (node (lf 34636696870935) (lf 8043618164838932889616) (lf 34636696870935) (lf 34636696870935)) (node (lf 1056831) (lf 1318926) (lf 1056831) (lf 1056831)) (node (lf 761937) (lf 747687705881919524) (lf 761937) (lf 761937)) (lf 3490077)) (node (node (lf 792726454291169416) (lf 8043735265026314502172) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 119310502109321) (lf 15972810785) (lf 119310502109321) (lf 119310502109321)) (lf 139104396091621) (lf 3490125)) (node (node (lf 1378131176279400482) (lf 9372026945722454507560) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 120410953392339) (lf 801723200399654924) (lf 120410953392339) (lf 120410953392339)) (lf 16711868599) (lf 3416479)))) (node (node (node (node (lf 13745036271621) (lf 981863889644052496) (lf 13745036271621) (lf 13745036271621)) (node (lf 12148170917) (lf 8855274920576303972398) (lf 12148170917) (lf 12148170917)) (node (lf 1761367) (lf 891803990382395404) (lf 1761367) (lf 1761367)) (lf 13946306041455445885018)) (node (node (lf 47832447049751) (lf 1117002666804314179) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548349) (lf 9372026971011221946454) (lf 1548349) (lf 1548349)) (node (lf 8389369947) (lf 882787994900316182) (lf 8389369947) (lf 8389369947)) (lf 3326211)) (node (node (lf 1319065) (lf 6346391615862070296604) (lf 1319065) (lf 1319065)) (node (lf 2105505) (lf 2105370) (lf 2105505) (lf 2105505)) (node (lf 876579) (lf 8781713119864653971494) (lf 876579) (lf 876579)) (lf 3457321)) (node (node (lf 11879686309) (lf 6863008537417445982238) (lf 11879686309) (lf 11879686309)) (node (lf 129757137731789) (lf 9126903816) (lf 129757137731789) (lf 129757137731789)) (lf 62129856700463) (lf 3440993))) (node (node (node (lf 15944059559941) (lf 1134992876326117404) (lf 15944059559941) (lf 15944059559941)) (node (lf 12416639143) (lf 9371864823832450269238) (lf 12416639143) (lf 12416639143)) (node (lf 118211661586583) (lf 1126007667169984524) (lf 118211661586583) (lf 118211661586583)) (lf 9372076526007534436538)) (node (node (lf 10330573028833030774806) (lf 1080980466318344259) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12685058205) (lf 738678858701897736) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 9224254824853300346902) (lf 14832738461) (lf 14832738461)) (lf 3211535)) (node (node (lf 125356406571173) (lf 8043537106642709839900) (lf 125356406571173) (lf 125356406571173)) (node (lf 116561924391109) (lf 1157540564095877158) (lf 116561924391109) (lf 116561924391109)) (node (lf 197920146653224) (lf 8707809056576439468082) (lf 197920146653224) (lf 197920146653224)) (lf 3424565)) (node (node (lf 16040468655) (lf 8855364983772758523934) (lf 16040468655) (lf 16040468655)) (node (lf 1071978771065200838) (lf 90169080578056) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 7584194641) (lf 3391851))) (node (node (node (lf 1216014783430656015) (lf 918826688061136936) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8120639543) (lf 9371927876426256826426) (lf 8120639543) (lf 8120639543)) (node (lf 5973286937) (lf 801723200399654926) (lf 5973286937) (lf 5973286937)) (lf 9445872513899808129212)) (node (node (lf 1270064576834289691) (lf 5829873768000938803216) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819325103) (lf 2105356) (lf 12819325103) (lf 12819325103)) (node (lf 14967070879) (lf 945863679390810138) (lf 14967070879) (lf 14967070879)) (lf 3473689)) (node (node (lf 3288670245) (lf 7600896313666168111132) (lf 3288670245) (lf 3288670245)) (node (lf 44535120453701) (lf 141300398456900) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792478765) (lf 129756465823826) (lf 68726792478765) (lf 68726792478765)) (lf 3178821)) (node (node (lf 11879702697) (lf 9371846801737359360040) (lf 11879702697) (lf 11879702697)) (node (lf 14027432137) (lf 9127755784) (lf 14027432137) (lf 14027432137)) (lf 68727597867093) (lf 3252619))) (node (node (node (lf 114361021759633) (lf 1135002771931029550) (lf 114361021759633) (lf 114361021759633)) (node (lf 1531963) (lf 9372026965513663807564) (lf 1531963) (lf 1531963)) (node (lf 52232909905947) (lf 891810587452260366) (lf 52232909905947) (lf 52232909905947)) (lf 1056893)) (node (node (lf 52231030431771) (lf 9371864802941729341456) (lf 52231030431771) (lf 52231030431771)) (node (lf 1056817) (lf 10805477390) (lf 1056817) (lf 1056817)) (node (lf 1827037) (lf 107763145932836) (lf 1827037) (lf 1827037)) (lf 3440927)) (node (node (lf 12550791341) (lf 9298140883638609985564) (lf 12550791341) (lf 12550791341)) (node (lf 972888033719779464) (lf 2105460) (lf 972888033719779464) (lf 972888033719779464)) (lf 132507057627309) (lf 3227987)) (node (node (lf 133602945179827) (lf 7379508371979579588652) (lf 133602945179827) (lf 133602945179827)) (node (lf 133055538446547) (lf 945838390622994444) (lf 133055538446547) (lf 133055538446547)) (lf 139654621708502) (lf 3539325)))) (node (node (node (node (lf 9740061028098951421956) (lf 1134986279256350736) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1499191) (lf 8855419035764380090414) (lf 1499191) (lf 1499191)) (node (lf 12617996333166656897046) (lf 882803388063301644) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 140204713140467)) (node (node (lf 1252047979033116695) (lf 1080976068271767587) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8389107771) (lf 9298276025712291807322) (lf 8389107771) (lf 8389107771)) (node (lf 6241820701) (lf 90170020102166) (lf 6241820701) (lf 6241820701)) (lf 3482023)) (node (node (lf 417827) (lf 6862900449926877265948) (lf 417827) (lf 417827)) (node (lf 680003) (lf 747687706754334756) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 8707746006181656166450) (lf 1990891) (lf 1990891)) (lf 3522861)) (node (node (lf 15906349229) (lf 7379535385880762466334) (lf 15906349229) (lf 15906349229)) (node (lf 44535523106831) (lf 801715503818194952) (lf 44535523106831) (lf 44535523106831)) (lf 140203907735759) (lf 3539297))) (node (node (node (lf 42334217707533) (lf 837756396606275614) (lf 42334217707533) (lf 42334217707533)) (node (lf 100617327796375) (lf 9372062982216054931510) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967038103) (lf 1126008766681628684) (lf 14967038103) (lf 14967038103)) (lf 68727732084797)) (node (node (lf 12416393367) (lf 1144031961552699427) (lf 12416393367) (lf 12416393367)) (node (lf 16980091037) (lf 1157554855733985288) (lf 16980091037) (lf 16980091037)) (node (lf 6376087631) (lf 129752439291926) (lf 6376087631) (lf 6376087631)) (lf 3440913)) (node (node (lf 1324087979945549858) (lf 9297933718055750565916) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1630279) (lf 1157562554328760358) (lf 1630279) (lf 1630279)) (node (lf 8255299691) (lf 129755526299716) (lf 8255299691) (lf 8255299691)) (lf 3473719)) (node (node (lf 16040583343) (lf 8855419026968287068190) (lf 16040583343) (lf 16040583343)) (node (lf 5436465225) (lf 7305712368694143107080) (lf 5436465225) (lf 5436465225)) (lf 132507191877809) (lf 3244397))) (node (node (node (lf 26939175854093) (lf 1116985074618228776) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825541145) (lf 9372062984415078187066) (lf 3825541145) (lf 3825541145)) (node (lf 16711885015) (lf 97859890528270) (lf 16711885015) (lf 16711885015)) (lf 14093889002893577404510)) (node (node (lf 10478020867438799962124) (lf 6862900443329807499280) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12819292319) (lf 7784898572) (lf 12819292319) (lf 12819292319)) (node (lf 17114587343) (lf 15972810778) (lf 17114587343) (lf 17114587343)) (lf 3244315)) (node (node (lf 97318121824421) (lf 8855274910680699322396) (lf 97318121824421) (lf 97318121824421)) (node (lf 4899528713) (lf 13288611910) (lf 4899528713) (lf 4899528713)) (node (lf 62129722466349) (lf 130857722298476) (lf 62129722466349) (lf 62129722466349)) (lf 3342661)) (node (node (lf 11879686289) (lf 7896134297435675148328) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 90162369511436) (lf 14027399313) (lf 14027399313)) (lf 1675407239156768852) (lf 3506553))) (node (node (node (lf 14295474329) (lf 1080962874132160564) (lf 14295474329) (lf 14295474329)) (node (lf 67624193450011) (lf 8855401038958056620110) (lf 67624193450011) (lf 67624193450011)) (node (lf 12765696389844770185242) (lf 97864319909902) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 2105597)) (node (node (lf 104464343359638) (lf 6862891440528599253016) (lf 104464343359638) (lf 104464343359638)) (node (lf 1564849) (lf 10805755926) (lf 1564849) (lf 1564849)) (node (lf 1826977) (lf 129753378816036) (lf 1826977) (lf 1826977)) (lf 3227941)) (node (node (lf 1925293) (lf 6862945487022662680606) (lf 1925293) (lf 1925293)) (node (lf 44535388872717) (lf 17249026170) (lf 44535388872717) (lf 44535388872717)) (lf 9298240007368016167116) (lf 3391829)) (node (node (lf 133053390700723) (lf 7896017206044386557996) (lf 133053390700723) (lf 133053390700723)) (node (lf 102762974726248130400632900) (lf 108856348983308) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139654218825910) (lf 3473791))))) (node (node (node (node (node (lf 872488965) (lf 774698303698001936) (lf 872488965) (lf 872488965)) (node (lf 11363464596172608782372) (lf 9371765739143089799212) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14564368595) (lf 882795691481792524) (lf 14564368595) (lf 14564368595)) (lf 140754200232120)) (node (node (lf 14228553880) (lf 918836583665713187) (lf 14228553880) (lf 14228553880)) (node (lf 138001394393267) (lf 9371927887421373104206) (lf 138001394393267) (lf 138001394393267)) (node (lf 1126021967399051474) (lf 14093533198) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3195139)) (node (node (lf 1318945) (lf 6641602569237720039448) (lf 1318945) (lf 1318945)) (node (lf 1548449) (lf 1125988427595989014) (lf 1548449) (lf 1548449)) (node (lf 1777873) (lf 107763280150566) (lf 1777873) (lf 1777873)) (lf 3211559)) (node (node (lf 26941055082509) (lf 7600833264370896437278) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124504285802504204) (lf 1126030759531855982) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 9298240007367613317292) (lf 3359067))) (node (node (node (lf 110512261177481) (lf 774704900767768604) (lf 110512261177481) (lf 110512261177481)) (node (lf 11437260579666835947558) (lf 8855355988668131672116) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14564384967) (lf 1071954575231434764) (lf 14564384967) (lf 14564384967)) (lf 140204578660539)) (node (node (lf 100066162573463) (lf 1144026463994478627) (lf 100066162573463) (lf 100066162573463)) (node (lf 8389107757) (lf 9372081032898448162936) (lf 8389107757) (lf 8389107757)) (node (lf 14832853197) (lf 8781451902290172985366) (lf 14832853197) (lf 14832853197)) (lf 3227913)) (node (node (lf 99517413531813) (lf 7895918118056491204636) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953832472922519257092) (lf 17248321572) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 129757741613220) (lf 891810590539431986) (lf 129757741613220) (lf 129757741613220)) (lf 3506479)) (node (node (lf 26941189316623) (lf 8855274911780210950174) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929432590) (lf 82472499068936) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1144046262788374734) (lf 3309923))) (node (node (node (lf 9887797121270329483268) (lf 1134993975837745182) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12819292311) (lf 9298086856935755857978) (lf 12819292311) (lf 12819292311)) (node (lf 5973401673) (lf 16778215436) (lf 5973401673) (lf 5973401673)) (lf 114852675792886373586534460)) (node (node (lf 32437673631771) (lf 1144034160575987747) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341883) (lf 90170758299660) (lf 8523341883) (lf 8523341883)) (node (lf 6376054815) (lf 11006148634) (lf 6376054815) (lf 6376054815)) (lf 3227927)) (node (node (lf 11678318759) (lf 6862999529118679597084) (lf 11678318759) (lf 11678318759)) (node (lf 118211393167559) (lf 1157540564901183538) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846282987) (lf 9224317900536851087428) (lf 16846282987) (lf 16846282987)) (lf 3375425)) (node (node (lf 7583703087) (lf 9372080983420424912926) (lf 7583703087) (lf 7583703087)) (node (lf 7583965257) (lf 107761266884616) (lf 7583965257) (lf 7583965257)) (lf 1153054011597390000) (lf 3482023))) (node (node (node (lf 44533509398537) (lf 1080958476085461027) (lf 44533509398537) (lf 44533509398537)) (node (lf 16711622839) (lf 9150666034429723279432) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 1125990074983677966) (lf 16711885001) (lf 16711885001)) (lf 17114816751)) (node (node (lf 120958896832669) (lf 8043537100045640073232) (lf 120958896832669) (lf 120958896832669)) (node (lf 516157) (lf 141298384551950) (lf 516157) (lf 516157)) (node (lf 778321) (lf 91270471270436) (lf 778321) (lf 778321)) (lf 3391773)) (node (node (lf 97318121808009) (lf 8043699236229295472668) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614601) (lf 17248698450) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057873069) (lf 16778215540) (lf 132507057873069) (lf 132507057873069)) (lf 3293511)) (node (node (lf 8855234388183685070992) (lf 9371927866530652176424) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1522263958689046594) (lf 114700) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 16712097975) (lf 3277179)))) (node (node (node (node (lf 4630618117) (lf 927820693310300176) (lf 4630618117) (lf 4630618117)) (node (lf 12416622771) (lf 9372080991117006307372) (lf 12416622771) (lf 12416622771)) (node (lf 14564368581) (lf 1062939679260966924) (lf 14564368581) (lf 14564368581)) (lf 68727732002907)) (node (node (lf 30238650343447) (lf 981894675969933347) (lf 30238650343447) (lf 30238650343447)) (node (lf 16845889723) (lf 9298239993616737894484) (lf 16845889723) (lf 16845889723)) (node (lf 1810525) (lf 16778215438) (lf 1810525) (lf 1810525)) (lf 3260675)) (node (node (lf 270353) (lf 9372026936926361485336) (lf 270353) (lf 270353)) (node (lf 2105529) (lf 270362) (lf 2105529) (lf 2105529)) (node (lf 1712289) (lf 130853024677926) (lf 1712289) (lf 1712289)) (lf 3326247)) (node (node (lf 11068316686594672459788) (lf 8043564129339985739806) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1062970472298815684) (lf 738665108095467528) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 62129856929839) (lf 3318163))) (node (node (node (lf 109962438246537) (lf 981870486714081308) (lf 109962438246537) (lf 109962438246537)) (node (lf 101717107957911) (lf 9297996782744185028662) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967038163) (lf 945863679390810124) (lf 14967038163) (lf 14967038163)) (lf 9372081034555501002938)) (node (node (lf 117659959279767) (lf 1135020364117164067) (lf 117659959279767) (lf 117659959279767)) (node (lf 12685107357) (lf 137449759055994) (lf 12685107357) (lf 12685107357)) (node (lf 16980353237) (lf 7748515298953851863062) (lf 16980353237) (lf 16980353237)) (lf 3195149)) (node (node (lf 98967590600869) (lf 9297870667660967264284) (lf 98967590600869) (lf 98967590600869)) (node (lf 125907840344261) (lf 11140382753) (lf 125907840344261) (lf 125907840344261)) (node (lf 8120770601) (lf 130853829984306) (lf 8120770601) (lf 8120770601)) (lf 3309875)) (node (node (lf 11142328850567662002214) (lf 8043681222930297585694) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 122059751022790) (lf 9127018504) (lf 122059751022790) (lf 122059751022790)) (lf 1144045712696787118) (lf 3309929))) (node (node (node (lf 43433863553039) (lf 774711499381112872) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655861) (lf 8855419042361449857082) (lf 3825655861) (lf 3825655861)) (node (lf 8120901717) (lf 1126029657402867724) (lf 8120901717) (lf 8120901717)) (lf 1153060609606910172)) (node (node (lf 1270046982769180699) (lf 1144046255204073507) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8523341871) (lf 107760797122572) (lf 8523341871) (lf 8523341871)) (node (lf 14967070935) (lf 1062947375842476058) (lf 14967070935) (lf 14967070935)) (lf 3375385)) (node (node (lf 22542605918217) (lf 9371765730346996776988) (lf 22542605918217) (lf 22542605918217)) (node (lf 14362935495) (lf 13154656324) (lf 14362935495) (lf 14362935495)) (node (lf 68727060930667) (lf 13288505414) (lf 68727060930667) (lf 68727060930667)) (lf 3506497)) (node (node (lf 7583703081) (lf 9297996775047603634216) (lf 7583703081) (lf 7583703081)) (node (lf 14027448521) (lf 115457848393736) (lf 14027448521) (lf 14027448521)) (lf 16846315731) (lf 3277173))) (node (node (node (lf 114910844559497) (lf 927837185984806947) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416524441) (lf 9371900864724097204300) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 91267250044942) (lf 1794139) (lf 1794139)) (lf 9445881521099197104318)) (node (node (lf 52228882915351) (lf 7527172381168909221904) (lf 52228882915351) (lf 52228882915351)) (node (lf 499769) (lf 2105358) (lf 499769) (lf 499769)) (node (lf 1056857) (lf 9224119724561060380708) (lf 1056857) (lf 1056857)) (lf 3522845)) (node (node (lf 828755251310133384) (lf 8043744272225569259548) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 972891882211819716) (lf 15972966510) (lf 972891882211819716) (lf 972891882211819716)) (lf 132507057823917) (lf 3359055)) (node (node (lf 1378133375302656034) (lf 9372080988917983051816) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 119861130461395) (lf 882787994900283404) (lf 119861130461395) (lf 119861130461395)) (lf 17114751159) (lf 3441021)))) (node (node (node (node (lf 22541666230281) (lf 981863889644314640) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416622757) (lf 9371783754641110941742) (lf 12416622757) (lf 12416622757)) (node (lf 48934106587207) (lf 11140382732) (lf 48934106587207) (lf 48934106587207)) (lf 13946306041455445884986)) (node (node (lf 1252030385236410391) (lf 1135017065582231587) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094124085) (lf 9372081014206750490710) (lf 4094124085) (lf 4094124085)) (node (lf 6241869853) (lf 10066542614) (lf 6241869853) (lf 6241869853)) (lf 3350935)) (node (node (lf 1319057) (lf 6420178592157042720796) (lf 1319057) (lf 1319057)) (node (lf 9445588753034933305504) (lf 17247928346) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 194620672196642) (lf 7305793456577180106802) (lf 194620672196642) (lf 194620672196642)) (lf 3375405)) (node (node (lf 15906250925) (lf 7822239229252087496734) (lf 15906250925) (lf 15906250925)) (node (lf 129757137707204) (lf 945830694041518088) (lf 129757137707204) (lf 129757137707204)) (lf 69826438094895) (lf 3473761))) (node (node (node (lf 24740152582149) (lf 756691603313459230) (lf 24740152582149) (lf 24740152582149)) (node (lf 12416639127) (lf 9371900852629469298742) (lf 12416639127) (lf 12416639127)) (node (lf 14430134423) (lf 13288128524) (lf 14430134423) (lf 14430134423)) (lf 2072701)) (node (node (lf 84628054252200188107210760) (lf 1135023662652096579) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091061) (lf 882794046778015752) (lf 16980091061) (lf 16980091061)) (node (lf 16980353181) (lf 108861718052886) (lf 16980353181) (lf 16980353181)) (lf 3244303)) (node (node (lf 1368103) (lf 6641602571436743295004) (lf 1368103) (lf 1368103)) (node (lf 125358017413317) (lf 1157555957258895398) (lf 125358017413317) (lf 125358017413317)) (node (lf 1925227) (lf 9224317890641246437426) (lf 1925227) (lf 1925227)) (lf 3359031)) (node (node (lf 131403519221927) (lf 9371873817837565493278) (lf 131403519221927) (lf 131403519221927)) (node (lf 130856783569094) (lf 7231871349203642138632) (lf 130856783569094) (lf 130856783569094)) (lf 111225898279995991998988336) (lf 3457387))) (node (node (node (lf 1216014783430770703) (lf 927833887450095656) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825639465) (lf 9298239979323086733370) (lf 3825639465) (lf 3825639465)) (node (lf 8120901657) (lf 891795194289242126) (lf 8120901657) (lf 8120901657)) (lf 1153060608667254972)) (node (node (lf 1286173) (lf 6862891436130552741904) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 115459526115340) (lf 12819325087) (lf 12819325087)) (node (lf 14967038159) (lf 13288128538) (lf 14967038159) (lf 14967038159)) (lf 3490073)) (node (node (lf 3825541157) (lf 7822257242551085383708) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 1126007669787672644) (lf 4899528773) (lf 4899528773)) (node (lf 59930564993069) (lf 130855977467986) (lf 59930564993069) (lf 59930564993069)) (lf 3195205)) (node (node (lf 11879702673) (lf 8855355982071061905448) (lf 11879702673) (lf 11879702673)) (node (lf 16174948557) (lf 137448081276936) (lf 16174948557) (lf 16174948557)) (lf 68727597867061) (lf 3408249))) (node (node (node (lf 936845490254913672) (lf 1144009971319816227) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 33539064487963) (lf 9298276018015710412876) (lf 33539064487963) (lf 33539064487963)) (node (lf 67626341195803) (lf 11945787406) (lf 67626341195803) (lf 67626341195803)) (lf 1056889)) (node (node (lf 86441664369572614550798358) (lf 9372026932528314974224) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 96718788214909369626001440) (lf 17247928334) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827033) (lf 108862657576996) (lf 1827033) (lf 1827033)) (lf 3490079)) (node (node (lf 1433773) (lf 9371927859933582409756) (lf 1433773) (lf 1433773)) (node (lf 972891882211819656) (lf 16778215457) (lf 972891882211819656) (lf 972891882211819656)) (lf 139104127590605) (lf 3277139)) (node (node (lf 102266796671155) (lf 7527082324569524437036) (lf 102266796671155) (lf 102266796671155)) (node (lf 1744981) (lf 1062931982679457804) (lf 1744981) (lf 1744981)) (lf 139654621708470) (lf 3359103)))) (node (node (node (node (lf 9740205143287027277828) (lf 1134986279256612880) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 31339772796967) (lf 9371927869829187059758) (lf 31339772796967) (lf 31339772796967)) (node (lf 12617996333166656798742) (lf 891810587452260364) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 140204713140443)) (node (node (lf 100615985504407) (lf 1080976068271767619) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074925) (lf 9372063002007264231514) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 91269531746326) (lf 8389369933) (lf 8389369933)) (lf 3514795)) (node (node (lf 1351717) (lf 7379409283991684235292) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 891802896977936420) (lf 1613893) (lf 1613893)) (node (lf 16242262244) (lf 9224254840246463135794) (lf 16242262244) (lf 16242262244)) (lf 3359023)) (node (node (lf 130304007577765) (lf 7527109338470707314718) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232104501263) (lf 882780298318823432) (lf 52232104501263) (lf 52232104501263)) (lf 140203907735727) (lf 3162467))) (node (node (node (lf 24740957888517) (lf 927828389891694622) (lf 24740957888517) (lf 24740957888517)) (node (lf 12282388647) (lf 9372080996614564446262) (lf 12282388647) (lf 12282388647)) (node (lf 14430036119) (lf 14093533196) (lf 14430036119) (lf 14430036119)) (lf 68727732019261)) (node (node (lf 14563877015) (lf 1080983764853276707) (lf 14563877015) (lf 14563877015)) (node (lf 9298010295745849426076) (lf 141296371925000) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8523604059) (lf 130851950936086) (lf 8523604059) (lf 8523604059)) (lf 3457297)) (node (node (lf 1324087980348203042) (lf 6862972507520915324956) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 47834058006599) (lf 891810587452260385) (lf 47834058006599) (lf 47834058006599)) (node (lf 1630370142700273771) (lf 130855037943876) (lf 1630370142700273771) (lf 1630370142700273771)) (lf 3522871)) (node (node (lf 131404458746023) (lf 9150566932148176764958) (lf 131404458746023) (lf 131404458746023)) (node (lf 7583965263) (lf 97865662087176) (lf 7583965263) (lf 7583965263)) (lf 1153054011731837136) (lf 3244399))) (node (node (node (lf 44531361898509) (lf 1134999473396146216) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639513) (lf 9371864833728054919240) (lf 8120639513) (lf 8120639513)) (node (lf 14564384921) (lf 213006) (lf 14564384921) (lf 14564384921)) (lf 14093889002893577404478)) (node (node (lf 10478164998020239958042) (lf 7526983229984559317008) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 17114325175) (lf 17247928332) (lf 17114325175) (lf 17114325175)) (node (lf 14966972575) (lf 950298) (lf 14966972575) (lf 14966972575)) (lf 3277083)) (node (node (lf 101716168335525) (lf 9150422815860589019164) (lf 101716168335525) (lf 101716168335525)) (node (lf 4899512329) (lf 17248600134) (lf 4899512329) (lf 4899512329)) (node (lf 68726792233005) (lf 15838642284) (lf 68726792233005) (lf 68726792233005)) (lf 3162439)) (node (node (lf 16174686381) (lf 8855364989270316662824) (lf 16174686381) (lf 16174686381)) (node (lf 16174948497) (lf 91262015356940) (lf 16174948497) (lf 16174948497)) (lf 1675407239156768820) (lf 3539321))) (node (node (node (lf 14295670937) (lf 1135006070465912884) (lf 14295670937) (lf 14295670937)) (node (lf 67623924949019) (lf 9150548944137946316878) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003542139091) (lf 1125997771565187086) (lf 138003542139091) (lf 138003542139091)) (lf 2105593)) (node (node (lf 122056529404054) (lf 8043483061248158040088) (lf 122056529404054) (lf 122056529404054)) (node (lf 1564833) (lf 17248206870) (lf 1564833) (lf 1564833)) (node (lf 1810649) (lf 130852890460196) (lf 1810649) (lf 1810649)) (lf 3260709)) (node (node (lf 1532079) (lf 8043537107742221467678) (lf 1532079) (lf 1532079)) (node (lf 51132458639373) (lf 1157562557281550418) (lf 51132458639373) (lf 51132458639373)) (lf 9298240007368016167084) (lf 3424597)) (node (node (lf 1482805) (lf 8043591158634331406380) (lf 1482805) (lf 1482805)) (node (lf 12544200349672429731908) (lf 213004) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 2039929) (lf 3506559))))) (node (node (node (node (node (lf 2483101701) (lf 783705503086960656) (lf 2483101701) (lf 2483101701)) (node (lf 11363716797751741530148) (lf 8043618180232095678508) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 121510330785989) (lf 891802890870751244) (lf 121510330785989) (lf 121510330785989)) (lf 2056315)) (node (node (lf 14228553884) (lf 981886979388424227) (lf 14228553884) (lf 14228553884)) (node (lf 16845873339) (lf 9150666037728258162766) (lf 16845873339) (lf 16845873339)) (node (lf 137453853442267) (lf 15838576654) (lf 137453853442267) (lf 137453853442267)) (lf 3219847)) (node (node (lf 270367) (lf 9371765728147973521432) (lf 270367) (lf 270367)) (node (lf 2105533) (lf 1157562553255018518) (lf 2105533) (lf 2105533)) (node (lf 2105561) (lf 108862791794726) (lf 2105561) (lf 2105561)) (lf 3227943)) (node (node (lf 59926672416781) (lf 8043555122140730982430) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114897932) (lf 74767730311176) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1957999) (lf 3391835))) (node (node (node (lf 110512261243017) (lf 837755297094647836) (lf 110512261243017) (lf 110512261243017)) (node (lf 11437260579666835849238) (lf 9371864822732938641460) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 119311441649815) (lf 97864319909900) (lf 119311441649815) (lf 119311441649815)) (lf 138004481663163)) (node (node (lf 117658348617879) (lf 1144026463994478659) (lf 117658348617879) (lf 117658348617879)) (node (lf 8389107741) (lf 10805583884) (lf 8389107741) (lf 8389107741)) (node (lf 16980353243) (lf 801723204829069334) (lf 16980353243) (lf 16980353243)) (lf 3293449)) (node (node (lf 125905692598437) (lf 8043492070646436053020) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953868501719538221060) (lf 945846092506480676) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8121098313) (lf 9224263847445717893170) (lf 8121098313) (lf 8121098313)) (lf 3162419)) (node (node (lf 34637770711055) (lf 9150422816960100646942) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967751) (lf 675614718681071624) (lf 131405666967751) (lf 131405666967751)) (lf 1144046262788374702) (lf 3342691))) (node (node (node (lf 9887797121271134789636) (lf 1134993975838007326) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12282290327) (lf 9371873833230728282170) (lf 12282290327) (lf 12282290327)) (node (lf 8120901719) (lf 1062964968028782604) (lf 8120901719) (lf 8120901719)) (lf 139105067180221)) (node (node (lf 50029859676187) (lf 1117024657037197379) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309023) (lf 141298250317836) (lf 4228309023) (lf 4228309023)) (node (lf 8523604047) (lf 11140382746) (lf 8523604047) (lf 8523604047)) (lf 3277079)) (node (node (lf 12215189671) (lf 8043591149838238384156) (lf 12215189671) (lf 12215189671)) (node (lf 117661570236615) (lf 1157562555134066738) (lf 117661570236615) (lf 117661570236615)) (node (lf 1958123) (lf 115462009143366) (lf 1958123) (lf 1958123)) (lf 3408193)) (node (node (lf 3288702993) (lf 6641602578033813061672) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 7748515291257270468616) (lf 5436416017) (lf 5436416017)) (lf 2056435) (lf 3506545))) (node (node (node (lf 82209907429036952849072140) (lf 1116987273641484332) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622761) (lf 9298239987019668127816) (lf 12416622761) (lf 12416622761)) (node (lf 14564270233) (lf 11140382734) (lf 14564270233) (lf 14564270233)) (lf 17114816703)) (node (node (lf 1302559) (lf 6641602564839673528336) (lf 1302559) (lf 1302559)) (node (lf 516153) (lf 141300398063630) (lf 516153) (lf 516153)) (node (lf 1056863) (lf 8707610890496253411364) (lf 1056863) (lf 1056863)) (lf 3440925)) (node (node (lf 101716168319113) (lf 9371864809538799108124) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502125705) (lf 15839010924) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104127639757) (lf 1062964968565866578) (lf 139104127639757) (lf 139104127639757)) (lf 3342663)) (node (node (lf 1466419) (lf 9150666016837537234984) (lf 1466419) (lf 1466419)) (node (lf 1522266157712302146) (lf 129749619949580) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 17114800343) (lf 3375485)))) (node (node (node (node (lf 4630814725) (lf 954842291477438480) (lf 4630814725) (lf 4630814725)) (node (lf 103915996995749) (lf 9371765740242601426990) (lf 103915996995749) (lf 103915996995749)) (node (lf 14832804037) (lf 90167738400780) (lf 14832804037) (lf 14832804037)) (lf 68727731871803)) (node (node (lf 47830836387863) (lf 1080973869248479267) (lf 47830836387863) (lf 47830836387863)) (node (lf 16845856947) (lf 9372026969911710318676) (lf 16845856947) (lf 16845856947)) (node (lf 6241869909) (lf 1062964968028782606) (lf 6241869909) (lf 6241869909)) (lf 3293443)) (node (node (lf 1319071) (lf 9372080980121890029592) (lf 1319071) (lf 1319071)) (node (lf 1450145) (lf 1318938) (lf 1450145) (lf 1450145)) (node (lf 9445732885817342951584) (lf 11141021734) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3375401)) (node (node (lf 11068532865974057410596) (lf 6862999530218191224862) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 120960239378628) (lf 801715503818178568) (lf 120960239378628) (lf 120960239378628)) (lf 69826572574799) (lf 3375457))) (node (node (node (lf 109962438312073) (lf 1080949679992365084) (lf 109962438312073) (lf 109962438312073)) (node (lf 12416639155) (lf 9371783759039157452854) (lf 12416639155) (lf 12416639155)) (node (lf 122609976631447) (lf 1062957271447273484) (lf 122609976631447) (lf 122609976631447)) (lf 9372081034554964132026)) (node (node (lf 1253401) (lf 1135020364117164099) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 88519812939784) (lf 16980091067) (lf 16980091067)) (node (lf 14832803997) (lf 8707745990788493377558) (lf 14832803997) (lf 14832803997)) (lf 3244301)) (node (node (lf 125355869667493) (lf 9371657643955939688476) (lf 125355869667493) (lf 125355869667493)) (node (lf 125908377215173) (lf 11141128230) (lf 125908377215173) (lf 125908377215173)) (node (lf 197920146980936) (lf 11946328114) (lf 197920146980936) (lf 197920146980936)) (lf 3326259)) (node (node (lf 91277957943850287122137102) (lf 8043699237328807100446) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130855844044998) (lf 6567779555349635563528) (lf 130855844044998) (lf 130855844044998)) (lf 1974385) (lf 3342697))) (node (node (node (lf 43433863667727) (lf 783718698635870248) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655849) (lf 9150566947541339553850) (lf 3825655849) (lf 3825655849)) (node (lf 5973385241) (lf 1126030756914511884) (lf 5973385241) (lf 5973385241)) (lf 1153060609606910140)) (node (node (lf 1270064574955225115) (lf 1135043453861691427) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8523341855) (lf 108862456250380) (lf 8523341855) (lf 8523341855)) (node (lf 14967070927) (lf 1071954575231434778) (lf 14967070927) (lf 14967070927)) (lf 3408153)) (node (node (lf 2751782949) (lf 7379535384781250838556) (lf 2751782949) (lf 2751782949)) (node (lf 14362984647) (lf 13154394180) (lf 14362984647) (lf 14362984647)) (node (lf 62129722712141) (lf 137452242026566) (lf 62129722712141) (lf 62129722712141)) (lf 3522881)) (node (node (lf 7583703057) (lf 9371783751342576058408) (lf 7583703057) (lf 7583703057)) (node (lf 16174948559) (lf 129751499767816) (lf 16174948559) (lf 16174948559)) (lf 16846315699) (lf 3309941))) (node (node (node (lf 96767761850504) (lf 981880382318559267) (lf 96767761850504) (lf 96767761850504)) (node (lf 16711622825) (lf 9150666036628746534988) (lf 16711622825) (lf 16711622825)) (node (lf 51133398278171) (lf 1125991174495322126) (lf 51133398278171) (lf 51133398278171)) (lf 2105473)) (node (node (lf 34636696870927) (lf 7600959357463881646096) (lf 34636696870927) (lf 34636696870927)) (node (lf 499761) (lf 141301337702414) (lf 499761) (lf 499761)) (node (lf 1056849) (lf 7231925407792333471780) (lf 1056849) (lf 1056849)) (lf 3359007)) (node (node (lf 828759099802173576) (lf 8855419025868775440412) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7969930299079227113608) (lf 17248927854) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 139104396091597) (lf 3162451)) (node (node (lf 1378133375436873762) (lf 6715425585324827770924) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 133055269994707) (lf 891795194289242124) (lf 133055269994707) (lf 133055269994707)) (lf 16309215415) (lf 3473789)))) (node (node (node (node (lf 40133852274697) (lf 1080943082922598416) (lf 40133852274697) (lf 40133852274697)) (node (lf 12685058213) (lf 7896134300734210031662) (lf 12685058213) (lf 12685058213)) (node (lf 52232641470535) (lf 945847186716147724) (lf 52232641470535) (lf 52232641470535)) (lf 13946297033705294348346)) (node (node (lf 1252047977422454807) (lf 1135017065582231619) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094124077) (lf 9298239996915272777818) (lf 4094124077) (lf 4094124077)) (node (lf 6241820749) (lf 1062931982679490582) (lf 6241820749) (lf 6241820749)) (lf 3416479)) (node (node (lf 303139) (lf 6641539521041959993372) (lf 303139) (lf 303139)) (node (lf 565315) (lf 141304022384666) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 107764085456946) (lf 1925349) (lf 1925349)) (lf 3391789)) (node (node (lf 12684992677) (lf 8043600158137004769310) (lf 12684992677) (lf 12684992677)) (node (lf 1062970472298815684) (lf 1062924286097981448) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 13503521126143666798638) (lf 3490145))) (node (node (node (lf 24740957921293) (lf 783713199668355102) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015642841255) (lf 9298140897932261146678) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967038151) (lf 945864778902454284) (lf 14967038151) (lf 14967038151)) (lf 68727732084845)) (node (node (lf 10330573028833030774792) (lf 981902372551442467) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12684992669) (lf 891801246032773128) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 7748524306153106620438) (lf 1826911) (lf 1826911)) (lf 3260687)) (node (node (lf 10846928735012546469922) (lf 6862963500321660567580) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 125358554284229) (lf 141298385190950) (lf 125358554284229) (lf 125358554284229)) (node (lf 7449976939) (lf 108864805060676) (lf 7449976939) (lf 7449976939)) (lf 3408183)) (node (node (lf 12819226791) (lf 8043735266125826129950) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 91268592222216) (lf 1712209) (lf 1712209)) (lf 132507192107217) (lf 3506539))) (node (node (node (lf 1187857) (lf 981877083783626787) (lf 1187857) (lf 1187857)) (node (lf 3825639449) (lf 9372026955618059157562) (lf 3825639449) (lf 3825639449)) (node (lf 14564384981) (lf 10066509838) (lf 14564384981) (lf 14564384981)) (lf 2089087)) (node (node (lf 33537051025421) (lf 8043483056850111528976) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325179) (lf 141301337702412) (lf 17114325179) (lf 17114325179)) (node (lf 17114587351) (lf 14093533210) (lf 17114587351) (lf 17114587351)) (lf 3522841)) (node (node (lf 2751766537) (lf 7896044218846057807900) (lf 2751766537) (lf 2751766537)) (node (lf 40136939708425) (lf 13288128545) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930637) (lf 14093811794) (lf 68727060930637) (lf 68727060930637)) (lf 3260741)) (node (node (lf 16174686383) (lf 9298077839840896450600) (lf 16174686383) (lf 16174686383)) (node (lf 14027432081) (lf 945830696323792904) (lf 14027432081) (lf 14027432081)) (lf 66528305913909) (lf 3424633))) (node (node (node (lf 936845490254913672) (lf 918833285130780707) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 67624059232283) (lf 9372062994310682837068) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626072694811) (lf 1062947375842476046) (lf 67626072694811) (lf 67626072694811)) (lf 1056881)) (node (node (lf 86441664369572614550798350) (lf 9372080975723843518480) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564861) (lf 1157516373765963798) (lf 1564861) (lf 1564861)) (node (lf 1827025) (lf 7748524313849688014884) (lf 1827025) (lf 1827025)) (lf 3178789)) (node (node (lf 1532077) (lf 9372026939125384740892) (lf 1532077) (lf 1532077)) (node (lf 972891882211803272) (lf 16778535034) (lf 972891882211803272) (lf 972891882211803272)) (lf 139104127590573) (lf 3293523)) (node (node (lf 133053122248883) (lf 7600869300864496861228) (lf 133053122248883) (lf 133053122248883)) (node (lf 64327403610195) (lf 1125982378402168844) (lf 64327403610195) (lf 64327403610195)) (lf 136355683942582) (lf 3383707)))) (node (node (node (node (lf 9740205152083120300036) (lf 1143993478645571600) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 34638307680295) (lf 9372080992216517935150) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441748167) (lf 11945787404) (lf 119311441748167) (lf 119311441748167)) (lf 139105067229371)) (node (node (lf 118208171548823) (lf 1117004865827602499) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094074909) (lf 9298276037806919712880) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 7305712376390724501526) (lf 6241755165) (lf 6241755165)) (lf 3547567)) (node (node (lf 10773096719422698307588) (lf 7526983236581629083676) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 46734412161093) (lf 11006148641) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 108863597101106) (lf 15906676933) (lf 15906676933)) (lf 3408175)) (node (node (lf 130304812884133) (lf 7600896314765679738910) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197523471) (lf 9126920200) (lf 61028197523471) (lf 61028197523471)) (lf 132507191861423) (lf 3195235))) (node (node (node (lf 42334217805837) (lf 981871586225446942) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388631) (lf 8043681238323460374586) (lf 12282388631) (lf 12282388631)) (node (lf 8191327264458147414166) (lf 15838576652) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 114852675792889672658419772)) (node (node (lf 12416393353) (lf 1117012562409111587) (lf 12416393353) (lf 12416393353)) (node (lf 4228341815) (lf 10804641804) (lf 4228341815) (lf 4228341815)) (node (lf 6376087583) (lf 10067279894) (lf 6376087583) (lf 6376087583)) (lf 3490065)) (node (node (lf 100617059377319) (lf 8043564128240474112028) (lf 100617059377319) (lf 100617059377319)) (node (lf 1468216364308684866) (lf 891810591411847218) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 16040960235) (lf 13154287684) (lf 16040960235) (lf 16040960235)) (lf 3359035)) (node (node (lf 1071961176731410598) (lf 9298140884738121613342) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436465169) (lf 8707664918298619166728) (lf 5436465169) (lf 5436465169)) (lf 1153054011731837104) (lf 3285391))) (node (node (node (lf 26939175854089) (lf 918828887084204067) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416639157) (lf 8855365006862502707272) (lf 12416639157) (lf 12416639157)) (node (lf 14564368585) (lf 747687700647411726) (lf 14564368585) (lf 14564368585)) (lf 14093889002893577273406)) (node (node (lf 85837127663781805736280076) (lf 7895918111459421437968) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819226783) (lf 141297310679054) (lf 12819226783) (lf 12819226783)) (node (lf 17114587295) (lf 16778215450) (lf 17114587295) (lf 17114587295)) (lf 3293467)) (node (node (lf 92919941079177) (lf 9297996768450533867548) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614661) (lf 14093533217) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429788193594314408012) (lf 137454792163436) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3211591)) (node (node (lf 11879653521) (lf 9150512894450206359592) (lf 11879653521) (lf 11879653521)) (node (lf 8855378520966094717072) (lf 97859890429964) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1675405039931916340) (lf 3187075))) (node (node (node (lf 14295670941) (lf 918834384642424867) (lf 14295670941) (lf 14295670941)) (node (lf 11584834534455804051482) (lf 9371909873022863589454) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 138003676356819) (lf 13153894414) (lf 138003676356819) (lf 138003676356819)) (lf 2105585)) (node (node (lf 999903581619609750) (lf 6862900447727854010392) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 2105535) (lf 1062938032812687382) (lf 2105535) (lf 2105535)) (node (lf 1810641) (lf 11006804004) (lf 1810641) (lf 1810641)) (lf 3309861)) (node (node (lf 15772115119) (lf 6641602572536254922782) (lf 15772115119) (lf 15772115119)) (node (lf 59928551661581) (lf 141303082811500) (lf 59928551661581) (lf 59928551661581)) (lf 8855504637150434525356) (lf 3359063)) (node (node (lf 31339638579237) (lf 8855247897879028072492) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308438262711230546) (lf 129749620047884) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 8121131097) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p29985 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19f451d867b147a142c28085d3146a39ee195838c9443241c2858501071a19ec33c8a3d065628d433e8a3b0ba619fc51c8a0500220c44186816f029216c40dc8b82940b241c33c867d147619fc51c867b147a0c441868529139239ec55d81710ab228140928a210baa2af273dc6790cfe28e433e8a3b0a52272401288e91cf628cc4a6c6790cfe28e433d8a3d0aae241c2808313060e2b6401c894c9cf7241c2858501072539e60358e778d761a6436880b69ceb361c3ae4e7385421912738c7d5162b1fac3f44aab8dfe1d663c687589333174428e4907920e19e433e8a3b0cf619fc51c852913920c342a18aab0afa387433c867d147619ec51e8a210baa2662555c9070cf219fc51c867d1476149c51885291392142c283850106260c34183851f0a420ddc10c802701ca0202483c9070cf219fc51c867d147614a44e4854306220c342e881fb155614840b4817d02912aae33f867b02ee15f2483c6790cfe28e433e8a3b0a4e28c42a1867b120e15ec555832b0cf619e451e867d147628d42e98998955719e433f8a390cfa28ec2938a310a52272428585070a020c1c2088377004e38e40414907920e19e433f8a390cfa28ec29489c906220c3428c852102d205240be81fa920f19e433f8a390cfa28ec2938a310a5227242a5867b147a19bc28585070a020c341838b150a3e14842088377043228d400880271442174c2268499120e0a8412c8aab0c8a1fcc05b86d78d3e1b5a58ac6790cfe28e433e8a3b0a4e28c429489c90a86152c33d8a3d0cde0c342be857b1c3a28842ea82a1162a0c741958a35089a126432287ed0d321df42004b158cf219f451d867f1472149c51885291392142c283850108220ddc517c02701092536072894c941f03243078b168ea714543a987df0f39266656e86790a1614041898311060e2c54072894d15ea3974039899911d2031401b8049145e28140b98a0e9cdf0c1c17f8da5052139b61f4877580061dd43df868c8d431f7c3504e6b8e0a04f26e6c70d1b9a0d02734c433069d399e33f867b0a8615ea732c67909b6143a731c4a901c9398616a81009277398414d82971275398649b82a512bd397e3eb874886df0f4c1b74e3d9c7a038272ec2ff09f2040272dc111055a0b4418a4e5985b2390c71f4e4b9c96120a728c52302610dbe195836e9c8f133c7288e468b8b19fc1ec85c49caf13e427d83149cab0cac255838e9ca719fc2e24e518946129419c4e4f8e8e0bd2726c5b10b2d391e1e68e470a1d392e1f683ef0b9a121a724c12502e1391e1b083ac9c8b0924721c5cb03f1390634f879a9c7f04fc12447d78d321f5a71ec4f10dca1fac3c840db9c22036a71dc7eb0e2d38d615f8e349c73044425980e48ef71fac3bd47978d3a1e5c2784e3789ea0eb23b5c7990ed51fd63fb87f48d871f843614e35852a09340f48e2f85ea38bc1024e338fd61cc2718c2f51c5f1cc43f587469c5b0b4416981489c57034c3b986db8fa61b6a714c5cf03f5389e2a0857e958f148c0994ac5958e2b1418a4e258226380c28383149c47038410486e70fb21cca710c5c70a39387e2a4851c9c3b049470dc2b10431386615881d90629385e2908523071903ee08780fa9c2b0cac1bb4e138a821472708c6eb05ea1a743a64e0f89621952706c21502ba04c26ddcdbb0d85382e10981f89c13118c7014e0784260202702c11308ce030a701c1130185380608782d501f537fe02a8dfd9bea1d826fdc5470a3937e602a8df78e0e37d63e986b49be719942fd473f8fee1cfa6f8c5450a39198e33884c70cc537be33886629bdb1fac3724deb88160fc23e0c7eb0f8137a63e987e29bcf172c28e4de58fee1dfa3b6c7f70ed91ee63ef87b89bc71c1409c4de18f3e14526efc7090d8f1efc3634ddd8cfe19ec33c8a8b0b222a226edc50b06260c440394d9f8b92367a6eccdc9067d375e3c687648d131a240014dd58dee1c0a6e9cd8d0db51a46001868f8d221a3a34ac6950e1937463868dcf8686373634a87669b9703a406980550db21ace3f086b28d0f0464343813c9b931d943c6870a9b8f173428e4dc581ce02b26e1c50b09f20eb26e0c50109f2120a6dfc34307d236f63af8dbb8fc21dc26dcc17d0b4d369633d86790a9236942e386289b6f0ca4341c7530d061a0634080028e031a543804db58b9e36ce147862a87cf0c6c1f34db19b0e1dba6d6c67f0cf636b26bfc0031afe048a6d2c50109f236942414da78232369a3bbc78d0eed1e8e28a83e70f4636be3df87749b5b06642be47058a2a1c143f0879e9b570c6c1f481ef1b531ddc3c6872c9b4f06a409e4da58a9204d433d86790b9a18ac1478d9e9b47053c09d4d8f8a2a363c0f74da187320d3a6cfc67d0cf20c3417f85f30bea10d412446878e0a1a1c39481ee9b3b05dc0994d9b9ae61ca20f5c1eb0e521a1c382813a9b331e8c28a4d978e4e1bde3ef86f69b2b364c6c785149b27080c0f646ab8fbe1aaa6c8c40b010d363e3d1872b8f7e1caa6c6c7d30d11362e20583389b13053c5924d878fbe1d4a6c2c67d0cf210c42f94d83824236060018d7f8dee1f7c3404d7d8a2a0d0c6bdc79f1af31f843af468b8d161e863d085149aef17cc11f843e9aeb10cc1f94d738fc21c126b8c67f0cf206e42d34d6f86322d726b6c119027935ae08d81ea9ad30c44186813f02d1) (ReplayFast.packedGroup 6 0x23d433d8aa3054e12841ff85d3151e082472a8a69002e10021ffc50b0cf219fc18882ff060e0c3402d808b00c23894486831300ee23d406a8abd15ba005c00a803714d227ac5058e5514ba0222030c67b0cf219fc55182a7094219f4550801107fe2a3c1048061121a1154372440182121a5a030c2090cf619e433f8aa3054e1284084867d154219bc285850106220c1c39e807d1452037437386eb0d321a7439987f100c2191408e854b03421cc2104c05b011619fc33c850109f20c4c17f80ff138603140638a571532121c3138209121a1cf45b943ff80b6022c33d86790cfe2a8c15384a10cfa2a84337850109f20c4c17f85d3089a100407f89c3018e2a6424384830c0e0f8432087ed0d320ffa200c6790cfa19fc550844d0cf62a8c2e982a709420424337850b0a02037437386eb0d321a743be87f10802191418e838f00fe0dfc56e47c3889a1b96084825d0d2f02dc3e180dc8bdf07c414843ff8efa0ffa104c6790cfe0bfc27c805b01160c4c07f89c30cf62a8c33e8aa10cde141c280845504ba023c0468a9311d20fac24285ef0c0e147410485d5082228a429181f11149082615384a10c8239c4301405b8cf619e433f8aa3054e1284337805b0d2e1fa43ea854b0c86082450586070cf619e433f8aa30a0213e40bb89d2841319ec33c867f15461284084805b0d2e1b94539850b06260c4401b82088fab140428583930fa9274e52b84871ae11f5633c867f0cf62a8c02d869700fe1b9425081090a160c4c1888a73007208223a3c523066d1cc61c9890700fd082603988f480c3175412c820880bb0424070405b8cf219fc084867d15421b3c02d890d08aa0974059405b80b61cf4581405b8cf219fc28583130622016c47a80b900ed016e33c867d0cfe2a8402d8a93088e1e44378867b15461284084866f0e620b9c12988e9013a02e44e184c509e203e4030805d15611cc63ea86790cfe19f4550805b1526111c337873d0c05016e33c867f00b628a43a3867b15460a9c084867d154219bc28583130622027c05089c311d2094c16382f5017201dc47a81cb038e27ac52e8a0a80b71d1c37886cf0cf619e433f8aa3054e042433e8aa10cde142c18983110baa0964711890d0e62138c2238451152629a4581809f0142270c47482c705ea01cc47a89d30cfe19e4283830d05d2072c02d89eb01f2009c4e1809f1c05274e33c867f0cfa2a84398845114d2111c54984e30d9e388c48682590e8e1bc433d8aa3054e04243378ac1013e02844e188e9058e0bd407c81cb00be27ac0138ab08e6319e433e867f15421b3c711890d0f221cc433d86790cfe2a8c33e8aa10baa2c0c33c867d0cfe2a8412c867b154617540fe82a70942042406a866f0a16140427c831306220c3405c807711ea00e403f8e5d14d2274c1e3817109e20474043820916a61ccc20586990dce1fb406e864108ea35ea72ec50b0a0e0ddc19580868e6319e433e867f1542096433d8aa30baa0a9c2508311061a2b0439880b9023a2ac40b8815713d5388e12c810908aa02ca6edc67d0cf208f42e585f48e271f143894a33821628ca38bc6970e2e0632368c7d90da1360e3a482f49af7181c2428a989ae3183c54c4b839cbe0bd25bfc10b1cf11aee36887d90d751cf633d86790cfe2a8c33e8aa10ba61754547807d14511a7e34f873c8e6b1fdc39a4b538a1614041c74b298f321b5253bc0a11c0529ce15380e094db175473949d98d3a042c36a80b693a719fc33c89d30a4e27624e9c67f0cf2274c5344a5d86220c347244a3b8dde1e3a51cc4f10d7b1b443ec87928d371a6c35e46ef8fee1bba51ac51f067128ce05b87c301c128c61898e5d014d289e13e8d8e944319f433c8a208d1b1a340014a21887a17ca0f5c11903d5242e05c80aa920f19fc33d8679120e242c5514a0986fe2b4a502c1171b05276629689ea93a714a44e949678cf619e433e8aa50cfe2a8c285850706ee25362938a6a9217156c50649078cfe19e42ab855d141523ce12385f8914b0c34183821880ff01fc45286790cf629e433f8a730a020c4c1888307034228246ed88f28d831a7c36048f391e6241c0728966914f35ec28a47c18f821c5a398c1091c4501fe08e867d0cf229dc33f8a730a4e14a452e89d9114e23cc03f810d129a0494513867d0cf229dc12c867b14f20a8433f8a730a5227642938a5d114a082439886970d9e281400880271216115405b4a0586220c340b78b7f0b622e0c4e4c5471ae1253603f86790cfe29cc452867b14f228242ac8b7e80ff19e433e8a770cfe29cc2938a5d0a52276445388f3114a19ec53c85d50ba6289c53681251412241c03f48a78a160c4c188802500ed1e763ce8514914b19ec33f86790cfa29dc53c8a730a16141c28088a50ba629b473385190a3e10442938a5d1b0a0db2452c9c90cf619fc2c08679114a229c33e8a7714e62534092852913b1272633d867f0b0219e445288a70cfa29dc53c8a73144e17540cc894d95ba19ec33f858103062ca4733800b0a3e2d4c2938529064a2aac08f407f80fe259a3e1c6e50fd61b3a2c2c69b0f8516062c285170b01241e2ac803715b123a633c867f147223a4518867d0a4e28ea474c679120e28cc50280110a160c4c1888077129a23a2483c6790cfe28e433e8a3b120e14a44e44907920e28845bf89070cf2)) (q (ReplayFast.packedGroup 6 0x283450543ff8c0e0c1c17f8290827b172c28e854916f624bc2e5851d0a8615245348b5d09f235bc28583ab0b9619f433c85f504360ffc08c8941027a2da4514870c87ff140427c84870cfe29846ee83ff0b2218245404a69925e2dba505c67b0cf2282a497c67f0cf2142c27c892e944f289c0f74a618cfa19e42fa85f30436104c51d4a5f86220c34094816894bb142c283832f06d9296e2e58d770be9295e33d86791b69274633f89d114ae14b42948a5e94af19fc33e8a870a5629823f2c7bf0fc9294e241862893a319fc33e89d0946f2dbc1cf8b5c941f046c0f7433f86320cfa4f2cb6508ee2c4a02dc67d0cf2016c54e852913c923a65078a0d0cf623a4507860b146d291e33f867b00b62a5c3058a4c948b14dc6cc47618f7a1d824f0c5d313c128f60b9857c94770c646e88d6c94630c646ec8d6c8f7b1f4c3de47e39ae61d52345c68b0fc528b608d8d8e94531d0c29b87a6944f373c3974a1f827a1a3e001868f0e15287608d8a26942f1454001868f0f49285633f8679142a285a509c67f0cfa19ec5094a1b86320d0c4efc0030ebe1f8434249dd8e0a04ea4e8c9dd13be149c4e84a1594fe164453d47a78f4e1452509ca9f13d214b45334a0f8cf623a4515860914592836308860f0185282e4f68a850c162a0a4f6c67b0cf2290c5238609148927ae2c78a1a80ff01fc4a0c5950b26016a03fc67f0412163c50989410c2201fa4dac1191bc526ce025804d1319262e33f8679136a26cc2c8898a8d6b03a402a80031b1a1ad24e9c017038e00dc5bf49cf83b601ca1b9c3dd03c601d21b8c3710a0a0dca4e2c2bb0ca5270e1e984a50a1d027e089809f020525e61ed807292ef12b43284975854e190a4b3c51f0669258627984f70725253622c84d5079a143a487c53f0b59243618f83c1070d23de2788a3b01f123d6084829901920372479c449011e02ca070c10d0072127c07047e982120a8c01b80e0819b000c6e980cc8fab097422a86bd89e21af4059477f8b8e18aa366cdcd02750e5e086825d08aa39dc03441cd86660cdc28f8392818719ec33c867d154a016c188830d11ea030c0e685270a5229ac4f6836302e1073647a8943039a2b9c57a867b0cf2141c28087e915dd073648680c311ea19ec33c867d154a016c18984f906220c3417f852913da05c401288f7039a040c4e280490096287c5458d69068a17e20e6c0c306220c340b888f50cf219ec01288f7004e0c4c27c82ff0d9a35a43ea83451461030e33d86790cfa2a9402d894d018619ec33c8311039a19f4552805b061a05bc1cb40c3862623d427c82ff0efe0d1408080c3114b091c056477f91ea030c36ac43d069d1b3608080a481871b5433c867b0a160c4418981cd00ea23dc08688f50676141c27c830d05fe030c081890f138a005c00a8a6b13da1b341a28a8b0faa012c56f808d147a38fc109817d1cb11b3633d86790cfa2a9422a825d152a023c26280b30d9a1cc63fb877f08391b560e688f50cf619e433e8aa50626141c18687310186243c22a825d0da91fa620883f915211cc633d86790cfa2a9402d8311061a14a44f6816f087a23ca36ac05b0cf219ec28583110626073403a88f70792073c33e8aa5015e2dfc293852912ce29ac4f687310b622aec337c54312c1073633d86790cfa2a9402d890d039a00941cbc52913d9073648688f506c622940e680110cf619e433e8aa500b619bc18882ff11ee043429489ed004e057c4878975166e097422a80b716fe2bd436a83970f321f1c3f485b492eb19e433d890d0cfa2a9402d852913da009c487815f11ee043447a8363114a0734008866f0a1613e418882ff0c0217fc05b8b7f0daa1e643e383970b6a161c0df83b10fa925862908dac872f19ec33c850b0a02152c483839712f200e453c47e98b0e06a43f449438b92361247ac50b11ea141c1ba890c925f151c1d685a4921b19e433d867d154a253402d48f58cf619e433e8aa500b60044293852914d627b40e68027004a243c47b825d08aa0f2447a8b7e8e63016c1e4867b0cf219f4552890f08aa0974085866f016e1b543cc87c70b6a241c4bc87310072283453c812506560212483c3130a020c1c07248f580b619e433d867d154a149c535852913da009447b80270a16141c1b683130a020c1c47a80e5010523d633d867906261404183832b14f200e40728978914b19ec33c805b0626142c18883c900e623da0e6c05b0cf619e40e681cf13da009447b47e9837e287a3eac67b0cf22a2c02d8a1f0b2619ec33c8a8b0cfe287c2d5804d15e11afe3cc86be8e7b073c1e480668e6710cc053473180b619ec33c8559006e25e2375c36306691b963cc86ea8d3b0d8c0174401880225d44b080cb125d100620089ab018e294a030c67b0cf2018234cc67b0cf2140427c8487090615042e6862a8d2f0d8c016462780b619f433c8a5b0a52273a200c0c9018a27021ffc05b0b622da2104c679128619ec33c8a1f143a283c50a407f81922c5a02dc67f0cf21404189830700b603944bb407786c600aa030c5410c5d016e33d86790cfe2a8c33e8aa10a160c4c188830d060e0bfc02d808b00c201dc71288f5121a082403f8039156200544f58add0baa28a452e8581120e2b62104c6790cfa19fc550831105fe0c1c186805b01160184712890d04ba1154285831300ee) (ReplayFast.packedGroup 6 0xfd41f74d81879e394a6bec2b103a20c5256bc6330c56129c57c4ad595ae2b5418a4d7b87f217826bbc5231676078419a8d7187aa394a142c5cf041e0a126b7c1dd0b812df60fe813096bb16bc2984b47879e0d2a5a2c26702dd2cee29185c503c207740974b3788260f9259ac3e506a2104c1a64b3388260d0a595c72b0d192c5e2e683f107de107c5774b0b874e18ba583cd81023d2c0e3198629055e195257cc2b50ca92bde2e683ee95eb068c6b64af182a204ea204c40907e12bbe23e847f0a1d1ee63dc879c95cf17341f94ae586a20d2a56fc68306492b766eb834295b307f46b54ac19bae0d0255ec5b10a612aee1b18336956309743a7462f86be0d2a316c62f0a3618b252bc14d14ad2a961e583349547001c3484aa18dea0bd2453c8a706812a7e1fa8338953b02e40174a99840635aa54ac35115270fd419b4a9186aa0d023f0c7e10cc12a3e1ad83409517052c0a34a8782be04b23ecc7d90a292a161a08a839b7a0f92540c0090d2129fe3488a7d8e5a35aa142c28503f129ee234808494f3085c0994a738c361472536c519026529ae0da815b028929a602c804494c307f40f64a5f86a20d0252ec3cf03c2394a52dc15714af001c08f4a3784360522513c4131b4128561a88a0b87320d2a4e9c1a30b5e16a24bac059000a1a243578044921b365c09148f38016047a3fbc3f907c91fae05c80828fc31e5c3fe47df8a460ce23ecc77707c91f563428d7906811f4e1f28db106511f362ec81ec8f9716d42c2879080ff11b403f47c5821238f206dc10901b51f0e1e389d28f7f042c3ea47bb89361f0a3dbc10b11e51ed624b890c8f3319cc4ba478d8cea29b23a8c2671c311d0e1308e3e86470c5c1914329862e0ca206fc10901bd037608480dc8cbf19c432f46618ce2198232dc6710cb51976338865c864f0c5c1934325862e0c92301c6750c0518fe339863e823f045c08f434186320d02091c1170245048608b812080d704340354067821a019a05bc10b016d02c608580b08167042c05940b5821602d2320c6730c81191633986448c8719cc32145b58cee16d238dc7510e351bb63a886ec8deb1e6437a40038e86000a397c7430e5d1b863a186e08d971d0c36546a98e861aa236fc78d0dbd1b263c686c88d631e3435846a78f1a1a9a3cac7c50f291da63e287688e471f1439147818fb21e023bec7d90ef91ce63ec87388f271fac3c947878fd61e1a3a0c7eb0e811e6e3fb879a8f0b1fdc3c247b38f7e1f3236ec7bf0db91ec63e987ba8d5f1f4c35747ab8fc21eaa351c7e10d451ea63ef87ca8f4b1f7c3d4453d8f6e14f23cdc7b10a791e563da853c8f271ecc29e45158f4a1452278c79b09e11e463ca84f08f1f1e4c278474d8f2213c23a5c78f09e10bd63a682f48d271d2c17a40038d26000a342c68500050f9618d83e487d30c6c1f440f5820e03d207bc10701ed01a6086806893db046c6c941ed823607b209dc119027504de08c81368273046409c434386320d0a07cc10701f1027e26c809e92ef19ec4bb49c58cf627124e7c115139d25e608a89788e7b043439e48f5892a23d21b7c45f06dd276e0888e629317043c730492f87a6395245dc67b1c1d22e61338e1c80e30454038406f822a01ba03ac11500e901ce08a807281cb044407240ff821e03fa2e1c67f0b85170633f85c08b7f19fc2df45bd8cfe16f232ac67b0ca9181633e860481fb043c07e4101821e0402336c6790cd9194e33d86528ca319ec328464f8cf6193a326c67b0c990dce08a83728f3f0adc71c474985ea1d24388c7d90e211dfe31a86308e9f0bd42788e410e9d1d163a282f48ebf0bd43a8874e876b04646d143af876a13dc1d7471d8a6e2da2386c70d16f507be18c81ee8d9b1fdc38e43b39af21be2189c60707fe2cc20f7c1190d9904f608d821b03dd040e5ae813d125e19f433c83190f3e17242f98413020614d445c8ddb1661040e3cf867d0cf217242f984130bea086c18c892f0206295c3bf827313da0d0c3af87e10e52283c5a141038f3e17240818a690cfa19e445d85f282071e7c33e86790b9217cc21a813d125e0c4c28584f906220bfc6ed8b3515ee0ecc0df8ae502060e7c4c580e916151e7e09e867d0cf619e428384f9142a1e7c2a485c70efe18a42fa85f304e611b410d8413087e091c5958b3313a3046c6d5479f942a29a43cf88bb88262dec29d892f063222e64f68a0b16851e7e45c8a69125e19e433e85f9048e13e428583b3142a140424089ed0f3e09cc3868b7d160e10644ed48b9942a04f418382ff13a22cea3cfc21b06321e7c5be8b47160e046c20c8a268f3f086c18c853b145a0c6433d8679168a2be420c8dbf06861d7c3f0879f0a2a22e430488ba942b19f433c850709f2296a4edc67f0cfa29f450a8a7b0a5204fc4ed4a298a92295a505c11b1af927461488a0a827b04f41ffcda516f504f65ae8135027a367c7378a0a827b141c09e85190cfa19e42f984f90bea08fc21f8413043624bc3b28d6f0a160eac30381190a02121c1f88a5d07fe28dc57889411cd51d9629d8b6e87ff146409a811906861d943c6870b13a2052c52f813b043607da09ec3ff027a15245bd413d87fe04f45bd877f8cf619e43bf413d827a39ba1ffc13d026a367c1ff8a0b8a0213e430384810a1624bc1d5870d13db28dc576470d93da))) (q (q (ReplayFast.packedGroup 6 0x1acc3618055144e026a02dc05b1af923a602d8b169113016c57747d380b6270a3a9c05b12991d4602d8e468e3b016c3a8467f80b6396a287c05b0a1d0c5602d83148cfb233c4df467b818e257a33cc00f064e2aac090450b859e1982283c6c7012914061fc87d2861b0c3419444f99bc21eac55e448192ca26bc0628a4087ff244c4c380c913010e361f584828627052c29943118b8e387a186c1170ea50bfe08c89dc8207054409c40c3844235aa02dc1030186016c285850106222d4454b8ab916fa0bfc186811b1bb62d0a186c30d16de016c5b480c3062636a417f8d990f3a1cac3d28abd0296055c0a38b250436376c0988ad916850c461868b6f00b62da42d883131b5219fc33e867b0a16141c2808317063a0e345b983ff06220ddc53288891b12299a188cb7306222c94285850100b60c741c6830d16de2da42d88da905fe057c4ea43ff801a2b4a188cb73001e045c18e8317061a2dbc02d8b690b620c4c6d485150f3a1d643d28327157a14bc2e9814b13ad0c364e482ff96620ffc576831105fe19fc33c84810a8e0c342d3448182062bb418882ff0a1613e41d886d4861b040c5a18b3103460c3410d868704fa2c4a186c67d0cf2378a17fcb430c0e2cc433f86790a0213e418682ff15fa09241108941090223a41398a0f0e5235cc6d38b6f0a8e2bd42d3431182062cc44a1871d0a0228a427c848116f6016c5b4867b05fe040458989e50622241c4f188cf94a203144b9471d94522dec5b2831b00b62da429c827313ca2dcc31b86171bd23862188c05b16d219fc33d850b0a0226ec4df8557072626ba061c67f0cf2145c28c80c30b4a169c1cc81a30e3a28845768afd062237d43868b128623030c4e48b31023219e433d85170a320c443158b7b0e3a250c5b2831b00b62da429c87a08e3b145c33f86790186370c2d243118cf2145c33f8db901850c1e3598052818727ac38e80c3060e2dbc4678ad2860f040c4a1830d01860c440b48ddb061a030c18889e702d2146428b867d0cf619e428084f9060e0bfc24186290522060409f85f493cf0c1c188805b0341233e02d8b690a4604a45a88b7306fe16c433f867d0cf629c453785d51449030e5b780c30b622a6a38ec05b0a161404196838c81871c74061867f0cf6142c27c83b115111c760818a9b0e3a2c945b981170c6e2dec33c867b0a2e146431582730c5211b433e85f30bea250c209821b16ca233c6d58b4293c3003c19240c396de0e640818a9b0e3a016c33f867b0a16140459289e10186163c4f4834b13ce0e345a88a0914e1279e1b181571571278638e8b250732040c54d8b6f0cfe19f45468b730b620d2c19783631572055c4f089e6951b1c7402d852494eb0fe41934a539b32284e3958d6a8e3b016c5b4871d16dd275e5b98b510cfe19ec28585070a02284c1b6894316ca10441fc8a8c8e3b148c5a8805b0e3a142c2808e1716e616c44eaca09062e19fc33e89d714de275444d85d30a5a1d4c19149d78cfe19f433d8a7113ae14a453a49ab82321c146d348959342264c04888fe911f18244d548898cfe19ec44a888f0aae2222189c3130205233e2e7867b0cf2140427c8a528627233c5bd831306a2383a6d4c53716dd35a62e68e1e96fb0c6c4a18b64952f0e4c375431393920c4a467ca9b13c6233c303867f0cf6140427c89410902279454b4a9b80b62da24f5ce0f020525064a181028f731ee42b048cf8a4e016c33e867b0a1614045b488cf16a20e344f58a0914e9233e4f5805b16d214e429383510cfa19ec46888cf1b321ecc4a083f50bb62dca4f5c05b16d2278e31b8b728cdf003c194407f829e04e2030c15f025d016e03f867f0cfa19ec33c850b0a02150c3378a9b00c2278c4f5838f0af614642fa8d6900b527ae4f18543153601844f5805b80b62dea4f5c66f0206142c27c8311061a05a40b889c913d52a6e08189431b8129661f5848094ab36a40f64a478d2a1eba506c21b03fa07da4e6c14b16f9189e29f851c80b727343138a0d00b5278e0be807e939b19fc33e867b13c628343048a5514b214a44e649e38cf6291c54d852913c6182c4e54a9b8cfa19ec54d860b149d37466c38326947b37442da476595060d0a386c0e900a91a666eb833e80c301fc33f867b0cf218a40308519147918663f286188cb306a409c407f8cb22dbc33f867b0eca150c28e851f0a1614041c785810cb219e427c830702ee03943158699076201fc3864d898ba61d4c1934b538a4214723b2c10316a6146433d867f0a361d940a2857d0cb2142c27c8311061a06640b889eb86c627aa3b2c1030cb2250c2e387651b122cc23b2c76516f5362608c867f0cf6146428d857d03062b4c5b2831b03321e746c48dd31649386608c87a09c1f142c27c89eb87620d2a4a0c50b0a020732104c221145901fe33f894100fe27ac1044b538a3219ec33f851b16a615ea6f1c43d0bf136a66d483e69bbb1be46b9813a9bb31a3c09d4dd38dee23ca6e8c5850ff5373e0af814493b3276417a4dcd9cea0cfa32cc67f0cf214fc2d34645839e0f2415384a102121fc43e386430c8a16d4300865905e936fe039807103be00ba6dac0e5056602126d6c4af055a03926d2c4a3090d368e2e78e0a9b430b7c0804d9f93be0cfa6cbc1d500e928de0d18a369b272c547274d8f8436051a6c6c4131b0b) (ReplayFast.packedGroup 6 0x10fa453c31906aa229a72ec5470b51396e22284c109e1396613586049cab0d3c57e834a9c8f04640014e41869a0f341a745538aa6178271fc0e9012938f62e385410c6538ae63e84771c5538c636d80d29b17148c6c54e25819207b2711c36306992dce0048b729c3b0fd40434dc3894a1d1c1e98dc29c2f14dc3ce430d862e0c326eac7a10f7a39323d1c31b0f4523ce0c588f29ba319942d24dc1837216a26d8cdc9067d360e6ea811e8e67043c08987329afb172428e47b98c6e1ee2667c0b30da2360a595cb2b141d33366e8875c8c47188c3364ab786ba0d5455b403182c61c5c01848cd87a22332652c26704be051a1c6c4a3099a0e3263ec47707d1273e014802f07b6273a63dc02f005211641ed850e98f30e7c1aa833e8d77097422a80b50d7601a263bc049059603e262dc26103a604fc0b74c5389be03fa5efc3171a6d028e2e880a303f62ea670082d5020210bc5d440a38ba20b6c05181011753134c1f94ba188ee0f9a5a3c45f08ae0d32569c4f309fe0ec20cfc19f033a0c5255ec3e51b620c9a55cc2b512ed081e718820695570d146e0833509561d1a43fc8c9168e170a2e2c5c5168e394a438c1d714ca23241a5486d842e0c5241ec6a1003d20de1208148905310641f2480587b601d22dec3cf0b791c5e131814682f305e4569811b0e2e066469547178e2e2b4c097817915a6148408d8d2a82f321fc0bc81b1151a06dc56987170372152c2df8805062a05d441448179c1a0c52403c377069920160cb854b025e04b429182b50722219238bc87f02f206dc0d88ad3151a057409f871706290e5663a8d2d073e347a0f2c2e309be04020bcc87f15a62a3408d8dcf02f2065c0c9819903ca01bc0a2814902ba0c5416d824105ba1ab42df8395102e201c6668ba9199e201462d48178236328c6298ba1100a3292403c11b18ea2aac5de480580b216c440b43958236307a0f2c17b02f105fe253865282f32b4c43f8dcf02f2046c0c085170a8615242a3812f026605240ad85bf00de05fc6958865100a0e544b08399100e040433681e4900f0e6416d82dd03cb20dc438417f856a193a0bcc87f15a6079428b8179025e056c56981e50a2e05e443f817f107a36a41548a8d100d20f60f281790a2e04cc56941e590fe2b4c54681e5036206dc0b98829062a1c5c154813f025920a6569887f02ba203610a812c83cb2b4c43f8ab910fe2b4c0f2814502b6057c03741e582ee21fc5698a8d03ca1484097813302b60aa4403c31505a205220f2c17710fe2a340f2880716860c542df82d70d59201e43f811b06060ab415782871ca616fc1e78abd100231ec5ef8c77110a31f20f2c17710fe2b4c546811b100e0b440f28315105234aa0f2c15b03c9201e0a4887e9003201c41e88371001201e4368807009e2032436c049106e21b2438c11b18ee31e44388d7c9c1f06dc18a4e07833214842bf48cd83aa01ca458c355064922ae3058611118121d643a8871916221c42ca88aa916316442c7886c90eb22c4466859310e9378e32a862c9bb716946e9c5ad03ae394a6e1c4cd0a1e116422b87469b831d4c26a874708ae143a57ec4cd15f936e60cc85210b0536ae26c8da0906f013402588369b5304cc133812e9b1308540b3813094530d74192481b8c6e185238bcad3032e1c5c53c4805900a206c2ac88169387016400f48c987b2170a456c15f10c1226e23286048e2f2b4c29185210606046c0cb887f144a05240a388250b7e04a40be839100de34ac44d829302361c5a442c63710d220cc01b881a90ff046c08c8d0290ef12ac2874861825e0ac4098485f887a02aa417c5210a86065c1818133056a28a2414c19703020aa4157813310ca148c1c8482582be051a1cac86512c20e54405c3cb07610e5643088ab0ab222b21c8c39509fe0e4238bc80b0e2e205c4178c1e9017046c42f8825100a00e460f47178cee045c2ad81c91052202c43f888510ee042401b87171385226e15d886509660e52432c8651136217c2ac88a090cb21942ad855710d1219646488649afb16c446648c98aba23225bec5f50bf6116c3024b7b8e72360a5b9c35706492dbe52e853296d310b41f94b6586aa0c9a5a8c3ef1b4a0fca5a1c1b1166307840a249e993d202623a4c1170232005412d874902b12c962a385ac962f0f74589c1e300e52bf622c87d295df150c28e40a385b6028c26c80fe95db134c0804ad985b613741d783b101fe0f34051834c95a7045c08d8cf0957b151c0dc8abd144a0b6c0804abd89ba137c2d642ab83b20aac18a482f905e00dc4324ab982ba051254dc1150226057c0144a8d951a2a5c54d4aab81d201644004a9b82362d0254bc1110226381a546c11716412a266d883e694e30444089808294df17441f74a678afa15fc15a84b10ca129961e7859f03ae170a52ecdd70f5928a62c1857d144f0f542e14a2583720522289c5130a2200143424a218a3e102c19c833707de0fc41b584cd0fa528261ec85bc93d7136407e49e98d961d9a4f3c6650be51ab62d385ad14ba0512022c045003e1a8c35649e58b9e07e24f1c5cf03ed277608c82211bb1275e132860493ab10d42e483ee939309bc30249c3857e0934727498b9c76064212cc2590baa180a4c3c45908ce02aa4c0c4d9131525362348604928703041b5802a9283129425583f0920f)) (q (ReplayFast.packedGroup 6 0x31c286830f035e394c4ad41af826e044414080c711f6019408781130c820bac0d7895d0bd2179c4a480a9011a199458241af8b0e045408880c711aa24f402483c9039e19dc41384bf11f62a3408284550e7e1e5c3a584f10e4a1bbc36081af18ee01a4294808d0276004c34742eb89f60bf41754641826e0a0427d82fd0c820bae33685c7060a140c32a82ea8c83045408880c711aa0f2433b84bf11f604142c385a312a6012c39f864112ba17a42f3894912ae023422488f68c831154320473f82220c1428184930caa257a320c115022223541e481cf0cee1424082850d0e9613c43b686c1074a01a4293833b00220dd44a74137822a044414080c711aa209c47d8065151a043c17482cf01de03ac16582c7080224f44a4873f0bd2256c4ae83c90d760054009869112621c2c4b8813f026e1f6c3328b3885030a04286830f0c8239f2285c4cb0a1519060898281121211c452789bd0222256408a88eb021e268c08283050a061904079c1cf08aa097415387bf01e603b466747bf854e12841e481cf08aa09743a780eb0f7d26f6140850d061e19dc73e48cf821e268c08882cf058e10042f48a2a8c83195446744759652114c44a428180ca045408781050222240c23a80c50532238414084e309da112422a89b9137a18fc2f384010fba2764320875e93b31424087825b139225f23eec7ff0cbd18fe0878111057e0b144cb85e908010a060878475018a0454470829912060414088828112fa00540e5825b0fba10044ec89bb0cee18fc15f89970bd214a44de463f84b618fa4ecc115021e2384082850d061e17042cd873f136226341df89b305822aa473847dd9206096c08a810f018a238414c81050ce20b1431f4281821e11d4062811511c2240c032810502220c1428187dd05020b9c128825d132e26f473b89bb079217a420085eb1372130c32f87fd0f2e195473c4281821e01940888281058a10044b887db12e719945bb47db89f60bf43ed4971860a140c32a47db8cda171c175473f8a1a0c3c2ce85c0850311d40628115021e23841408641839e1f6a140c475018a043c2848281139226f2140c475018a043c08287dd053239dc4dd87450e7e1d7c3f983050a06195423a8299018a019408781111cf226fc3cc86410baa15644c883ff1172079c1404895802e02da3eec10f0cee1f6e73b89ba8f0710641f4447582220c1428184750caa25ca31fc0150396276231ec01106e911d60878111124e0b0c481829b08e225c412e86730222045446b81050a1a0c3c729896f039e1d7c17a8b290fe60444187850d1ca625bc032810f0a06149c4b184750c7e190c2e9849d12d639ec240447582220c3c2868e5312de149c4b1811511ae0f2422a825d0ce6043c49381050aae120423a84f101da02ca23ac1110a1a140c24c8e7b12d511c6284830b0c09106e08a811300550bae2a4863080cb043c08883050a06044c30386531ce60bac2f485e70152019420d890308ea0314467896d1296024c2384475821e044c0548503060a181c32989bf132e26e4048847195fe18dc580441b821e044c28183050c0e194c08a81050222143418789a311d629444ac8909149628ac33984a1054e11242628251058e394c52681cf07921d3a032c60709f60bf43368503060a194c0878105022611c423b84750c7623ec33d867300ca031c47f8895134211243c7878108350196339810f022602a408a81050222246c46a894912ae023412882c70892106c57f87831bca18f436b87450e96019405a463b821e044431d42eb9ce6140c18286070ca6043c08887dd05d618ee06580c90c1e24b2175c60709f60bf4336811502222574175863b11fe031c46a83c9077e256c2cd89528c7723ec22a825d0a060c1430386530cf619cc23a8471022a0414088850d061e1e5c3ed8e530c0618ec3a78e81018e23540e7895a9d03045408788db039e2692175c503060a181c329867b11f613ec17e866d0b0e3a04175495d821e04444d380c712b919ee08781110cf53a0608a811111fe031c16588d5127a0f242ce895a91ff045408788db07920efc4d2859b133d23ee0878111022623ec06388fe85d70ba417382eb08ea11c408781050222143418784550f2e1f6c3e38e530c0618dc2da89a5018e256a3eec60709f60bf4739866d0b0e140c1828653022a043c082850d061e044c7298e831d02268c4758a511212293c5268673054e097422a81cf07921f7436b875f01d602ca740c115021e041413b827b120603144de89bf11c23a044dd4e83822a0414088811312b225cc4b888d711fa25bc13b827b1d0319cc12e8455039e0f243af87dd8fba1f2430186370b6939fe4b880c5137939e606284a1137d240e08781110226240c06288fc9ce7140c18286070ca6045408781110a1a0c3c2008e6f135223ac7398e79039e39f273cc11112b2140c18286070ca62944153810f1346132c1678671020a39e43af87ff1bdd39f67298a4c9cf3044c484850904ba095c5278e59144539de286830f1ca539ce28183050c0e194c0878111080239bc4d484fb0a1a0c3c2c385c1149a163c1d88a429ce301a434d8692954302341288aa101f139be08781110c22182c33e49a9821e0444304867b8cf626a2735c4fb0a1a0ec2733c5cb03f5398e7238767067d398614181f8900f39044034e5f899a) (ReplayFast.packedGroup 6 0x1e643f886e501c1019e0878b0f00ba031414c8903020a0444182850300ce138c224845513721cfc2f389d908021d7c3ee86070ca239ba033c10f161e0174062890300ca152c088806704a209744cb873f0bd2100414f867d1cf239bc3cc87e70fea197c26185eb13710a7e03283050a06036671e865080cf04540878b0f00ba031447082991206142408281110a1a1a4c3af8e4f05ea16143f98ded165211d44d682ed00ce03643a7849f0936120405b829f136d0366587805d018a043c08a88e1053201942a5850d061e138406c85b50fb6170c1d0867d0c8609642cd859d136626c21d0c115021e2c3c02e80c511c2019408885710fd20ffa06cc10f161e017406284fb0a1a161c1d083b11361019e082805d0532393c176875f0fe61a4c2c2869b022a043c58780c511c201942a584fb02220bf406c806709c200dc01c83ff090215e42b9867d0fb6190c320860704b2161c33642ed822a043c587805d018a238414c80650a9604441e183c909021f6c2b983ff006e262a06cc6930e9e1a6c06c806681e716742e1405d82262424284805d04a2097437880d793ae1cfa02ec11511d6017450381c701ae044c4848b0f020a03cc27684e908aa1fa439f86e5119e0bd2079c11511d601745038037038e044c4848b0f0a12043c088850d0f8628fc07984eb093e126c5bf848114920a7e0088e1481e704544758113121201745038037038e035c08789a3161e142408287e914661b9c37280150da2272c05989c901d61cfc33a82f480bb035c08a88eb0226242408789a3161e0194284830b053e19f433984a101e60bc40e78a4d0c0a15cc39f8a4108aa0f0c01c805d0f8a1b9c07686d1016503ce14f867d022a23ac08789a300ca13ec28680f3149a15cc52083c300720bb434d80670092012c5088a430b3e0ec2176c11511d6019414f867d01e629342b98a4101ae1ba407040f38ce6045447581131212043c4d18b0f0a120c2c08280f3054f181439f429f81ae045447580650ae215e45268a410072127c14f86e900b90a7e08a88eb079201942a587690709035e587806505da0bbc15180d7053e0a9c5038a2314a215c4526888f022a23ac1e48113121214245bf84551cb21cfa447ca0714460454475811312120c2c1878011002a39244e5483b8222045446b8959161e01940e381cf127215c43edc10f022225bc06289ba8e7f2c3c39f8a4e8cfb2c3c08781110cf91f5e162865e8f970c3c17e81bf03011efe0cc81808f7303144a3473f821e044473f46f1961e043c0888a2b1326031c4a445758a8215d453946618b8e18c22d1c5a30fb519162bd861b0b4919060e785b48c1f073c1e487ca88a711545584137826e1bc21d1c5a31cd50bae0dc8144850314e43dc425984b2183c30589c084b3223c4d1406580ca2c3a0d7c74d026f37b406e40658a120c2c08a810f020a044418285030226019414081370196032447c88d31cee24a433b83c9035e0bac2c382590802190416286530cc224b43fa84930e961154302892a84b30a0409b80cb01920e8c17581af0222045408788d31cee24a41e481cf0cee044c47c80650a120c2c08283050a060c3c3328653170224b4249829b0ab21e3c3cb83ff0fae1814495825d0a52096417a8911122e0afc09288b9123208f40b442eb835e044414081370196045408780c911a639dc49483c90cee044c47c8065060a14342818655125a124c17584010c5a0b145c08557123e15342278453124639ec48e454d820a1d2c238c7f50cbd0e8e088810f022623e42248455124a179c49541af850204dc0658111021e032425c84730976249449083ab02220a0409b80c90196043c1828503035e0a6c32a892c835f04dc14080cb0192043c08884bd080212ec49085a3122a0b0408988f9097224942f3892b04ba138c08a88d31cee24a40e786770a12041428682f50a4e2ca448e834506ea004405b4137822a043c286830f026e236c3df8e77050223ec238895d08aa04140878111026e246c24a81af0746100425e87970ffa01942a685870cb515360878115026e236c14088fb0222246c238895d08aa06bc24a81050746100425e89a50f2e019418285030a9a378c329454d821e0444200867b0c5a1cfc32243a3850223ec238895d08aa09740d7810f022204dc48d8495022a236c41d8065151a0414182850d0a060c3c4af879709e21fc41d185c1134a25c400986550cf61e642a68a168747043c09b88f7133e161c0d7828111f611c44ae84550222246c24a810512be13c436b874b0eda097408a88db0a12143444a8971133600441ba833b074523de0d7828111f611c44ae8455021e044409b891b092a04144af84f10dae097408a88db0a120c2c286830f11ee16842d189a5112a14a44cd897b12e200440b8837702de148c0a485ed0a3925c636b80b692bf0a04087813700ca12e423984bb1342267c4b983aa92af043c1a2852713350eae27d850d075610c45b048f78a1a0c3c2cd85c0835f043c09b850d061e19dc0d747bf879206be72989a4826f140c1828655026e044414080c71cee256c0d780650c5a2e0439fc5b1170904de08a81110502031c46a8e7712b60f2408781af080219c409b84bf11f60194284830b020a0c1428185870cc21ff432086530cf6124c3cb84550c0a2572320c3050a06378a0d7c1110502)))) (q (q (q (ReplayFast.packedGroup 6 0x25442b7867b0ae624ec00a81cb0a9603cc32180eb0fda1b4405a429f8222124c248867b0ade254213dc015039607ce03184f10d8201a2079c115022223542a5810509d60f0c4a885730ade24ec33d875f0fe6190a06cc05f161e017447d825d08aa019408a810f0222236c48d849501e625ec00a81f301b20f0c1e4899d134a15cc1ff82a3006e28ca0f9c10f01e625ec08a88db00be0174587806509f60bf40f983c3079223fc4ce89a50cda158c2b7866083e723ec087811511b60054088891b092a097422a8675020a25c427884bb133e14a407889a481e7043c08a88db161e0194088850d061e07cc74081c703860ffc4c48573133a0f0c07980d883e7017408781111236125408a88db00be2c3c47d825d0cea01942a5810503e6100412c80d907860f241df899d134a267c2b9856f14ca0ffc33d89890546190c1668d9281b32c3c02e810f0222100412c84bd1236125402f88fb08aa19d4032854b020a0c1428187970fe21e6406c867a84b30c1428186070ca226a20f9c05d021e044448d849500be2c3c47d825d08aa19d403281f3021e045446d8509020a14341878259134a170c078858711fe16744cf874b09e226243b686d712e201341d2889500220cec1ba899a84b3152c27d830b020a0c3c17e83c90c1e13c42c389710cda00442a085c7089107ce0878b0f00ba23ec02f80650a96139423984bb0972267c4d080f1134a0eac087811511b6097422a85090a1a161c4ab86410f8e1f2423a89710c7a266a078c50d061e166c2e1405f80ba2c3c284830b021e017c06380c90c0a269a02fc05d161e1424185860500bd03b621e834c81af18443eb405f821e04444ae80cb12550176284830b054e019402e80d7161e04444ac811511ae073c3ed805f107619f40e389390ae6259424e83c30ada15940e58933038624fc17882f3021e249c08988fd0a96041417e845501e202d4045808d01da252c3cb87430fe21e340f9894681e3017406b883b0cfa044408a88d7038e24e40328b0f12b2073c3ed857312ca12741e182ef05e6043c493854b020a1b3c3688b150f1e190c264825912d1018e07480f1147202d202fc111022a235c031805f157d035e087811100ba249c08a88d704f6035c024804b127e25a41d1829e86df11c43a240d784f60c1428180d70c0e194206bc1130222017447e827b022a235c06b801512660044032830b061e0b9c2a0836f0c3611265a9817086df38f403242e7860a140c32841f383e6147206bc111022a017446b80d700d21ae43fa86bf12b2043c49382c3022623f458782e70e7e1aec046808f01da252c4b6865f0be21002173c27b022201744ac810f124e0b0c032810505ce0dbc17a8297127215a42bb829f0743178c28e436f822201744ac8b0f00ca043c33b8671155a1f6c20085410c3615ac28e42e78226044402e88fd04a2252c2f4829e84f7035c088805d12b22c3c08789270586045446b867d04f6138424e8499090225ac173836f080218b41d0844900d211c435c44498226044447e811511ae20b454680170026258c56f832b16a90e86087811100ba249c08a88d709f61434025896907620174088810f124e045446b804b12d2012449f8b0f06de100413d82e701ae2564032854b0b0e167c2858a3d0fb50dbe088810f00ba249c08a88d7074225a41b780490b4624fa1b7c05d02220e844b4867d04f612644b5810f161e127424084e112b20a6c33980d7124e0b0c08988fd022a235c0828aa1129617a439f825d0d260bd434d86f500d203e40088017011e258c4b6834506dd0e86088805d0cfa09ec24c896b021e2c3c24e848109c2256414d867301ae249c161811311fa045446b810500962a844a585e90e7e0974349869b00d2005c497896285cf19f4087811100ba249c08a88d70c7209644b4804b15e509ee088805d12b219f414d867301ae043c49382c3022623f408a88d7161e041413d860b080209644b4804b09922a84229894b0bd21cfa12cc60709f60bf40878111161e19f402e89590c16100433685870a120c2c12c86051d0509ee088805d12b20a6c339810f124e0b0c08988fd161e01942a581050c861f9c3f987f50ebe094412e894b0e7e17a420084cb0cbd035e088805d12b2043c49382c3022623f408a88d7161e01942a58509020a13bc27583c307920efc24087db12d215cc2b7867d1276096432187f30ebe094412e80d71295096658784fb021e044417e86070c16019e200859b0cd9017658780650a96043c02e8903018a09641d0806705ce09ec31f873f08aa112433e8e790f321fb436880b7161e0174062810f022a238448182590742019c160898d057e1b944cb4449961e017448180c504b20e84033810f02220b1420082c1131a0afc4cb811511c20a64032854b09421f6c1e4871907fe15e42bb89af0072127c22487c70ed60e12224c115021e23841e484fb05fa19042c384488e330f2401b81910e321afc03586e58022005462d897c894313ec17e856b0b3a1126188866c874304540878b0f00ba031447080650cee19cc3ed89bf0ade26bc01c8aa684b304540878b0f00ba0314470806509f6044417e81c70386073c1ff898d0fb615942b8825905db1674330866c84b304540878b0f00ba031447081cf0fb6019408881c707fe15cc4d785711cf219f414c854b04b2) (ReplayFast.packedGroup 6 0x71c07844758776396a238c11b00050c36007830c88a7148c5554449822e2a8a200c3191c8d0ffe0028a688787151471043bf8a861efa1d5c26f00c90e961e4864082db17441f9416b82da0c240b543a38a8e37021cbc5451ba10e1e2e38df2870b171c4f3438183722c921b7c5d11c150bd616c8742806b0b5c01a42e385c6314a178c31917bd0bbe23289c885db09c44a642e98ba207ea173c52306690b962e881f8858312d44e242a7833204ca14fc00906ba0c9a13dc147029205740ad8e0e84b30f44039425786aa27820f9c39f035228ea085c2d903a606fa082c497070903ce24584f3091103ae05c890b1302029206cc7bd0e0d02de123814880d3172c11f81f680cf129c328406588c21812031c2af0c3e194202fc10b04ae393a02ec295049a1a4a01ac62509a219b2009c4fb021e044417e80650a962c3c02e80130192032c031840100be00d427084e509762484033892d0536190c3f7858500d219b42a0866080d3044408a810f11a6161c2cd86411251019e0878111161e018c200805d0026032c0648065022a234c17385410c3615d428e891f0aee0ffc01d8ad080bf0c1428186070ca218ea01ac10f02222c3c031840100be017400980c90226032c47c8455022a234c33a80650a9613ec08282fd00ce0b94160891501d600d449686430fe21e5c1e183c9123e24a42b182ec806b019402f8675161e017400980c90196043c089811111f2115403382e500c6100415f89190582245407580d90e360ba408a88d30a9613ec08282fd006a1e442c28069123e03c405b83fe81e300ec0c84069806a152c08781110ade159c2bc8069125103ae0878111060a140c2498491125a247c2ba865080d3044408785290b6a24442c3813f0f95019e0878111161e018c200805f00ba004c0648113019623e422a811511a619d4032854b09f60bf403387c900d20ffc14b81c701b213ac2498491125a247c2b789290b6a161c2ba866c81b31fcc2a5810f020a04442788643006a24b2034c111022a043c469810500d213c41e183c9123e15cc4944069821e044406c406780be2c3c02e80130192043c0898111019623e412e811511a619d4032810500d20ffc03380d9892612444968579123d019e5878111021e017400980cb020a017c33a80c9022a234c08988f904ba01a41ff806308021154032854b09f60bf4033892d016f15a42b885771252183c2c38a730cd901a614b81c70ebd019e02f8b0f00ba004c064810f0226044406588f904ba115408a88d30cea01942a581050536190c3af87f1039e071c3cb892907fe0f0c2b9891e80c7017c587805d0026032408781130222032c47c825d08aa0454469867500ca152c0828611097a0b14031892d09260a6c32187f10fe61e5c3af83c30792071c48f89290ae60ffa031c013058a017425e861100be2c3c064810f0226044406588f904ba0454469867500ca04140318491123e15bc2bc892907fe073c14b836e80c70194587805d002603240658035058a12f4308805f021e044c08888f908aa19d42a640358222045408788d307860f2448f856f1251004e02f8b0f00ba23ec12e84550cea019408a81050222036425f80c711aa019c4ad81cf0792004c49b803503e6124c248867b0af2254201ac11100ba2c3c06c80c7002624dc08a88d500ce256c1e484bf00be23ec22a867500ca152c28481050a1a004400b894f006a19ec2bc895109221e443b48377063a0e0201ac05d161e0364063811111f6045446a801512620044009893700ce256c1e481cf097e017c12e84550cea0c2c082830f092613c405b875f02e20a8409289448027044402e8b0f01b2031c47d80130922123c4aa806300ca2c3c02e80d9018e044408a88d500ce256c1e481cf104e017c47d825d08aa152c546810f00d203a4024804b016a24f44a986d307461a6c2c2840100d616d42c48035142d018e088806312a101a608a811111aa0f240e7839680c7045408888d50a12143400880171c2a253a009c1150222017458780d9018e2354033895b0792073c41384bf00be23ec12e84550cea01942a58a8d020a09ec307874b09e21e5c49887350d8202dc17a829d00c6004c075893d0b1a285a031c06300d103ae088805d161e031c413811511aa017c47d825d151a0c2c1878011002605bc62d8691026a1bc4396808d03da088a05bc05f161e017447d8455022a044406c80c711aa019c4ad83c90cea12fc08284f10d82097413d8931039e03bc16582c700d224f4378801118b5019e08a811100ba2c3c06c80c711aa12fc02f88fb04ba115433a80650a9613ec087810505fa0a7c033893101d613c43c887970d821b5c3b487f1016e24dc0e380f312a215bc078867b1276181c304874f08020b2c336859d127902de14f811111f6097422a854b06160c3c2b8867b0f1a251409280b7002205c2079c11502222354284850d038e00ec03583870022005c18e8377129d03c614f854b022215cc2b7893b0c8619ea075c05d161e03640638111022a235402f88fb04ba19d4032810f07860efc4a889530ae624dc07881c708020b3c12c80f280cf0194587805d018e0a7c08a811111aa12fc02f88fb04ba115433a84fb021e041417e827b07860efc4a889530ade19ec07586070c12019a075c0c70222045446a810511f612fc14f827b0786)) (q (ReplayFast.packedGroup 6 0x1b1c1fa80e91315299623680ce892711dc2494a55801a3052065c2210832046c34684930196265a529c1fd015e02124c5c973019a262c0f649bd823626f2528ce0309fa03924cec11b1339293e00783f9040619ec4b7456787f2080c2ef83e50ace35aa526c5371a91292e0fe8086949314d428e4a4181d2088447e47619c9a1d8419f4a3f87f22a1251ec00f1579032e36380cb013528ee1aa8ccd127928e61aa814f03dd28ce22b85f69457150c67343219bae1ddc3ec83211051288e18b800d00051e3629c878c943f340429d8cfc943b046408b8cc29427077c03a49bb862e26ea0f5c1fd029607aa508c02f0056077c0b4468f8d1e369a40bc9b7102d281e18b8a8093cf03a406949e19abe14ec6ad49978236265a4efc53b19bd1a0e1fc868292d70fe44b549d987f21e8a321c4770c85121617e8503060a0a4424249d18eb20a7a4e5ccc10a7632f24e2ca670265180e5c18602938314dc6b149bf8a8a371a4dcc0e913721a324dec47704fa25ce07489730d1926ee006869093731b1c04d49638a6e258a4dbc19714f118fe18b863f1c2d22b654d88ac936709f450749b18b8e172c698456186fe1582491c00d124526be2e78df0935b173c70f48ad915a373c0af8061028e04c40e882d9194a0c5202dcca500b526a61ae8bcc8e0b046c382822109ca273409d49a78232285a4d2c5491a21268e1108a1e9327045c0a789929343146421e85f6933f13741d8470784621c1a4cec22114fd266e0068c0a932f088459542ef869a0bbc2fb40d98a6e03624c9c68f0cb126261fc800f022e0c5c10189889323129c24148fd91fa283a4c7c437131b0ea41a7498b83fa03541f18089015e025a4c4c6410d012606115831492470c5c491497d857218aa4bdc3171b6d25ce36e80d292e310941b3c367069925be3bc875b12d525b63ac877712d72cd419349699c2203824b2c2211b4d258e18b8a16920f06a44838de092bf17f432b85f292bb10941a6495b83c6078401646f18a32145c3784959829e2c1a06cc5b101b1255e18c8a1692ab07746c049538a32145c581495192a2148c28f8cfa92a334ec2908cf28f231da43c8494f9b36283a4a6c5371a19252e29b8d60929314dc69e46f18de238041718632928f2d0c2df494599fe14846ae493f87f21282049c09301a524f61aa87d892770c644ef87d89273003c0068c088d631ac437f49378bfa18f2499c9330a42148c6174933980a147c606493187322cca496c6650c6524ae6018523183524a60a78d8300fd249e1fc882892470dfc6db477582360c643ba49218fb236f4414491d86aa246e20c83f915061f6212cc1df04b11a2e08d847704fa14e4345878c923300a44bc802e922f0774729482d81d220b248ac1b91b9d244633281b90d5922c61bf88b092130fe45b24903837202da47fc0c31b361fc247ec0d30dbe1cb247dc72d03d923e66ff833e91ef05bc09648eb815e0252470c70b1ad921b6406886d150d236e29b8a1691af088457848d5829a233e6ee8120917314e450e477f88da1dfc2f0489586321a423f8c14f0fe1223e0a48261028920ee1398e30905b09f471548278632000a406c16710191fce31b8d7a8fe3088409d47ef828a052413081708c870fe432147ed843628923f4c247028d194e15c86528fcf153c29847e384fa14e4245459786ae0cfa06cc59701b201fa3eec5170cca374c1cb47db88320d0a341c683053d1dd63ba88288fb310641a047d789e613f421f47cb899e36923e4c0b9121636ac05247c7847e02aa3e1cc8b07f232123dfc2190566020a3dec35d02ae19e2068c0d501a11ee639689ec8f331a9c37f4641801e19023c6c6370c2d1bee09185610f621bea3b6c31505b20ba23b5c20d06290c36007830c8c7b146431e475785a20c523a7c36500551d0e28c87428e931d243a78917019226423a7c0cb0f711d264a28a23018e263a3a1c41f168e0fba39fc0b9017602840a3871b8292074c0b847198cca18a2383c163028d1bc626980fc8dcb146427a86690daf17ec4eb85f28d9f14dc64346c18226044404046bb8242284c37e46b98a32145c15d867f0c551aa6253864c8c2b195c30a467d86a20d3233dc7010e5e187a330c2030c3d190e54483268c831bdc6c387a902420c9c29685de8c7f361c14f463d8cca17d231dc6ff0e5a187e30f81208c7314642fb85f508ba135c21f462d9b76026230fc14b1b1e35aa30dc23d03ed183e28c82470cca0e1c0a385f5085227222f1c317022e1e9c00780028b6b080c33c4423884610141f745a38d521eba2cfcdcd064d166e14782e48b1b0c9c2c4ce75068115e614781f88ae7128c287455d8bfa0e122a9c43107dd030e10180c28aa31f8c193430d861a1544194875b0eae1c043d98553024515462aa8551024615cc2f0430d801e045c18b8d990f4e0c343d987010bc21574091457588021e9a2b9c7b30df915c66468539190d15b60a783550cf115a66488539191d159e209821b0acb17f42fb45638436195c2fd454d8832142e13e847713a11216242801289f309f423b8a54868f380c702845d068d13be0408e09010d13ae3bc8ba089cb046c52944c98a6e3752022c0050089128618d87d8893b0c5c56f449981d60602249c11b1cd9122e08b8d94891304343a444818a6e13e2153c521054d017615f805c81e3) (ReplayFast.packedGroup 6 0x5e45468117023203e440981ad107e01240d587210e221ce402e828305120c5412580a1110209841318857104200540ac40a18496046c08c822480bb21bc08c829901f2204c0d6883f009206ac38f87410d9a05e40868057151a046c44380a1105601e411488c10ce60a6c3a2824b00ba0c5203cc2b70566060428d81f880bb046c4378299035a20fc08c80f9102601240d5871f0e82221c050882b0e461b3408682f7031a22044438229118219cc14d805d0e8a21e41288079104108a625a80e4831b221c43780f9102606b441f804902f2015c0c7811702320b7411b88c518be316463783bf018a063445541ad90de0a6408c81e5118a08a40d685870b22165445e88a9079e267a114c17904520b6c166c23f01f508a639087390e461fec0f288c5045203f426e88a90b2a198a114c881023604640458228858305e408d811905f2092c07d808b045a2a0a14cc2cd059623140f2883e84ab015c529418f82f22a342e78549051e18cc0c0863103f207ec15c825f05ba0c5207cc05700e625e428283dd111a22f4295852710ae272445f40a1818a0a6413f40578232070418182cf10de015c40981e303b603e40c7883f03ca231416680a0831f21bc08c82cb014302840d6418d858220aa07cc0571026078c45e82cf10de161c2c88593118a22a41e884db0761028645e8863022e1c7c71d80a110560a8c0c6818f007e152c2ac889911762302050c863022e039425984b511822194152818e80af0b3c43783030382046402b885703b2078443188bd01f220fc02482cb03561c9435f873d006e00ec4158e391131015e17d80a101f6052c167886f022e046441f804900ae051462f4057859e21bc08c81c1107e012416581ab0d9a02840a5810d0326218c4d28ae318a2015c440808d049e2084544874480af218c167886f0232070441f8049059606ac36680a10296043402b817915c612240f88879053a09543a2448990c60b3c437883f0596221c14b87148143052c167886f038205e408b81190912131462f819310c603e441f8ae301411316167886f009203e441f448984760502050c2cb011602843878a89104103e6167886f05f6079408088c509ba29fc45440a18116043408c8049059606ac38787250d9a208437a874501f2093c2628881014222da167c2fb02f206c40d981d703aa074c0e888bd10c619dc5408101107e0b3c462866d0b960a3c44382c3052e07ec11f8714859f0bec54081d103aa204c0e9885703ae22f433b8101107e218c0d88179059e05f444382970e2a022c03482cf091220840e084ca8e2b204c42b810d02f2045c08c871510f2084c50e8c5f01d2326238ac1c1022e046c12a8e2e89972a1426582cf021a05e408b8037031a1c5471d86ef1c9e03d412780c5110207c44434a89853a0a8c43c8a8580f220aa387c179022e046c08c801504b612240ac829d052e1c3c43c88870e6a07c4541c22311012a060ea881303a607440d884f310c60c0c0bc81170232039441580371802084c0964a7f838204641668595035a1c8c3fd866294e702e4053498182f20a241418a8d168626045124a5387ba01ca4d2c1b10289268e16c81d7062926561c289d7070d1c662a2871893230d6c6cf415382a604824c4c4a308ae13342874963866e0ce457e83f0927b052c35d4877866e0cd422b8876920f0b6412448eb88ee25ca347c1190d1d1a2e18d868a9163003445846b986061ae2436c3191cc512260e584888f87370c3ef47738b92186a067c09914a635aa04ac11b012a0d5449e891b0ece288c6214095812a002400680cf11d62e4c378ca9b1b9e06dc0d8817510d9033e04a8009001a033c5c946298a6e3102067c095001a305418b822111d6258c61f88b9188a15243e18be501d2022c0f3811b18860fe42e383110de2033c236877318821994319862912a605dc14684ad101a09244ca47738a6e241a067c0e907ce1dc43b987790d861b6c3978e3f019e35ac05780d503fa02024b1c2211223066429081eb826607ac09748eb927202523e1c095001a30d2249c1b30629025624980948d07264431544938d06046c18b84930a9238843e1847112de0fe4475854b11b61f446b048eb82361a4439686810dee2514475861e8f871a0c24985490b8e1f0c2a587d11912046c4b147d18a9224423e1cc8b190e293c5a98c6089270c5c2498471137a25bc1fc8d648dcb06e42a38a250be21ab2249cc8d062e124c209834d06a2190c6454683862e1a0c2388779137a046c3e18d11134a171c70f87d104e61b946868a170a6e342c6878b5313123392372c5c707c21994319862b08da129c1f4848308261b923e8c317137a34442e3811b0d1a1cac0f687d11a1a285c29b8d0b1a1e2d4c1018ce48fa3046c18b868d0e56283c10d897308da26f468885c708e21f44332863d0c52343c2fe863507f2176a3e1c31708e22674475896e8d07046c1f083170f86000c4b74095862e320c4de8d4f0b8e046c2a489a319ea02546a588db16a6352204ac9a319ea0c5c04a811b0372373c6a686831795268e4c48d4c812b0c5c64189bd01d2046c3428d730d86341c6a7822113ba262c4cb8549012a2bc40a581a304e602bc5e589cf0301262e08d89a291d7046c34286c307ea03a44c581fd03d223aa534c35d02ae270a475c8eb0109262e08d868d0e56))) (q (q (ReplayFast.packedGroup 6 0x5e41448015023205ec0d6812b024a088c4cc8228844708dc0a041ad85ca07d411b822882e705e40b9828300f3083c15e81ad00f105ce00a8179151a046410381730a8614840f8822303ae268c18a828905d208a2111c179151a0604144831503c204ba103c179151a017418a823704f505ce00a846d02f22a3408c8223045217441f982250496115c287817307960f5c07283910a4604bc0518207100205f40e9876c82e7092c072811902e63442125c179002a11b408c82290ba210220b9c1191a16305431b8172845334246888477198d08962e883f08447046468741739066228401f88688237084c034405f8a8636e200ac17900be0a0c00a89db02e6046c1478179042636940434207823231bc6368c69110a2f72102c4a5090d07c6290857c82e705cc05040a993aa10d411f806900fa02a20b9c11b02f2017c144810102e605e402f801502ff00d40dc823d029105ce02f817d00be05cc2a389810b4d05ce08d817900be0a3c1448283002a2a340a4822b090e051418a8ad303be05fa08dc179002a134426681dd00be005426784d109a61334102820709ee05e4144828304e62a3450e81f102e60c540d9811a82e708140bc8173045e015a0f8c1170232088c62f8b13100105ce0bc805f03e2083402f8015099e134426984cd040a081c0bc8289050609cc546831502e608940d981b102362872112c1170232050411181e31002317a111c117023216ac43a8ce882e7134c0e981df03c205ca103c179042605e41448283151a046402b8177025a098418a81d303be078440085ab10ea056c6354205802a05e402f828f01e507762e5823d0bf5046e08b811918be33a40bc81a3037e075c08d8c99038f172c11f85fa823703a46e588490b1e2102050c1170232339202fc05f0236045c08c8ce502f2017c0db81b1151a071c18a822b0141071e0e3821102f1071e0bc81c703b7173c73041c782f20b940798014838705e4105822b0319046e0bc81ad042605e2077cda302f1028610681f480bf005402f8179151a028408d8549030203bc38e811702320514672417f82f2045c08c8801047a317a0b9c11702fd046e0bc80a115da046c02f8a8d022e03cc172825f02e60604158831503b607740e1817f899e13442d5817e838705e407985d116a2070c2f885a682e703cc08b81190a86151c0bd8173090e19b427f84a7094a2b4c10281c71002077c589814510ca28aa102c48709fe01cc2e081c282e705e42e8811709ee133c26884cd07de2ae40b980730b8205fa0b9c4d1099e13dc0e3880103be2c4c0a28172838f045c08c8c6318be2cc443a41c3822e121c3368ad302ff200443a8c628143017c0bc81170232046c11b8ce480bf05e408d80a105b6017a050c17901de082c10783bf151a046418a81930302145c2a48547025e05fc0f0815b02e619b424384a515a602820b9c11912c2133c26880a081df0b944f280f280bf05e408d83bf01de017c0c0411b85d207ec2e780f280bf0bec0bc811905ba08dc02f8107090e13dc2678073100216b46358d6f10e9041e2e780f995ae279202fc4f309fe017c2d683ad0b8a169a077c2fb05ee0efc0bc81190a3615242a3817b03f605fc16e823701f2121c27f84a515a603ba07cc11909ee258426780ef8b82028643288751a25017e08c84ff15a601cc6b7880110ea31aa02ec15b1349015e2e881f6802b05e4050805d020e02840bc821300ba063402b8a8d02f20a2418a80a100ba00540b9820b026605e428c81f680bb028400a805702f22a3416c81c3062a082c130805d110e05cc096405d80ae005416c8a8d02f202840e1831504ca22fc33a822d01f220fc1058263104221e402e811b052a0b0c02f80ef0e8209fa0e1c20f035b05f40ba81ab94da07e20c6c1f502f105660bc81078506083c0fa40ef907e041c00a82d90142017402b8179151a0c54125820b04ca21e445f80ef1182056414782a70c9d056641f8887018a08a441540f985b203ea077c11702360a842ea82068143028408b8c60814305e4077823d01f2017400a805702f22a3408b811b1102063441f82c703560a0c0b9831510c6092c050873b0e6e1c4c719815910f20a74102415984960b1c08b811904d209ac1338821117e215c046867502b21c3c008852910260dcc45e41ab9cce05e20c6c0f900ae05e4546818d03ea06ac1088314835708340bc418d82f203e400a8057151a0a0c7008dab03ca0c5405582710bf103be07c801500ae2a340df858701de20fc0c68881021a0c546d081e509ba231445482c90582198c34f87fe821b05e4108810c831b03e41668178821b05e42e58e6081df03e400a8057037e151c0bc8a8d022e046450e80e901de3264086822d062a0a0c44380c510560acc15b82bb13ca07e44608ced0a32182c67588c50c6e16742be8ce6821b05e450e811702322c6c58c80f900ba005402b8a8d11020434141828f02e60c54431824b01421cd43a282a50546230441584b50ca10436440811702322c6c58c8179151a046c44381f51c520314676882b04ee0acc18a824b16f6088a07cc01502f2045c08c82f705120b7c16c81b705c2221c41f8a1d118a03144158e29045222ac676405d80ba204c0e3886302ea005202ec01504aa22f40e4817510c500564378015038a070c45e825510250056437829900ae) (ReplayFast.packedGroup 6 0x43c27d850309062192019c8410fb5004e3ea803f107e2c3c3ce801304e600cc45b41118a2e199431e813f0b4d043e185803f021e148c18286c0821f043c01f403380662a5c01f8523021f20fc2424033807e221409e850909f60c2c08a810f060a0c3c17e81130066002c0038aaf107e01dc20d8ad5087e218c1a884190fb21d743b187a50d8e044446f809b1202094444085310a660f240e7845516fd0446019800b110a1c6455f4033807e221409e850909f60c2c08a8305061e0bf40898ac5000a2acc41f8077164e10fc43184190066221457080e9161100ce08a810f0222237c01989248a1b0d5424e403f8a0614341c7803e913314dc28a488d8a72145201fcb4d007e0034568471981d22b0a265c4190b5500fe58784cb15a2221418b85090222140c0898b7115d603a401f88a70e320dfc5b3819916421c840fe820301122d042cd84108e330c5c4468718807f04540878111007e247c01b88dc807f04540878111007e00ec46944cb95a22d34450889909f6140c243800d062e22144558b0f15d603a426580cd0ba20fcc01f84130e722a5c10d8b2103ee07f444348ab801a0c5c4558b0f116f2bac265cb61110a132c5bb48ab89f6140c243822507ea003426248a988321cca453c115021e04444c1891300722362436c35710d9228613987d50025226627d83050a060bf4148848700252256380869e911b0fd4538488780161c82442c13d15f522060a5802890f3000c3ad4255833209523b0c5370ec121d66b9860a90df173c14781fa90d318244704865851e004a431cacf00162c7242bc4130e251fee1fa8a6e827b1fec09e48498632211409c413d827a2d02422cd730d091cce18d8732908335e43054801801e0482399c81307d104f609e88010e662d62389c3190e251e863048a7c827b04f4400810f0222044c3d047d589f6140c24346c184321b0209ec80110821ccc28481150a1a044c1b6802b10021ccc42087d505fa0c140f3801305222b9c209827306821d8c395810f022604f40524841900220fe08881130816020a41cc40b13a920060f38801090920ce353801e9057014c6fb8138904f001c0a68a0490030c2c18286c11002148c10c448586221212410c0050c11204e001877890031424281841114e1121627d84848fff052c1a881ee8ff7043c08987fa8f47171c3d147d58faa2adc5a447fb847e02923eacab706b62ad23d3c33f00061d9a3d1c54116a51e8605383eb01051e7618d8b608f0f182437f4015802a3762111c01504451db600a89908ed7005449f4757802a288a3a0c015137515d600a85748c7f005431f473d802a248a39dc01513b11ce600a89b88e6f005446d4725802a2562391c01512ad1c8600a8d7e8e3f0054413471d802a24ea38cc0151b6d1c5600a88948e2700543ea4711802a229a140c01505011c3e00a8a168d9b00543d146bf802a385a264c01509911ad600a8a448903005424044a1802a1282342c0150d091a0600a86808d130054344468d802a1a3234fc0150f4d1a4600a8d988ce700543ce461b802a1e8228ac0150a29182e00a8de08c1300543484003802a000a2eac0150d6916ae00a8a1a819b00540664595802a281a2c9c01512e516361ab849c8afb171c38c4559802a25d2265c01511d5127600a849c898b00544bd440d881a103c28744938b9607da248c1d902dd12262308a7a85b70d6c2998a5d06810b3e1aa858c859b39441558132859308f415242c78c9e195423e84ad04490b0623083ee854b051c0e981488543117423183ee8537116c72c42998b96186a14ac457095a143a13fc2db015603f213bc2b50ca109c61e5838f072212c42be426b892209963a6878708f50956290812e8497148c0974237832608be0b2812e822f098c08b422b84be1d5a111c31b0d21081e29f85b914cd070e117820d03ed063e0de883682f302e44e741198102021425780e4822f117453b410d9c4a0f9a07dc1bb092503be66880a19a7211dc6a04079851e368a00ac01500f205e414780ef01410056086817900f2173c1478a8d002a06dc0d88315045607ea00ac179002a11b403c8549051e063c0c081d9028901e608c80fb029205e407d8117002a01e40d582e905120a0c02b8119151a06c43b540fb822e01e407d8cc4835b151c5a185a681f705e408b801500f206ac2e8846d07e617c408c823b044a03ec0d68c9b18c203a442486110c1220e4422828312ed06b608b80791a0106ae6628d0108ee33e207dc11902f206ac11b823b01f506ae0bc81190356136454681ad036e06c407d80ab028e09b418a8283042207d20d6c149023106ae0808da1106e03f20c6cad909ba36840a44119814201e603c8301031a092c07281790416005408c822900ae098c040418d82f2082c0e1815d02e705dc09641599a1634141bf8c1480f305e4546807902e60a0c144831500ba194400a846d02f20464256815882e705e40b98197041e06aa0b9c17900f2005423681190ca212b41038159844a08a203cc173031a06b40bc815900ba08dc72b819700f10566546815904f506b600a8119045205cc00a846d02f217445b4418d82e605e41448a8d05060c5402e8015023206342e88228831b05e41448a8d05060c5402e801508da04645b4822882e705e454681730326065c18a8289035a0b64109818c835b)) (q (ReplayFast.packedGroup 6 0x8c15d89350526197c24f83b702121fe43fe8ded0f2e038422888e707b627ca05ac3d3011f149c4f94075804613dc27f848680cb008c28283010c09008e15a82b9057624d41808075093627e401180651401008e15c82b5057624d403a849513fa138417b802315da25fa03ac2b9056a0c0404789f301ea27fc03a8605016101d615c82b500ea280c05a82bb126a0abc4f8829305ee1104062845b08d227ec48285e913de09440d740c585720ad404789f301ea02c44ff4075816a0cf420d82b9056a023c4f980f513fe0f1416182bb126a0abc4f8829306060bdc03a80b18a4e280203ac4410212116c23489fb120a130c3c784f10da21bb406e80c512fe03fc0458075016103de27886ed01ed0cf616182b9056a023c4f982bb126a0abc4f88293060612c425684a713ea27e44fe844b067903de47580dc81eb02d415c82b5055e03d450180f70b3216740c042958dda23d207bc30305ee19b432385c081eb0ae415a830301ea27d42b78e5281eb02d414a841b05720ad415d80f705720ad404789f307820abc4f882c501ea280422882c3057624d4084874b0fea0e842c38dee87430c0c2e1433d8212032425e88e0852b0ae415782b513e20b1404789f301ea280422882c3057624d408483030962192c25389f50b8227f41e085870c2212f43f040f7898627ec14a845d011103d616182b9056a023c4f982bb126a0424180830301ea170c72980f70ade280c30282ed13ea110422d89050c4e17941e089fb13de130c12880910d790b0e15a82b90cee19c433a89ff1406280407bc30301ea170c729853f074103d62b58e52816b0ad415c80b511ce0c0c03940b5856a0ae415789f1057624d407a808f13e60a4c06e83c713e224d407a84f5096e13cc08486e30dda02d43c283bd12fe012c4fb848509aa280c4fd8671088a13c2047c2bb05720ad449a82af13e20a4c04780f711ce0cf420d80f501ba27c449a841b01ea12dc37187f50f0a02d41de897f0586012c4fb8485099e280c1dd89fc877b12dc26984df08f627f205ac6e30dde1fd44f8893501ea12dc05a897f09a6137c4fe80d781ae280a1ddc6110cbd0cf615a82b9057624d415789f105260bdc27a844108ca11642338a0113f6241412e81af91d6037437386d101661edc04580ff12fd03de181897881eb0314064897f09a627f205ac2c301ed023e15d82b5095a021a011c2b9056a04dc01189f7055e27c416182bb126a0314181848d09d2126c24a89f913fa133c3a9841b13f6118c22f890513e6023c12e80f50de61b4405a80758022005c03a88e6826f0ae415a82bb126a13dc2828137093e12544fa89fd0a120f544f9852713fd04de15c82af056a27c415d8935018a0a4c09b83b709fe27c416180c50cea042407b81af1bda1d34228844713e627ec28183db13ee012c47341af877a27c2011c2b9055e0ad44f882c3057624d4062867502120a4c181833d13f606bc20e86e31bda1bbc3c280f70096239c03a80110cc627e422687bb0e9a24141dd802313e5198e15c82af056a27c415d8935018a1d4c14a89fd09ae11ee501861108f506be15a82b9067a27ec15d8935093606bc22b89f8883b0ad415c82af13e20aec49a83bd818a0a4c06e433d85720abc15a89f105860aec49a80c50cea0424181844711be1bbc19e874b077a0ee44ff88e913e90cf618182b505720aec49a82af13e2031416188df0de61e04223849b13f206bc231845f120a27cc047833d083906be15c82b5057624d424a89fd091a106c15c82af056a27c416182bb126a031418184cd09a227ec5018447035e198c3fe86f511bf03dc02588de835f0ae415782b513e20aec49a80c50cea042414983030b0e163c4ff85c10ade27d424f83b9035d23ae06280c912fe2bb44fe48e98ade35c2470c3c10e9a37b406f803911bf01cc47348dd8946296205ac08f0169236e2e48b6891b3052416f80a5015a084c39f42d385520b4c18a46178b96189a2ecc72b1b5e1f940f683e70bb2185a02dc145028e394412582d900b5234e215898c918b00240068b8c8c33186434848c1997e326c1018ca0917f2ee41aa8bba917b0d6c1ae8d14916f0e9c20d427f84fe0402135c4bb077209aa455c40b00250ade05c8081056e0462453c0e91bf1228626784a30806106c27d8aa491130884442cd6d1bbe026a440c5490a8e19b243bc53b135521966ae820319f5218e0b08163062920fe19782950699205e2e3854512591e7626a833507961e723e5c3ef0f960fca3eac30104ce0462191c3550645004e00983ee8fa70f341ec83968f8707ec0fb8e2d05520c52009c01312c5016e009805a81f7004c07d479d802621da206c01308190a5600982948ea7004c4c4422b802608aa166c01305991d4600988168e33004c72a427b802609ea0cfc013033d1b060098c7a8d63004c3e144538026114a309c01314410aae00982aa8ae7004c474450f80262222284c0130fa5140e009875289f7004c3a844858026399220dc0130a1d0c56009831481f3199407c43ff80260d3c2678e4107de1d0c2b943c98a7218dc34887b30fca176c4af8612861f11841768605046a02aa185c247028e0eac2fb43059526128217ec00d059d067611f8e66827b06740f0824a822b0ca46c3867282271ac41ff410f8296006a01fc51f066d004e01f883f0026) (ReplayFast.packedGroup 6 0x5c40b5826102911bd616f82d901491bce07488888ddf135426b85ac8ddb0e7c6ad45a589aa135c2d246e9879e16b2373c66516f909c6138857e8dc7109420d46d387ea1282368c7310e951b060ec8e488d371294266841a8ce30e7c29d88410685198e101818b13da002c486465f9582163a286c00d0a19118e1b5874708c600aa2ccc773047a1662228c5d10bf5090e11f85cb033a114428e4233848608cc18a464b8b620d4450488590901188e3ac877712d518762e483f28c230ce419a83cd0819183e0b2812c8bdf150c12a80231c0d08ee11d82a511b20c522bcc5cf0af117ae05c802a8bd3172431345e58c1e0f0a194c36b128603040398161005d011e3558d87008e0ca406a8e1c813f0ccc01f84b115f2027c45d45df83c205a22e0cd09197223fc694443f89ee141421f45bb87160e2420d45a1829e233a160c3850c4e0b041c3459d83521322283c6d5087a17244ea81091aea22842834033863600ca2ccc56f05d1163e18c85148b170d5438942c18a3217ac16089d68adf0aa471682a50add162610881da8b0b148c10982ab03ed15be6528314885310a421d841a8ad722641cf8adc8a1318d46d7872b0a8a171c332857d0c5611b413987cd07cd094e1aa82531521141e5a388068a07174445544f18b9a22aa276c0b9014913a619b84e78a320fba271c14b1ca113861d488b689bf388c3ce834a89b7103c04244c78d46006a261c3d11b2d12f6257841089731b0c04b44b78426390a251c009001a2e4a24fc00f118912561768638837b06f435682dd029111ee1cf876085a7141471b42c981ce104c05642998b96070c14c823d059207ec169814888eb10c4233c3f307de0d3c72084cf09462d1c20d44518a360d3c2fd84db05ae1684311444d8a761452115c2a90455111e18d8684819f1b1c39580ce85570b44099813104c20aaa220c5231159109e2308a32883b14e434887e50f190ffe07484191c550f761bf8b7287ab0f4420d43c784720a240fa43c5936e04c409981d90629036e06d8138877b19942a283971bb616ec6b843bb86960d3c1b0843908350ede3cc801e87570cd419b83cb08190e861a5834d0796114a1c1c08504be0a52159c79f096604cc15980e486cf162c298433d869a29cc05380bd06ed0c3612380b71b4202b2185c20306190bce05c82c2858b1bfc40042938e7e02140418ca505250b0e017802907b60db2157c0b907e20fbc0428083085e0acc254821904ce1b0214ac7bf01090a4e159821884bb146421a85f684a7104c6c2832684a30c0c1848218839f109c1b341cb829e20020d7ccf704063542059c15706b6048437c8d790d461eac1a0833f0042007c2988533088e0974059858b074a1614369413786162752084c43301ad03de2ef87a90ce503d629c871081c310c421a8cb481bf36d404140dd86aa162445840db809a007a06bc51907fe0fca064c34f1c821212054c31b000a1a32051c0a3015103160ea8804816b141c34640b185520b442f7406780ce09dc04fc2bb010d023e33285450b4d01d61b1834a80d7133c1d84065851a0c52011c1e11191005e15c82b5004601ac473801713f20f744ff867705ee0a4c15789f1057624d4032849b076e042407b82b9056a008c03588e707a227dc1ed89f307ba023c4ff406b802e008c15a82b9057624d415789f105260bdc03584e700ea27cc1e983cd07b227d44fb89ff0072131c26081cf140627ec2f385f1140227bc12988eb057e036a03ac2f705260aec15a82b9055e27c4011801700d624d44fc849b076e23ac06e86e90ed201d44ff809f13ee0f2c4fa8039063e0e0a04fc2b50572023e26384c1140627ec2f380b080eb0a4c15d82b9056a24d400b89f909360abc01182f713e223ac06e86e90ed201ac1e783d513ee27d426384bb0072280c4fe87b50c3a152c354406b926a01944fc849b076e042403589ff0cee03da035c93513f2126c1db83d907aa27cc4fa831f00721f141998acc80cb27e4271844b089a110c4f98a0113f60f4c1e683db07b2179c4fa89f711ce27fc50182c50b1e038437187f51bdd005e01182bb05720ad449a8109055e27c4149801713fe0f641ee83d513e6239c4fa806509da11442228a0113f617ac1d589ef138e0afc0e5824f12d1019615d82b9056a24d4011801713fe0f544fa849f079e27dc1ee88e707b227cc27b83b702120a4c07086e90dda1a6c03284f108ea131c25d89fb140627f430e88dc80cb0aec15c82b5126a008c00b89ff07aa27d41ee88e700720f644f983b70cea0bcc500806b075600644e3401780460aec15c82b5126a042415789f10cee01d44fe8495002e0f4c1e589f313ee01944fd829508e9019615c82b500ea27f415789f1057624d447a82b9056a01d44fe8023002e0f2c4fb84bb07a627cc15d8935092a19dc1db8109055e27c43718ded0fea1d342288a010bce035a00bc2b9055e0ad44f882bb126a01d44fe80c9092a008c1db829305ee27d403284b9097612fc4fd89f712fe0f441e688e713e600e40e780df0dd21a6c04f806b002e2412032c2b9056a0abc4f882bb126a01d44fe867700460edc17b8065140204dc4bf8495021223d46f6874d088e11544fd809f120901d633b802305720ad40328a0100ea181c30e8a03016a27d406284c713ee0f3404740c585720abc15a89f1058a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x211610984929027003c4cd48018206274c3e347bb801a1eea3e5c7cb001600145d847cb980a001c5c847c782a214c21a3c269068d056e0ad815d06291f0e3ec8a9510511e4628b85cf15ad042608484331cd235a43e546d999e2331467c809519350aee07282bb0336160231ac9e10a722702307c31b1a71154e0c9860e858f0a0c18a4105820a30fa0c8c51903f607dc31288c482ab18d46bd41058a32145c5a98c0902aa04141638c2711aa30640a7800f062e247c46a8c19029e003c18b87c6820b30fc0c88105187e05542a98791001e0c5c3e18801108a1b62400c7c3029e003c18b86f91ae60ed410d87c78a3207dc0fe8a048f8723544828c168f23003c4ab46d98a32053c1da8a0d1001154e28f8c1b0aa62414610851f18361b641f2841312860d3236cc51f1836003c18b88128cef003c2b3c31710f1154e28c83f507f2154c610456586a2096612c8a9c898302e44a544b9966a06c212cc34b04b217aa24bc13b07ff07f410d805683bb08fc49d4105820a07741ff823d0f860ffa1d9c79907662a3a0eec10502aa077446a8c2683bb125c0ee810502aa12e446a8c2089730d54007851907f2242448d87550f5623545f587e9048e052c29985fd125a17da24bc10502aa235460e42db82ae0b6a1ffc1551846147c60d41dd820a05542cc8c1e82ff0fac0bf81dc820b30540828c34877302e408c406d805600bc0368168820b041461f41d581721f1a082c1d503220ed438187a50dee1c2c3ac8695029e0d5440081b10a6214cc33b85d715b604120eac1d51829095e00783f90c821a020eac21b02aa14640a781d5001e30d412b86f9024207f40fb8c1e84af1eac6bc851906aa2a4429984130ac9075610d81d51856147c61c851902aa147c61181f703f6147c5ff82a904e605546118519051e31345f380e907fe311c6f5840b08da276c1f780d30106104c36c80af097107560a781550a32095c28f8c2317ea07540fd81f703fa281400380eb172d095e0a78519183630a45f681f7063207f4502851903f6001c0758b9082ab055461f85190a2e2d4c49c825682ab055412bcc3f0323147c61541058eb61d9c1aa833f0682095c0d884c10772041424b84430f2105566218317126624044998857029e052c0aa82030a32086c0a385670c820fd41fc819107de305a2b3c1551266215c0a7814b0436051c60985190e4e1dbc4828c170c461f3c2b3485792660c5c14bc203140906460c88221182610c460b41918436064461b893b17e506464ea843117dd0556499820306aa055453a81b107ea257c14b821b03220d5428c814f10ae305a14bc2030a322a6435d8729029e35e414b8c1692bf24cc4af8a990e2a1cb24afc93306aa080c10d8a8b0323048437c8d790f5614cc2fe81910a3217da14bc3ef0323104c54841559266080c3ad87590e021cbc090812302a627b454c814f02aa0a5c15f81911c7618ec5658ac91c9d24ce61f85190a2e2d4c4998c0f12be0d544b149698442033a4b1c3170a32000c389875b14ea0c9c6c68c0a92c30fe4723896e92bf146428b8c3f16a624cc6038c0f062e2414605892587f224920eac31906360754623495d817217ac01781df02d20be4080495983fa05d4543485790ae0fba4abc3f9062e24924a5c08501022d1c25e4943801e0c5c1a8887990f206c249fc4fd01bd24f618489189277217c17689a0926b09cc0c0492d882628f2492c00312dd248e1a880ec923f086c00a42c79896147c61841d597ea042461c4029805e00a40ea897883b70b1c15a81da914f06a44538964922703a420c809a921b108c17949058862035a480c2030f4123d607384ec8f0f1e1c52b48cf8a3201a411f88ce91d70d2c21f48e987ae01c2089c37f0316044c47948e790c60512470c51904c609a40fb48df86ba270a46ecb431ca521a620585248d8f0a240e18314809f0c64027809b0d8e1a32027c31908021d9c1a1804f10d12366332854b0fba13fc27b854b0906254a282c7dd0a0a265246ac23d0f870a9428c87c3194a07da467c665070e231614d85f4845b162418a820d045a278a3bfc2730efd22fe1b0841f069913260a381490296068c264473786361cda45ec00700162e3a45dc94b1ab922de1b0895c81fb27ac07e84dd069d1c5e1368716914334a444cc4771a6113262648a150901221e07488428c97055c325477f8a32145c3bf83e690e328242dec5bd0695210610d893c84df18f41378b7c904301fc6b98446900b14dc4a840c98be203223fec79908921bfa341c5190a2e1a0a3f0c1b706291f360c588868d07263c3328683102d1f16291807d042a381419b47bf82a219623ddc37f09391ede10187988f6b10f43d3c6d514e602e426e827e8f3f001c46a40f18ab603c23cec1f90556124a3ccc157000e0482033c4a700cd0ace29182b28f1f0c643d3476d86321db2194c505065119c618c86708ad70c642b5458d801216323c2c8bd117d032e18c80ca8f030c6c4de45838b062b1a3b4c3190d211d4618c882089bf0d8c26f46c186322262166c52305991ae618086b884cf099c36041b1801e0c9a0d6c1b1035915d618c857489af01743a843db8bee135c2fa402587b60094509476190e205122c1c24b0a4628d41738ab90b02160c29f80228ea7106438845ef8bde0b9a3a5c3db00e11cfe0c58a568e63) (ReplayFast.packedGroup 6 0x25dc028814b008a16bc33e80010a62168c00f4051863607341a48346808b23a406c81cd12ee20441a383930656203c221832d06a2206418d8c3d179a32145b18b5f0632351c1bc83170002052c00f80450d4a1a9c0e486af1bea1eb4021853309360a8c1a7839909f601440298815097e0b2c06384790f161e243af877d0c020fea1c9c1cd0636036418c834d1a8d036618d8319039a351c1a3803901b20f5c34b835f979a25dc1a4c2b11005036606c8346839b0d1c0e6832d123d07360e6834705f3102c27441cd86320d241a3803f00720d7c0e684ff07ae0be40168bca86bf0d1c1e980d8869310c41a3834f05e2102c25284cf1c950d1e18b834907960d1a1a4c349062e0d1e1af831b1a720d1c1c74349862e0d7c18c8d3707a60d221afc03f07210d1e25284ab07d90be618c80171a9e00e46a48d4d0c9a18dc40e889700322172178c40b07d9064602c8151105503660e680d9065a0c6c18c891f1a8d03660e6832b065a116455d8345032210ac21980d9083506460e6832b065a2aec01c8017007e0c6c0c884b1179a35646a982b110ba18dc6ab42b182ae054467c805b1a11099e4ba8d46839b0734255803f072507360e6834b06320c6c6a3803f072617244a041cd839a0c6c01f8d53002e35643a38cf909aa00e46ab863704ce106c326845b10ba225c29688d084cf0de418d80010a2212cc61e818b14961bea0e6c4d504ce07344a0426789aa108420d41cd8a320eaa0d0c5170a3622aa07fc0ff197d027e291891e811b102c04f40398072023421882f081ff32ec31b8cc081b312cc1a3409f86c60fac55d8333039a14644a0408d8072102c18c8039086230d401f8d49002e353c21085c91a9a272431b891f0a460fc467a86a90316234445a886b0bae07640d082b110f9022618d8c3d179a052c0008cf911e61be43518977003d00e601f801706320c6c6a3843d086e10944e480391aa635646ab8637011a355443885b1118e232c326864f09fe0ad4044887a811b00fc00b83190636351c21e843700720c5c3078b0b011a23746bb85de811b0c6418d8d47062e183c5858191084a272401f8d53002e35646ab8637011a231c46884b10c9e227c15c855b10cd023618c831b1a8e0c5c3078b0b032200fc00b843d086e00e46a98d591aae18dc5b18b5f0bfe022404f834506c6103424680d90962193c3ef808c81b30c5c18d88cb116a22bc43e85b304ce21ac1fe855b0ef6228c3a687190976230a04fc3190636351c18b860f161600fc6a980171ab2355c31b814b00020d2c2298cf902421bf43d985e107ea027c4658527112d027e2588332811b0c0c0b8408986320c6c6a38191007e354c00b8d590c6e07f42eb8089011a149c46584ad1165023644b84ad1115022618c831b1a8e064421e8437062e183c1b18e05081a022425a88b480730c6c6a98d591aae18dc65c82f906020984136864f1106208c04680ff108d005e331803f002e036418b860f00722c2c46e83170cc6183c06c80390a8a005c58585a5081a0d7c1a283ab0666027c1d1845b0d3615f21d1c11108f90d7e01c83a301b100e6331831b002e0c5c307803f1aa6355443885b10b8218bc1e883cb113a206418b860f06be0c6c1998c3d12ee00e43a7807b10611706331831b007e354c6aa85b1002e036443883170c1e355c21b842503220c4429188d519f234a4101887b194a39642068219118e22cc32485d31195036600b86e30a8a0364331831b1a120c5c307803f1aa6355c21e83c30a4633e42e088510346023c48b828f0301214618d80011252062c61e46e38636198c6aa80d91a120c5c307803f1aa6005c0c88ad3190a0d2c1a883630b622f343df8a470f8d0366331831b1a1200fc6a980170dc6355435880d88dc70f0c1d388d881b30c6c3318d55002e10f418b86630c1e0d7c01f831b1aa623ac1cc83cb05ce036467c46b183523212331c431002d11f623e88c7112614ac42d447d88fa2144293885888fb14b4294889087d70d7c19983cb0c5d064621b86e2802f005c19a8886802f221c0c8803f062e0c6400b895308f9005e44385cd032200fc18b831907d634dc3588cf50026145c00b40d181a2021a00bc3191a92251c6a685cd186a25e400b862b04e60a3c3318d1e92f30c640fe82030b36347a4a3c319031630d2443c3190636351a2ddc369083511f62788d368813327c63980e91991064618b831b0632351c69b840b0321005e00b865483230c6418d8d47086a19942f882e30a920c6418d8d4719aa352c0708d4d007e352418b8d370b8e147429183f119ea16c40c88d1f11fe341c4a3888719050cd62e6847d081100fe01f83170b7610c4307403f8b7600fc19a838b071210dc20d43358a3e0ce42dd851f066a0d7c21b840c92ef0c6c61e8bcd00b232122ddc319063616ec6a3497586320c5c2058d3692e7147c48f45bb862e0c6469b851f007e10b420585bb0671123e1c4836912cd107e0748096807f116422b803f062e0c6c178841f1a710996247826492c7148c278495f8a4622aa4a1c199158d24ce28f84f0925b1734203847d07e10fce2e6841b0a1e10bc1f946998d820e7c34c491f8b9222aa480c363157601f45084787800e1e1a43ccbc30a722efa263c00d00122e22048c7330122131a103c20716890d1e04383470105215e0068009170d)) (q (ReplayFast.packedGroup 6 0x148c28140dd99ae099c66a85d104261e742908cd901ba2ff214dccd70826331c0e585d104ce33540a78a39076a07bc668870306b61bdc5d6861319b223cc5fe41cb99ae10b410d8cc70572332c02b841304ce33540e58cd10536337417485d10bea0ac46f3851f19b237ac171c00104e611b4312841d19bd072e0fe8a910eba1bdc0e5821319890b2e29c825519b10ae6110843519290ac617485f505ae22020ebc21303ad0a8e000868e84cf074466b420180021c120ebc05705560b920e8c5c908e9073628f850483930d543dd4191883613841b2834a82070e6440040f786d616ea063c665070a118436b40c58ade07da053c28f033901d609d83550aa101ae4a7813a80cf00044da40518cea080c100860280972b742c7402d86da00b2024c27f014d01160fe8046807f0d6c6d88102802f00041fc80f680030c5c00b83191a6e00042188317002e0cc201cc1990b05005e025800100920c64028801701c2353c0338d070072347c110868704fa335201cc04b0632019c6838051002e353c01f8d49007200046a6863700d62174022840b00010116025804506321f7c0a78cf480d7193435484070449019e00085990632012c68f8051002e353c01f8d490002108401c85c9009201146a686370816362c6f58cf500ce080c43e887304a239640dc85bf03910146000804504cd012e1518000804b0f442064001809601440358023004a0002035c31b06320b2c6a3400186360c646a383170c1e014401c8e2312ee0c6c02283191a8e0c5c30780510072388c5e6814b00963554000881900d6147c2a185ef0afe33e4165818306a20edc52d405180960c5c307831b0092011403a8bcd018a147c2a185ef19f2055c42780510afe07444bb806f1005014618d8075179a011418b860f018a012c2f78cf902ae0dcc02840c5863601d45e6804b0636355406283170c1e01242df82b103ae213a062c3170c1e0c6c035834880eb012c18b860f06360c646a3804500ea388c063869715a613541ea404b862e183c18d83191a8e0124022804b07520e9c06286eb06c6388c199851f107e005c01c8d531aae356434b8637119a21ca062c04b07320c6c6428049179a0314684819118790316062831b0632351c02481b9039a25dc40440c586362f3418b860f0562012c024884f09860142025c54706360c646a383170c1e01d45e68c8500920d2c1a78b0b007e00e46ed82b1109e215406288030daa012c171883483c72cec17341cd807200941a641c991960cb442e40ad887a02b2044c27d03d9012617880490632068c1a382b9179607342a581e319ea07240448587008a099c19980390c950bc61b481c8839b012418c81c9068e01140e68d4883c7078c0e4c8870093072402481a3028a022418d82f0839301141a381c9039b00fc13341c9808a0d1c0e681c900920cac1af41cd881607321afc34703920124044831b00d62f341a4c2b110b1099e20584e7067101ae18d85b11aa5012613381a3029200e41a6834f1c820d1c1b080490112161c18d806a809302242c38ad9004a2b4c24283490b22207c024884a8693072440c80491085099e044831b04ce0bc63588d0884cf0d1c02280391c46362c0b541e3868e01146c5406b80d60bc464241c9868e02242c380450692072401c802305ce078c711816a83c702241a483191a0e06a464141c9868e01140e4833304ce0d1c02281c912ce02242c385bc83930d1c0448587008a0e8c0e483631192078c205834706360d7a0e4c0450112161c1a381c907450d260d18349007205121a4c34907250e8e51a8a088727068c0a2436988160d1a0e4c31903920d1a1a4c3470112161c18d831900460d3417c8d46868f02240d18317068e00e40a28d05035231fa1a3c31706630c6c69c83191a6e119c18b831b0b9234e2044c317011234f418c8d37063634e421883170a8e0c6469b831b1a72035c6be40d98ba2241428e40898112068c18d83191a8e036420582b8865b14a446842b986320c6c6a380451a9a1f7c1998339146a33d41b583690a3235241f883ef0a1e00e46a786a9028a18dc683814f10b90366044804501b20ccc133c31903930c6c2058d4681b3022418c8bcb01b201141ba84ff07b2072401f80170072352413387df19ea055c42c88530aae156c42e865310990726044831917960d440e4826786320c6c13341c98632011418d8d471a9a00043ef8a6f19ea347c0ab87b704061be435d87ab043614cc2fe81c881b30c6c18c8d47008a000420187df19ea036422c846514de353468f815704061aec10d81c98b9217da06cc31b0632351c20180450662146421083ee818f0d845a3833281130a8c15c8e23069a031c28f852306a20c6c6a980890346051406c40c78546068c0638045063607246aa40d98e96036215cc0c700720ae4195c3630d3a0bb423e42b983460a8c0638039028a005c01f80450636354c6848bcd02a2216442985570ab6217442682b90c9d07260e48e5c859700e41a640c7818e0a8e1518431069e390403582f08547234c58588bf008a106c20381cd920a0ce2063c31b1aaa0114063803f0a3e0d3c0e4c3a90c21031e585831b122e171446e81e103c6092c34b80c681b30c6c063cbcd19f234240a6805192ee200a022c0d90636073418c8d47068e388c18d81cd179a036418c8d4711d2) (ReplayFast.packedGroup 6 0x33741fc8cc501d63354062800f06aa28ec64a87e9040e052c2da8cca819f0fd406740eb81d63372130c0af0231077605c82b7010202146d68180819f033c3b140ab814a36ac055416593be05920ebc001018a075c0ee844104d502b636a843d015a1374186423b87420b9a0ebccd1000203140ee802f19ba0fe434886730a2a36bc6c381d719aa249c64a87e902be0a7c5d641d7805e0fe40eb896c840f01a41068211047505965128cda81d705940a580c5005e03ac14c8cca82cb00bc062800f028e188c11e86ff0e5a198466540eb87f2003c101896d0589031606280eb0a46081c14b826102ca059c1588cdf13be14e466d8cd9091e26dc4a1803901f60c541c58073077e0b5c231822b121e181420d84d50bf10ac607582970a6a0abc06242978002081c01780c501d603e46658523198e0a5c0a587050a2a182c64a8dd71ae61ed466a813b0436242c2098a5f06090a5e000820701d6031412580f91996148c663870502f23252103c0c501d6148c14b82b119be277c29c8cdb19b2250c12a8199040d0ac629a80c501d60abe2918e20852f0004135cbad17fa00143874261818a03ac29185351c420b2c66f41c380020a0431b8379153e178207cc5cb0b0a12da075c001198a331c66e80eb1996080c0a782b081d703ac64a85cb19ba331c662814f018a00bc5868b1104c2335413585170a3e33640e185390a6e337c66d828f01f1070e00084190b96070c25085150d2205b401983f71bae1ddc3f2821b0fb20fa40fd8b7d06b212ec139865710360992135c00101d6325401780c504d60fd419b83510fb235e4133860a84d703ac64a802f08321284133c5351bcd098613381dd80023314157870e81d708fc0ee80eb033907766628cc7005e2eb40a6800703ba32541218ccb19ba09841338cd506b6106449082db0bae0eca133c535018a00bc1f08de70a3e336429c853719be336c147868284c300040a6869f02da1c0410d879903fa124a121c00113b9077666281dd199600045d68007198e053414b8cdc83bb3314000806903fa022c5d68007198e053409086f90dee35e43d5867303ba33541ad80b3067e14c429c8537073216bc66f839719b5077621e81dd0485076629182131ca22b1c0ec816f04c236740fa417384260f1c1e2411b8002225439f40c5998e0ae4062802f19a20f845868b11059e046c665817319aa0d5466e891b147e32542098415017229cc13381fd010a0204257841109ea09fa133c00107f20d542728d6b0e521cb43938d790eb21ddc3d4833f06460f9c6bd860d04d505ce66e81d704cd046e66880c5059e00bc25b82130236337464a8173123a33520b9c02f19a233741f0894b015e0bc4209834d004e05ca178c62d0fed0b3e017821b108a332c1108c950172242c42f841319aa0d5451f8cdc818b334466282ff19aa337400780c5059e32541788069062f07f42d042f19996080c17142cf805e106417840c5805e33741fc800f04360b3c51d841301890bfe6688cdd0002003c4b0802e85fb104c3d342f1809e3172171c0010f41077e2f58a9d03be09840b442c38dfe23ca15cccd1198e33740178bad0012099c66a835714ea10043ad4267800224940174115800204520bfc43d10be201c23485f682db000417f411592da145203ac1f109620e3a01ac00106fe0452017c035005e148c48f8cd6805f000401a817f19ae1724017826719aa33441aa8075198e22b46e78521034618741f78cdd19b211b41fa83c919be031c66d847b18b901d61338cd519a20d5466b85c9006a00bc1f784050c3a01d429086d719b213446d280c719b61a6462e4075800205b403a8c95006a335c2e48a490e0901d61338cd519a205fc66b85c9005e27541fa890b121a086c0a5807503af00345fe417f99ae00d404f8cd1175a335c2e48035005e0fbc202861d07ea1b5c268817f1b4a2d4c0638cd90c7e336a09bc5c9026d05fe26886211b4905b601a8cd719963374017816d14de174425b840503ae148436b82e319b100d60178cd70b920fbc1fa8035198a099c66a840b19ba3344101800f0ada0d5466381b101eb1d6431d4035998a00bc1338cd519ae332c537816d07ea05fc66380350436053c20580f519a100d60b68a6f05d2114426880350cca36920bfc23d02fe0ba207ac00f00e903762698a72818b242c64a409986ae06c2017c26719aa335c20980dd01ea00bc21a8421192a02645d6815f08820b0c66880af13d22a4204cc00104ce335404c8ccb19ae10d464a85c9005e03d42098a8f0eba1d8c6bc8d870c1614d428e80cf0a460fd414f8cd08133037411e80c4805f03d406e841304ce335466b8cc5086a325466e82f107662eb42cc8ccb1ad61ca46bc86c3068202641a880af057200ba178c1fd04061dcc66542e58002139207ac0dd04360b94412800105ca086c209826719aa335c5d68a8f06b61d746bc8d870f4a182c29a85c90a3a2d4c2918cd919a203d45b9853719be153c66d89370a5d0b9610d80c501ba051c15cc0010296331466e8ccb04060ac650282af80162ff214dc0b90529072e20582ae818b335c17485d1018a037666b8cc703960374665829b19a20ac404f8cc485630ed4384872b1532337214dc0dd1996072c1338cd50826335c5488763086a325406783f505fa2ff206ec41319ae0a6c66280dd19a2))) (q (q (ReplayFast.packedGroup 6 0x2b5c2f8834c8043008464280c30042053c0758d29048615241af8317076e11542ad40cb8406103461e40218186133c0758c750196315c0a78ae90802088c1af8575109210a43d786ff0e161a8c29a81a303fa07fc1da821f004207745cf44cf8186133c38a835f076e1504065854909ba156e1af86a30f5a1c2c37f8b6b197a053c1da807f0242087410f81a3004207f40ee8bd08a8334b426ec14f08a90bbe17783848593086c16444cf8e2a1c2c2e78549051e21bc0fc84b9843607f46b681d78346075a158c35d0fce28a2061c2b1018603ac25c83a3187912e6699814f0852080c6b342b181860ac45f282230dfe137464342b18186088c38584b90562133c60f83b70fe231042a08bf0899f088c38586ff099d150621883c2899f0edc26784dd1a560f0c21887f119750ac611182b0899f13746ad44b9818630d411186ff09ba3522061c0c308e7171c14b42b18e16053c158813a82ab0d4400f40c382aa030c69b446f8346081a1cbc0fb0301030e18b872d01d6345c69f820301860a7c65587b5178905560aa846f187a0d641a38d871b5e25ac6214045808a0d620ebc1d7072d11be0aa846f062e1cb40758d291aae080c061829f19721ed45e6446f82aa0d641a38d871b5e133c237896b191511be1a38daf06b2361c25c83590d420fe46978095197e1ed42888bd2888b07f42bc43c18a820a3c0ca81b3030105560aa8d47068e36bc1f383f91a9905566a3846d068e36bc1ac8d87062e1f3c239846f16b62d5c0aa8d1f012a35341fc87f714ea19bc1e084450da105562e78549051e07e431881fd02aa35322acc2210765155e006858a8aa30034167452f800a01641ad81510a5b20f41ac451586ae00243c742618afe0d445ae401b84c2006a197c32f070509be2e383c30cca09bc28a4529873e06a451888f9043623d228ac6650b8e18f45be82ed127914460a888de891b12343c1450581ce29ca27dc8cf07850f8e2ae853281a30fd41f180d089d3062c1cb44e78f2a1a4a272c39f084913760a788f289b307f414f41f3843607ca06dc00f029a165c1ab80da808b01141cb44d387ea1cf2267c14f001e133a1c7c6f7071d0e8e0c583a289a30fd4229c45307cd133e11184290e1607f409d821b13c513261db8c72898731cc25b8bba897f086c00a44bb8406103225bc007029a11362268658896b053c12143eb87d615ca259c2470f9202da258c4df1c46147c37244af8a8e06e42e486e50d5a19a45a844698e2e05c220ec469083912ae18b86c088730d4420982f8805712341f4402586c60d2c71180b900560a4c21c80248937002c167448d9b5e0cb2245c28711cd1216101800706ce18ea240c183061902b612380ac88e3080c238447d93da11ee18b872c826f10d409b4479862e18ea23ac841144911c6195832d0dee1cac30f446984360b9222acd731af219942a2813b0272086c0d18387126216b20e2c3b10da60faa028c00701d500860a7800706b61e6401087c70a6611540e280508223121c4a081110665119e3db870106611186139861488b7086c0b6445989a21b5a062c86f0b36086c062443b862e23ea080c19d047e0a24276890b08760402229cdaf068d11466c3832a889b0c5c3854449829e019a221c0030eb510c621e80ed12760e1411a889a800300043c3442980022812212c0010b39107600084c8881b00043e64407800221d21fec0010ff9095e000825687f700043f143f78002113205ac00101690fb6000861887af000443b43d5800222321e9c0010b250f2e000898a879300044ce4209800208221e2c001132d0ede00089928767000439c43a78002269a1d1c0010e490e8600088b8872f00043904393800211c2140c00105010e3e00086be86e7000435a436b800212021b4c0011c310d9e000844886bf0004342435980021a021a4c0010d110d1e000868c8663000434f432d80021a42195c0010ce50c8e000861a8637000428a43198002182a18bc0010c11000e0008002861b00042ac430580021752066c00101990bfe0008a2c85e310a448542ef8bfa176a0e3c069047e23140e340eb81d621ba16dc435070d076e0ed8db2859f000438742cb86a2077e0ef84ed121613644ae42c58a3e2bba15cc51f0c4d0ac610d886e855f080c14fc001104d0a5e28f8e1284d702e46df85ea847b261c1bb420784e6075e0c18180835b0004245411186a2197a075c21b0b9e0a3c18b81f8802b000400a40cf8826242a062c1fd0f3d00be07581d70a6a044410381ad018a04441238c95005e09ac66a8419047a332c10d83550fb2033c490426b81d603140eb8111040e1e8c66c853719b601740dc85c5011d081e07581d7018a337c4ef853919b633642908199037205961df80b10265044607581d70a6a059408881ad855e3342088c11119aa03ac06281d702ca171c017835519ba0fe448d8c950fd2052c0af815d175a128c5be829f0b3e19943aa8cdb0f560d9a088c0eb018a075c29a81650b8e051c28e87a3054a057417785c5035a2df42f3811119b506b606280eb02ca075c29a85870a6e21fc66c819904f6191c0f840eb800203ac10d8cdd198a031411e8ccb15321cb45fe800b0c1103ae07581d70a6a03140b28e210a3e336429b8cdb070e18f40dc845b1392050a0a2c145035a1cc20b2c1d702ca0312075ccd1005e) (ReplayFast.packedGroup 6 0x7f4153448b851a06e4245458f817203340b4858583be246214dc3f50535160e0a582068ae72f442b7c53b17a915b61198863028d019e0a880668abb343429d8d108ab7001418b45418e2e380a288c0050921141e25182ce89ef1cf460a44e3998214e465d44dd874200ba13fc09d04fd13266228539187d131e29c8d3a898700341c9434f8c5230fa11dc23b069d12e669888ff1ac912de2338d0e894f14ec25344b5977a0d9c1fb44a784fa06b2248c0030921127e20987ed0765081e37f872d023e081c50744918a720cc223fc1a90a76019a23ac27d0789115649c8c2b001633ca00dcc6700363182228cc9b00363272225c3b3146e0c12201c2130b350fce20183f28477390411d8806886705b44e682e4885f128c5da8005182110ae215800f00122eba215ccef000e2ee2204c857173a00145f04407898e2fb40028ba2880700240068b8e87e72ee40028c1a87d70fac5e4800d17310fae002800918650f261e48bab001a2e2a1e4c009000a2fe21dac14b02d90cf6121833d07910e6e0988491026507c62a181990bde09540f881e1144d0e362288326867b07f4271432f93a20c6a0dac315036a239a187c59506350b6e1018478847713d41d8415588ea0baa02dc05b0476052c0aa41658a4206640dc816514490b062e480c707dd09be10183fc84db390419e4265801a1442063c5c7018d00d60068034838f172c0e3425185061b1a126c5cb0f39077e13687d483b70034534410b827e042a0d2c49f0f9506460048a288213047400d4047801a011a075c2030c75036e011876081af2f4429b8bce808b062c1bf8044818b068c033405187360e74225826480430884010401b803600ba027c5450b8e19944be8400806f101c6d340218832013a00dc021003600dc06b80db18fe001c02888390189036e2e680d986ae001c00187130eb6104c6c2809881af006c0f980d70036036a06bc021003600dc06c8b9e8027173428f848f125a004c20183f2806f006c01080371906035c00380db81d6031206bc0110a0d00de01b800b001e006c01080d7034a2f8206bc00b17c500de00d8b9f003600840c880370036008406b80c598ae12d463a4037866a1734639814f0486315405c842307e613dc21a80488037006c01b80c38016001c5c9409b8a3e22aa00dc0370042006c04d835f1ae603140a6813b0436090c35180030ece036c2e680c308160fbc2098a8e818b0d7c6b983b717a21fc41da8ba504360b6a061ccab05b6030a04dc01b006e008404d835f1ae612dc0f385cd018a042414f87f1118103162e6824d1a9610d44ea83c3058221a204dc5cd06be35cc5e587f102122e9200dc03703b60d7c6b980030f5e008419a803703be031404d8549003626fc3a184e115ca200200dc549096e053418b86ff06be35cc35183fd00fe296c0fe81a30306060400d8c248137053418b86ff06be35cc351809b0a8a0ff403f8a5b03fa068c0c18181183a006e14380590035077e0108037076e077c0758bbb120a26fa0efc0eb1781076e1af83b703b635cc0a6813b043621bc2a041db81d62ef2061cbc5096e34f204dc4c31a45023e2a2808d8cca1ba40474037806e00842e680c3001e002c04680d917e203a411087f111fe1c2c364809b08260fbc2058d3e811b079c61581cb011a32d447f8d4c8187008401b835f1ae6030c06c83b709ba0942061c35f1ae60cd40ed824d01860edc12840c38b9a030a0edc3350b9a04d406b842303be076c3e983f284a31fc465e424d8fe232d20edc3b71a9503de21a89d5061e0e1206cc3350a92173405c842301b2037c1f981e5175213dc319838d04fd00de07b8037034f002c60f4037806e03dc1af83b70a8103de0108191001e002c615886f051e166c2e6840b0a06184c53785f10f21036609a8a7301b2077c21780f681b30cec09a8a7309da243420981df04361ffa01bc021006e003c00581a701b2023460d40d98a9203620d3cc1d0a9217344378c290816184c53785f103b5069620583ea806f008401b81910349030e6f88743018506962a485cd06be0c5c6b986ff066a053c1db807f023e10a40d1818303fa06041438119054234b4061c5cd018637c20c8c191004105a60b48918819b0c0c1288118806f00840c8814f167e2cf42a485cd0c0e0d7c18b84c9085235cc37f8d2300fe04ec08f8c1d0346069c0d2824d030606243a281810fea09cc5d4826f0812033432e80370cca023c58b88e284df07f42a481dc8323166c437828f0a920d7c6b984b881af17346ba84330172035c23f827e81af10cc53940c381ae10ac0c84021818600840f9c00b17c9030e010800b187a0084003800b17260084061845503e6129c0f3800b026a11241e1826f01720cbc0ef44cf80161122253c0070016133c2538b92899f002c6208bf1073e229a253c135059631020f9c0210186115400581f3183e0a5e2e7828f0b120a5c20041f3894e2fc420c81f2894f029c60f41f3983e31040f9886e839b0f0c4ca82d303990b2e165852888ab002c0078c2a880319942e38545102e07fe31584a70ca9030e0ff80c30042002c20083110862112660f8c4311fe2fc2206c95b0b8907fe010800b001e30ac23981fe8803002c61a41ff988206a40058c3f0c521122061c0210b9e001c005800f0a920a3c43781f9172630d4615836308e6)) (q (ReplayFast.packedGroup 6 0x155c3dd837b06fa105c20a87930e99071667c83551a0200bc67f89390c85045663e802e80eb01d4679410786aa073c67e4075927201d2034ccf1002e14d403481151a020a3c4d6851f0cca041a08ac01719e201a418e853919f6254430b406999fa287c29b85cf058a33ea00bccf5022a33c40e38cf9038a33cc2e587110ea6104c64d8069047e07f42fb85fd002e33fa0e2ccf10b960ae467d8cf9065a1f9418d87771bae071464d841900661f6441483e907320d441fa8333077a06aa0e2ccff09f6071468041c7838e33cc1aa8711082629bc1fa84550719071e2e8831b1bae0ae42058deb14de1334209834106860d441cc8333077a0812081c35b0205071631b819d08c2071a03ac35500e9040e081833e822b339408a81c519e9073e63089390319071667e8c6103222ecc1cf80330596326a0c8c03f18c106361cf878e822b339467a8cf119fa33e40178c61022a028c64d411583520e7c3868df506d103c64a884f080ef0014167403f873e06a401f407586b21c4c6c384130ff60c9a015c5410e2e091c38d87e8804b001c0ab835d14b6064400f853101e21f041d24023805e00ac03a802319e2148c26f40238056009468181091a6201d401580231c46137c209851f18fa34ac3bb83d4804b01d4015844119e20094650836306960e641a6841318ea069c225402b80ee01d41b1831d09be03b471185230a3e104c015811512a214dc29c8cfd031a340208ac109089215c4271800b0ab100ae03a81d109be388c21b84130a3e148c1b1834b01da01dc01181c5031a04540d5802a822b126c22440fd829e11fa03ec00b188901de03a81cf09be148c28f807719ca343c685807b8976305203bc0751c4610dc209836301da03f40e884df0a3e148c1a5802309622b4c31a880b0762120c19983d112a60fd434b80770cce0f940b080af00fa01ec2b68771050e1b0c3a481150a6e21920e7c07506c6008c26f80ed1c460d2c28f8413086e07140c684b11a22319c4168c9c822b32f420f8c8881b703a410d80b480eb008c03a8d17183e00343ab87790eb625ac697407580ea1ed4011809517e200341c987790eb625ac65f40cf802a273417140cb8d9e3222056c21b019d028622a83a680eb02b403a81d1062202846a0827d18fe1ed45208caa815b01d401180cb01b6025408a80ad182a003418880ed1a220d443218d0e815b01d4065802301b6025405681148197008c10c80950576008c52781d1001e025408e8cbf0e0e073c065867b053625ba065ccbf023a07f405c80cb04b312f40404219823a01d40118d0518fe02b41888cab1a8211543c0415f81a20fa208acc9d115a326a06dcd05115a33ca03ac02300ea045406d809502be0fe412c8023012a086212cc39312dd057e4a28cbf188615943dd40db804601d406d811519e625440af85210a7235040c6c5190a2e07444b886830cca05f42d686d70b4e0d142064115823a115408a818d07f20c2c4b787570209063604a87b5197d04560848d4104fa11f469f40db80ea008c06d8095031a0fe408a8219801a1ed45f8418d804601d406d83a7001a310a06dc1d101b6254469f83190d1635cc6a0818d1a7a1ed43418cab04e608220c6cc7f084a25941cc86d51955036e28c81d1021202846a0827d04120bfc1f68cab0436195c2cc4075804601d406d8d05012a32740c68ce50a42343c60a8159001a0bf4280418d9a0a003c68783f90406188c32084f90e5a1f3c3b78d110efe27b206dc02301b6063410c8095015a245464d4219922a33ca0c6c0db03a2057c378836482bf201469e40db8a2e008c06d815f012a003c52781b902aa07f40ee8cbe82bf036c28b80231856289417581b90016063206dc11d0046057c04a8a4f197e036c292415f9856002c16d8d3e81b71c1c0e884c10172096470d8219056a0a5406d892f0b0101d603a815f1a0a008c04a82bb8f6a32720afc1d105760bac0af8cf306cb02b436c42bb8de2008c15d809519fa115418d896d0c460fd44a280cb08390aee6798d3d12a2373c4ac841c831b086c0a58223040d032e0fe80850172230203ac11d0063115416740238046137c0e880231a52148c28f8cf91aae032c6a9402383a234a469c802300ea06340188cf9187a003418b872d0622356429c80890b22354a018c1d100620aec684403183a222b467c800f006214d4031403183a222b467c800f006101d60e88d291a7201d4684836519f214846a98c3d190a00341bf849d06a20d3412c84130ab232e21b2c1d10577003c0848d5904fa0c5c3dc8d56831b07446948d390662130c61e407583a234a401181d11a7201d448a8cf880eb003c28b8063944a0bac0dc821b02960c5c103403183a211c46ab402383a234e46aa847900620d940318d09031a35640848cf90b3a14d429b8d5304aa066401180750afd063629d859c80c7074403185350a7614742e38d5880c722b40e885e319f100c623c81d11aaa34e42ce85350a7614dc6ac8d53187a00340188d09021233e412a814b089a3212018c1d11a5222b41a6834b0a3a33e426a8d5715a606341d8880b0406120c1e783d11c4e15ec15d80311c36018c3a445a1836e20da23cc1d11aaa34a469c859d0a7614dc6ac8d530a4233e44098d570212080c23c8d088b3b07442cdc31b0e8230f22ccc43d0bf5164e3ab8c208b23) (ReplayFast.packedGroup 6 0x6429f80551a520bac0a581b90446000c1a384290dfe1de436e81fd023e060c0c08273091622841a5413781d60154175814b1a5234ac60f8223058503ae02a80eb0a3e0b3c18882da81d701540b88d2880ab0be402a80eb026e32240178c8b1266129c64640558056018c0758137005600bc16787150e5a1bfc2a580551ac22db45b5820313da2a640a98089024209e413a824f09cd04de015839306621c5437f872d0cc222ea075c0eb190a03ac0aa80eb003200ac5f28c890956321c28f813718ae058c64541378eea2a5438e40eb8056018c01587150e5a1bfc07586611aad03ae0158019026e00ac38a80ea826f04dc259820685f300ac031ca2505d6151c03142db9a5a14ec69842a5854a310214dc57d095a254a14ac105028331041e18c44826f0e7c6b04099882615aa00cc019117a00bc04c801918e90266015801902820a5414d871f0eb62ef46968d1701320fd409b85c91942127c1f7429b8e3e1d9c14d8bbc852b050400c802b0e2a0a5469685c9058a34ac3e883d51a610b2669883d51a550a5602a802a828300640158141177a34a438f877905920a5420c8d2d12063282164c71f0ece0a6e0298d1682830064694802b00322ef419d81411a5a240c149889911523282149c47303b505061cf876c8193110c53a4055831a10e40e74053873e165a00cc0c3005e00ac00c827d0e2a1cb450789ed043628946b0871507ed006600c8c8d003200ac02a80530b9a2e7c06c8c7e80ab2e7c6428c8b06c603aa00cc02b00321c5439686ff0cc23592029c3350b9a102c57b80df05261c5c1508e02803300ac00c87150e5a1bfc33085490e2a0b246b04019805606341a881cf08260e7c38f875b0e2a1cb400c829b05f2032200cc35f0d66080c54c84290436052c0a081a300a60c1402a80191b8a2e9214dc39f0536081c3b68bd6840f132c65f40c995ee0fd45e980991a7d018e0dc814b04361c54103402b80c600ac67a4063805633c4011806303a200ac67c8c61048e00bc3c08393062e0d1c16d8c9a80c700ac0648d00805700ac0318d1e86cf1b74395836680c703240158d4f186a002c1e7854700c50f3e6a5853b093630d21c7c38f0f3103361a486db08ee0d040688732805700ac0668c74805703341e7802b07a2008c45e815706ba051460f43d180462ef2015c023096a345c011802b1a590f3e0648d31019b03240668023079e008c5cf8c89000e05560aa820319150f3e6468b9f0a76001c1d8c47119150d9e6d781ac85b71de439686dd035b09f423b8c7d035a283a164c1b9144a0bac10d858284df104c28541ad8592034a066c02303a209bc0648023019a06b401180cd000e0d9c37f872d0c3e12146b08903005e23043c08d64854b14ec62241ad800e1214167853b1ac9033606180cd17aa2f440aa802f1206080c3c08ba6819b15bc5ea802f04fa06b45e9402b837222dc3f7802b019908ee27083ba83b719942a285c70bca073428e87d7087e254c3ee82d31cbd051602c852c8193032468f80c903b6074469480230856051411d841300061de414ac3e51a5e0fe468b41db819233c40e88d290046051401188bd08e605c669687371a5503260ed8cf50192074467c8023034a0e4c3bc875b19e625ac67f40c9804615242e38473116e0c440158171019a1fbc14a838302fa2b5c20780c8852b020426d811901921ae2123c2471765076e15281db05b6008c62180c305290b6e61a82a58016076c2a482db004605c410d829517a6322c0ab805906ce081c29681a306a2282c0834295890a0a520b8c147054a077c0b8429584060554167847301ad09be6ab826f1799058e101800b0172033448c814b02c6048435d82950dfe086c1fa8777166e242a0edc3b103b630d461e8c2b149e310a024c4f3082601220edc3b1079e008c0ed8bc5090a34fa0edc1db190a293c64541db80160f440ed8bd2863f0fd4043808501aa02bc021831f00390f46527848517990f3e1e78d37077a351a0edc35f0d46076a1e7c3cf179612146a643cf896632d20a2c665037205121dec095005d0ec61d881d118690ec60e882db80160b6c6a64045801601121d2cd550a6e354a1b2ca4d1a950d8e003822286970fa406883e6868b356429d8d5486870cb4395827d141e158c1f64341800613aa10cc76103c221fa025ccfd009624e4025821903230d543c740f184420e82025c191009633cc63080f10d3210e42b5404b99e6064450f82190b92102c1f7841300950c2e21c85aa832333f467c821903220c7417e835508aa167a183c3f900690bf61fc8cfe832333f40c882bb85760b2e19d801685770a64678419199f2064415d831108320bf215dc219143e00ca123c0051811064615d8c9b048e064467282cb18c1091e2a485c71c42091c14d870716fa0794452841305fb31842b589508577326c10c833b075e287c01781ab01e60aec25982fd04fa290c0be8a1919ca06a463042fd99da0b2c63242bb805e0864680827d148605f405b82ba832333940c88bb285772ecc03b8bdb007e300214dc247016e1fa41528469015508661cf8c60840b00241ab83191af20d046c6838c839f0e7c2d541c7886a18720e2cdfd00a5041e0028059060e0d7a03ac39f099501a62058a34802f33d400b8cf116462c7c0348cf306aa041c2c3807519f207143038c090a1a)))) (q (q (q (ReplayFast.packedGroup 6 0x58c47f81b5198106ae00b85cb188a0b1400583a31abd064605d8084823714e408d8c3c82d70fec01741639a6235941578bd482c3352429c8d4e828b147c1308966820f086c010848f05e1031e0638107002d05060ef839a820f321464680f9020d03d618c80f50659041e645816318e9040e22d81f481eb36bc6bc87c2818f005c083814101f2040c07a8145018e13940b18d60818f35340638d4a828b347c2728d2c8207148c4db80f90a96045429c83190f5635cc6bc831b0a8e05140b08103179a058c5e94161986a156c5e541459a3e040c5de41418a9605046a784e51ac5050629189b71a9e31142978bd5022b36242918237062a151c07d866b0b4e35c40f14107802e041c29c852309be04540a040678352019a0a0cbd300ee310a08ac3d50d4e14e429184df01f204545e68d29187a054400280590402007c4918cb8822b14e40b18bbd00ee307a083c0f91a62152c08386350a96041c29184df06320c6c6b981150cb2050418b800517a905060a88b98822b2f642ad8c4e820f148c26f858702822f54002805902a214b419e82cf06a203b427140f59aaa031c6ab40f397a2352c3a88c40818f148c1b9847f0f66052c098812f03fa060c0e140a1800a0512031c0c3048d013e2e58250806f1c2c57a401b8032006a00bcc6100c633e400c801719c9008628f804e802f005c67a802119fe33cc22a8956804300840508cfd006e14dc2398cfa806f06a400c8c09006e33c40118bb3048e041c1e583990daa114201bc5cf051e07ec10d80368143008414b8cf100462ecc07a870b078610c446b8c9a80e32c2c1dd823b07520d841d5404f8716103c19c4021809e33fc67983f91a021154010404f9a0201c450f801719ea013c18d40719812340400b8cf5063a018c00c804f07aa254426f8bb300b205ac0a88b0b035603cc03888e4809f1ddc07a8e2308260452025c379090100861a0802e802f018c67c80a10042006419d801719fe33cc1fc804b009e0f0c02586650b8e33fc67983f90c0e161c292854b06aa1e4c51f87f90826105c32d8385018e1b5c2328a62809f0cb425087b30a12104c177402180c633e40b080190596013c0e2802103ce064405041c5981214bc5d9404f809e091a0dac0190b1d013e050804b009e066e28f83c2809f028458f8b2303ce012c2a2860703220884028870b0e5a35b450781a304e6013c0c040518832375c36487770fb61f6448983e500a20fa20c8c0190b1e11420c5c3f90e79058e345802e81eb091c18b40a19a02006467280a1057630242978bb301ea088420c850b005d03d60f380190b1e326a050c06319f102362cb80590389018e07a804b0142074400c85470316058c67285c91bf6064404c81cd005e018c20984350842326c287822101d202340d188848323012c2a381e70ed20cc418c86951af21eac0818bb308160fbc0e5841312d2326a0b1c04b02c602860e88cf519e602842e681908143066c04c8019014233920cdc19b19e5069e20280de8337172402586270a96041402ac00d00a9062e0c58cf08323115402a418b803207440f3801682c3006467240f583a233d202ac00302a500ae00584e907fe0eca013cd4f0a76352a00cc299003233c400c8c61004e00ac02a4027804e1152031c6650b9a0a6c1f8402b804e11540138063005603d42e681558726054e3ad876704a503d600c8cf280c700ac00c802708aa0e4c3ad8cf319f20d5417e8326804f00ac00c804b00c6009c01781630096289410d809905fe09f468040638032009c031802b00960bac01781ab02c203d40c5804b035603d4512821b0a8e06e4119819b030209cc47e80e9193503d60258a250a8e06e437286ad0bda02641a18d00804f11cc0158019004e054c02540558056006438a872d00aa340204ccd010a7233ea031c02b0032009c6808c0917661d443968055805600640258a25005e086c4d94027803200ac025833b0525006600c81f300a9006600c81a700a9006602a845500c6015404c80f500aa002c6228c4308160154005801905d62894017838307f6009c082833681eb002c6228c410a760cc407a8c428133018c04c85cd05721f4204cc06300aa00ac0058c41081613c457b80990209018e02a800b187a055403180550016064401541b1883231f20c8cc45144a240c017821b0a9a2fc20aac06300aa0064015800b187a002c6228c41073e14ec01984b317e1018e02a845508e6015400580190a9200ac19d85c71c42076c0828329187a018c20984190dae07944528bf080c715ac620405580c631d4031805502aa05c41d840f584061cbc044802e80ab00ac02a806301ea31fc1aa819107ea159a0c8c5cd07de104c2c540f580c603d463a4171991a14ec64440f582e2018c0158c851916080c07a890882e3018c02a8c7e80c7018c01581710322000c3ad87150f5a0bac0a5842906aa06c429985d71a5d064603180551a2d062e0c78707036a14fc0dc819b03ba0aa40c0417180c600ac02a833b072a064468b40638056018c0b8802b0e2a1bfc396866100061d9c63c8d6082e300ac02a87150dfe1cb43308d3e826f252469d40eb9ab61eec620405581d604dc02a81638a3e17a20a9c7d1095d015609b805500560bac0a587150dfe047c695818b183d04de075805500560cec1ca830b0f1d03ae09b80eb005e) (ReplayFast.packedGroup 6 0x3de07d854705220c540c981808107151c07d866b010625542d340e187f20d0206dcca90fe6328a05ac00d0169019e52884ee806f00dc20181ab006e03dc290833503a200ac69b8c351a9200bc0068c830e7a0e9c1fa836500ce037c57b811b015e036c07040f7838a03dc01b85cd00aa307a07bc1ab006e07142e68055020a070c3148be50b9a00bc02a851703a203dc5f880e9011e0b040d184131111070e2e680550e22104c5f282c10385071601b81ab0056071463f802b1a2e00bc28b81d101ee023c1608cab0346104c37941c5805604744a88d3d09ca31fa0e1c319066235e43ab8c79188106ae6b4803680fb00342ba403780f201f401b8d2880fb01e403e411f87e60b3a03ec03700fa047c63a802300560fcc08ac35f0d460f441328c1e80fb047c01b81ab04aa052c68f8c75022a01f469641ab9a3e34ac0e48c1e823f00dc0158d16816b03a405a411586aa34bc51f891b082632841c38235023d02361cf808c806f06ac01b81e700461e8c08a8d53187a26a43dd41ab8056045469c4179859e00340048b94822b00dc08a802b02f2079c011818b89460d7c35183bd17e22e941328c5682f3079c0118cab178a0884578870b0ab630aa08ac03703ce181c015802302f2128c18b83590e161eb46c3811517262f943df8151061e0ac414a411582f2128c1ac8d87062e1c2c08a417998fe30ac5e2805902a20014491852c822b128c2e387a301da05fc1a8821b064a2bc41bf8bce81d702e412c8084814705fc13f826c806f00dc6a38037014603ac2908255186a052c00685c70c4e320c2268d4a81d735246a6818b1869028e0158d36806f03ac01b80a30223044448840a3806e354c01b80a3039230f2075c0a3006e15241aa80eb0a42066412a8c3d03d6052c10d80ab190a02845e640eb822a028c01b802b01d605445e680b9153a0bcc22f893e822b028c01b814b01d70d546a9836b1aaa171c08a40a3805600dc69c4047801a011c1ac403f83be05ba01bc03f0056171c01b852104aa24440a582211bf632ac028cbf118ae32f4006844c806f00fc01b835500a232ec48d8d5c80a30d543dd8bf11236310a01bc02b18fe00ac69d802b09ca15243038cab16962d3c69e822100a200dc047403f8a9200ac09a803f0a42066412a89111b5204cc0a5821b023607f40558b4503a60efc13981ed0e5a0c5c0518408815702e40558498807f05e42a4803f01d62e7c05c81c5035503ae1aa8549038602e429480eb038b171c08a808f029600a20e1c03f036b2e4c0e48bce807f171c0a88115007e06ae5f28c871916032c183403f807e14bc62041a1936e08dc6c483148207171c2a4828d0cce040a0bcc1790a9200ac69d8c7f09ca34f4332808f036606845e280b9123205f409480ab08021ae404041a18a5e30aa0bcc02b1a7600ac2a48c2b136e31fc272852f1a7a2f140478d8901f5058e0028002823f171c29081150236052c122819f025d01f603e8c788237171c373411586aa199408a821b070e17d420985fd16de2a4208ac13b03de1c0c20987a507c504461108cb8811f19942e3808f0b5a0b4c1d684d50dad040e0ff863281fb021c040842708220bb405c87d70bed033e00680ce81cb0804655402b80560424072801681e70e642d78e5c8043008403840e58056148c18840c782f204ba051c7290e5a35cc32c80f2812f052c050408381f616b2031cbcb1a3e30d400283928057018c04f802a80cf0c0406f80e504d2021a015c0630816019c1128a6f099a104c281851f08da06840e88017090e00bc27f84a9094a0eb40418333015e0d4404b865f0826074461a8c831a9200ac07040978146104c2b8863509c6376c07485f1012e0ba441d86c480cf005c031840b13aa074448f851f00ce0714031840b0b9201fe1f7842d082604446f5406789c601fc29c84b880c7018c08e80c7026a03f40338d5281fb148c4db82550042150c4a1819900720e240ef865114ce07c409e8b1701f60c540b783bf08c602c416b8605083602ce37785f880cf018c29180b30c6a019c1098e5102963674081406780c604740638c8701fa02cc31a8063023a031c5e780671ab503f60598063023a031c64380230c6a018c08e80c70a4635246af8d5b01ea0f5c33880ad197502ce031811d018e321c07e813500c602cc0ec811d018e35246958c3f179e001402c8151048614b44918cba81fb018c059811d018e30fc643852f179d02ce0318523136e045203ecdc90cb1018e031801700fa02ca019cd1f072a00ca03ec11b00fa14ec167800b01fa2f9203ecc8d035201f4410411b9ac6046c29a81c31881046e167800b188102ce6aa8d5901fa3212031c01700c6355c6ac811f1a5223fc1018cb9036a2f34003811b08ce354c059851f004201c46a3411f80c6356400b85cb187a0b1400584911aa5018e00b816300c606ac2678547023d06ae2a381b5035507166a68d1f11fe32d203fcd2b09c623fc6ae4063802e058c0e280630202151c01784770b960b1403f800b17e2132424641c5802e058c2a38063038a151c26f8e230a3e104c0178c7d00fe36bc00584c90659071661a81c3805e002c03f4063802e058c2a3802f00c601fa0d5c0c3023f00bc03fc477029e0c5c1a480030e6610a437f870b0db61de40fe811f00fe2e8423780d082c7005c6b281ab1a62)) (q (ReplayFast.packedGroup 6 0xca031c09d00520744015803f0a4200dc08e806301a1027601f8521006e00ac05285710139029601f85210052074401b802b014a058401684c90a5e06d2052c0a5042a0c0401583310d96046405780bb0006101c1e482211c7d029601f85210a3200a401b802b016600cc041802b006e00a401f8521016600cc0e8811d014a03461f98bb91a3a346c495878502a2016441983d4814b02cc01f80290a420292041c08318e102ce059803f006e1484015802d006e00fc01480b30a4207440b085210a3200a401b80b580aa1322059c03f006e00a428c802b059e0fac1e4827d05fe086c11084070846181412e408383a22e6c1028c72807f03ac04189b7006e04d405982db01ee0bec019803f04a902ce09a8037010600ac1cd81c31a2e00a404180a583a2018e198806306361d645de8d2b07ba307a04ec409059d020e0758135136e00dc1cd809d0a6a06ac31a80f705f605bc041812e813b04d41cd81fd006e00ac04e404f8b7e0ebc1ef4049801221b2014c0a500921464014821303f2154c0274029805600dc0148049014a02cc29080b51a3235146a18cad0a72082413e8cd2816b00ac0148d1700920294011802b006e00a40598521016a00b4077831b0eee0fa420c8d36809302940148037005606840248213051204cc09881f50332052c10d802d02d9012601580291a7200a40158d17006e00ac01480a51b1208dc0d089b7009206642a182550266052c533805f01f60efc13982d1093201ac6554049806e00ac014802d0052029401b802b01de0c6c06886cd0eee02e41fa83e90092037a068c02b01c9029601480370056029410980a30a3214840fc81f705120a0c10d811904c60c540c9812d005a0ed2052c029006e00ac052852101a235145e38c2d0a22350a068c0a50a4200dc01580291a2e00b407783310636027416786cd0dc21ddc0fe83eb07920fa413e80d0819f08540c840b5995e32c4649868b196502964db8037005600a40528d19190235145e38c2d19a60164002827d06be10ec35181fd023204c4057810e814b029429a802b005200dc09a802d0332046a052c02b023e00ac014803701de00dc015833106360b3c219809d0d9a1b843bb83c903fa07a40af409d86620b3c39783eb01120f22016c4c71a8100a604e821301da154c0148519009e07e2014c09d005203b410980c7006e26dc0d08133026205cc08c82890332052c05781f5043605b401681250ad202d4271409d805200dc04e8521022a166a04ec0ed005200dc0d08237013a06642a1813314ce017c0dd83bf05a202ac69480290221027601b802901da008c08b8125013a26dc0678221014a138a092cc490a72311a08bc02901da0cc42c98029136e080408b80a58172029408c4117996e01f45f940ed806e00a40768521022a05e2076c037026a0494014803701da04566a985391ab103b60148178813b34d429c8d32805b338c29c8ce0805300ac014802d042602742a980c701da14640fc8289058d03b6109824c813b084c051851903f207dc141811904c6045c033809d04d9028e10989b701d605cc033402d8052008c01b802d0a32148425182cf0ae204540c580370c6a00ac21e898f014500b60148023006e04d44db80eb01da019c0e184a3062e0b3c01b84e3005a0b22076c029004600dc09a80ed024b06642a1811b84aa046c15340ed8052008c25180eb059e26dc0118037005618d407b86d501da09141e6823c80d7088403540298052084c092851903f207dc14482830232238418a8553024f08fc03341258052084c01b89b7026604c407581930332052c18a8173051207d410d812502c205b2092c13b02da1c2c6b984e30642111a07ec27d062e03343968a6080cf019c08c40eb842a077c09840339a5614e4698402d844202540678bfc8053050401b802b026a00cc28c80b3005200b40ba812d05ea125407e80850232038c2138410805b031c2a985190a2e03ac17b81190182125417682d105ba06042f98127087e01cc01640eb8aa60c54124819701fa0ab40c040c7860202fc08c40298a32145c10a8217025204ac06381810052241c24a40c78162031c14840b38a2e02e4028808501d6077422b84f51b4229ca028c0b90a2e04a40958029093202c40c04033828200dc4db81a11b1200cc09881330296066404183b90c6a0142019c1411b12068411b803703fa029405981bb05c20b640e581750066036e02f8a66806718d401940b383fa08dc09280db0332095453383bf01620b5c02f890f0b6e0b4c1d689c90165017e2e18a2709fe09dc02f40db81b618d427181610cd616b420c83990eca0fe4697809519b9036e019866b0b4e36042d6403382f600cc06d417b84020b3c0068bf081b7036c5f587410f9d049629a854702f604bc0a5805180a2080401940c785ae2df2052cd89034202e412280a50dea079406381250932072e28d8b7c81b7036c65341c589ea133422c4141806e04d40e281410a42141c31a81cd039603dc17d808311ed0736180811905da02ec131863883970c0c0cb88f68283071409a81410261071601b81fd042a085c0e585170a4204ac283863502c203ec0c08273094607120e5c217042a07f401b81350a0e14d425181ab0a6a18d40b080fb01ee020c49a81c58e2a1cb40f682c88387150c0d5c19904aa046e53381e11689) (ReplayFast.packedGroup 6 0x6143a24035807a004c688800d002e00f40178c15001600d401e80731a0e003400b8c15001600bc03a8d090ba2026c092407588ee1ccc454841303aa3272039c073001a005c01e8c150016004c29a81d11a1208a468780bf00ea02244ab8d0480eb319c01781dd193a0f4c1398e4280e700f4006802702fa06cc0dd8073017e01d40fa8e45017205a203ac0bf042203ea039c00d002e00f460a800b005e00d6681827d0876080c687400d807a004c01485210aba0184047802900c20a9c1548521033236a401a828905aa004c0588273045e09540a581fd007a14d40178c1518ce340c0f6843b0e521cb400687ab0dbe34140a284ed091e0e2c64e807313ce118c236822911b6106a030cbb7007b004c00c8075033214840308165007901d629a8019002618d40dc8dcf05d606f4512888f02b6086c0cb818104e602c414182cd10f200b450784a308f501960f380c0804f004c00c855d002e00bc03a853b188200ac0058d3d004e01ec1a240278026005c00c855d00ea019416d853b005634f40e885d1013a009a03dc34107f2358203acc450016358c1db817080cb0064009855d00ca00ac22a803d002600bc23a80fd1396020c1a240658032004c2ae81711ac606a401e81e70046009c01584550546073c1e5821b0826242c4e54047867e03cc298403d8ae6004e01e8065002601d403d8029182a059c12a8d0502b208544068183008d01ee2918d88807b0194009802900f600f45db80d7080200a40cb8217050a2b1c0118d051a0e30540e48d0a81af1484047c3bf0376068201ec0130a6a01ec0328029022a2edc0cc8521077e08bc0d181bf05b20b7c170886f00460ebc68380ab022a343460a802f18ce32741cf80e9060a1c344c286b7007a38f436e8a6480f701940098029050e0a3403d8115006a2eda03dc17d051e14d403a8023011d01d6009806500522eda032c0130de201940ae825505d6035a032c0130a6a1bc402e801b00ca06041df819701ae06f418a406580ba06dc0dc8315105e035a00dc28700c9004e03d80ed022e005c06280191a1a045400d80170a6a0a3c2e7802f182a002c08f8d07073e07e40fe8075002632740eb83048027173c60a81150026049602a8d0480eb342403a819d08a1047e00c81d11a120a3c68785cf002e38a40fc81fd04be022412b8d048113147c480407b81da006408b808900f6066c08f8d05002e1734011800f1a060554683411f823e005a05fc309017e161208fc0191a12022400c819b0046341c682810b06aa19da03dc11f003202246818ce500f6343a08fc0191a15046e2748c14811314d4044828f0b121002044c28f1c52173c0fc825f0782162418a80fb011206043158577135d045e00c8bb6822b253468541118ba20272087c15b033e29e2085c3f91a1d041e01480ec820b0acc3f540ff86263942078c06b078208b2076c109002d031608e80191a060306062802301da0304239855d096e2eda060c0c501ba03c40608d0481e3008c5db40ed9a1a03140118bb71a16343c101838e81bb074468440c59a1a03140768d0701ba30540058d0f0406171c04d8d0918ce01d41fe82e3193a041c5db40dd81ba3412076cd071a1614dc39180e58016305206ec355001e03460c68c66818b341c062855d1a220cc418d86e10e5e375c3bb80d10a3e25cc68487c3005e06b464e40d18636375c6828c7918cd0316062802e818f178c68240c59a22342c1fd8d0e8183343c10183f90f7902d63ab8c14806300ac01480308167053c05240af8052005a052c015141a10a204ec00f029e054c3808695092e048203ec5cf0a9201f414789ad03f2082c095839681130b74437407d841e3982035c28b047238a202bc5210a8606644a1824b14ce04f45a2405188ee00ba01ac521006900fe0e288da806f09541df80fb021500d618a819f045d00a6014803506de084c02b82d1006e154c06382c6806f00a401a836f0426015c141811904c6049a01ac02b006a345c01b8029007e01440418035006e00ac08e8d4112a232ac11084dc80a300ac01a8d17007e00d40288037005208dc0158535015e00b2028c20100560294655403580d600dc028802903a201f469385211a4214e419687b31a4a0da46f487b107aa1d6431b8b3f167a146408e8c1d001a00d41bf832507ea0a042af83f1030e149c295846d0bba1e3471a816c80fb01ac2908051006e00cc18d8759183e22c4695406b80a200a40e88d1f0166014403e8c1e80a300fc01481d1006e014403585210106058465a8221059e00340828bfb074230ea035c051007e00a40e880370056068411b80890a6a05840cc8255054e299c04e814b00be16dc0dd836d077e09ac139806b1969022601f8051014a00a40e882011969014604485210a3200fc0148037016a00dc1988051005e1d5c0828bf101e23112028c5190a2e00a40e880370056014448681dd02960312044c03f01660222057c199015d02ce29a8d7d00510276060809c811308dc0148037011206642a180af854e299c2f4805e81130c8c3d8831b0eb20cc43978201014a00dc0578183026607f405980890eae2fda059cc9711622fa2057cbf1197603fc2b040a5805200dc041409d89fa069a041c1c713aa10d406e8da480c7071c4ea81c51b4900fe01f8519005200dc015809d014a018c04140a58a42))) (q (q (ReplayFast.packedGroup 6 0x740a68011002e00a40d284bf003a004c00684d9003e005c0048535078e07dc0fa8519050600cc07d831502ee16e413885a8803f004c00e8109054a00340a68011002e00a40d280090a96000418b800306b2062437f87ad0eb61a840b8844d004a34f200ec0af0027004c00f80171a0a00bc0068011085e008400e8d06804334440e88d0901c2343a00fc0130012003429a801f0042009c0328c151a063434147857900d608b40fe8d0f18ce06540c081a3011a341c0e882571a11009e0098ce50f46002200fc00901e2004c6818013001a004400b842f004e00746838393003e037200ec013001a004400b842f011630545968b2f003a319a013c0130043005c68240138012009c29a8013003203ac02e81990042036c09940278a420062009c0130031005e0158017004e002428f800d007230546838005078634341ad80d08073002400b851f003203ac010c05d09ae006c0db83be802f00ac01c8017001200340088056802f00340108039182a0de46338059000a0d643558043002e03546c880871a1208a4268401783fa005c1fe800c80730064004851f002600e2020c1b9077d00e6013800900420e24006801104aa07c44a18ab9056a1d1c0ad83750482261a013c00900420e2c28f853500e2009c015855d003208640cc8a671285009e23980088043002428f8339004200ac1fa803900323394013800d000e342411484528073008401c8008804f01a40044021804e002428f82b912ce117c020800912ce0034008802106e90106004853507b20f3432240218012147c01040278056009c00c8ce5014e0312013c5ef0011004e0c780270602004c430401d801a01641ab835f00061634050878f0d461d6c1bd837d073a0074193844f04b61af2019c20d060202ec08c402794d6063c18a8231004d00b6009812e804f063c0ad8146803f042c4b740138a42043a004c0090a6a007c019802700263054017800d005a016400280130012007c019807d1a06342c1ac86ab006a060c2aa804301aa00f4563808709a6341201ec53503fa085410b843b01f624d201ac00506b21aac18b872d07261de402c830d00820de40ac80350fbe07f41fa840b021a342201ac37902b20b9c7288351012d00b60098c670012007c0168033819600f401983af06ca007c009811500ba00340088035074a16fc0228371069e01bc1c8805911e223bc476854f0dd9011600485cd12be007a01ac035008e00cc0228364808f0034002834e808b004c08a878f0e3a0e7c3f48cbc807b00d40198365003e00341a88357026e0b9c125804b069d00d60198365001a052c1a7835b014100ce0098115003e00340e883a501960d3c45d800500b2255c28981370d46016a016c535004f06e402e888f037a006c18a81970301007e00c8013004e340c685801f1a1d009e00680190026342c6728007001215e40fe811a803f003400c801319ca001c101811a8027041c004c635001a004429a800902c2004c013801900ba06e444781bd0dca0c5448184d7069a390410b852306ee38145a38084802700340148099029a00ac016800902c215c401780130a72044c6224013801a00a404c800703a2357c0198d528013004c0138009005a18d400c8523136e006402e8233144900262b88635002600341ab8027037200242648059006a0e641c0803d0eba01140a5801f0d4e1eb4023404585d618d201ec0190372003400486a10d56361c00f832702960c7c0a182150426085c16e80f6806b145400640279a2214e468540138ae20034015802d005202640a68007001f0d5c024852d009a2122006c013001a00f400785391a2200a400b802b008a00b2007c013001a00f46858029002e00d4013802b005a003c0888d52801f003401e8d0b0052005c009802b005a003c6af802f006703846ae4027801a004c019803d00260154688800d004d011602284c880ab004c006803d0a72342c5e78029002e0154016800f005e09f423a843b09c6020c0fe80cd1aa50156006803d0a7200ac6854035802600340b0803d006a14e46858055005600b202ac00d007a14e4685802903a2354c00b800f12ae357201ac013001a00f468880279abe00ac057802d008a3112006c02700c20034017801700262f540618055177a09f41a3843b006a11d4460403597aa0d9c01a8bcc80ab009c030800d002e030c01780b300262f5403085d1179a2f4c070802b178900d62e48062804f01d40138c1f00da022429a8d7d0b92147c02a8d16804f00d4013800d00f600bc00b853504fa0c5c21d83c50e5a07f41018a0f043632fc15b80aa80db00d40138075001a01ec017803d005601b4039847504fa230421d40739a52345c0708d2e80db00ac011807b005e01cc1fa83411a5234e41c9875b00d9022601a802700ea008c006807b005e004c68f847504fa32d41a3843b06ce020c0d7407b8056115203ac00d006a005c01584550b9602ca036c3f5017202fc00b800f064e0d44036826a80e702e406f84fd09fe0db41354027806a00340138587002e152c0098c4516f22dd429e800b1aca01cc6ac80030ef200ac6a089570fee0fe40648d4f082a105c262835306fa1e5a039c013001a009c00b802f188a161c2a5879b00e634c400585d1016501ce0058b7516f20c5c37f872d1aca002c1018a9913da048c10e821f04ea) (ReplayFast.packedGroup 5 0x29cc10d826e802f38ac05688fc801b173c1f08017176e008c006801b1a09009e687802f004e09f42e38d10804f00040f380271a0e008c5db83e10b8e344411485d9005302a460a40278002343c20c85190ed603d4682402580020cc2010cd05016a0cc200ac015176d007e00080f919ca03941674007800e026c68540138002137c009400d801a00bc6838d090dbe1ddc00f8d030042344411481b118fa09f464e84130a0a034a010cd091a0e1c5401080010a92148c6c481a1136e040c14680f50332327401b80aa803f1c543bb801f1a2201e4010c0e519c9007e0d881011939006e60a80010aa1001e000801b0ba2001c0e88d07081601fa00dc0071a22340c04f8ce502d6343a003cc15000e002c4b18ce4802f000400ac0771829004e07a8d06802314840cc85431389003e2908e0d033e00b2006c001063500260008722800f000416740059b52000e02e801b0039000600380030002002400680050032339468481d10ba2341c04d80d91a09001e001800100120034002801919ca001c007851f1a1e3414017815706ba0fe43218679088a3442007c26700050016004800d002214840514003801e00540008ce51a0600340008009182a06640018005007a0a9a001c00d0026000464e8c15000a0d7c6bc8d0d0aba00bc0018d05012a005c0e88d0700a6319a001c00900021574017800d0a423054002801306b21aac0018779062e1cb400889430bde07f43e28379071613c406f8c671a120fd402c810d0085005600480190332148402e800d026636a400e822b00362894152800504e6005200ec05d00820efc41787e0802b07f400c805d0456006c512843b05b5003e006811d0032001c0008d03062e1bfc3db8d0e800300ac00680af000e004c007801d000232d40e88cb912ae32fa000c00d015e001c0a682430a6a00bc2ca801500020d1c38581830dba04e40d1818104e6008400f80930e6500860108d1f03a234a2010c0af001a0a7c0fe8007029a005410d8492803f00bc00680af029a04240038051113226c4052401d801e0034057814d0212001c0098d37195607446158c7f1a7203bc00a851300b20242007c00d015e05340038013001e32ac1218d170b960292007c00d06ae02bc0a68007001e1634296800100762f9200bcd090052042467c40138042007c009800d003a053400880170052069401986ff0242009c52b829d0d460092013c00d0022005c0098029034a0d7a012c00d0066004400b8029034a053437f81210f5a161c004854b004e080c001875b004a34fa013c017004e0032019c00d0022005c01481a5062d009e60f8d1704ca31d2010c013001a)) (q (ReplayFast.packedGroup 4 0x1c28c801301d626dc4568066802b00fc20d840505421084244846a801f19fc2774005801a1bc40034003801a001c02e81990a42003c15380051b52000c00e805f05a22892009c00d000e14642d084d680230e440378371009d00160068007033214840028010801b0064003400b9c06381422e834c80030004018400980020b92003c0091a12172400080210012001c68440099a1e00040058d03001a341400985230011004e000800b1a06004c004cce508ce00245db4013800200346828017193a004c00a40178016340c0068d05002e0fd40118bb70036092c0c1802f0332305401a8c66803700040068d05002e0fd40058d0306561e9400d82e50046033c00f808b06621cbc0f682bf0e8e0d445978b2d029614cc30082270e6a2d140e0874504ea00ba011c1050fbd007e3a38e51145e0e6a00dc3f50e8e0d440fe85d701fd005e00086cd07c20c44114400d821600041978bb7001a341c0058022801b00041aa8a550719002e0068d0e8013079c0118d07182a002c004400d803e34141fc801719ca084c017800d03ee07e4155852109ee342a00bc001003e031a006c017001a344200bc017176e181c00d8d03004e32741b38028803700041f08229003e343c39d8d04802f0f840068d110452172c681802704fa327400b80e709da) (q (ReplayFast.packedGroup 3 0x1c09f81b905ee148c28b8013000601741b8802305da006c0088017066a0052007c00d003a065c00f8517000a0024003805d0292060405b800e803700340048013000e145c291802305da065c09682f7000601740dc817d027e004424a83db002e02f400d4023800e00340048371032e04b4001805d0102021415680e3030206e409f8011084e0054208402183a2252a00ec00500120034003805d003a0c5200fc0050012003400389b709ae00762d0806680130034109800700ba085c10a8315036e00946e781fd04f6086c0048c1f02c62ef200dc41b0c92038c15e401986021c5c08c401787b619b42fa4013801a) (ReplayFast.packedGroup 1 0x2001c0048019000a001c00680090026007c291801d032e04b4007813f000605fc0058020800700240068197025a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29985 : (runProg 6 (evenMask 217) (s29985,get4 s29985 0) p29985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h52 h57 h69 h74 h85 h115 h116 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s29985 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3981,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1312,Z5440,Z1312,Z1312⟩,⟨(R Z2162 u10 10),(R Z6946 u70 70),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u52 Z3067 52)⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4493,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R Z1488 u21 21),Z5828,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R Z2342 u101 101),(R Z7130 u71 71),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3317⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z4931,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u96 Z1648 96),(R Z6282 u122 122),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2479 112),(R (R Z7545 u37 37) u101 101),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3496⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),Z5211,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R Z1945 u37 37),Z6686,(R Z1945 u37 37),(R Z1945 u37 37)⟩,Z2784,Z3719⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4101,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1374,Z5597,Z1374,Z1374⟩,⟨(R u123 Z2218 123),(R Z6985 u70 70),(R u123 Z2218 123),(R u123 Z2218 123)⟩,Z3145⟩,⟨⟨Z548,Z4613,Z548,Z548⟩,⟨(R u32 Z1532 32),Z5870,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2364 48),(R (R Z7345 u37 37) u101 101),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3351⟩,⟨⟨(R Z907 u50 50),Z5065,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1727,(R (R Z6370 u37 37) u101 101),Z1727,Z1727⟩,⟨(R u113 Z2555 113),Z7700,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3539⟩,⟨⟨(R Z1147 u70 70),Z5262,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1997,Z6768,Z1997,Z1997⟩,Z2827,Z3769⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4237,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1403,Z5720,Z1403,Z1403⟩,⟨Z2242,(R (R (R Z7012 u37 37) u70 70) u101 101),Z2242,Z2242⟩,Z3181⟩,⟨⟨(R u74 Z606 74),Z4701,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1574 32),(R Z6040 u70 70),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2406 48),(R (R Z7376 u37 37) u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3399⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5111,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z6502 u37 37) u101 101),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u113 Z2712 113),(R (R Z7747 u37 37) u101 101),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3591⟩,⟨⟨Z1201,Z5306,Z1201,Z1201⟩,⟨(R u48 Z2041 48),Z6835,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2890,Z3827⟩⟩,⟨⟨⟨Z360,Z4337,Z360,Z360⟩,⟨(R u96 Z1444 96),Z5765,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2280 112),(R (R (R Z7087 u37 37) u71 71) u101 101),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3235⟩,⟨⟨(R Z697 u10 10),Z4779,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1607 96),(R Z6114 u71 71),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2456 48),(R Z7469 u77 77),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3449⟩,⟨⟨Z1021,Z5147,Z1021,Z1021⟩,⟨Z1846,(R (R Z6602 u37 37) u101 101),Z1846,Z1846⟩,⟨(R Z2759 u50 50),(R (R (R Z7812 u37 37) u101 101) u122 122),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3645⟩,⟨⟨(R u96 Z1245 96),Z5399,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2083,(R (R Z6891 u70 70) u71 71),Z2083,Z2083⟩,(R (R Z2971 u50 50) u57 57),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3995,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1333 u10 10),Z5480,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2169 74),(R (R (R Z6951 u37 37) u70 70) u101 101),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3108⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4553,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u85 Z1503 85),Z5833,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R (R Z2346 u77 77) u101 101),(R (R (R Z7148 u37 37) u71 71) u101 101),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3321⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5007,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1652 96),(R Z6294 u77 77),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2483 112),(R (R Z7605 u37 37) u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3503⟩,⟨⟨Z1112,Z5224,Z1112,Z1112⟩,⟨Z1962,(R Z6715 u70 70),Z1962,Z1962⟩,Z2789,Z3737⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4153,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1386 u59 59),Z5649,(R Z1386 u59 59),(R Z1386 u59 59)⟩,⟨(R u123 Z2225 123),(R Z6992 u70 70),(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3152⟩,⟨⟨(R Z561 u73 73),Z4629,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1546 96),(R Z5883 u71 71),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2378 112),Z7352,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3359⟩,⟨⟨Z924,Z5069,Z924,Z924⟩,⟨(R Z1737 u50 50),(R Z6392 u122 122),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u52 Z2646 52),(R (R Z7705 u37 37) u101 101),(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z3555⟩,⟨⟨Z1167,Z5266,Z1167,Z1167⟩,⟨Z2020,(R Z6782 u77 77),Z2020,Z2020⟩,(R Z2836 u115 115),Z3793⟩⟩,⟨⟨⟨Z308,Z4249,Z308,Z308⟩,⟨Z1407,Z5733,Z1407,Z1407⟩,⟨(R u48 Z2249 48),(R Z7021 u70 70),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3194⟩,⟨⟨Z628,Z4713,Z628,Z628⟩,⟨(R u32 Z1579 32),(R Z6049 u70 70),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2410 48),(R Z7435 u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3428⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5127,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1813 u67 67) u97 97),Z6534,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 (R u85 Z2725 85) 113),(R (R Z7771 u37 37) u101 101),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,Z3616⟩,⟨⟨(R u32 Z1216 32),Z5362,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2050 48),Z6847,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u123 (R u113 Z2933 113) 123),Z3832⟩⟩,⟨⟨⟨Z378,Z4361,Z378,Z378⟩,⟨(R u96 Z1451 96),Z5785,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2287 112),(R Z7102 u71 71),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u123 Z3254 123)⟩,⟨⟨Z735,Z4848,Z735,Z735⟩,⟨(R u32 Z1629 32),(R (R (R Z6137 u37 37) u71 71) u101 101),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2461 48),Z7497,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3455⟩,⟨⟨(R Z1037 u116 116),Z5167,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1857,(R (R Z6612 u37 37) u101 101),Z1857,Z1857⟩,Z2769,Z3675⟩,⟨⟨Z1255,Z5413,Z1255,Z1255⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6917 u70 70) u77 77),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,(R u123 Z3032 123),Z3874⟩⟩⟩,⟨⟨⟨⟨Z141,Z4027,Z141,Z141⟩,⟨(R u74 Z1339 74),Z5537,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R Z2183 u122 122),(R Z6961 u70 70),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3121⟩,⟨⟨Z522,Z4575,Z522,Z522⟩,⟨(R Z1515 u77 77),Z5852,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u48 Z2350 48),(R Z7157 u71 71),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3326⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5057,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1656 96),(R (R (R Z6319 u37 37) u77 77) u101 101),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u49 Z2500 49),(R (R Z7611 u37 37) u101 101),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3510⟩,⟨⟨(R Z1119 u21 21),Z5242,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z1973 u70 70) u101 101),(R Z6721 u70 70),(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,Z2796,Z3759⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4175,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1394,Z5671,Z1394,Z1394⟩,⟨(R u123 Z2229 123),(R (R Z6998 u70 70) u122 122),(R u123 Z2229 123),(R u123 Z2229 123)⟩,Z3156⟩,⟨⟨(R Z587 u10 10),Z4645,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1556 96),(R Z5956 u70 70),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2388 112),(R Z7359 u122 122),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3378⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5077,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R Z1759 u97 97),(R (R Z6420 u37 37) u101 101),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),(R (R Z7711 u37 37) u101 101),(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩,Z3564⟩,⟨⟨(R u85 Z1175 85),Z5287,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2027 u71 71) u101 101),Z6796,(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,(R u52 Z2841 52),Z3801⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4275,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1419 32),Z5745,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2259 48),(R Z7055 u71 71),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3207 u122 122)⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4723,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1599 96),(R (R (R Z6070 u37 37) u70 70) u101 101),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2430 112),(R (R (R Z7445 u37 37) u77 77) u101 101),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3434⟩,⟨⟨(R u52 Z999 52),Z5139,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1818,(R (R Z6540 u37 37) u101 101),Z1818,Z1818⟩,⟨Z2742,(R Z7779 u122 122),Z2742,Z2742⟩,Z3620⟩,⟨⟨(R u96 Z1229 96),Z5374,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2065 112),(R (R Z6859 u37 37) u101 101),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u113 Z2939 113),Z3849⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z4405,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨(R u96 Z1458 96),Z5812,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2305,(R Z7118 u71 71),Z2305,Z2305⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z739,Z4864,Z739,Z739⟩,⟨(R u32 Z1636 32),(R Z6156 u71 71),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2471 48),(R (R Z7514 u37 37) u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3462⟩,⟨⟨(R Z1041 u116 116),Z5184,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1867 u116 116),(R (R (R Z6618 u37 37) u101 101) u122 122),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2775,Z3699⟩,⟨⟨Z1281,Z5432,Z1281,Z1281⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R (R Z6924 u37 37) u70 70) u101 101),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R u123 Z3044 123),Z3878⟩⟩⟩,⟨⟨⟨⟨Z160,Z4035,Z160,Z160⟩,⟨(R Z1355 u122 122),Z5561,(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨Z2204,(R (R Z6968 u70 70) u122 122),Z2204,Z2204⟩,(R Z3131 u57 57)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4601,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1522 32),Z5865,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2360 48),Z7307,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3333⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5061,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6349,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2508 113),Z7690,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3533⟩,⟨⟨(R u85 Z1128 85),Z5257,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1977,(R Z6730 u70 70),Z1977,Z1977⟩,Z2815,Z3763⟩⟩,⟨⟨⟨Z262,Z4209,Z262,Z262⟩,⟨Z1398,Z5704,Z1398,Z1398⟩,⟨Z2233,(R Z7004 u70 70),Z2233,Z2233⟩,Z3164⟩,⟨⟨(R u74 Z593 74),Z4685,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1560 96),(R (R Z6000 u37 37) u101 101),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2402 48),(R (R Z7370 u37 37) u101 101),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3392⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5097,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z1763 u66 66) u97 97),Z6446,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u49 Z2686 49),(R (R Z7741 u37 37) u101 101),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3575⟩,⟨⟨(R u85 Z1187 85),Z5298,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u48 Z2032 48),Z6829,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2870,Z3810⟩⟩,⟨⟨⟨Z354,Z4299,Z354,Z354⟩,⟨(R u32 Z1426 32),Z5750,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2273 112),(R (R Z7069 u71 71) u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3226⟩,⟨⟨Z680,Z4769,Z680,Z680⟩,⟨(R u96 Z1603 96),(R Z6084 u70 70),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z7463 u37 37) u77 77) u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3443⟩,⟨⟨Z1010,Z5143,Z1010,Z1010⟩,⟨(R u52 Z1824 52),(R (R Z6570 u37 37) u101 101),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2749,(R (R Z7802 u37 37) u101 101),Z2749,Z2749⟩,Z3639⟩,⟨⟨(R u96 Z1238 96),Z5389,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2073 112),Z6880,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2965,Z3861⟩⟩,⟨⟨⟨(R u74 Z497 74),Z4449,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1478,Z5816,Z1478,Z1478⟩,⟨(R Z2317 u37 37),(R Z7124 u71 71),(R Z2317 u37 37),(R Z2317 u37 37)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z749,Z4904,Z749,Z749⟩,⟨(R u96 Z1644 96),Z6252,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2475 112),(R (R Z7539 u37 37) u101 101),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3489⟩,⟨⟨(R u85 Z1077 85),Z5192,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1924,(R (R Z6627 u37 37) u101 101),Z1924,Z1924⟩,Z2780,Z3706⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5436,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2144,(R (R Z6936 u70 70) u77 77),Z2144,Z2144⟩,(R u123 (R Z3050 u115 115) 123),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3987,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨Z1316,Z5442,Z1316,Z1316⟩,⟨Z2164,(R Z6948 u70 70),Z2164,Z2164⟩,(R Z3075 u59 59)⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4507,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u85 Z1497 85),Z5830,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R (R Z2343 u77 77) u101 101),(R (R (R Z7137 u37 37) u71 71) u101 101),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,Z3318⟩,⟨⟨(R Z775 u71 71),Z4932,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u96 Z1649 96),(R Z6284 u122 122),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2480 112),(R (R Z7580 u37 37) u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3498⟩,⟨⟨Z1095,Z5213,Z1095,Z1095⟩,⟨(R Z1946 u37 37),(R Z6692 u122 122),(R Z1946 u37 37),(R Z1946 u37 37)⟩,Z2785,Z3724⟩⟩,⟨⟨⟨Z185,Z4115,Z185,Z185⟩,⟨Z1381,Z5603,Z1381,Z1381⟩,⟨Z2219,(R Z6987 u70 70),Z2219,Z2219⟩,Z3146⟩,⟨⟨Z557,Z4615,Z557,Z557⟩,⟨(R u32 Z1533 32),Z5871,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2375 112),Z7348,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3352⟩,⟨⟨(R Z908 u50 50),Z5066,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R Z1733 u50 50),(R (R Z6371 u37 37) u101 101),(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u113 Z2558 113),Z7701,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3540⟩,⟨⟨Z1148,Z5263,Z1148,Z1148⟩,⟨(R Z1998 u37 37),Z6769,(R Z1998 u37 37),(R Z1998 u37 37)⟩,Z2833,Z3771⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4239,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u123 Z1404 123),Z5727,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u48 Z2243 48),(R (R (R (R Z7013 u37 37) u70 70) u101 101) u122 122),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3182⟩,⟨⟨Z616,Z4703,Z616,Z616⟩,⟨(R u32 Z1575 32),(R (R Z6042 u70 70) u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2407 48),(R Z7398 u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3424⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5114,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z6504 u37 37) u101 101),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u113 (R u85 Z2714 85) 113),Z7749,(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩,Z3613⟩,⟨⟨(R u32 Z1209 32),Z5309,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),Z6838,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z2891 u116 116),Z3829⟩⟩,⟨⟨⟨Z365,Z4349,Z365,Z365⟩,⟨(R u96 Z1445 96),Z5773,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2281 112),(R Z7091 u71 71),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R Z3236 u59 59)⟩,⟨⟨(R u74 Z716 74),Z4783,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1608 96),(R Z6119 u71 71),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2457 48),(R Z7473 u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3451⟩,⟨⟨Z1023,Z5152,Z1023,Z1023⟩,⟨Z1848,(R (R Z6603 u37 37) u101 101),Z1848,Z1848⟩,⟨Z2763,(R (R Z7814 u37 37) u101 101),Z2763,Z2763⟩,Z3647⟩,⟨⟨(R u96 Z1247 96),Z5410,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2084,(R (R Z6892 u70 70) u71 71),Z2084,Z2084⟩,(R u123 Z3026 123),Z3869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4013,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1335,Z5505,Z1335,Z1335⟩,⟨(R u74 Z2171 74),(R Z6952 u70 70),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3109⟩,⟨⟨Z512,Z4563,Z512,Z512⟩,⟨Z1505,Z5837,Z1505,Z1505⟩,⟨(R (R Z2347 u77 77) u101 101),(R (R (R (R Z7149 u37 37) u71 71) u101 101) u122 122),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3322⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5028,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1653 96),(R Z6300 u77 77),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2484 112),(R (R Z7607 u37 37) u101 101),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3505⟩,⟨⟨Z1114,Z5227,Z1114,Z1114⟩,⟨Z1967,(R (R Z6716 u70 70) u77 77),Z1967,Z1967⟩,Z2790,Z3741⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4169,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1388,Z5658,Z1388,Z1388⟩,⟨Z2226,(R (R (R Z6993 u37 37) u70 70) u101 101),Z2226,Z2226⟩,Z3153⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4633,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1547 96),(R Z5942 u122 122),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2385 112),(R (R Z7354 u37 37) u101 101),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3372⟩,⟨⟨Z927,Z5070,Z927,Z927⟩,⟨Z1749,Z6408,Z1749,Z1749⟩,⟨(R u52 Z2647 52),(R (R Z7707 u37 37) u101 101),(R u52 Z2647 52),(R u52 Z2647 52)⟩,Z3559⟩,⟨⟨(R Z1169 u21 21),Z5267,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z2024 u101 101),(R Z6783 u77 77),(R Z2024 u101 101),(R Z2024 u101 101)⟩,(R Z2838 u115 115),Z3794⟩⟩,⟨⟨⟨Z309,Z4251,Z309,Z309⟩,⟨Z1413,Z5738,Z1413,Z1413⟩,⟨(R u48 Z2253 48),(R (R Z7028 u70 70) u122 122),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3204⟩,⟨⟨Z634,Z4715,Z634,Z634⟩,⟨(R u32 Z1580 32),(R Z6051 u70 70),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2411 48),(R (R (R Z7436 u37 37) u77 77) u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3430⟩,⟨⟨Z989,Z5133,Z989,Z989⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z6537 u37 37) u101 101),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2734,(R (R Z7772 u37 37) u101 101),Z2734,Z2734⟩,Z3617⟩,⟨⟨(R u32 Z1218 32),Z5368,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2058 112),(R (R Z6848 u37 37) u101 101),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u123 (R u113 Z2934 113) 123),Z3842⟩⟩,⟨⟨⟨Z379,Z4363,Z379,Z379⟩,⟨(R u96 Z1452 96),Z5788,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2292,(R Z7103 u71 71),Z2292,Z2292⟩,(R u123 Z3255 123)⟩,⟨⟨Z736,Z4854,Z736,Z736⟩,⟨(R u32 Z1631 32),(R (R (R Z6138 u37 37) u71 71) u101 101),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2462 48),(R Z7498 u122 122),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3456⟩,⟨⟨(R Z1038 u116 116),Z5173,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1859,(R (R Z6613 u37 37) u101 101),Z1859,Z1859⟩,Z2771,Z3677⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5414,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2110,(R Z6921 u70 70),Z2110,Z2110⟩,(R u123 Z3035 123),Z3875⟩⟩⟩,⟨⟨⟨⟨Z152,Z4029,Z152,Z152⟩,⟨(R u74 Z1341 74),Z5538,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2189,(R Z6962 u70 70),Z2189,Z2189⟩,(R Z3126 u57 57)⟩,⟨⟨Z531,Z4579,Z531,Z531⟩,⟨Z1519,Z5859,Z1519,Z1519⟩,⟨(R u48 Z2351 48),(R Z7297 u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3327⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5058,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1657 96),(R (R (R Z6320 u37 37) u77 77) u101 101),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u49 Z2501 49),Z7623,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3512⟩,⟨⟨(R u85 Z1122 85),Z5247,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z1974 u70 70) u101 101),(R (R (R Z6723 u37 37) u70 70) u101 101),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,Z2797,Z3760⟩⟩,⟨⟨⟨Z258,Z4181,Z258,Z258⟩,⟨(R u123 Z1395 123),Z5679,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2230,(R Z7000 u70 70),Z2230,Z2230⟩,Z3157⟩,⟨⟨(R Z588 u10 10),Z4659,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1557 96),Z5974,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2389 112),Z7361,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3384⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5083,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6424,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),Z7713,(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩,Z3566⟩,⟨⟨(R u85 Z1178 85),Z5288,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2028 u71 71),(R (R Z6798 u37 37) u101 101),(R Z2028 u71 71),(R Z2028 u71 71)⟩,(R u52 Z2852 52),Z3803⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4279,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1420 32),Z5746,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2260 48),(R Z7057 u71 71),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3208⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4751,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1600 96),(R (R (R Z6072 u37 37) u70 70) u101 101),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2431 112),(R Z7446 u77 77),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3436⟩,⟨⟨(R u52 Z1002 52),Z5140,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1819,(R Z6560 u122 122),Z1819,Z1819⟩,⟨Z2743,(R (R Z7798 u37 37) u101 101),Z2743,Z2743⟩,Z3632⟩,⟨⟨(R u96 Z1232 96),Z5381,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2067 112),(R (R (R Z6860 u37 37) u101 101) u122 122),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2958,Z3854⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z4415,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨Z1466,Z5813,Z1466,Z1466⟩,⟨Z2308,(R Z7119 u71 71),Z2308,Z2308⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z740,Z4875,Z740,Z740⟩,⟨(R u32 Z1640 32),(R (R Z6158 u71 71) u122 122),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2472 112),(R (R Z7523 u37 37) u101 101),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3463⟩,⟨⟨(R u85 Z1070 85),Z5185,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1868 u116 116),(R (R (R Z6620 u37 37) u101 101) u122 122),(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z2776,Z3701⟩,⟨⟨Z1284,Z5433,Z1284,Z1284⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6925 u70 70),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R u123 (R Z3046 u115 115) 123),Z3879⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),Z4041,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1360,Z5577,Z1360,Z1360⟩,⟨(R Z2212 u59 59),(R Z6982 u70 70),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3132⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4605,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),Z5866,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2361 48),(R (R Z7312 u37 37) u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3335⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5062,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6351,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),Z7692,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3534⟩,⟨⟨(R u85 Z1130 85),Z5258,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1984,(R Z6737 u71 71),Z1984,Z1984⟩,Z2821,Z3764⟩⟩,⟨⟨⟨Z263,Z4211,Z263,Z263⟩,⟨Z1400,Z5706,Z1400,Z1400⟩,⟨(R u123 Z2234 123),(R Z7008 u70 70),(R u123 Z2234 123),(R u123 Z2234 123)⟩,Z3165⟩,⟨⟨(R u74 Z594 74),Z4689,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1561 96),Z6012,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2403 48),(R (R Z7372 u37 37) u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3394⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5100,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1765,Z6448,Z1765,Z1765⟩,⟨(R u49 Z2692 49),(R (R Z7743 u37 37) u101 101),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3577⟩,⟨⟨(R u85 Z1189 85),Z5303,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u48 Z2035 48),Z6830,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2876,Z3813⟩⟩,⟨⟨⟨Z356,Z4303,Z356,Z356⟩,⟨(R u32 Z1430 32),Z5751,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2274 112),(R (R Z7071 u71 71) u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3232 u59 59)⟩,⟨⟨(R Z692 u10 10),Z4773,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1604 96),(R (R Z6089 u70 70) u122 122),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2435 112),(R (R (R Z7464 u37 37) u77 77) u101 101),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3445⟩,⟨⟨Z1016,Z5144,Z1016,Z1016⟩,⟨(R u52 Z1828 52),(R (R Z6571 u37 37) u101 101),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2750,(R (R Z7808 u37 37) u101 101),Z2750,Z2750⟩,Z3641⟩,⟨⟨(R u96 Z1241 96),Z5391,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2074 112),(R (R Z6887 u70 70) u71 71),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R Z2967 u50 50) u57 57),Z3863⟩⟩,⟨⟨⟨(R u74 Z498 74),Z4455,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1482,Z5824,Z1482,Z1482⟩,⟨(R Z2319 u37 37),(R (R Z7125 u71 71) u122 122),(R Z2319 u37 37),(R Z2319 u37 37)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z4910,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R u96 Z1645 96),(R (R Z6262 u37 37) u101 101),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2476 112),(R (R Z7541 u37 37) u101 101),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3491⟩,⟨⟨(R u85 (R u69 Z1078 69) 85),Z5197,(R u85 (R u69 Z1078 69) 85),(R u85 (R u69 Z1078 69) 85)⟩,⟨Z1937,(R (R Z6628 u37 37) u101 101),Z1937,Z1937⟩,Z2781,Z3708⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5437,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2157,(R (R Z6937 u70 70) u77 77),Z2157,Z2157⟩,(R u123 (R Z3051 u115 115) 123),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3989,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1328 u10 10),Z5453,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u74 Z2166 74),(R Z6949 u70 70),(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4517,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1499,Z5831,Z1499,Z1499⟩,⟨(R Z2344 u77 77),(R (R (R Z7145 u37 37) u71 71) u101 101),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3319⟩,⟨⟨Z777,Z4953,Z777,Z777⟩,⟨(R u96 Z1650 96),Z6290,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2481 112),(R (R Z7589 u37 37) u101 101),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3500⟩,⟨⟨Z1107,Z5214,Z1107,Z1107⟩,⟨(R Z1948 u37 37),Z6698,(R Z1948 u37 37),(R Z1948 u37 37)⟩,Z2786,Z3733⟩⟩,⟨⟨⟨Z186,Z4129,Z186,Z186⟩,⟨(R Z1382 u59 59),Z5621,(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨(R u123 Z2223 123),(R Z6988 u70 70),(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3147⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4617,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1534 32),Z5872,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2376 112),Z7349,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3353⟩,⟨⟨Z920,Z5067,Z920,Z920⟩,⟨(R Z1735 u50 50),(R (R Z6372 u37 37) u101 101),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R Z2574 u116 116) u122 122),(R Z7702 u122 122),(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩,Z3542⟩,⟨⟨Z1154,Z5264,Z1154,Z1154⟩,⟨Z2002,(R (R Z6771 u37 37) u101 101),Z2002,Z2002⟩,(R Z2834 u115 115),Z3773⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4245,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u123 Z1405 123),Z5730,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u48 Z2247 48),(R (R (R Z7015 u37 37) u70 70) u101 101),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3184⟩,⟨⟨Z621,Z4705,Z621,Z621⟩,⟨(R u32 Z1576 32),(R Z6046 u70 70),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2408 48),(R (R (R Z7403 u37 37) u77 77) u101 101),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3425⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5116,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1796,Z6508,Z1796,Z1796⟩,⟨(R u113 Z2718 113),Z7753,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3614⟩,⟨⟨(R u32 Z1210 32),Z5312,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2047 48),(R (R Z6840 u37 37) u101 101),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z2892 u116 116),Z3830⟩⟩,⟨⟨⟨Z372,Z4353,Z372,Z372⟩,⟨(R u96 Z1446 96),Z5783,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2285 112),(R Z7094 u71 71),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u123 Z3248 123)⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z4794,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u32 Z1627 32),(R Z6120 u71 71),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2458 48),(R (R Z7493 u37 37) u101 101),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3452⟩,⟨⟨Z1027,Z5160,Z1027,Z1027⟩,⟨Z1851,(R (R Z6604 u37 37) u101 101),Z1851,Z1851⟩,⟨Z2764,(R (R (R Z7816 u37 37) u101 101) u122 122),Z2764,Z2764⟩,Z3649⟩,⟨⟨Z1250,Z5411,Z1250,Z1250⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R (R (R Z6893 u37 37) u70 70) u71 71) u101 101),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,(R u123 Z3029 123),Z3870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4017,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u74 Z1336 74),Z5508,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u74 Z2177 74),(R Z6954 u70 70),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3113⟩,⟨⟨Z518,Z4569,Z518,Z518⟩,⟨(R u85 Z1507 85),Z5848,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2348,(R (R (R Z7151 u37 37) u71 71) u101 101),Z2348,Z2348⟩,Z3323⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5053,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1654 96),(R (R (R Z6317 u37 37) u77 77) u101 101),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2485 112),(R (R Z7608 u37 37) u101 101),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3506⟩,⟨⟨(R Z1116 u21 21),Z5230,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z1971 u101 101),(R Z6717 u70 70),(R Z1971 u101 101),(R Z1971 u101 101)⟩,Z2791,Z3756⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4171,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1389,Z5661,Z1389,Z1389⟩,⟨(R u123 Z2227 123),(R Z6994 u70 70),(R u123 Z2227 123),(R u123 Z2227 123)⟩,Z3154⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4641,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1548 96),Z5951,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2386 112),Z7355,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3373⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5071,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1750,(R (R Z6417 u37 37) u101 101),Z1750,Z1750⟩,⟨(R u52 Z2648 52),(R (R Z7708 u37 37) u101 101),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3560⟩,⟨⟨(R Z1170 u21 21),Z5272,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2025 u71 71) u101 101),(R (R (R Z6785 u37 37) u77 77) u101 101),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,(R Z2839 u115 115),Z3799⟩⟩,⟨⟨⟨Z310,Z4255,Z310,Z310⟩,⟨(R u32 Z1414 32),Z5743,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2254 48),(R Z7030 u70 70),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3205 u122 122)⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4717,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1581 32),(R Z6063 u70 70),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2428 112),(R Z7439 u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3432⟩,⟨⟨Z992,Z5137,Z992,Z992⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z6538 u37 37) u101 101),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2736,(R (R (R Z7773 u37 37) u101 101) u122 122),Z2736,Z2736⟩,Z3618⟩,⟨⟨(R u32 Z1219 32),Z5371,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2061 112),(R (R Z6856 u37 37) u101 101),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u113 Z2936 113),Z3847⟩⟩,⟨⟨⟨Z398,Z4389,Z398,Z398⟩,⟨(R u96 Z1456 96),Z5801,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2295,(R (R Z7104 u71 71) u122 122),Z2295,Z2295⟩,Z3261⟩,⟨⟨Z737,Z4859,Z737,Z737⟩,⟨(R u32 Z1632 32),(R (R (R Z6140 u37 37) u71 71) u101 101),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2466 48),Z7500,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3458⟩,⟨⟨(R Z1039 u116 116),Z5178,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1865 u116 116),(R (R Z6615 u37 37) u101 101),(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z2773,Z3680⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5417,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6922 u70 70),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u123 Z3038 123),Z3876⟩⟩⟩,⟨⟨⟨⟨Z158,Z4031,Z158,Z158⟩,⟨(R u74 Z1347 74),Z5541,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2191,(R (R (R Z6963 u37 37) u70 70) u101 101),Z2191,Z2191⟩,(R Z3127 u57 57)⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4581,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),Z5862,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2352 48),(R (R (R Z7299 u37 37) u77 77) u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3328⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5059,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1658 96),(R (R Z6340 u77 77) u122 122),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z7688,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3527⟩,⟨⟨(R u85 Z1125 85),Z5251,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R Z1975 u70 70) u101 101),(R Z6724 u70 70),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,Z2807,Z3761⟩⟩,⟨⟨⟨Z259,Z4191,Z259,Z259⟩,⟨(R u123 Z1396 123),Z5692,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R u123 Z2231 123),(R (R (R Z7001 u37 37) u70 70) u101 101),(R u123 Z2231 123),(R u123 Z2231 123)⟩,Z3158⟩,⟨⟨Z590,Z4667,Z590,Z590⟩,⟨(R u96 Z1558 96),Z5990,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2390 112),(R (R Z7362 u37 37) u101 101),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3385⟩,⟨⟨Z936,Z5089,Z936,Z936⟩,⟨(R (R Z1761 u66 66) u97 97),Z6436,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2681,Z7717,Z2681,Z2681⟩,Z3572⟩,⟨⟨Z1181,Z5291,Z1181,Z1181⟩,⟨(R (R Z2029 u71 71) u101 101),Z6808,(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,Z2864,Z3806⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4283,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1424 32),Z5748,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2261 48),(R Z7059 u71 71),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3210 u122 122)⟩,⟨⟨Z671,Z4757,Z671,Z671⟩,⟨(R u96 Z1601 96),(R Z6074 u70 70),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z7453 u37 37) u77 77) u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3437⟩,⟨⟨(R u52 Z1004 52),Z5141,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u52 Z1821 52),Z6566,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2744,(R (R Z7799 u37 37) u101 101),Z2744,Z2744⟩,Z3633⟩,⟨⟨(R u96 Z1235 96),Z5386,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2070 112),(R (R Z6862 u37 37) u101 101),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2959,Z3859⟩⟩,⟨⟨⟨(R Z404 u71 71),Z4417,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨Z1472,Z5814,Z1472,Z1472⟩,⟨Z2311,(R (R (R Z7120 u37 37) u71 71) u101 101),Z2311,Z2311⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z747,Z4900,Z747,Z747⟩,⟨(R u32 Z1642 32),(R (R Z6160 u71 71) u122 122),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2473 112),(R (R Z7531 u37 37) u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3465⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z5186,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨(R Z1869 u116 116),(R (R Z6625 u37 37) u101 101),(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2777,Z3703⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5434,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2136,(R Z6927 u70 70),Z2136,Z2136⟩,(R u123 (R Z3047 u115 115) 123),Z3880⟩⟩⟩,⟨⟨⟨⟨(R Z163 u3 3),Z4043,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1362,Z5580,Z1362,Z1362⟩,⟨(R Z2214 u59 59),(R Z6983 u70 70),(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3134⟩,⟨⟨Z544,Z4607,Z544,Z544⟩,⟨(R u32 Z1530 32),Z5867,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2362 48),(R (R Z7324 u37 37) u101 101),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3337⟩,⟨⟨Z883,Z5063,Z883,Z883⟩,⟨Z1712,Z6366,Z1712,Z1712⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7696,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3536⟩,⟨⟨Z1134,Z5259,Z1134,Z1134⟩,⟨Z1995,(R Z6738 u71 71),Z1995,Z1995⟩,Z2822,Z3765⟩⟩,⟨⟨⟨Z264,Z4221,Z264,Z264⟩,⟨(R u123 Z1401 123),Z5707,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨(R u123 Z2235 123),(R (R (R Z7009 u37 37) u70 70) u101 101),(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3167⟩,⟨⟨(R u74 Z595 74),Z4693,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1570,(R Z6020 u122 122),Z1570,Z1570⟩,⟨(R u48 Z2404 48),(R (R Z7373 u37 37) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3395⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5104,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1770,Z6497,Z1770,Z1770⟩,⟨(R (R Z2705 u21 21) u37 37),(R (R Z7744 u37 37) u101 101),(R (R Z2705 u21 21) u37 37),(R (R Z2705 u21 21) u37 37)⟩,Z3579⟩,⟨⟨Z1192,Z5304,Z1192,Z1192⟩,⟨(R u48 Z2038 48),(R (R Z6831 u37 37) u101 101),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z2887 u116 116),Z3821⟩⟩,⟨⟨⟨Z357,Z4307,Z357,Z357⟩,⟨(R u32 Z1432 32),Z5760,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2275 112),(R (R (R (R Z7074 u37 37) u71 71) u77 77) u101 101),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R Z3233 u59 59)⟩,⟨⟨(R Z694 u10 10),Z4775,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1605 96),(R (R Z6092 u70 70) u122 122),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2436 112),(R (R (R (R Z7465 u37 37) u77 77) u101 101) u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3446⟩,⟨⟨Z1017,Z5145,Z1017,Z1017⟩,⟨(R u52 Z1834 52),(R (R Z6572 u37 37) u101 101),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2754,(R (R (R Z7809 u37 37) u101 101) u122 122),Z2754,Z2754⟩,Z3642⟩,⟨⟨(R u96 Z1242 96),Z5393,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2076 112),(R (R Z6888 u70 70) u71 71),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R Z2968 u50 50) u57 57),Z3864⟩⟩,⟨⟨⟨(R u74 Z501 74),Z4463,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1485,Z5825,Z1485,Z1485⟩,⟨Z2327,(R Z7127 u71 71),Z2327,Z2327⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z4916,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R u96 Z1646 96),(R (R Z6264 u37 37) u101 101),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2477 112),(R (R Z7542 u37 37) u101 101),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3493⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z5203,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨Z1942,Z6652,Z1942,Z1942⟩,Z2782,Z3710⟩,⟨⟨Z1307,Z5438,Z1307,Z1307⟩,⟨(R Z2158 u10 10),(R (R (R (R Z6938 u37 37) u70 70) u77 77) u101 101),(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3052,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3993,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1331 u10 10),Z5459,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2167,(R Z6950 u70 70),Z2167,Z2167⟩,Z3105⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4533,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u85 Z1501 85),Z5832,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R (R Z2345 u77 77) u101 101),(R (R (R Z7147 u37 37) u71 71) u101 101),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3320⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5001,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1651 96),Z6292,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2482 112),(R (R Z7597 u37 37) u101 101),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3501⟩,⟨⟨Z1111,Z5217,Z1111,Z1111⟩,⟨Z1950,(R (R Z6713 u70 70) u71 71),Z1950,Z1950⟩,Z2787,Z3735⟩⟩,⟨⟨⟨Z187,Z4147,Z187,Z187⟩,⟨(R Z1385 u59 59),Z5624,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨Z2224,(R (R Z6989 u70 70) u122 122),Z2224,Z2224⟩,Z3151⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4619,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1535 32),(R Z5879 u70 70),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2377 112),(R Z7350 u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3357⟩,⟨⟨Z922,Z5068,Z922,Z922⟩,⟨(R Z1736 u50 50),Z6374,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u52 Z2645 52),Z7704,(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z3553⟩,⟨⟨Z1165,Z5265,Z1165,Z1165⟩,⟨Z2009,(R Z6776 u122 122),Z2009,Z2009⟩,(R Z2835 u115 115),Z3774⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4247,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u123 Z1406 123),Z5731,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u48 Z2248 48),(R Z7017 u70 70),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3193⟩,⟨⟨Z622,Z4711,Z622,Z622⟩,⟨(R u32 Z1578 32),(R Z6048 u70 70),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2409 48),(R (R (R Z7415 u37 37) u77 77) u101 101),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3427⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5122,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6532,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u113 (R u85 Z2720 85) 113),(R (R Z7769 u37 37) u101 101),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩,Z3615⟩,⟨⟨(R u32 Z1215 32),Z5314,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2048 48),Z6841,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u123 (R u113 Z2930 113) 123),Z3831⟩⟩,⟨⟨⟨Z377,Z4359,Z377,Z377⟩,⟨(R u96 Z1450 96),Z5784,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2286 112),(R (R (R Z7099 u37 37) u71 71) u101 101),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u123 Z3250 123)⟩,⟨⟨Z724,Z4800,Z724,Z724⟩,⟨(R u32 Z1628 32),(R Z6132 u71 71),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2459 48),Z7496,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3454⟩,⟨⟨Z1029,Z5164,Z1029,Z1029⟩,⟨Z1853,(R (R Z6610 u37 37) u101 101),Z1853,Z1853⟩,⟨Z2768,(R Z7824 u122 122),Z2768,Z2768⟩,Z3651⟩,⟨⟨Z1254,Z5412,Z1254,Z1254⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6896 u70 70) u71 71),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,(R u123 Z3031 123),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4023,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1338,Z5531,Z1338,Z1338⟩,⟨(R u74 Z2180 74),(R (R Z6956 u70 70) u122 122),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3115⟩,⟨⟨Z519,Z4573,Z519,Z519⟩,⟨(R u85 Z1510 85),Z5849,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2349 48),(R Z7153 u71 71),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3325⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5056,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1655 96),(R (R (R Z6318 u37 37) u77 77) u101 101),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2487 112),(R (R (R Z7609 u37 37) u101 101) u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3508⟩,⟨⟨(R Z1117 u21 21),Z5236,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R (R Z1972 u70 70) u101 101),(R Z6720 u70 70),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,Z2795,Z3758⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4173,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u123 Z1390 123),Z5662,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨Z2228,(R Z6996 u70 70),Z2228,Z2228⟩,Z3155⟩,⟨⟨Z565,Z4643,Z565,Z565⟩,⟨(R u96 Z1549 96),(R Z5954 u70 70),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2387 112),Z7357,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3375⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5072,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1752,(R (R Z6419 u37 37) u101 101),Z1752,Z1752⟩,⟨(R u52 (R (R Z2649 u50 50) u51 51) 52),(R (R (R Z7709 u37 37) u101 101) u122 122),(R u52 (R (R Z2649 u50 50) u51 51) 52),(R u52 (R (R Z2649 u50 50) u51 51) 52)⟩,Z3561⟩,⟨⟨Z1173,Z5280,Z1173,Z1173⟩,⟨(R (R Z2026 u71 71) u101 101),Z6795,(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,Z2840,Z3800⟩⟩,⟨⟨⟨Z320,Z4259,Z320,Z320⟩,⟨(R u32 Z1418 32),Z5744,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2255 48),(R Z7033 u70 70),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3206 u122 122)⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4721,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1582 32),(R Z6066 u70 70),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2429 112),(R Z7440 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3433⟩,⟨⟨(R u52 Z993 52),Z5138,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z6539 u37 37) u101 101),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2737,(R (R Z7775 u37 37) u101 101),Z2737,Z2737⟩,Z3619⟩,⟨⟨(R u32 Z1221 32),Z5372,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2064 112),(R (R Z6858 u37 37) u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u113 Z2937 113),Z3848⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z4401,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨(R u96 Z1457 96),Z5811,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2302,(R Z7106 u71 71),Z2302,Z2302⟩,Z3264⟩,⟨⟨Z738,Z4860,Z738,Z738⟩,⟨(R u32 Z1633 32),(R Z6144 u71 71),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2468 48),Z7512,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3460⟩,⟨⟨(R Z1040 u116 116),Z5183,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1866,(R (R Z6616 u37 37) u101 101),Z1866,Z1866⟩,Z2774,Z3697⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5431,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6923 u70 70),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R u123 Z3041 123),Z3877⟩⟩⟩,⟨⟨⟨⟨Z159,Z4033,Z159,Z159⟩,⟨(R u74 Z1350 74),Z5560,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2200,(R Z6964 u70 70),Z2200,Z2200⟩,(R Z3130 u57 57)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4583,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1521 32),Z5864,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2359 48),(R Z7302 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3331⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5060,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6348 u77 77),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),(R (R Z7689 u37 37) u101 101),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3528⟩,⟨⟨(R u85 Z1126 85),Z5253,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1976 u70 70),(R Z6726 u70 70),(R Z1976 u70 70),(R Z1976 u70 70)⟩,(R Z2810 u51 51),Z3762⟩⟩,⟨⟨⟨Z261,Z4197,Z261,Z261⟩,⟨Z1397,Z5700,Z1397,Z1397⟩,⟨(R u123 Z2232 123),(R Z7002 u70 70),(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3163⟩,⟨⟨(R Z591 u10 10),Z4673,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1559 96),Z5994,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2401,Z7363,Z2401,Z2401⟩,Z3386⟩,⟨⟨(R Z958 u51 51),Z5091,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6440 u122 122),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u49 Z2682 49),(R (R Z7733 u37 37) u101 101),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3574⟩,⟨⟨(R u85 Z1185 85),Z5293,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2030,(R (R Z6810 u37 37) u101 101),Z2030,Z2030⟩,Z2869,Z3808⟩⟩,⟨⟨⟨Z353,Z4293,Z353,Z353⟩,⟨(R u32 Z1425 32),Z5749,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2269 112),(R (R (R Z7060 u37 37) u71 71) u101 101),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3211⟩,⟨⟨Z679,Z4763,Z679,Z679⟩,⟨(R u96 Z1602 96),(R Z6076 u70 70),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z7461 u37 37) u77 77) u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3439⟩,⟨⟨(R u52 Z1005 52),Z5142,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1822,(R (R Z6569 u37 37) u101 101),Z1822,Z1822⟩,⟨Z2748,(R (R (R Z7800 u37 37) u101 101) u122 122),Z2748,Z2748⟩,Z3637⟩,⟨⟨(R u96 Z1236 96),Z5388,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2071 112),(R Z6866 u122 122),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2962,Z3860⟩⟩,⟨⟨⟨(R Z405 u70 70),Z4433,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1476,Z5815,Z1476,Z1476⟩,⟨Z2314,(R Z7123 u71 71),Z2314,Z2314⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z748,Z4903,Z748,Z748⟩,⟨(R u96 Z1643 96),Z6244,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2474 112),Z7532,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3488⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z5189,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨(R Z1870 u116 116),(R (R Z6626 u37 37) u101 101),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2778,Z3704⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5435,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2139,(R Z6931 u70 70),Z2139,Z2139⟩,(R u123 (R Z3049 u115 115) 123),Z3881⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z4047,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1371,Z5586,Z1371,Z1371⟩,⟨Z2217,(R (R (R Z6984 u37 37) u70 70) u101 101),Z2217,Z2217⟩,Z3138⟩,⟨⟨Z545,Z4611,Z545,Z545⟩,⟨(R u32 Z1531 32),Z5869,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2363 48),Z7344,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3339⟩,⟨⟨(R Z906 u50 50),Z5064,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1723,(R (R Z6369 u37 37) u101 101),Z1723,Z1723⟩,⟨(R u113 Z2554 113),(R (R Z7697 u37 37) u101 101),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3538⟩,⟨⟨Z1139,Z5260,Z1139,Z1139⟩,⟨Z1996,(R (R (R Z6740 u37 37) u71 71) u101 101),Z1996,Z1996⟩,Z2823,Z3767⟩⟩,⟨⟨⟨Z267,Z4233,Z267,Z267⟩,⟨(R u123 Z1402 123),Z5712,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨Z2237,(R (R (R Z7011 u37 37) u70 70) u101 101),Z2237,Z2237⟩,Z3180⟩,⟨⟨(R u74 Z605 74),Z4697,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1573 32),(R (R Z6030 u70 70) u71 71),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2405 48),(R (R (R Z7374 u37 37) u101 101) u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3397⟩,⟨⟨Z967,Z5110,Z967,Z967⟩,⟨(R (R Z1788 u3 3) u51 51),Z6499,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u113 Z2708 113),(R (R (R Z7745 u37 37) u101 101) u122 122),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3589⟩,⟨⟨(R Z1199 u71 71),Z5305,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u48 Z2039 48),Z6834,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z2888 u116 116),Z3823⟩⟩,⟨⟨⟨Z359,Z4333,Z359,Z359⟩,⟨(R u96 Z1440 96),Z5764,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2279 112),(R Z7082 u71 71),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3234 u59 59)⟩,⟨⟨Z695,Z4778,Z695,Z695⟩,⟨(R u96 Z1606 96),(R Z6108 u71 71),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z7467 u37 37) u77 77) u101 101),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3447⟩,⟨⟨Z1018,Z5146,Z1018,Z1018⟩,⟨Z1845,(R (R Z6601 u37 37) u101 101),Z1845,Z1845⟩,⟨(R Z2755 u50 50),(R (R Z7811 u37 37) u101 101),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3644⟩,⟨⟨(R u96 Z1244 96),Z5394,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2079,(R (R Z6890 u70 70) u71 71),Z2079,Z2079⟩,(R (R Z2970 u50 50) u57 57),Z3866⟩⟩,⟨⟨⟨(R u74 Z504 74),Z4477,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1487 u21 21),Z5827,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2333,(R (R (R Z7129 u37 37) u71 71) u101 101),Z2333,Z2333⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z773 u77 77),Z4926,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1647 96),Z6274,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2478 112),(R (R (R Z7543 u37 37) u101 101) u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3495⟩,⟨⟨(R u85 Z1083 85),Z5209,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1943,(R Z6680 u122 122),Z1943,Z1943⟩,Z2783,Z3716⟩,⟨⟨Z1309,Z5439,Z1309,Z1309⟩,⟨(R Z2159 u10 10),(R (R Z6941 u70 70) u77 77),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u52 Z3066 52),Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29985 ok29985)
