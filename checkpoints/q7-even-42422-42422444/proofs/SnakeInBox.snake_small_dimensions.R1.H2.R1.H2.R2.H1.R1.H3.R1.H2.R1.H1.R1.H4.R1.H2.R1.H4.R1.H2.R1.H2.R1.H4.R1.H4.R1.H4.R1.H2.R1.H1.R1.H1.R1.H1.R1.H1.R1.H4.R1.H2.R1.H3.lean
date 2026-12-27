import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s39770 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 3490125) (lf 1126034056791670900) (lf 1171593)) (node (lf 101716973740197) (lf 9371864816135868874792) (lf 1126010969463406642) (lf 101716973740197)) (node (lf 14027448465) (lf 97865931169842) (lf 14027448465) (lf 14027448465)) (node (lf 140203907735727) (lf 7305712368694143107080) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1243039678521868309) (lf 3391869) (lf 1107970180795777046) (lf 1243039678521868309)) (node (lf 16711622809) (lf 7822320302841473335342) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571270) (lf 1157552657650221078) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204444672183) (lf 135249326424084) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 160531650773029) (lf 6863008534118911098904) (lf 111062621044786) (lf 160531650773029)) (node (lf 1548449) (lf 9371783759039157452854) (lf 1548449) (lf 1548449)) (node (lf 16980353243) (lf 1126007667169984545) (lf 16980353243) (lf 16980353243)) (node (lf 2089087) (lf 1126007668378386500) (lf 2089087) (lf 2089087))) (node (node (lf 97318390243469) (lf 6715425577628246376478) (lf 8781695104366632828964) (lf 97318390243469)) (node (lf 8560262142083443753096) (lf 9371900864724097204300) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642313) (lf 945833996200853512) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490077) (lf 747687707626749988) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188972293469110281) (lf 3473761) (lf 891802890870751252) (lf 1188972293469110281)) (node (lf 65424767508519) (lf 9372062974519473537064) (lf 1107996572161851460) (lf 65424767508519)) (node (lf 119861130461395) (lf 141303619879028) (lf 119861130461395) (lf 119861130461395)) (node (lf 16175145137) (lf 7748524298456525225992) (lf 16175145137) (lf 16175145137))) (node (node (lf 48929945329673) (lf 9371720687753653223440) (lf 909818394260586518) (lf 48929945329673)) (node (lf 4094124077) (lf 8855401021365870575662) (lf 4094124077) (lf 4094124077)) (node (lf 14564384969) (lf 801730902282879012) (lf 14564384969) (lf 14564384969)) (node (lf 136905775554793) (lf 91269801017382) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 100617059377319) (lf 9371900836136794882072) (lf 137452510724218) (lf 100617059377319)) (node (lf 125908377215173) (lf 9371900852629469298742) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523603999) (lf 141302815080552) (lf 8523603999) (lf 8523603999)) (node (lf 9445881518900173848766) (lf 1098993767195508818) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1071961176731410598) (lf 9372080983420424912926) (lf 909834888008990758) (lf 1071961176731410598)) (node (lf 13758980293) (lf 9372062998708729348180) (lf 13758980293) (lf 13758980293)) (node (lf 1117020815994978472) (lf 1098953083653881864) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3506473) (lf 1044926382545371174) (lf 3506473) (lf 3506473)))) (node (node (node (lf 94568470151309) (lf 3244399) (lf 882803388063301652) (lf 94568470151309)) (node (lf 105015642841239) (lf 7379535393577343860780) (lf 9003056051943247773766) (lf 105015642841239)) (node (lf 121510330785989) (lf 13557153921) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528305913909) (lf 9003056017858387312648) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 119859250954395) (lf 7822122132363240767512) (lf 909835986446893078) (lf 119859250954395)) (node (lf 16980091053) (lf 7896026217641687826484) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139091) (lf 891803996489564198) (lf 138003542139091) (lf 138003542139091)) (node (lf 13946306041455445885018) (lf 945846091097194532) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 89464347826477860678565896) (lf 8043555121041219354652) (lf 7748434241857140441124) (lf 89464347826477860678565896)) (node (lf 14430101703) (lf 9371864826031473524794) (lf 14430101703) (lf 14430101703)) (node (lf 106390194915959185433296928) (lf 1157562558757945448) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3482023) (lf 13557153812) (lf 3482023) (lf 3482023))) (node (node (lf 16174686383) (lf 7379508369780556333096) (lf 1071967773129556006) (lf 16174686383)) (node (lf 1504262754990161999) (lf 88520082391048) (lf 1504262754990161999) (lf 1504262754990161999)) (node (lf 16980467917) (lf 747682209665957896) (lf 16980467917) (lf 16980467917)) (node (lf 3506485) (lf 945863683417456708) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1187857) (lf 3252619) (lf 134153975529492) (lf 1187857)) (node (lf 3825655833) (lf 9371927868729675431980) (lf 9224444009022999085138) (lf 3825655833)) (node (lf 47834326425623) (lf 141300532297748) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298276040563618382004) (lf 130851414311022) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 105014032031887) (lf 7527046284777389129752) (lf 945846092036718628) (lf 105014032031887)) (node (lf 17114325175) (lf 9371900851529957670964) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029675162) (lf 1157559256599134258) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 138004481663163) (lf 882803392895287346) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 8560081976655523119240) (lf 9371846795140289593372) (lf 8560181053094384680996) (lf 8560081976655523119240)) (node (lf 128106595147973) (lf 9371873840927309676616) (lf 128106595147973) (lf 128106595147973)) (node (lf 2900074) (lf 111060070760456) (lf 2900074) (lf 2900074)) (node (lf 3293461) (lf 1071939184216621078) (lf 3293461) (lf 3293461))) (node (node (lf 102266796671155) (lf 9150422822457658785832) (lf 7305793456577180106802) (lf 102266796671155)) (node (lf 8191291231262545068174) (lf 1157555955245629448) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135039062795190444) (lf 8560027915313891016712) (lf 1135039062795190444) (lf 1135039062795190444)) (node (lf 3293509) (lf 134153975742580) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1237135) (lf 3227987) (lf 882787994900283412) (lf 1237135)) (node (lf 134702322573477) (lf 8043735271623384268840) (lf 9003056040948131495986) (lf 134702322573477)) (node (lf 16174948553) (lf 141300532871238) (lf 16174948553) (lf 16174948553)) (node (lf 1144046262788374702) (lf 8781451894593591590920) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 30238650343447) (lf 3359103) (lf 7231862349700968775702) (lf 30238650343447)) (node (lf 103916399648923) (lf 9371846805035894243374) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798002144061472918) (lf 1157560354231730198) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144050661371822262) (lf 747680010911137814) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 125906229469349) (lf 9371765728147973521432) (lf 945863684222763076) (lf 125906229469349)) (node (lf 2105529) (lf 9371846809433940754486) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 111063963279430) (lf 14832803997) (lf 14832803997)) (node (lf 115457138711704186097745982) (lf 1071965572361470022) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 12684992677) (lf 7822230222052832739358) (lf 9003083054849314373668) (lf 12684992677)) (node (lf 1053962173398221003) (lf 9372062994310682837068) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1621361844068098120) (lf 1107963582786486280) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3178789) (lf 111061681422372) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11342585993) (lf 3162467) (lf 1071946878649925652) (lf 11342585993)) (node (lf 65424633258007) (lf 6715425585324827770924) (lf 9076743947946906239044) (lf 65424633258007)) (node (lf 1744981) (lf 10805690388) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 9224263824355973709832) (lf 16443662547) (lf 16443662547))) (node (node (lf 828750302635278472) (lf 9371765723749927010320) (lf 9224119716864478986262) (lf 828750302635278472)) (node (lf 8389107765) (lf 9150566940944269787182) (lf 8389107765) (lf 8389107765)) (node (lf 16711885013) (lf 111061681578020) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812360888) (lf 13557252236) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 100067236446375) (lf 6346436651858344083484) (lf 7231871364596804927524) (lf 100067236446375)) (node (lf 125358017413317) (lf 9298140897932261146678) (lf 125358017413317) (lf 125358017413317)) (node (lf 14967070879) (lf 137452510461985) (lf 14967070879) (lf 14967070879)) (node (lf 1056889) (lf 1126027459587686504) (lf 1056889) (lf 1056889))) (node (node (lf 1071961176664227982) (lf 7822194198753371848744) (lf 9002893904764476096550) (lf 1071961176664227982)) (node (lf 13758980237) (lf 9150666042126304673878) (lf 13758980237) (lf 13758980237)) (node (lf 8255299691) (lf 6051207670890045292552) (lf 8255299691) (lf 8255299691)) (node (lf 3309867) (lf 1125991175838187558) (lf 3309867) (lf 3309867)))) (node (node (node (lf 918828892453732493) (lf 3408241) (lf 1044932977064558612) (lf 918828892453732493)) (node (lf 135801968418967) (lf 7896107278036934131756) (lf 1098993771356258386) (lf 135801968418967)) (node (lf 134705007206597) (lf 127554154512488) (lf 134705007206597) (lf 134705007206597)) (node (lf 1675407238955171892) (lf 9224443968341068857352) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1279072875734892573) (lf 6641539518842936737816) (lf 1098989369820086294) (lf 1279072875734892573)) (node (lf 8523341883) (lf 7896044232040197341236) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066955) (lf 1157540564095877158) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204713140459) (lf 1107975677682827300) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 128104447402149) (lf 7822230220953321111580) (lf 9076599815166644076580) (lf 128104447402149)) (node (lf 48933166964805) (lf 9298122885732774887482) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105567) (lf 1108019656671526945) (lf 2105567) (lf 2105567)) (node (lf 3178761) (lf 134149948997652) (lf 3178761) (lf 3178761))) (node (node (lf 11879653521) (lf 8043591156435308150824) (lf 8560235097389424853030) (lf 11879653521)) (node (lf 131405666967751) (lf 725162012505718792) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175112397) (lf 111061010284552) (lf 16175112397) (lf 16175112397)) (node (lf 3391803) (lf 1107993270003089476) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10035389090458612408328) (lf 3375481) (lf 1098993765584617492) (lf 10035389090458612408328)) (node (lf 8120639541) (lf 9371756733043346669614) (lf 9224471046013926146158) (lf 8120639541)) (node (lf 103367511432038939215151126) (lf 115457378631700) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 82472767504404) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140627843104910) (lf 9371720692151699734552) (lf 1107975678622351396) (lf 8191210140627843104910)) (node (lf 9371806279240076607646) (lf 9371909858729212428340) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1810525) (lf 1157533969039278148) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 1044932979480920114) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 385069) (lf 9371900838335818137628) (lf 9224263839749136498724) (lf 385069)) (node (lf 128106595147913) (lf 9371900862525073948744) (lf 128106595147913) (lf 128106595147913)) (node (lf 16242262244) (lf 1098955284020101128) (lf 16242262244) (lf 16242262244)) (node (lf 3293463) (lf 90170289405988) (lf 3293463) (lf 3293463))) (node (node (lf 133053390700723) (lf 7600959370658021179432) (lf 9002893911361545863218) (lf 133053390700723)) (node (lf 5436465225) (lf 17248141452) (lf 5436465225) (lf 5436465225)) (node (lf 62129856929839) (lf 9224110701968642834440) (lf 62129856929839) (lf 62129856929839)) (node (lf 3227975) (lf 1071972169565454418) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1630359) (lf 3391829) (lf 1125982378402168852) (lf 1630359)) (node (lf 9002857885867424759972) (lf 9371900844932887904296) (lf 8560181070686570725444) (lf 9002857885867424759972)) (node (lf 50033618231379) (lf 115459526590546) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974385) (lf 7305793433487435923464) (lf 1974385) (lf 1974385))) (node (node (lf 1252030385236410391) (lf 3506559) (lf 8560027923010472411158) (lf 1252030385236410391)) (node (lf 138001528610995) (lf 8855364992568851546158) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973401673) (lf 13557252225) (lf 5973401673) (lf 5973401673)) (node (lf 2039929) (lf 111060741881878) (lf 2039929) (lf 2039929))) (node (node (lf 125355869667493) (lf 7822320290746845429784) (lf 945864783734390854) (lf 125355869667493)) (node (lf 9445588753034933305504) (lf 9371864823832450269238) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087639) (lf 1157552660871446598) (lf 6376087639) (lf 6376087639)) (node (lf 140204578824415) (lf 115462278053970) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1433647) (lf 7379517371482252951582) (lf 9224480012531250675748) (lf 1433647)) (node (lf 128657491869899) (lf 9150666037728258162766) (lf 128657491869899) (lf 128657491869899)) (node (lf 136904835899561) (lf 738665108095533064) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326245) (lf 1098968478562287652) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13490266249) (lf 3309923) (lf 891803990382395412) (lf 13490266249)) (node (lf 65424633159703) (lf 7896017206044386557996) (lf 9224444001326417690692) (lf 65424633159703)) (node (lf 64327135158293) (lf 141298251186212) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 1107996568135319560) (lf 16577880243) (lf 16577880243))) (node (node (lf 972878685320454280) (lf 9372026932528314974224) (lf 7748434234160559046678) (lf 972878685320454280)) (node (lf 12685107381) (lf 9372026949020989390894) (lf 12685107381) (lf 12685107381)) (node (lf 16711884953) (lf 1157552658589745188) (lf 16711884953) (lf 16711884953)) (node (lf 2056315) (lf 134150754500724) (lf 2056315) (lf 2056315))) (node (node (lf 22542605918217) (lf 7822176177757792567324) (lf 8560036937906308562980) (lf 22542605918217)) (node (lf 47834058006599) (lf 9372062982216054931510) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587343) (lf 1157555960211685458) (lf 17114587343) (lf 17114587343)) (node (lf 2105593) (lf 1126034056657453172) (lf 2105593) (lf 2105593))) (node (node (lf 3288703017) (lf 7379481348182792060968) (lf 7748524314949199642662) (lf 3288703017)) (node (lf 14832738501) (lf 9298239996915272777818) (lf 14832738501) (lf 14832738501)) (node (lf 2056427) (lf 7305586267904576503816) (lf 2056427) (lf 2056427)) (node (lf 3506477) (lf 945853787812806706) (lf 3506477) (lf 3506477)))) (node (node (node (lf 96217938927759) (lf 3506545) (lf 111063828299796) (lf 96217938927759)) (node (lf 9076653869361651925158) (lf 7896125292435443646508) (lf 1126027463748436072) (lf 9076653869361651925158)) (node (lf 1098997070630109380) (lf 134151224279156) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 139104933028021) (lf 90169484083236) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 990895282853224602) (lf 6715371531134182948888) (lf 9076743922658138800150) (lf 990895282853224602)) (node (lf 4228243487) (lf 9371846808334429126708) (lf 4228243487) (lf 4228243487)) (node (lf 122610245001371) (lf 1157560355305472038) (lf 122610245001371) (lf 122610245001371)) (node (lf 139105067163867) (lf 891803995080278054) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 97318121808009) (lf 6863008536317934354460) (lf 7748515306650433257508) (lf 97318121808009)) (node (lf 57729259986953) (lf 9371927876426256826426) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105565) (lf 76974940913672) (lf 2105565) (lf 2105565)) (node (lf 3326217) (lf 738672811790598166) (lf 3326217) (lf 3326217))) (node (node (lf 32439284441139) (lf 7527091329569755938856) (lf 9224317884044176670758) (lf 32439284441139)) (node (lf 113813078204559) (lf 882780302412906504) (lf 113813078204559) (lf 113813078204559)) (node (lf 16174915757) (lf 1098962980601495560) (lf 16174915757) (lf 16174915757)) (node (lf 3440961) (lf 1044943974731415622) (lf 3440961) (lf 3440961)))) (node (node (node (lf 97316510998665) (lf 3473785) (lf 1126034055449444372) (lf 97316510998665)) (node (lf 12416639145) (lf 7822239238048180518958) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415255) (lf 134148203487252) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975031351) (lf 97865930522644) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 270361) (lf 6862999526919656341528) (lf 111061815738406) (lf 270361)) (node (lf 96718788214909369626001440) (lf 9372080995515052818484) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820749) (lf 945863682545041476) (lf 6241820749) (lf 6241820749)) (node (lf 68727329235005) (lf 1125997772773736498) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 876589) (lf 9372080982320913285148) (lf 1098989370759610404) (lf 876589)) (node (lf 128106595131529) (lf 9298122893429356281928) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241445) (lf 675618018558132232) (lf 15638241445) (lf 15638241445)) (node (lf 3424537) (lf 108861987078214) (lf 3424537) (lf 3424537))) (node (node (lf 64324987412517) (lf 8855337967672552390696) (lf 7748524321546269409330) (lf 64324987412517)) (node (lf 7583965261) (lf 10805788812) (lf 7583965261) (lf 7583965261)) (node (lf 69826438324303) (lf 909818393321062408) (lf 69826438324303) (lf 69826438324303)) (node (lf 3375433) (lf 1071984264193359976) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 22541666230281) (lf 3318163) (lf 115459056353300) (lf 22541666230281)) (node (lf 1098981675520925860) (lf 9298140890235679752232) (lf 945866985576218692) (lf 1098981675520925860)) (node (lf 185823505596499) (lf 141302814572648) (lf 185823505596499) (lf 185823505596499)) (node (lf 16175194345) (lf 8781532959386884407304) (lf 16175194345) (lf 16175194345))) (node (node (lf 12282224791) (lf 9371657637358869921808) (lf 9224110709665224228886) (lf 12282224791)) (node (lf 1126004373065261234) (lf 8855392014166615818286) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973385241) (lf 141303619993716) (lf 5973385241) (lf 5973385241)) (node (lf 66528306077753) (lf 1098960781846675478) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 30239724216359) (lf 9371846792941266337816) (lf 127556906074216) (lf 30239724216359)) (node (lf 178125984563269) (lf 9371873831031705026614) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376054863) (lf 1157560357452955718) (lf 6376054863) (lf 6376054863)) (node (lf 9445881521099734106334) (lf 135253487353974) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 131404458746023) (lf 9150485867354883948574) (lf 7748434242956652068902) (lf 131404458746023)) (node (lf 114912724082885) (lf 9150548947436481200212) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789159081) (lf 111059801374728) (lf 132506789159081) (lf 132506789159081)) (node (lf 3260711) (lf 882796795959738406) (lf 3260711) (lf 3260711)))) (node (node (node (lf 95118293082253) (lf 3260777) (lf 1071947978161569812) (lf 95118293082253)) (node (lf 101717107957911) (lf 7822239236948668891180) (lf 1107996572296069190) (lf 101717107957911)) (node (lf 64327135043605) (lf 108862456840262) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 9002956938666584981512) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 120409073901723) (lf 6346382606463792283672) (lf 8781532967083465801750) (lf 120409073901723)) (node (lf 12685058221) (lf 6863008549512073887796) (lf 12685058221) (lf 12685058221)) (node (lf 67626341195859) (lf 1157560355171254308) (lf 67626341195859) (lf 67626341195859)) (node (lf 68727732002875) (lf 801730903021076516) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 57727649128485) (lf 6641602571436743295004) (lf 9224119724561060380708) (lf 57727649128485)) (node (lf 179226167328839) (lf 9150485882748046737466) (lf 179226167328839) (lf 179226167328839)) (node (lf 761937) (lf 1157555961688080488) (lf 761937) (lf 761937)) (node (lf 3285391) (lf 91268994875412) (lf 3285391) (lf 3285391))) (node (node (lf 7583703081) (lf 8855220874082240544808) (lf 9076689888258703278118) (lf 7583703081)) (node (lf 8117504253868195217548) (lf 9372063014101892137072) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846250187) (lf 8781325793804024987656) (lf 16846250187) (lf 16846250187)) (node (lf 3277107) (lf 1107983374398439474) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13892837519) (lf 3309941) (lf 111063962533908) (lf 13892837519)) (node (lf 9076653868811560468630) (lf 8043735273822407524396) (lf 1126035160329830518) (lf 9076653868811560468630)) (node (lf 48934106587207) (lf 141297310679060) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664330421) (lf 108861181755462) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10551960982613844549654) (lf 9371702677753190219800) (lf 801730903960600612) (lf 10551960982613844549654)) (node (lf 12819325087) (lf 7896134304032744914996) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855771) (lf 141300801617970) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204578791643) (lf 1071947980175425574) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 128104447385737) (lf 9371765730346996776988) (lf 9076680879959936892964) (lf 128104447385737)) (node (lf 99135754527527676485877768) (lf 9372062984415078187066) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1777825) (lf 747674513084563464) (lf 1777825) (lf 1777825)) (node (lf 3490065) (lf 891795199121473558) (lf 3490065) (lf 3490065))) (node (node (lf 168229171806259) (lf 7379535391378320605224) (lf 9003083055948826001446) (lf 168229171806259)) (node (lf 131406606491847) (lf 111061480046600) (lf 131406606491847) (lf 131406606491847)) (node (lf 1135039063198040236) (lf 7231862342004387381256) (lf 1135039063198040236) (lf 1135039063198040236)) (node (lf 3547567) (lf 1126008768024232006) (lf 3547567) (lf 3547567)))) (node (node (node (lf 29139004497941) (lf 3219847) (lf 882790199426842646) (lf 29139004497941)) (node (lf 12416622745) (lf 9297978763947629002798) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164807) (lf 891801246972297238) (lf 135804116164807) (lf 135804116164807)) (node (lf 1684415537855774774) (lf 115458116829204) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1319065) (lf 7822230218754297856024) (lf 1098969578879221798) (lf 1319065)) (node (lf 1564833) (lf 7896044233139708969014) (lf 1564833) (lf 1564833)) (node (lf 6241755165) (lf 1098986069003108385) (lf 6241755165) (lf 6241755165)) (node (lf 16980599005) (lf 1044942875085570116) (lf 16980599005) (lf 16980599005))) (node (node (lf 1342130966965370924) (lf 9371702681051725103134) (lf 8781596025174830497828) (lf 1342130966965370924)) (node (lf 7969930299079227113608) (lf 9372062992111659581512) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547845) (lf 801718808124735496) (lf 16443547845) (lf 16443547845)) (node (lf 3375389) (lf 130852219633774) (lf 3375389) (lf 3375389))) (node (node (lf 64324987297813) (lf 7600977385056530694184) (lf 1044946176170590258) (lf 64324987297813)) (node (lf 7583965201) (lf 91270270779430) (lf 7583965201) (lf 7583965201)) (node (lf 13503521126143666798638) (lf 9002758780282980319240) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3490121) (lf 1099009160492515438) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 1237129) (lf 3539279) (lf 1126035156303298678) (lf 1237129)) (node (lf 134702591025331) (lf 8855364989270316662824) (lf 9002956961756329164850) (lf 134702591025331)) (node (lf 14027432137) (lf 107762945196100) (lf 14027432137) (lf 14027432137)) (node (lf 132507191861423) (lf 909824990390927368) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1243039680132481045) (lf 3416479) (lf 1125984579305291798) (lf 1243039680132481045)) (node (lf 1531963) (lf 8855337970971087274030) (lf 1531963) (lf 1531963)) (node (lf 8191327264458147414166) (lf 1157555956185153558) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775308983) (lf 137448349712404) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 160532187643941) (lf 7822239225953552613400) (lf 1044932980420444210) (lf 160532187643941)) (node (lf 2105533) (lf 7822320307239519846454) (lf 2105533) (lf 2105533)) (node (lf 14832853149) (lf 1126007667640188996) (lf 14832853149) (lf 14832853149)) (node (lf 69827243729007) (lf 111063963107398) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 11879686309) (lf 6862999530218191224862) (lf 9003056033251550101540) (lf 11879686309)) (node (lf 120410416455883) (lf 9371909871923351961676) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642281) (lf 1044913188003184648) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359007) (lf 801730903155294244) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1188989885655154697) (lf 3490145) (lf 111061680554004) (lf 1188989885655154697)) (node (lf 34638307680295) (lf 9372080988917983051816) (lf 1126010970671366212) (lf 34638307680295)) (node (lf 133055269994707) (lf 135250735890550) (lf 133055269994707) (lf 133055269994707)) (node (lf 9445818464106941382832) (lf 8560181037701221892104) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 84628054252200188107210772) (lf 9371729694952907980816) (lf 7748380190965030502422) (lf 84628054252200188107210772)) (node (lf 8389107771) (lf 9150548926545760272430) (lf 8389107771) (lf 8389107771)) (node (lf 16711885015) (lf 882795697723179044) (lf 16711885015) (lf 16711885015)) (node (lf 136905775456473) (lf 97866870784050) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11745435815) (lf 9372026936926361485336) (lf 1099005862762938472) (lf 11745435815)) (node (lf 125908377247941) (lf 8043744286519220420662) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070935) (lf 141303217733742) (lf 14967070935) (lf 14967070935)) (node (lf 2105473) (lf 1108000966450266194) (lf 2105473) (lf 2105473))) (node (node (lf 1071953480082833550) (lf 6641602578033813061672) (lf 7748515307749944885286) (lf 1071953480082833550)) (node (lf 112713566560397) (lf 9372081013107238862932) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117024664621220008) (lf 1107960283042840584) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3195179) (lf 1071947980309643302) (lf 3195179) (lf 3195179)))) (node (node (node (lf 112160656195725) (lf 3260783) (lf 891810587452260372) (lf 112160656195725)) (node (lf 135802505322675) (lf 7527109346167288709164) (lf 9076843028238220197958) (lf 135802505322675)) (node (lf 134705007206611) (lf 17248632974) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727329169461) (lf 9076842994153359736840) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119859250970779) (lf 7895909108658213191704) (lf 945866982489210902) (lf 119859250970779)) (node (lf 16980091037) (lf 9371765743541136310324) (lf 16980091037) (lf 16980091037)) (node (lf 121510733439131) (lf 1157533967026012198) (lf 121510733439131) (lf 121510733439131)) (node (lf 13946297033705294348346) (lf 1044925282899525668) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 97318121824421) (lf 6715425576528734748700) (lf 8560090981101837107236) (lf 97318121824421)) (node (lf 117661570236615) (lf 7896161328929044070458) (lf 117661570236615) (lf 117661570236615)) (node (lf 1827037) (lf 1157559260625666158) (lf 1827037) (lf 1827037)) (node (lf 3514795) (lf 115458251046932) (lf 3514795) (lf 3514795))) (node (node (lf 11879686313) (lf 7527082322370501181480) (lf 1098989370893828134) (lf 11879686313)) (node (lf 114912858300615) (lf 141296640524296) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980467885) (lf 801725405194502152) (lf 16980467885) (lf 16980467885)) (node (lf 3359031) (lf 1044942875219787844) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1225005489071464456) (lf 3277175) (lf 137452510461972) (lf 1225005489071464456)) (node (lf 8120639543) (lf 9372026947921477763116) (lf 9224471030620763357266) (lf 8120639543)) (node (lf 65426781003799) (lf 13557309460) (lf 65426781003799) (lf 65426781003799)) (node (lf 9150688575524852891828) (lf 134149949194356) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7010483411371519295630) (lf 7822194189957278826520) (lf 1044925283839049764) (lf 7010483411371519295630)) (node (lf 12819226783) (lf 8043744285419708792884) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029609626) (lf 1107983372787269665) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9372081034555501134042) (lf 891810592150044722) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 8560118005452542083208) (lf 7896125283639350624284) (lf 8781541981979301953572) (lf 8560118005452542083208)) (node (lf 110514274869385) (lf 7896161336625625464904) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925349) (lf 945832896689225736) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 1098960781980893206) (lf 3326229) (lf 3326229))) (node (node (lf 1089973376620331187) (lf 9297996775047603634216) (lf 909834888814297138) (lf 1089973376620331187)) (node (lf 8781650092566125297806) (lf 1157559253780561928) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 8781388844198808289288) (lf 1957999) (lf 1957999)) (node (lf 3342661) (lf 135253487370358) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1368207) (lf 3277139) (lf 111060740915220) (lf 1368207)) (node (lf 134702591025317) (lf 8855392010868080934952) (lf 9224443991430813040690) (lf 134702591025317)) (node (lf 14027399313) (lf 13557309580) (lf 14027399313) (lf 14027399313)) (node (lf 1080995317913600174) (lf 9002812823478508863496) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 47830836387863) (lf 3383707) (lf 7305649325995941199894) (lf 47830836387863)) (node (lf 138001394393267) (lf 9371864819434403758126) (lf 138001394393267) (lf 138001394393267)) (node (lf 9076798001593970114710) (lf 1157562553255018518) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1117028513516011702) (lf 801723206439682070) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 125906229502117) (lf 7822257240352062128152) (lf 1044942876025094212) (lf 125906229502117)) (node (lf 1450145) (lf 7822338321638029361206) (lf 1450145) (lf 1450145)) (node (lf 16980353229) (lf 111063963017286) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711701987074490430) (lf 1098987170125742150) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 11611185293) (lf 7896017198347805163550) (lf 9076870031144286797860) (lf 11611185293)) (node (lf 119860593524939) (lf 9372081008709192351820) (lf 119860593524939) (lf 119860593524939)) (node (lf 1621361844068098088) (lf 1125977981296001032) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3195173) (lf 945846091231412260) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13490069641) (lf 3195235) (lf 1098968476816801812) (lf 13490069641)) (node (lf 34638307581975) (lf 7379508371979579588652) (lf 9003056050843736145988) (lf 34638307581975)) (node (lf 48933972369477) (lf 17248141332) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662515) (lf 945866981549686792) (lf 16443662515) (lf 16443662515))) (node (node (lf 972865490711134344) (lf 7822320286348798918672) (lf 7231925400095752077334) (lf 972865490711134344)) (node (lf 4094009373) (lf 9371927869829187059758) (lf 4094009373) (lf 4094009373)) (node (lf 14564368537) (lf 141300801503268) (lf 14564368537) (lf 14564368537)) (node (lf 9445854497302812229816) (lf 115459056828498) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1384489) (lf 6641584557038233780252) (lf 7305658340891777351716) (lf 1384489)) (node (lf 125358554284229) (lf 9371927874227233570870) (lf 125358554284229) (lf 125358554284229)) (node (lf 14967038159) (lf 137452510519418) (lf 14967038159) (lf 14967038159)) (node (lf 1056881) (lf 1108016359613055086) (lf 1056881) (lf 1056881))) (node (node (lf 3288719405) (lf 7895981175048344272936) (lf 9076680881059448520742) (lf 3288719405)) (node (lf 14027432133) (lf 9372026971011221946454) (lf 14027432133) (lf 14027432133)) (node (lf 909419) (lf 6124994647185017716744) (lf 909419) (lf 909419)) (node (lf 3326251) (lf 882803393029505074) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10671497359) (lf 3441009) (lf 1098976173398310932) (lf 10671497359)) (node (lf 135802505322663) (lf 8043681230626878980140) (lf 1108000970611015762) (lf 135802505322663)) (node (lf 9003002018649834406084) (lf 127552879337576) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028083) (lf 9530605588) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10478164998020239958036) (lf 7379409281792660979736) (lf 1126010967584358422) (lf 10478164998020239958036)) (node (lf 4228309039) (lf 9371783757939645825076) (lf 4228309039) (lf 4228309039)) (node (lf 138003676356819) (lf 1157552658723962918) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204713140411) (lf 1125990076192342052) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 128104984289447) (lf 7896017197248293535772) (lf 9224173767756588924964) (lf 128104984289447)) (node (lf 57729259987013) (lf 9371909862027747311674) (lf 57729259987013) (lf 57729259987013)) (node (lf 1826977) (lf 1157562559563251828) (lf 1826977) (lf 1826977)) (node (lf 3211529) (lf 135249460641812) (lf 3211529) (lf 3211529))) (node (node (lf 16174686377) (lf 9371756729744811786280) (lf 8781596026274342125606) (lf 16174686377)) (node (lf 114912858267791) (lf 1157516372826439688) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175112365) (lf 945840593270620168) (lf 16175112365) (lf 16175112365)) (node (lf 3350935) (lf 1126007668512604228) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79724190736521) (lf 3408249) (lf 1126015363751493652) (lf 79724190736521)) (node (lf 8120639529) (lf 6863008546213539004462) (lf 9224480056511715786868) (lf 8120639529)) (node (lf 119311441748167) (lf 141301337702420) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827109511255) (lf 10335911956) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8191210140627843072142) (lf 7379481339386699038744) (lf 1125990077131866148) (lf 8191210140627843072142)) (node (lf 516145) (lf 9371927873127721943092) (lf 516145) (lf 516145)) (node (lf 6241869909) (lf 111063829061700) (lf 6241869909) (lf 6241869909)) (node (lf 9372076526007534436538) (lf 1071954577245192242) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 7181033517) (lf 9371909845535072895004) (lf 945866983428735012) (lf 7181033517)) (node (lf 128107132035269) (lf 8043744296414825070664) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908965) (lf 1107962483274858504) (lf 1908965) (lf 1908965)) (node (lf 3326231) (lf 91269801033766) (lf 3326231) (lf 3326231))) (node (node (lf 1482805) (lf 7822320299542938452008) (lf 9076680887656518287410) (lf 1482805)) (node (lf 7583965263) (lf 17248124948) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574799) (lf 6567788562548890320904) (lf 69826572574799) (lf 69826572574799)) (node (lf 3260743) (lf 1098993767329726546) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1630375) (lf 3424599) (lf 90170288537620) (lf 1630375)) (node (lf 1098981675520925874) (lf 8043744278822639026216) (lf 8781541999571487998020) (lf 1098981675520925874)) (node (lf 1522266157846528083) (lf 115458117214290) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 13577380161132323012656) (lf 909834885995724808) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1252047979033067543) (lf 3539327) (lf 8781388851895389683734) (lf 1252047979033067543)) (node (lf 138001528610971) (lf 9150512897748741242926) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973401625) (lf 17248632986) (lf 5973401625) (lf 5973401625)) (node (lf 66528440393833) (lf 945838394515800086) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 125356406538405) (lf 7896107267041817853976) (lf 1044943975536721990) (lf 125356406538405)) (node (lf 1613893) (lf 7896134305132256542774) (lf 1613893) (lf 1613893)) (node (lf 6376087631) (lf 1157555959406379078) (lf 6376087631) (lf 6376087631)) (node (lf 140204578824383) (lf 127556905959528) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 7449468967) (lf 7822239229252087496734) (lf 7231925408891845099558) (lf 7449468967)) (node (lf 1679437) (lf 9372026966613175435342) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 747672307484491784) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162407) (lf 1107975677817045028) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110512261177481) (lf 3342691) (lf 111061814788116) (lf 110512261177481)) (node (lf 93696104730989123407855638) (lf 9371756731943835041836) (lf 945866985710436422) (lf 93696104730989123407855638)) (node (lf 64327403610181) (lf 141298385403942) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315731) (lf 1126010966644834312) (lf 16846315731) (lf 16846315731))) (node (node (lf 102815008792731) (lf 9372062961325334003728) (lf 909834886935248918) (lf 102815008792731)) (node (lf 12685107373) (lf 9298276001523035996206) (lf 12685107373) (lf 12685107373)) (node (lf 9150562459341049888920) (lf 1157555957124677668) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 69827377979499) (lf 135250266128502) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 57727112241189) (lf 7895963154052764991516) (lf 8781397866791225835556) (lf 57727112241189)) (node (lf 1468220762757857351) (lf 9372080996614564446262) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14966972575) (lf 1098993765584617505) (lf 14966972575) (lf 14966972575)) (node (lf 2105585) (lf 82472901722132) (lf 2105585) (lf 2105585))) (node (node (lf 3288702993) (lf 7527055300772736909352) (lf 8560181054193896308774) (lf 3288702993)) (node (lf 121509793800333) (lf 9372026973210245202010) (lf 121509793800333) (lf 121509793800333)) (node (lf 1925323) (lf 909809597227909128) (lf 1925323) (lf 1925323)) (node (lf 3162419) (lf 1044932979615137842) (lf 3162419) (lf 3162419)))) (node (node (node (lf 113810124972175) (lf 3178869) (lf 945863679390810132) (lf 113810124972175)) (node (lf 9076653869361651925142) (lf 8043699245025388494892) (lf 1126030762283319406) (lf 9076653869361651925142)) (node (lf 1098999269653364932) (lf 141303619895412) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641205973) (lf 91268995711014) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 990895282853224588) (lf 7527028270378879615000) (lf 9003056025554968707094) (lf 990895282853224588)) (node (lf 8523341855) (lf 7822338320538517733428) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356763) (lf 1157562554328760358) (lf 138003676356763) (lf 138003676356763)) (node (lf 139105067032763) (lf 111061815623718) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 128104984289445) (lf 7379517370382741323804) (lf 8560172045895129923620) (lf 128104984289445)) (node (lf 57729796874309) (lf 9298239979323086733370) (lf 57729796874309) (lf 57729796874309)) (node (lf 1810593) (lf 675616919046504456) (lf 1810593) (lf 1810593)) (node (lf 3408145) (lf 747680011045355542) (lf 3408145) (lf 3408145))) (node (node (lf 1378133375436881971) (lf 7822239234749645635624) (lf 9003056034351061729318) (lf 1378133375436881971)) (node (lf 131406606491851) (lf 1157532865501102088) (lf 131406606491851) (lf 131406606491851)) (node (lf 16980418765) (lf 1107970179856252936) (lf 16980418765) (lf 16980418765)) (node (lf 3473729) (lf 1071965572495687750) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7674638256168252850316) (lf 3506553) (lf 1126035154961088532) (lf 7674638256168252850316)) (node (lf 12416639129) (lf 7896026214343152943150) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631495) (lf 141303619682324) (lf 122609976631495) (lf 122609976631495)) (node (lf 1684415537923154006) (lf 107761535320084) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 270353) (lf 7379508360984463310872) (lf 945847191548346406) (lf 270353)) (node (lf 1564861) (lf 7379535399074901999670) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 1157540566109143108) (lf 8389369941) (lf 8389369941)) (node (lf 14020102025499227422780) (lf 891820487754694724) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 483375) (lf 6641584558137745408030) (lf 1107996570014367780) (lf 483375)) (node (lf 128107132035209) (lf 9371909869724328706120) (lf 128107132035209) (lf 128107132035209)) (node (lf 2007269) (lf 84671925911560) (lf 2007269) (lf 2007269)) (node (lf 3473689) (lf 13557252238) (lf 3473689) (lf 3473689))) (node (node (lf 64324987412501) (lf 9150485872852442087464) (lf 8781541989675883348018) (lf 64324987412501)) (node (lf 5436448785) (lf 10335912065) (lf 5436448785) (lf 5436448785)) (node (lf 69826438094895) (lf 7748380183268449107976) (lf 69826438094895) (lf 69826438094895)) (node (lf 3408201) (lf 1099005861957632104) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 40133852274697) (lf 3375457) (lf 747687700647411732) (lf 40133852274697)) (node (lf 1499191) (lf 9371927866530652176424) (lf 1044946177378549828) (lf 1499191)) (node (lf 120410953392339) (lf 141303217225838) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194321) (lf 9076680864566774104072) (lf 16175194321) (lf 16175194321))) (node (node (lf 118209782210711) (lf 7379454313390888255504) (lf 6567788570245471715350) (lf 118209782210711)) (node (lf 1126004373065261210) (lf 9150539919346505515054) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901705) (lf 141303754211446) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445950812216) (lf 1107967981101432854) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 161631296618535) (lf 7822338305145354944536) (lf 130855440957550) (lf 161631296618535)) (node (lf 178126521434181) (lf 7896161326730020814902) (lf 178126521434181) (lf 178126521434181)) (node (lf 8523604055) (lf 1157562556476244038) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099734106302) (lf 137452510609530) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 131403384938639) (lf 9371900839435329765406) (lf 8560090982201348735014) (lf 131403384938639)) (node (lf 14027432139) (lf 9371909876321398472788) (lf 14027432139) (lf 14027432139)) (node (lf 1117024664621449416) (lf 945830694041583624) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3309863) (lf 891803995214495782) (lf 3309863) (lf 3309863)))) (node (node (node (lf 112710479126669) (lf 3309929) (lf 1098969576328445972) (lf 112710479126669)) (node (lf 135802102669491) (lf 7896026213243641315372) (lf 1126010970805583942) (lf 135802102669491)) (node (lf 102762089264516544363790356) (lf 141300532887622) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 9076743914961557405704) (lf 2007157) (lf 2007157))) (node (node (lf 102265185861787) (lf 6641530511643681980440) (lf 9002893895968383074326) (lf 102265185861787)) (node (lf 12685058205) (lf 7379517383576880857140) (lf 12685058205) (lf 12685058205)) (node (lf 12765696389844770185298) (lf 1157562554194542628) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 68727731871803) (lf 882795696313892900) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 57727112224777) (lf 7527046286976412385308) (lf 7231925407792333471780) (lf 57727112224777)) (node (lf 118211393167559) (lf 9298059835337991585850) (lf 118211393167559) (lf 118211393167559)) (node (lf 761889) (lf 1157559260223012968) (lf 761889) (lf 761889)) (node (lf 3350935) (lf 97866064740372) (lf 3350935) (lf 3350935))) (node (node (lf 7583703057) (lf 9150368779262130241576) (lf 9224263840848648126502) (lf 7583703057)) (node (lf 1695823) (lf 9372081028500401651824) (lf 1695823) (lf 1695823)) (node (lf 16980517099) (lf 9002686722688942260232) (lf 16980517099) (lf 16980517099)) (node (lf 3309875) (lf 1125997772907954226) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13892968591) (lf 3342709) (lf 1098987168514752532) (lf 13892968591)) (node (lf 1515577) (lf 9371900847131911159852) (lf 9003056058540317540434) (lf 1515577)) (node (lf 48934106488855) (lf 141298384551956) (lf 48934106488855) (lf 48934106488855)) (node (lf 134705544077493) (lf 13557153932) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 87421577519247) (lf 6641602569237720039448) (lf 882795697253416996) (lf 87421577519247)) (node (lf 17114325179) (lf 7896161325630509187124) (lf 17114325179) (lf 17114325179)) (node (lf 138003407790235) (lf 1157540564901183538) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204578791611) (lf 1098969577939697702) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 128105521160329) (lf 7379535384781250838556) (lf 9224254832549881741348) (lf 128105521160329)) (node (lf 99135754527527676485861384) (lf 9371864833728054919240) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105553) (lf 801717708613107720) (lf 2105553) (lf 2105553)) (node (lf 3522833) (lf 111060741898262) (lf 3522833) (lf 3522833))) (node (node (lf 102816619602099) (lf 7896044225443127574568) (lf 9224443984833743274022) (lf 102816619602099)) (node (lf 122609439662223) (lf 945830694041690120) (lf 122609439662223) (lf 122609439662223)) (node (lf 1080992568731861164) (lf 7305649318299359805448) (lf 1080992568731861164) (lf 1080992568731861164)) (node (lf 3178821) (lf 115462278070354) (lf 3178821) (lf 3178821)))) (node (node (node (lf 46731190542357) (lf 3244411) (lf 111061010399254) (lf 46731190542357)) (node (lf 16711622837) (lf 9371765740242601426990) (lf 16711622837) (lf 16711622837)) (node (lf 118211661586583) (lf 1157533965952270358) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204444672243) (lf 127552744914964) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1319057) (lf 7896017195049270280216) (lf 1107976778133979174) (lf 1319057)) (node (lf 2105535) (lf 8043618185729653817398) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 1157559257807093828) (lf 8389369885) (lf 8389369885)) (node (lf 16980598973) (lf 1071964472849842244) (lf 16980598973) (lf 16980598973))) (node (node (lf 1417261) (lf 9371720695450234617886) (lf 9002956954059747770404) (lf 1417261)) (node (lf 8560226109437932765320) (lf 9372081006510169096264) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547813) (lf 882783601417551880) (lf 16443547813) (lf 16443547813)) (node (lf 3391773) (lf 134150754517108) (lf 3391773) (lf 3391773))) (node (node (lf 93089501971846011145191444) (lf 7822338313941447966760) (lf 1071967773934862386) (lf 93089501971846011145191444)) (node (lf 14027448525) (lf 91268861403174) (lf 14027448525) (lf 14027448525)) (node (lf 13503584176538449985582) (lf 9076545756577952743432) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3539273) (lf 1108016359747272814) (lf 3539273) (lf 3539273)))))) (node (node (node (node (node (lf 1368201) (lf 3162451) (lf 738672804676943892) (lf 1368201)) (node (lf 103915996995749) (lf 9150512894450206359592) (lf 9076743938051301589042) (lf 103915996995749)) (node (lf 16174948557) (lf 141300398653508) (lf 16174948557) (lf 16174948557)) (node (lf 140203773485231) (lf 7748434226463977652232) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1243039680132513813) (lf 3473789) (lf 6125057705276382412822) (lf 1243039680132513813)) (node (lf 8254873651) (lf 9150485876150976970798) (lf 8254873651) (lf 8254873651)) (node (lf 9076798002144061571222) (lf 1157559254720086038) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310192311) (lf 84672462815254) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 160532187676709) (lf 7896026202248525037592) (lf 891820488694218820) (lf 160532187676709)) (node (lf 1515697) (lf 7896107283534492270646) (lf 1515697) (lf 1515697)) (node (lf 14832804045) (lf 1157562556342026308) (lf 14832804045) (lf 14832804045)) (node (lf 69827243728991) (lf 945864782794866758) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 11879686285) (lf 7379508364282998194206) (lf 9076843009546522525732) (lf 11879686285)) (node (lf 129207314784459) (lf 9371927886321861476428) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129453998121) (lf 1071934785767456776) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473695) (lf 882795696448110628) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1188989886728896521) (lf 3514795) (lf 945846087204503572) (lf 1188989886728896521)) (node (lf 30239992635415) (lf 7895990184446622285868) (lf 8560235113882099269700) (lf 30239992635415)) (node (lf 133055538430163) (lf 141303754096758) (lf 133055538430163) (lf 133055538430163)) (node (lf 16577896691) (lf 9002902895471056437256) (lf 16577896691) (lf 16577896691))) (node (node (lf 84628054252200188107210760) (lf 7822230214356251344912) (lf 8560036930209727168534) (lf 84628054252200188107210760)) (node (lf 4094074925) (lf 9371909855430677545006) (lf 4094074925) (lf 4094074925)) (node (lf 14564384921) (lf 1157532867380150308) (lf 14564384921) (lf 14564384921)) (node (lf 136905775456441) (lf 107762475434052) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282306727) (lf 9372080980121890029592) (lf 1126030759062093934) (lf 12282306727)) (node (lf 1026937276964864197) (lf 9150548930943806783542) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 14967070927) (lf 141303620386932) (lf 14967070927) (lf 14967070927)) (node (lf 1056895) (lf 1126015364959780946) (lf 1056895) (lf 1056895))) (node (node (lf 1071961176731410574) (lf 6715389554328785485864) (lf 8560172046994641551398) (lf 1071961176731410574)) (node (lf 14832738507) (lf 9298140915524447191126) (lf 14832738507) (lf 14832738507)) (node (lf 9150666052578913616040) (lf 1125974681820758024) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3244331) (lf 1098969578073915430) (lf 3244331) (lf 3244331)))) (node (node (node (lf 112161729937549) (lf 3285391) (lf 111062620192788) (lf 112161729937549)) (node (lf 100617327796375) (lf 9371783753541599313964) (lf 9224416980828165046342) (lf 100617327796375)) (node (lf 134704470319301) (lf 115459526606930) (lf 134704470319301) (lf 134704470319301)) (node (lf 1675407239156768852) (lf 9003083039456151584776) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1286173) (lf 9371648634557661675544) (lf 1044946174291542038) (lf 1286173)) (node (lf 4228341815) (lf 7379535397975390371892) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139083) (lf 111061815795750) (lf 138003542139083) (lf 138003542139083)) (node (lf 13946306040904549089338) (lf 1071946880663797796) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 101716168335525) (lf 7379508363183486566428) (lf 8781451909986754379812) (lf 101716168335525)) (node (lf 1646665) (lf 9371900854828492554298) (lf 1646665) (lf 1646665)) (node (lf 1827033) (lf 1157560360137310318) (lf 1827033) (lf 1827033)) (node (lf 3547567) (lf 127552879132692) (lf 3547567) (lf 3547567))) (node (node (lf 11879686289) (lf 7822230227550390878248) (lf 1107996570148585510) (lf 11879686289)) (node (lf 131405666967755) (lf 141296774742024) (lf 131405666967755) (lf 131405666967755)) (node (lf 15772262573) (lf 882790198487318536) (lf 15772262573) (lf 15772262573)) (node (lf 3424567) (lf 1071964472984059972) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1225023082331373585) (lf 3309943) (lf 1044950569250865172) (lf 1225023082331373585)) (node (lf 3825639465) (lf 9372080991117006307372) (lf 9224444021117626990696) (lf 3825639465)) (node (lf 52232641372183) (lf 17248632852) (lf 52232641372183) (lf 52232641372183)) (node (lf 9298262528114529304756) (lf 135249460822134) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8191075032088930599054) (lf 7895981166252251250712) (lf 1071946881603321892) (lf 8191075032088930599054)) (node (lf 17114325167) (lf 9150548929844295155764) (lf 17114325167) (lf 17114325167)) (node (lf 9224362949183415074970) (lf 1157560356110778418) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9372081034555501134010) (lf 111062620930098) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 8560118009301034123400) (lf 9371864809538799108124) (lf 9002902910864219226148) (lf 8560118009301034123400)) (node (lf 128107668906183) (lf 8855392028460266979400) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990885) (lf 1044912088491556872) (lf 1990885) (lf 1990885)) (node (lf 3211543) (lf 1107967981235650582) (lf 3211543) (lf 3211543))) (node (node (lf 133053122248883) (lf 9371783751342576058408) (lf 7748515314347014651954) (lf 133053122248883)) (node (lf 8781650092566125265038) (lf 1157560353292206088) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574827) (lf 9002749773083725561864) (lf 69826572574827) (lf 69826572574827)) (node (lf 3162439) (lf 137452510625914) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1630351) (lf 3293523) (lf 945838390622994452) (lf 1630351)) (node (lf 134702859460773) (lf 9150539916047970631720) (lf 909835989533900868) (lf 134702859460773)) (node (lf 16174948497) (lf 17248632972) (lf 16174948497) (lf 16174948497)) (node (lf 1144046262788145326) (lf 9076599799773481287688) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 47832447000599) (lf 3408255) (lf 909817294748942358) (lf 47832447000599)) (node (lf 138001394393243) (lf 7822347324439237607470) (lf 138001394393243) (lf 138001394393243)) (node (lf 1777753) (lf 13557252129) (lf 1777753) (lf 1777753)) (node (lf 1144050661371592886) (lf 882787999732498454) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 98967590600869) (lf 7896044216647034552344) (lf 1071964473789366340) (lf 98967590600869)) (node (lf 2105521) (lf 7896125297933001785398) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 141300801781830) (lf 14832738461) (lf 14832738461)) (node (lf 140204578889967) (lf 1107994369380499526) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 12684992653) (lf 9150395795362336374814) (lf 9224443983734231646244) (lf 12684992653)) (node (lf 128656686547147) (lf 9150548944137946316878) (lf 128656686547147) (lf 128656686547147)) (node (lf 1621357445551554600) (lf 675614712372822024) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3260709) (lf 1044925283033743396) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11342651529) (lf 3228003) (lf 1125990074983677972) (lf 11342651529)) (node (lf 65425170161703) (lf 7527082324569524437036) (lf 9224416979728653418564) (lf 65425170161703)) (node (lf 64327135158341) (lf 141297311662102) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846348531) (lf 1044946173352017928) (lf 16846348531) (lf 16846348531))) (node (node (lf 972878685320454294) (lf 7896107262643771342864) (lf 7305712376390724501526) (lf 972878685320454294)) (node (lf 8389107757) (lf 9150666020136072118318) (lf 8389107757) (lf 8389107757)) (node (lf 16711885001) (lf 945846087204503585) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302006923448) (lf 127553684734056) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 26940786663461) (lf 7379454319987958022172) (lf 909818395200110628) (lf 26940786663461)) (node (lf 125358554316997) (lf 9372026953419035902006) (lf 125358554316997) (lf 125358554316997)) (node (lf 17114587351) (lf 141304023040122) (lf 17114587351) (lf 17114587351)) (node (lf 2105599) (lf 1126030758122569838) (lf 2105599) (lf 2105599))) (node (node (lf 3288719377) (lf 9371720700947792756776) (lf 9224254833649393369126) (lf 3288719377)) (node (lf 114912724033677) (lf 9372062999808240975958) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007723) (lf 6567716504954852261896) (lf 1007723) (lf 1007723)) (node (lf 3391789) (lf 891810592284262450) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11745239183) (lf 3457393) (lf 1125997771565187092) (lf 11745239183)) (node (lf 135802505322647) (lf 9371846803936382615596) (lf 1126015369120530514) (lf 135802505322647)) (node (lf 990910679573217476) (lf 141302814589032) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905641320629) (lf 82472902688790) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 103914386186381) (lf 6346436649659320827928) (lf 8560235088593331830806) (lf 103914386186381)) (node (lf 4228309023) (lf 7822320306140008218676) (lf 4228309023) (lf 4228309023)) (node (lf 122610245066907) (lf 1157555957258895398) (lf 122610245066907) (lf 122610245066907)) (node (lf 139105067229403) (lf 801732002532704294) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 128105521160359) (lf 8043591149838238384156) (lf 7305793448880598712356) (lf 128105521160359)) (node (lf 40136939708425) (lf 8855419042361449857082) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810649) (lf 1157562559697469558) (lf 1810649) (lf 1810649)) (node (lf 3260681) (lf 137448483930132) (lf 3260681) (lf 3260681))) (node (node (lf 16174686353) (lf 6863008542915004121128) (lf 9002956955159259398182) (lf 16174686353)) (node (lf 122609439695047) (lf 1157522969896304648) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980517069) (lf 1044919785072951304) (lf 16980517069) (lf 16980517069)) (node (lf 3375425) (lf 111063963123782) (lf 3375425) (lf 3375425)))) (node (node (node (lf 97316511015053) (lf 3424633) (lf 1099005860212703252) (lf 97316511015053)) (node (lf 8120639513) (lf 7379517380278345973806) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415315) (lf 141302814277652) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827109511223) (lf 90169349013524) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 270367) (lf 9371729699350954491928) (lf 882796796765044774) (lf 270367)) (node (lf 499761) (lf 9372026952319524274228) (lf 499761) (lf 499761)) (node (lf 6241869901) (lf 141300801765444) (lf 6241869901) (lf 6241869901)) (node (lf 2072701) (lf 1098976175009464370) (lf 2072701) (lf 2072701))) (node (node (lf 483373) (lf 9371927859933582409756) (lf 1044946175231066148) (lf 483373)) (node (lf 114912455598217) (lf 8855401035659521736776) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443580645) (lf 1125976881784373256) (lf 16443580645) (lf 16443580645)) (node (lf 3375385) (lf 97866870800434) (lf 3375385) (lf 3375385))) (node (node (lf 33538661834789) (lf 7896107275837910876200) (lf 9224254840246463135794) (lf 33538661834789)) (node (lf 5436465169) (lf 88520753512470) (lf 5436465169) (lf 5436465169)) (node (lf 69826572574767) (lf 7231871349203642138632) (lf 69826572574767) (lf 69826572574767)) (node (lf 3293511) (lf 1108000966584483922) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 891803995751956616) (lf 3359067) (lf 107762474844180) (lf 891803995751956616)) (node (lf 1098979476296319140) (lf 8855401018067335692328) (lf 9002902928456405270596) (lf 1098979476296319140)) (node (lf 185823237144659) (lf 141301338177618) (lf 185823237144659) (lf 185823237144659)) (node (lf 111225898279995991730552880) (lf 7748515291257270468616) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1252047979033116695) (lf 7822104113566684741648) (lf 9002749780780306956310) (lf 1252047979033116695)) (node (lf 138001260109979) (lf 9298086850338686091310) (lf 138001260109979) (lf 138001260109979)) (node (lf 5973385289) (lf 141301338292306) (lf 5973385289) (lf 5973385289)) (node (lf 66528440295513) (lf 1044917586318131222) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 125356406571173) (lf 8043681219631762702360) (lf 1071965573300994118) (lf 125356406571173)) (node (lf 46734412161093) (lf 8855364996966898057270) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604059) (lf 1157559257941311558) (lf 8523604059) (lf 8523604059)) (node (lf 140204310388927) (lf 130855440842862) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7449600047) (lf 9371765731446508404766) (lf 7305712385186817523750) (lf 7449600047)) (node (lf 182525104881741) (lf 9372062995410194464846) (lf 182525104881741) (lf 182525104881741)) (node (lf 136905372803273) (lf 801715503818244104) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211559) (lf 1125990076326559780) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110512261243017) (lf 3178857) (lf 945847186716147732) (lf 110512261243017)) (node (lf 93696104730989123407757334) (lf 7379517379178834346028) (lf 1071967775277039686) (lf 93696104730989123407757334)) (node (lf 48933972254741) (lf 97867340562482) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315699) (lf 8560235080896750436360) (lf 16846315699) (lf 16846315699))) (node (node (lf 120407194837147) (lf 9372080975723843518480) (lf 7748515298953851863062) (lf 120407194837147)) (node (lf 12685107357) (lf 9372062977818008420398) (lf 12685107357) (lf 12685107357)) (node (lf 1794139) (lf 1157559255659610148) (lf 1794139) (lf 1794139)) (node (lf 69827377979483) (lf 137449289384058) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 57727649128487) (lf 8043537106642709839900) (lf 9002758795676143108132) (lf 57727649128487)) (node (lf 179225630408775) (lf 7896107285733515526202) (lf 179225630408775) (lf 179225630408775)) (node (lf 17114587295) (lf 1157559258746617938) (lf 17114587295) (lf 17114587295)) (node (lf 3219847) (lf 10335928340) (lf 3219847) (lf 3219847))) (node (node (lf 7583703085) (lf 7600842277067709333544) (lf 8781541983078813581350) (lf 7583703085)) (node (lf 13758931085) (lf 9298276025712291807322) (lf 13758931085) (lf 13758931085)) (node (lf 16846282987) (lf 7748308125674411048968) (lf 16846282987) (lf 16846282987)) (node (lf 3195187) (lf 1071954577379409970) (lf 3195187) (lf 3195187)))) (node (node (node (lf 113811198713999) (lf 3195253) (lf 1098986069003108372) (lf 113811198713999)) (node (lf 9076626847213796245654) (lf 9371864818334892130348) (lf 1108019662308687988) (lf 9076626847213796245654)) (node (lf 1098999269854716100) (lf 141303754113142) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136905641205941) (lf 97866065477682) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1302559) (lf 7822176175558769311768) (lf 9224443976037650251798) (lf 1302559)) (node (lf 12819325111) (lf 7896125296833490157620) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855819) (lf 1157532868319674418) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578857179) (lf 945847190608822310) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 101716168319113) (lf 7527091322972686172188) (lf 8781532974780047196196) (lf 101716168319113)) (node (lf 57730333745221) (lf 9372026955618059157562) (lf 57730333745221) (lf 57730333745221)) (node (lf 1777873) (lf 84671791693832) (lf 1777873) (lf 1777873)) (node (lf 3440913) (lf 801723206573899798) (lf 3440913) (lf 3440913))) (node (node (lf 168228903354419) (lf 7896026211044618059816) (lf 9076843010646034153510) (lf 168228903354419)) (node (lf 122609439694991) (lf 891801246032773128) (lf 122609439694991) (lf 122609439694991)) (node (lf 15369609389) (lf 6125057697579801018376) (lf 15369609389) (lf 15369609389)) (node (lf 3506497) (lf 1098987170259959878) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7674638256168252850312) (lf 3539321) (lf 738675011350724630) (lf 7674638256168252850312)) (node (lf 16711622839) (lf 8855256906177794457646) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068499) (lf 1157516373765963798) (lf 135804653068499) (lf 135804653068499)) (node (lf 1684415537923153974) (lf 108861046964244) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1319071) (lf 7527082313574408159256) (lf 1044926383350677542) (lf 1319071)) (node (lf 1564857) (lf 7527109351664846848054) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 1157552660737228868) (lf 6241820701) (lf 6241820701)) (node (lf 14020102025498824769596) (lf 111063828889668) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 876591) (lf 6715371534432717832222) (lf 1126010968523882532) (lf 876591)) (node (lf 128107668906121) (lf 9372026963314640552008) (lf 128107668906121) (lf 128107668906121)) (node (lf 1876165) (lf 738668413341433864) (lf 1876165) (lf 1876165)) (node (lf 3490073) (lf 115459056844882) (lf 3490073) (lf 3490073))) (node (node (lf 64325255864357) (lf 9298059825442386935848) (lf 9076689894855773044786) (lf 64325255864357)) (node (lf 7583965257) (lf 17248239756) (lf 7583965257) (lf 7583965257)) (node (lf 13503584177088541573198) (lf 8560036922513145774088) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3424585) (lf 1108013061212389480) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 40134926016521) (lf 3408225) (lf 801730896981164052) (lf 40134926016521)) (node (lf 31339772796967) (lf 9150666016837537234984) (lf 1071967775142821956) (lf 31339772796967)) (node (lf 133605092925651) (lf 134149814779937) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175194289) (lf 9224254817156718952456) (lf 16175194289) (lf 16175194289))) (node (node (lf 963870386419859607) (lf 7822176171160722800656) (lf 7231871356900223533078) (lf 963870386419859607)) (node (lf 1548349) (lf 9298113871936450363438) (lf 1548349) (lf 1548349)) (node (lf 8120901657) (lf 1157516374705487908) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955258445145505848) (lf 1125982379610947606) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 161631833489447) (lf 9371864807339775852568) (lf 134153975840884) (lf 161631833489447)) (node (lf 178126521466949) (lf 8855392018564662329398) (lf 178126521466949) (lf 178126521466949)) (node (lf 8523604047) (lf 141301338685522) (lf 8523604047) (lf 8523604047)) (node (lf 9445881521099733975230) (lf 1044950571666964562) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 131404458745999) (lf 9372026940224896368670) (lf 9076599816266155704358) (lf 131404458745999)) (node (lf 114912724082829) (lf 9150666041026793046100) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117024664621449384) (lf 1044909887320129544) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3326247) (lf 111061815640102) (lf 3326247) (lf 3326247)))) (node (node (node (lf 112711552868493) (lf 3342697) (lf 1107976775717404692) (lf 112711552868493)) (node (lf 135802102669479) (lf 8043600165833586163756) (lf 8560235114981610897478) (lf 135802102669479)) (node (lf 119311307530437) (lf 13557153825) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727597867093) (lf 9224317867551502254088) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 119857371906203) (lf 7379400274593406222360) (lf 9076680872263355498518) (lf 119857371906203)) (node (lf 16980091061) (lf 7527091336166825705524) (lf 16980091061) (lf 16980091061)) (node (lf 1558312547588472923) (lf 1157522971909570598) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 69827243630651) (lf 891802895568650276) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 57727649128457) (lf 7822194192156302082076) (lf 7305712384087305895972) (lf 57727649128457)) (node (lf 13893181639) (lf 9371846811632964010042) (lf 13893181639) (lf 13893181639)) (node (lf 729169) (lf 1157560359734657128) (lf 729169) (lf 729169)) (node (lf 3416479) (lf 107761669537812) (lf 3416479) (lf 3416479))) (node (node (lf 11879702701) (lf 9371729708147047514152) (lf 945866983562952742) (lf 11879702701)) (node (lf 61028331806791) (lf 9372081032898448162936) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175161549) (lf 9224047651573859532808) (lf 16175161549) (lf 16175161549)) (node (lf 3326259) (lf 891820487888912452) (lf 3326259) (lf 3326259)))) (node (node (node (lf 113811198828687) (lf 3162487) (lf 1126008766681628692) (lf 113811198828687)) (node (lf 3825655861) (lf 8043744281021662281772) (lf 9076843034835289964626) (lf 3825655861)) (node (lf 52232641470535) (lf 107756703195156) (lf 52232641470535) (lf 52232641470535)) (node (lf 9298276040563618513108) (lf 115458251522130) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 105014032031895) (lf 6715389545532692463640) (lf 891802896508174372) (lf 105014032031895)) (node (lf 12819292335) (lf 8855392017465150701620) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029675210) (lf 1157552659529269298) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204578660539) (lf 1107976777194455078) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 6789194545579406164104) (lf 7822257242551085383708) (lf 909835987386417188) (lf 6789194545579406164104)) (node (lf 114912455614661) (lf 8855365006862502707272) (lf 114912455614661) (lf 114912455614661)) (node (lf 1712289) (lf 882782501905924104) (lf 1712289) (lf 1712289)) (node (lf 3178773) (lf 945838394650017814) (lf 3178773) (lf 3178773))) (node (node (lf 133602945179827) (lf 8043618178033072422952) (lf 9224471006431507546150) (lf 133602945179827)) (node (lf 131405532684431) (lf 1157540562082611208) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135039063197843628) (lf 909817293809418248) (lf 1135039063197843628) (lf 1135039063197843628)) (node (lf 3195205) (lf 127556905975912) (lf 3195205) (lf 3195205)))) (node (node (node (lf 46732801155093) (lf 3277179) (lf 945840594210144278) (lf 46732801155093)) (node (lf 12416524441) (lf 9371783754641110941742) (lf 12416524441) (lf 12416524441)) (node (lf 135804116164759) (lf 1157540563022135318) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775538391) (lf 130851279847444) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1351717) (lf 9150395792063801491480) (lf 1125991176643493926) (lf 1351717)) (node (lf 1548473) (lf 9150422830154240180278) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 1107993268392067105) (lf 14832853205) (lf 14832853205)) (node (lf 16980549821) (lf 1098986070614114372) (lf 16980549821) (lf 16980549821))) (node (node (lf 4094009381) (lf 7379481342685233922078) (lf 9076743930354720194596) (lf 4094009381)) (node (lf 8560262138234951729288) (lf 9371873843126332932172) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15369543845) (lf 891790800672309256) (lf 15369543845) (lf 15369543845)) (node (lf 3440925) (lf 135250266144886) (lf 3440925) (lf 3440925))) (node (node (lf 93091568025198314593337364) (lf 7896125290236420390952) (lf 1098989371699134514) (lf 93091568025198314593337364)) (node (lf 14027448521) (lf 141298385387558) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735787) (lf 9224119709167897591816) (lf 140203907735787) (lf 140203907735787)) (node (lf 3391821) (lf 1126030758256787566) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 1630345) (lf 3195219) (lf 747680004065902612) (lf 1630345)) (node (lf 134702859460787) (lf 7896161319033439420456) (lf 9224317890641246437426) (lf 134702859460787)) (node (lf 14027432081) (lf 108862456823878) (lf 14027432081) (lf 14027432081)) (node (lf 1144046262788374734) (lf 8560090965708674318344) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1237015) (lf 3506557) (lf 6567779563046216957974) (lf 1237015)) (node (lf 11585104751533025091634) (lf 9298059828740921819182) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9076770979996205891734) (lf 1107974029086474262) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144050661371822294) (lf 738672811656380438) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 99517413531813) (lf 8043600154838469885976) (lf 111063829004356) (lf 99517413531813)) (node (lf 1515681) (lf 8043681236124437119030) (lf 1515681) (lf 1515681)) (node (lf 16980353237) (lf 111063962533921) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711704186634747998) (lf 1044943974597197894) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 103915460010125) (lf 7600869293167915466782) (lf 9224416962136467374116) (lf 103915460010125)) (node (lf 129207314800843) (lf 9372026965513663807564) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500509225) (lf 1098956383531728904) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522847) (lf 891802895702868004) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1188989886728962057) (lf 3539297) (lf 1044925280483049492) (lf 1188989886728962057)) (node (lf 65424633258023) (lf 9371729710346070769708) (lf 8781596042767016542276) (lf 65424633258023)) (node (lf 133055538446547) (lf 141304022532218) (lf 133055538446547) (lf 133055538446547)) (node (lf 16846332147) (lf 9076689871766028861448) (lf 16846332147) (lf 16846332147))) (node (node (lf 84628054252200188107194376) (lf 9371756716550672252944) (lf 9076545764274534137878) (lf 84628054252200188107194376)) (node (lf 4094074909) (lf 8855419035764380090414) (lf 4094074909) (lf 4094074909)) (node (lf 14564368585) (lf 1157533966891794468) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302812360920) (lf 108861987061830) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12282355879) (lf 9371657643955939688476) (lf 6567788577942053109796) (lf 12282355879)) (node (lf 116561924391109) (lf 9371909859828724056118) (lf 116561924391109) (lf 116561924391109)) (node (lf 17114587355) (lf 141303754604662) (lf 17114587355) (lf 17114587355)) (node (lf 1056893) (lf 1108013061078171752) (lf 1056893) (lf 1056893))) (node (node (lf 8781505959783715618958) (lf 7527046293573482151976) (lf 8781532975879558823974) (lf 8781505959783715618958)) (node (lf 121509793849485) (lf 9371927891819419615318) (lf 121509793849485) (lf 121509793849485)) (node (lf 1925227) (lf 693636815114125320) (lf 1925227) (lf 1925227)) (node (lf 3260715) (lf 1107976777328672806) (lf 3260715) (lf 3260715)))) (node (node (node (lf 112161730035853) (lf 3342703) (lf 945853783786012692) (lf 112161730035853)) (node (lf 135801968418983) (lf 7822320301741961707564) (lf 1071972173591986258) (lf 135801968418983)) (node (lf 134704738771141) (lf 127552879132705) (lf 134704738771141) (lf 134704738771141)) (node (lf 1675405039931916340) (lf 9076870015751124008968) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10478164998020239958036) (lf 6198817661073102192664) (lf 1071967772055814166) (lf 10478164998020239958036)) (node (lf 4228341791) (lf 7600896326860307644468) (lf 4228341791) (lf 4228341791)) (node (lf 121510733373595) (lf 141300801519654) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204713140467) (lf 1098968478428069924) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 92919941079177) (lf 7527082315773431414812) (lf 9002812838871671652388) (lf 92919941079177)) (node (lf 44535120453701) (lf 8043744288718243676218) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827025) (lf 1157562559160598638) (lf 1827025) (lf 1827025)) (node (lf 3383707) (lf 130851414065172) (lf 3383707) (lf 3383707))) (node (node (lf 16174686381) (lf 7896017203845363302440) (lf 1126010968658100262) (lf 16174686381)) (node (lf 114912858300559) (lf 141296371138568) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980517093) (lf 891797397742075912) (lf 16980517093) (lf 16980517093)) (node (lf 3522871) (lf 1098986070748332100) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10035389090458612408328) (lf 3342711) (lf 1071972167417741332) (lf 10035389090458612408328)) (node (lf 3825639449) (lf 7822230230848925761582) (lf 9224480049914646020200) (lf 3825639449)) (node (lf 65426780905495) (lf 115454224113684) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040562678857908) (lf 137448484077690) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8191210140627843104918) (lf 8043555118842196099096) (lf 1098968479367594020) (lf 8191210140627843104918)) (node (lf 17114325151) (lf 9298122882434240004148) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956382669815962) (lf 1157562555134066738) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9372081034554964132026) (lf 945853787678588978) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8560118009301034107016) (lf 7896161312436369653788) (lf 9076689887159191650340) (lf 8560118009301034107016)) (node (lf 119310502125705) (lf 9150539933640156676168) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990891) (lf 1071933686255829000) (lf 1990891) (lf 1990891)) (node (lf 3277079) (lf 1125982379745165334) (lf 3277079) (lf 3277079))) (node (node (lf 133053390684339) (lf 7527172394363048755240) (lf 8781532982476628590642) (lf 133053390684339)) (node (lf 5436465229) (lf 10805690508) (lf 5436465229) (lf 5436465229)) (node (lf 62129856929871) (lf 9076536749378697986056) (lf 62129856929871) (lf 62129856929871)) (node (lf 3211591) (lf 1044950571801182290) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1368215) (lf 3342675) (lf 1098960780235292692) (lf 1368215)) (node (lf 846777897163571364) (lf 9298113868637915480104) (lf 7748524331441874059332) (lf 846777897163571364)) (node (lf 1728595) (lf 115458116829217) (lf 1728595) (lf 1728595)) (node (lf 1144045712696787118) (lf 9224173752363426136072) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 47832447049751) (lf 3441023) (lf 7748371183765775745046) (lf 47832447049751)) (node (lf 105015911276699) (lf 8043708253324154880046) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973401685) (lf 13557309594) (lf 5973401685) (lf 5973401685)) (node (lf 1144050111280234678) (lf 891795198987255830) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1026919682631073957) (lf 9371783742546483036184) (lf 111063963222086) (lf 1026919682631073957)) (node (lf 2105505) (lf 8043699250522946633782) (lf 2105505) (lf 2105505)) (node (lf 16980353181) (lf 1157540566243360838) (lf 16980353181) (lf 16980353181)) (node (lf 140204578889951) (lf 1126008767890014278) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 846773498580074636) (lf 9371756724247253647390) (lf 9224471005331995918372) (lf 846773498580074636)) (node (lf 128657491853515) (lf 9371909873022863589454) (lf 128657491853515) (lf 128657491853515)) (node (lf 1621361843598065704) (lf 84671522308104) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3309861) (lf 1071946880798015524) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13490135177) (lf 3260771) (lf 882796790993436692) (lf 13490135177)) (node (lf 65425170161687) (lf 7822230229749414133804) (lf 9076870048736472842308) (lf 65425170161687)) (node (lf 46734814781461) (lf 90170759168036) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 1098989368880562184) (lf 16577880275) (lf 16577880275))) (node (node (lf 7969822190145161576584) (lf 9371864802941729341456) (lf 909824991330451478) (lf 7969822190145161576584)) (node (lf 8389107741) (lf 9298239972726016966702) (lf 8389107741) (lf 8389107741)) (node (lf 14564270233) (lf 1157540563961659428) (lf 14564270233) (lf 14564270233)) (node (lf 9445854496202495295672) (lf 130852219617390) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 31338833174565) (lf 7527028272577902870556) (lf 7748380198661611896868) (lf 31338833174565)) (node (lf 1630279) (lf 9298276005921082507318) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 1157552661676752978) (lf 14967038111) (lf 14967038111)) (node (lf 2105597) (lf 1108019658147938420) (lf 2105597) (lf 2105597))) (node (node (lf 7583703087) (lf 6715398561528040243240) (lf 909835987520634918) (lf 7583703087)) (node (lf 14027432077) (lf 9372081014206750490710) (lf 14027432077) (lf 14027432077)) (node (lf 1958123) (lf 7231799291609604079624) (lf 1958123) (lf 1958123)) (node (lf 3457325) (lf 111062620946482) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13892722831) (lf 3482023) (lf 891820483057057812) (lf 13892722831)) (node (lf 7010591510958326464662) (lf 7822338316140471222316) (lf 1099005865984163944) (lf 7010591510958326464662)) (node (lf 1098999269854716114) (lf 141303217242222) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 134706483601589) (lf 10335928460) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 121506572230797) (lf 6641584554839210524696) (lf 9002956946363166375958) (lf 121506572230797)) (node (lf 8523341879) (lf 7896107282434980642868) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356811) (lf 1157559255793827878) (lf 138003676356811) (lf 138003676356811)) (node (lf 139105067229371) (lf 882796795825520678) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 128104447402121) (lf 9371756723147742019612) (lf 909834887874773028) (lf 128104447402121)) (node (lf 44535120453641) (lf 9150566947541339553850) (lf 44535120453641) (lf 44535120453641)) (node (lf 1810641) (lf 78074721927176) (lf 1810641) (lf 1810641)) (node (lf 3293449) (lf 84672462831638) (lf 3293449) (lf 3293449))) (node (node (lf 1466419) (lf 7379517376979811090472) (lf 9076743931454231822374) (lf 1466419)) (node (lf 131405532717255) (lf 882780298318979080) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980517037) (lf 1071941382837223432) (lf 16980517037) (lf 16980517037)) (node (lf 3408193) (lf 945864782929084486) (lf 3408193) (lf 3408193)))) (node (node (node (lf 114908697059469) (lf 3449251) (lf 1126030756914511892) (lf 114908697059469)) (node (lf 12416639157) (lf 7600878309163263246382) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748119) (lf 141303216979988) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440148023) (lf 91268860657684) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 270365) (lf 6715425574329711493144) (lf 891803996019802150) (lf 270365)) (node (lf 466993) (lf 9372062981116543303732) (lf 466993) (lf 466993)) (node (lf 8389369947) (lf 945863679390810145) (lf 8389369947) (lf 8389369947)) (node (lf 68727732084797) (lf 1107983374264221746) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 7181131821) (lf 9372026939125384740892) (lf 1071967772995338276) (lf 7181131821)) (node (lf 128107668906181) (lf 9150548940839411433544) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241477) (lf 78074452541448) (lf 15638241477) (lf 15638241477)) (node (lf 3408153) (lf 107762475450436) (lf 3408153) (lf 3408153))) (node (node (lf 29140480991253) (lf 8043681228427855724584) (lf 909835988325941298) (lf 29140480991253)) (node (lf 5436448841) (lf 10335911969) (lf 5436448841) (lf 5436448841)) (node (lf 62129856700463) (lf 7305658325498614562824) (lf 62129856700463) (lf 62129856700463)) (node (lf 3342663) (lf 1126015365093998674) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1122313) (lf 3391835) (lf 13557252116) (lf 1122313)) (node (lf 1098981675319574692) (lf 9371909852132142661672) (lf 9076689904751377694788) (lf 1098981675319574692)) (node (lf 185823505580115) (lf 127554154496104) (lf 185823505580115) (lf 185823505580115)) (node (lf 13577380161131920359472) (lf 8560172030501967134728) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 10671562903) (lf 7895891089861657165840) (lf 9076536757075279380502) (lf 10671562903)) (node (lf 855787295844221082) (lf 8043735274921919152174) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8120901717) (lf 127554154610792) (lf 8120901717) (lf 8120901717)) (node (lf 66528440295481) (lf 1071939184082403350) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1368103) (lf 9150485864056349065240) (lf 115462278168658) (lf 1368103)) (node (lf 1459212463857270853) (lf 9150512902146787754038) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087583) (lf 1107994370789785670) (lf 6376087583) (lf 6376087583)) (node (lf 140203773386943) (lf 134153975726196) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 131403519221927) (lf 7896107270340352737310) (lf 909824992404193318) (lf 131403519221927)) (node (lf 1495245659191222340) (lf 9372081009808703979598) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 136905372803241) (lf 891787497707831304) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227943) (lf 801732002666922022) (lf 3227943) (lf 3227943)))) (node (node (node (lf 900812294652559497) (lf 3211625) (lf 1044926379994693652) (lf 900812294652559497)) (node (lf 101717107957927) (lf 7527091331768779194412) (lf 1098989373041311814) (lf 101717107957927)) (node (lf 64327672045637) (lf 141299190710322) (lf 64327672045637) (lf 64327672045637)) (node (lf 16309182643) (lf 8781596009781667708936) (lf 16309182643) (lf 16309182643))) (node (node (lf 120409073885339) (lf 6198808653873847435288) (lf 8560172038198548529174) (lf 120409073885339)) (node (lf 16980091067) (lf 9372080992216517935150) (lf 16980091067) (lf 16980091067)) (node (lf 67626206978131) (lf 1107975676205760545) (lf 67626206978131) (lf 67626206978131)) (node (lf 69827377979451) (lf 747687707492532260) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 57727112241161) (lf 9371702679952213475356) (lf 9076545771971115532324) (lf 57727112241161)) (node (lf 179226167279687) (lf 8855337977568157040698) (lf 179226167279687) (lf 179226167279687)) (node (lf 778321) (lf 1157560358258262098) (lf 778321) (lf 778321)) (node (lf 3252619) (lf 90169483231252) (lf 3252619) (lf 3252619))) (node (node (lf 3288670225) (lf 7895990182247599030312) (lf 9002902911963730853926) (lf 3288670225)) (node (lf 14832738445) (lf 9372063002007264231514) (lf 14832738445) (lf 14832738445)) (node (lf 16040943819) (lf 8559964864919107715080) (lf 16040943819) (lf 16040943819)) (node (lf 3227955) (lf 1098976175143682098) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11745353871) (lf 3277173) (lf 1126007667169984532) (lf 11745353871)) (node (lf 9076653869361651826838) (lf 7896161321232462676012) (lf 1126034060818202740) (lf 9076653869361651826838)) (node (lf 1761367) (lf 141304022548602) (lf 1761367) (lf 1761367)) (node (lf 136905641074869) (lf 107761670127684) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1288081174635479071) (lf 7895963151853741735960) (lf 747687708432056356) (lf 1288081174635479071)) (node (lf 12819325103) (lf 9371864822732938641460) (lf 12819325103) (lf 12819325103)) (node (lf 120410684874907) (lf 111062621102130) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204578857147) (lf 1044926382411153446) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 128105521160357) (lf 7822239228152575868956) (lf 9002893903664964468772) (lf 128105521160357)) (node (lf 57729259970569) (lf 9298276008120105762874) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105561) (lf 738667313829806088) (lf 2105561) (lf 2105561)) (node (lf 3457297) (lf 882787999866716182) (lf 3457297) (lf 3457297))) (node (node (lf 168229171789875) (lf 9371765736944066543656) (lf 9224416963235979001894) (lf 168229171789875)) (node (lf 131405532717199) (lf 1157533965012746248) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135039063198040268) (lf 6567779555349635563528) (lf 1135039063198040268) (lf 1135039063198040268)) (node (lf 3522881) (lf 1107994369514717254) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7674638256168252833928) (lf 3187075) (lf 747682210605482006) (lf 7674638256168252833928)) (node (lf 12416622761) (lf 9150404811357684154414) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631447) (lf 1157522970835828758) (lf 122609976631447) (lf 122609976631447)) (node (lf 1684412239320891446) (lf 13557137428) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1319069) (lf 7600869289869380583448) (lf 1071947981114949670) (lf 1319069)) (node (lf 1564849) (lf 7822257256844736544822) (lf 1564849) (lf 1564849)) (node (lf 8389369933) (lf 1157555959272161348) (lf 8389369933) (lf 8389369933)) (node (lf 16980599029) (lf 945863683283238980) (lf 16980599029) (lf 16980599029))) (node (node (lf 876603) (lf 7895963155152276619294) (lf 8560235096289913225252) (lf 876603)) (node (lf 8560262142083443769540) (lf 9298276015816687157320) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1876133) (lf 747675612596191240) (lf 1876133) (lf 1876133)) (node (lf 3522841) (lf 127553684750440) (lf 3522841) (lf 3522841))) (node (node (lf 64325524299813) (lf 9371846801737359360040) (lf 945866984368259122) (lf 64325524299813)) (node (lf 5436416017) (lf 91268860657697) (lf 5436416017) (lf 5436416017)) (node (lf 13503584177088541573166) (lf 8781397851398063046664) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3457353) (lf 1126027459721904232) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 40134926082057) (lf 3440993) (lf 882795691481792532) (lf 40134926082057)) (node (lf 31339772698647) (lf 9372026945722454507560) (lf 1098989372907094084) (lf 31339772698647)) (node (lf 1089990970954121427) (lf 134149814886516) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16175145169) (lf 909835985507368968) (lf 16175145169) (lf 16175145169))) (node (node (lf 13745439023113) (lf 9371702673355143708688) (lf 7305658333195195957270) (lf 13745439023113)) (node (lf 4094124085) (lf 9371900848231422787630) (lf 4094124085) (lf 4094124085)) (node (lf 14564384981) (lf 801730896981164065) (lf 14564384981) (lf 14564384981)) (node (lf 113643749955257345633878072) (lf 90170289389604) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 161631833538599) (lf 7896161310237346398232) (lf 135253487468662) (lf 161631833538599)) (node (lf 117111747322053) (lf 9150539923744552026166) (lf 117111747322053) (lf 117111747322053)) (node (lf 6375989279) (lf 127556906131560) (lf 6375989279) (lf 6375989279)) (node (lf 9445881521099197104318) (lf 1071972169431236690) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 855780697969049742) (lf 9372062969021915398174) (lf 7305793449980110340134) (lf 855780697969049742)) (node (lf 121509793849541) (lf 9372026969911710318676) (lf 121509793849541) (lf 121509793849541)) (node (lf 1080992018976014504) (lf 1071931485487005704) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3424553) (lf 945847190743040038) (lf 3424553) (lf 3424553)))) (node (node (node (lf 112711552966797) (lf 3211631) (lf 1125991174495322132) (lf 112711552966797)) (node (lf 105015642841255) (lf 9371765739143089799212) (lf 8781596043866528170054) (lf 105015642841255)) (node (lf 134704738771155) (lf 13557309582) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727597867061) (lf 8781695088973470040072) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 981886983952629915) (lf 7526974227183351070744) (lf 9224254824853300346902) (lf 981886983952629915)) (node (lf 12684992669) (lf 7822239241346715402292) (lf 12684992669) (lf 12684992669)) (node (lf 121510733439179) (lf 1157532867514368038) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827243499579) (lf 111061681405988) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 89464347826477860678582280) (lf 7895981168451274506268) (lf 909824992269975588) (lf 89464347826477860678582280)) (node (lf 14430052551) (lf 7896125300132025040954) (lf 14430052551) (lf 14430052551)) (node (lf 663585) (lf 1126027460996972648) (lf 663585) (lf 663585)) (node (lf 3449251) (lf 108861181181972) (lf 3449251) (lf 3449251))) (node (node (lf 11879702697) (lf 6715425583125804515368) (lf 1044946175365283878) (lf 11879702697)) (node (lf 61029271330887) (lf 141302814277665) (lf 61029271330887) (lf 61029271330887)) (node (lf 16175161517) (lf 738675010411200520) (lf 16175161517) (lf 16175161517)) (node (lf 3391797) (lf 111063828906052) (lf 3391797) (lf 3391797)))) (node (node (node (lf 927837191354318991) (lf 3211639) (lf 115462277578772) (lf 927837191354318991)) (node (lf 3825655849) (lf 9371909854331165917228) (lf 9003083080138081812562) (lf 3825655849)) (node (lf 65426781003847) (lf 141300398063636) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298276040563618513076) (lf 127552879427688) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 122606218076311) (lf 7379472332187444281368) (lf 111061681520676) (lf 122606218076311)) (node (lf 12819292319) (lf 9150539922645040398388) (lf 12819292319) (lf 12819292319)) (node (lf 8191345281055680184474) (lf 1157555958064201778) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 138005018534075) (lf 1125991175703969830) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 8560118009301034123428) (lf 9371783744745506291740) (lf 7748524313849688014884) (lf 8560118009301034123428)) (node (lf 119310502125765) (lf 9150512912042392404040) (lf 119310502125765) (lf 119310502125765)) (node (lf 9445732885817342951584) (lf 891789701160681480) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3277077) (lf 1044917586452348950) (lf 3277077) (lf 3277077))) (node (node (lf 133603213615283) (lf 8855274917277769089064) (lf 9224480013630762303526) (lf 133603213615283)) (node (lf 8781650092566125297862) (lf 1157552656710696968) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135035764260307116) (lf 7748371176069194350600) (lf 1135035764260307116) (lf 1135035764260307116)) (node (lf 3260741) (lf 130855440859246) (lf 3260741) (lf 3260741)))) (node (node (node (lf 46732801187861) (lf 3342715) (lf 1044919786012475414) (lf 46732801187861)) (node (lf 16711622825) (lf 7600959373956556062766) (lf 16711622825) (lf 16711622825)) (node (lf 135804116066455) (lf 1044923634303172630) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775538359) (lf 134149814779924) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 29140078370853) (lf 9371756720948718764056) (lf 882803393834811442) (lf 29140078370853)) (node (lf 1548465) (lf 9297996782744185028662) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 1157560357318737988) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513900345000124) (lf 1107993269868871748) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1351112876781576228) (lf 9371729702649489375262) (lf 9224317882944665042980) (lf 1351112876781576228)) (node (lf 8560262142083443769480) (lf 7896161338824648720460) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 111060204978184) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 137449289400442) (lf 3473693) (lf 3473693))) (node (node (lf 93091568025198314593222676) (lf 8043699242826365239336) (lf 1107996570953891890) (lf 93091568025198314593222676)) (node (lf 16174948559) (lf 97865930522657) (lf 16174948559) (lf 16174948559)) (node (lf 140203907735759) (lf 7231925392399170682888) (lf 140203907735759) (lf 140203907735759)) (node (lf 3457357) (lf 1108019658282156148) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p39770 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x338228bc72d0e662cb41f8872f166613dc3988b310e46154418783090606197c107937d12b200e406888a901e606ec0f480b701664dc459589951212145c24e854110421d043ab8064a6fb13dc39180ef26f70abc37a88870e861e04064537986321f6e2b087db26ef21dc41453758e5a1cc4598872f16661ccc2ad8551061a0c0c0c785d90bc2159c2d9859b07720c7c32e9373964218f46104a7b8e5a1ccc596855b0a920c3417d85e3034a0f8c53d85ef16314dc62ab830f061202b400180b0a6df034c4ac536d83de31ca9b5c30305f618cc14c52e38c664b8a9b4c635052a07a2942c57b0c564a129b3c7330e5e16bc2eb5365852a02ea9b1c11b004a4d863c9874990ee1d229afd2c5023d4b8e397872d0dc6136439c479d8f3a4b8c19b535d861a0bec009800d033d4d6e18682fb001e00240cf535983f204122cbc5970d5d4d5e0e1810702b94d56178869d26a74cc43e8534f88064d3a997d32f01954cd62a4872d26694d4607b80d09037150497e888910354d3e18f8378a69b129c227533787fa14949a193370abe0e0c9a5c4a706594d26091815ca68f300c6028310a68b0c7c28283b8a68713f427f832ca6830e0c1f047cf8f9e0bc299bc3fd266e157a99fc421084618cc2715325a64a0bc299ec10702cd4cee34686890c5e0cfc24153398c4a1a2299bc35f07c14cd61f083e50b6e1822999c63103cd4ade3a288268ecb4adc3b253318e7e21b2997c5410ef6220c40e443b89d610ea996c8830f5910ee288843a83f70b140fd48118246067a21dc48f0822150421d881d11062042411c74310461502995c54507c14ca627b817f072e1ec4400c82510014c9e12e867105e24bf4992c7cd1113222c444532190f21d920fdc29f04ba0744178932103f54c8e0b2801306fd4c863df88830f9d328e6528ca306214c7e2b7832aa63b16c42ef531b8b62176a98cc1c30572041c0c7531781f24c1c2ab8310a62b18b42b45313820e0ae410853118ad615a2054c0f901514c3e2d88568a61b0664389860ea6171c4c30452b9a5721d92984c6350ad14c1e07c80aea60b0b5c14d40e381ea0b640714795a5721e52385c7250a361c2a981c70d0d1d4c062da8568a5ff1ffc427877ea5fb1c9438552fb91061dea97cc2f1109a213c3e952f78ffa220c424480990124bd6430887aa5e715ec2b452f18c6215a2977c6310d154bb6962811aa56320ac2b049e18f321d9e422876693bf1ccc39889e113b216044ef4c938c5e4ac239cc1170e661cb418682fb0e7216d43038609033e0f5c64952dda5ba0cd23f6c8190fd91cee3ce84190e76203a975d29d0f254ba60bd85d897531ccc3988ba88f571cec3d552e78e761e72972c79d06724b8e39d87ee8fcf1cd43f38338a5c34abc08f52ad844e4ab495152df8e661cc42cd859d068a04ac19a811b25bb1fb440c879a975316142c38ba8a5b71ccc3968606a5b3117c96bc33925ab1064963c7e7257321e440347398e5e1cb418182fb0b621ce437386e30c6a0a5a507c7db10ee1eca417c44f16411ee66988d430e621cb42ab8551089633dc2168415163e19ac59047398b621cbc39684b525721ce43dc85650dca20bc507528b885a326a507cd3119ee045c398872f0aae154418683090ae615dc2b5844b1a8632cc0af8d39085a04cc5078a0d082e18fc40781030f231cec3c8482f850615442a484df0b56064c399872f101605ec2ee83a917e9202e93a81788f731ce43dc8551257212d42d881170e621cb42ab830d06120bec0d085690c4e18b431a844b19ca094466d8cdf19c233540c9842d258e2a7c3368a9a8e731ee495c84b50b62045c18682fb25aa15d40d085690c6a337c2d581170e621cb418482fb0c5a18d467282510ac2064c41792c70e72202c9458418a5ab336c31a92d38aea15a2960c7330e5e4b02968c3a306594b3e0c785d8a59b4a0c402475d90ee1d7258ac5f30bda2c52965c22708be4af2964c63f0c7a4b0e0eb92bb082d4afe40c880c993332642b04c9b8ac2105c64cc82f192b211440547b9a57216c495f86270c5a1ee464a4b2f802212123dccc990aa2152426f92c3022e073c17d830904a2326c25a87b90e721f7c2b28b2f0e661cbc2eb8393074233dc216831c965f12d408b830d05f6068496347b98e621cbc3dc880b03aa2cbc20b52c78e621cb42d581930ac229ec53b882f0cd61ce44058418a58b15843ca887910554b0e1138c9aa5830e842eb52bf839e16c4397872d06060bec14b86e4a57b10640ec92bb901a20643dd52b989aa324a95bc8790f694ad6099811ca567089c948c56125220762958c7310e5a0c2417d86870d1211f41274b2f8c82190c59752af8f2a1cd43da81d883a7074c956c11f255749cc3da52a983aa1ed4953c7350f2a0472952c22519114a8e11381d8a54320bc2b0529f8f664a7643b8788a5374a5c94cd2910ac14a5e0f881d6a52b07cc949c56103ae4a46417928f908a1ee2946c02b00e94a2e33792898ce22ad2943c66f17294a16398872f0412197a50ec7330e621cb45108a1d0bda26ea941c8770fb54a06398872d08f21a1a93fc82b24fb21e43f347a590c21e9239bc737105b20b42b0527b8d0e092424152798ace49de23d8426a4eb15843d2886110591e8e3d1927390f21e52938c193190549be0c98d38a4db0c34184812102bd) (ReplayFast.packedGroup 6 0x21c044808d00a6014425d82610e621cb42898ba100fa2bba289c345010e1cb439185570a92160440a85130c2e212c39f87f510da0d6c1ac869d08720cbc33484891735205639987311a761fc62b5859a89771ccc398872f0e5a2eec5dc8b9f0c7a00045f140538e661cb42a4830f05f60fd41fb83e9133a22c45c9805301d501462ab855108aa113c13087330e5a156c2a4830f061a0bec25d805101d626740dc81bb12f22264014807480a31ccc3968051133a06bc0dd897f009a2262028c5570aa2115418987330e621cb458c835b0fee1d0443887f1177206bc0dd8ab500a222ca3f8c5570a921ccc39687230d3e1a74334851317561bc600684888a271cbc39681af036a06e40dd85130c7e22d40288ab68a271cb418483030a26014445388a11056227a289c72d06120c0c5348a27105626f225dc3130a920c3c17d8513097603aa289c7330e621cb4391899d133e16041ad86170fea21bc42544bb881e0c4c13080f10e661cc4397872d0e462c641ad87f10fea1fdc3a3873f0e8220543aa884b10e2019c30b88b117762ee45d5884900a61a7c20d86ef0de22e4c5d9851309752c66399872d0afe2c642c085871602287a58cc57f0e661cc43968bb90b0a2884580c00b14f70c34184800102c9212613080f10e661cb439187550fa2019c17888b10596014455845178e661cc408581070b4913ce18f845489df4a0c3f240358e5a1cc4598872f1666155c2a884f3006a15d42b585731a7618f422a8b20806b13bc396873116621ccc39785570aa2175c28b8035092e126c5908b09063e1132417c1bb07f2185a177c2a90de900d628b87330e5e13bc2eb85d90e5a15441878303105e00d44ac803f01a500d6279872d0e622cc43998b2d0e5e2ccc3918557061e0c2427d82af0dea22a444082ef04d609b439e89d7121221240588617006a0fd4584482f8e5a1cc4598872f1666155c2a8863b0c7a20ba454c2af09f61a7c37a886b1106220228bc7330e5e13bc2eb85d909e61cb43988b31165a2ccc3918551061e0c0c28b89d704d606e453d8b010d3e21ac436873d0e7e220442586170a720fe437a88a9055e00f49b74b018e5a1cc4598849d26e2242253dc51709de1ccc39785d709e61cb43988b311666155c2a8863b0c7a2c8422a83a1063e169469049958fc61e4408247e18f1e1eb640c87e08a2f1ccc39784ef0bb21cb43988b3116660c2418182fb0f5a15a431b863326262b0c31f937d26fd13ce27784f30a2e1ebe2b987ad8c5215a228bc4f30e5a1ccc59687311662160c4eb84ef0e5e2ccc18485170f5a17649898ac30c7e15a49b5863326fa2c023d6c5170e5a1cc4598872f16660c24181857704222b0c31f8ce126da32d228bc4f30e5a1ccc596873116621604584858313ae15fc2778309060618dc0f285170aee086228bc7330e5e0c3418485d9020e145a279c72d0e662cb43988b310b022c24277872f09e61ebc2ec85d70f5a0ed418f872f0e5a2ccc398937316611eb63968733165a1cc4598858313ae0c2418187ad1057041c10c47af89e61cb43988b310e5e2ccc2ab85510aea112c590863d1a6a1cd467d47778e8a1dda3d6c72d0e622cc43978b33158618fc69a85570aa2112c67d8b210e6b10bc63944f38e6613bc39785730bb21cd42b4862b0aae1544226872d0e622cc43998b2d0b06275c3978309060613cc33347358e661cbc27785730bae17643968b2d0e622cc42c08b090b06275c1848303063e1974333862b09e7041c10744ef8e5a1cc45988733165a0c3418484f309de15fc2c1858113ae2c2428bc03102cd13be39a830309e60c242b187310ace1cbc2d889950cbe083c32e863b0e5a16cc39985570aa234842ce859b09de11341da85e10a2e2c42277c63b06060bec22281e9053600c4396873116621cbc59987230ab6155c187830901620de448480f104da127434f886b10da1cf439f877b1102212c27780b712b213ec15780c889df1cb43998b2d0e5e2ccc3918b2b084e13bc19d86f516320bb41f586168e6b158c39885670e5e13cc4ca865d0b661cb45988733165a156c1868303031e4dd42f093451612160469044f38e5a1cc42b386890b6616bc2d38b310e5e2ccc9c287ad0c7618f42798b2127061ebc69e8d390ac229ec415873510be002400686791902119c68847af8e5a1cbc599873116621eb431e8b210c7613cc9c285b30ac61ccc596855b0b0616044eb87af16114e0e2d985630e661cc4397855b0b3a166c3d7c107268a17823d6d38701fa16c42d985630e5a1ccc596872f16661c8c2ad855709e6062c9428a3f0bc24e0c0da82ad02fe0ed43d687af0e7a1d0442488850dea14e4309861714f615fc0008380a70f4e142d885b30ace158c396873116621ccc596872f16661c8c2ad8551061e0c0c069895909f60abc37a88810e7a212461092850cba4e0c9a285e11622041c1f889d70372160c30b53858ace158c396873116621cbc5998ac30cbe18fc2798c20a7071cb417d830305322c043988b310e662cb4584859b0b024e0666e82851a814dfe14c8b00a6fb352c1428ce089e7159c2b1872d0e622cc43998b2d0e5e2ccc39185570aa2265407e818b147e17840da82ad02fe0ed43d784550e822c84442863d09e61bd24cac72d0e622cc43978b3306120c0c10c8ac30c7e32d463981ef03ca)) (q (ReplayFast.packedGroup 6 0xe8c5cf83df0c7a18245968c7283ff1cb4399937112460c3417d81ad036e06cc5588a1f14c6048c0ff8bc70002067a457c6690afe1a72154c72d0e6622c43988bb926e2248c136849d0e5e2eec2ab855126ea006c00c8b75143e193c2bf81ff008a0aa431d863d09e62e7a154c72d0e661cc45dc9371124609b424e872326e61a7a0ffc01706120c3439687330032287c615815d01fa006c5ba864f0afe1cc45dc826d093a1cbc5dd872305524d5c576863f115e07fa154c72f0e5a1ccc5dd830905522bb49ab8c2b801630aa9bac0f1014e01a43b8886f0ea94dce078886d0e7e1d54032536f8ab6155c186830902ca0dfc4bc536d8e661cb42ab854906120bec244825726d72eac0468034a68b1ccc396855b061e0c34003833f00ea2dd4458932380362f12445c5710b3521d639687330ab60c3418780751162155c2a483ed07ee0fcc5c98b7500aa0f841d183788f8f21d411a87450f8d1f0e44587c2a6330c3c184855701594c4e2308baaa54b20943ba4cb597a632d41a5926fa4de332a65accc30326344a5e9ccf7032632fa4cfc585133d25ee399872d07e20f9c5c942ef8c7e0bba424c97b109233a41a88cf491333384667830905f63214127889895df1ccc398872f0ae619742b385d8944f1ccc3968a270b022bba513c7330e5a289c5ba482b8b0620aa5dfc5410ee221bc40f4bad8e821d5a5cdc5570a920c3c18482fb012e4c1c00080ea97171e0c06b4b89814e1bc40654b878cf22df63da885f90f2217a5add2bb03a92cc6398872d06120bec12782510c4a11fc343497b90920d5c4bd4b2d8ace1972577c587143d2a2e2bd8112944f160c4fb499f803a2f7a4cdc72f0e5a1cc45de87331776156c2ab838116f6160400d8bde931f1cc4397872d177a19bc5d7497f861a0c2418182fb000a003c98b497b869a34424bcc7330e62168c3968bb91246287c5ba8587003e2f7a493cce5254a3342459c7330e62156c2ab83790b3522be34f87bf8f7e220c43548a986e20ca2450c7e10205053e3998731029e167244cc225006920ae00c8bde905349fc2b046ef8e621cbc2ab85510cbe1984314844c8ccf002403a464f8ab6155c186830900624c8a2d2c5710e661cc40a4859c832b089c01a41418fb60c72085c8290ac10156398872d17121ccc5c3872f061a0c0c17d85dd0c9e20ac02a85730bae16c40c793190b3a4a1450082990b064e045a040558c9e1cbc39985dd061a0c0c2d2818f0e5a1cc45c4872f171618f45c0882b0c9e1ccc2ee8b870e460c3417d80fd020e042c50085d726ce09ac0dc85830b624e0c5df8d391a821bbc333801702821e7c39f87d110960bc430b819507d60fe45458b7d115e01540d246678c9e20ac399872f0bba042c2eb93830e621cb45c48b87020e28042c1855b0aae0c3c186830900ee2f7c45780190ccd1696415864f0e5e1ccc2ee872d0e622e245c385a5020e042c50085830b3a34ea415c64f0e5e1cb43988b8917162b5c453863f1841169639787330b4a1772327c72f0e661774396873117122e1c0c5864f1142226441588a71a7616042c18b5b00622802453c7330e621cbc2b9865f0ace175a415c72f0e6617740c5864f002e22843968b870e46156c2a4830d05f6229c2b985d726ce16cc4158965007222bc07981bb07f201a40008759034a0f8c3a18a8b16fa21442f78612914f1cbc39985dd031606d2450c7310e5a2e243978b8b06120c0c31d863f04322b5a378c77b11061dba327c7310e5a2e243978b8b0de218fc3278ad68de31cbc39985dd03161cb418683091132059c3788a0091331cbc39985dd0e5a2e1c391857f1056259401c88af01e606ec1fc861710a21d0c3ac806490571cb43978b8b0e4603bc27d937a8de31cbc39985dd0e621cb45c48b8b170e1c8c13581b90b061bc401c896509f60abc45486f50a7a221430b88158e822132378c7310e5a2e243998b870b0606e413587230aae0c3c18488af07f2185c425873f10da1a7c24e866781622472327c72f06121ccc2ee818b0606178631d82188bbb17842b185dc8b4b0c34181818e836b0c24181821880a3021c01a808900a6098439987310e5e1cb43918551061e0c0c028863b0b4a26844ce899f0b0222a434f892710da034c39f884b0c2e06d40dd897b007222622d2c0510c76021c01a808900a6023413085570a920c3c17d80eb01ce1694333864f105607a405c889f102a1bc4213489f8e621cb4344484997ae2f4c1a58bde905700d4398872d0d1200040058bcd1796089c5f248158e661cc439687230aae15442a4844d090a0c4c5d58bad0b021fde34f835b10e21fd642787f68ccf0d1404380350e661cc4397872d0aae15242b9865f0c4a18a4315859b090a2eac5d6858119ba08a469e45a58c7600d4046808704c21cc439787f50b4a198633385650cc11fd639987310e5e1cb4391807b173e2e8c5d0858111511696398872f06120c0c2d2820f0c5615cc32e45a58e661cc4397872d0aae15442a4830f060615ec32e85670c4a18a4242896b01a612ee0c585d880a3021c01a808900a602342a4830f05f601442d284bb01d516961a287330e621cbc3968309060626844ce899f1336160431e807d17c634ec4c7856b0b4a056410c44bb806a1cc43968309060612ec109800100162f2c1188be50a2718c434444bb806a) (q (ReplayFast.packedGroup 6 0xc3417d83030612041c0439317124609b424e855b061e015c03b88b10a6e2ecc26b84db0e5e2eec15784fb01de1c8c2ab8549013e00640638a1f0ef61cf4435864f0afe1a7c34e863b0c7e19a45768639090a07749b541b78e5a1ccc18682fb06060c240838087262e248c28f85371766135c2ab8549036e120c3ab8bab0116267232dc057178517863968733061a0bec1818309010e4c5c491855b061e015c03b88b10aae15245ba801b036e2f74241931317ad14de25a851f018a030425a8107010e015c399872d0e5e155c2a8830f061a0c2418185370dea02b42f0892300f201ec5768b9f0b660e3c1d084550cb64a1496747578a92021c17d830f01d61ccc398872d0aae2e6c006800b1246120c343936c8deb0c0c17d82988bc3015c5f54537896a147c08380870e5e1cb439985570a920c3c18482fb052a16e4371862d0c66094c242803517560234177451f80ae2fd2279c107010e4c62177c0ad1245041e397872d0e662eec15784fb0e622ee439183090606041c39e888109e60bbc37a85e115d913ce083873d11021ff4397872d0e662eec15784fb0e622ee4391855b0aae15442a4851f0a6e15dc37a863b0c7a2e7c27980550bae4d9c2d9845506260d8c1ef897b072d13ce399872d0e5e2eec3988bb9055e041c39e888109f61c8c37a863d173e18ec29b85570aa213ca3a3c57d065514de29b851f0e661cb43988bb9144e168c0018c808a6f147c0a3815914f6015c5f4451f820e1cf43a3863b0e661cb429b8b9f0ab60c34187805700ee22c43fe872f177613ec2ab85510a3e1154189831f00aa0fcc1cb47478e661cb4083873d11021cfe3978bbb055e13ec39186f48a3f1cb4399851f16e914de396873311021cbc5dd82af09f61cc45dc87230c7a1bd228fc72d0e66156c186830f00ae01dc458855706122f0c00d80b11245041e397872d0e662eec15780ef00ae1cc45dc87230ab6155c2a8830f061a1dbc435851f15da4dc4491849d04da0294051801700f601dc5cf88b10032006c50f8b750e7e03f40838a630e8e0e0429b84548e8f06cc189831f00aa0fcc994473f8e460c3418483030432059c29bc63b0afe1a7a28fc72d0e661cc45dc876f0a3e4dc4491451f84d203bc24e80790145144e398872d048e144a1fbc0f117110f76398872d26710bae398872f088a18a432e42d190de1dc2166c7d105e10aa62b7859a83ff0f740d6c5af0c0d03462d7860880c74d4c17840578e5a1ccc02b80630012002c026804f15621834068927118e90346396873300ae4dc44918063009626740278b930a3e013455882d1001a0004005936f0afe00243988bb904da1274078872326da19a4166869c80c71cb439887331772156c187830d00ea00ac0148a270b46313202bc72d0e664dc449187310aae1544184830303fe034402b803100c605642cd856d0ade0aa2031c7330e5a015c002830d05f6000445880d100622dd41fb819f1562001c2ad933500c61e7c65a40638e661cb42ad93350c19015e068872d0e6622c49b8892300ae2dd400d80631789036639987310e5a0c34184859b0ac615c49a4860880c71ccc398830d0612002c53d888b02b9015e068872d0e6622c43988bb926e2248c136849d01e21cbc5dd87230612193c2bf88750012002c0318b9307da06b45588057133a147c06c82eb0366298c9ab8aed0c7e1a7c166c8690e8e2e2a06cc72d0e621ccc5dc9371124609b424e80f10e460c2417d80650eaa1d5c39f82cd01b106b639687310e662ee49b8892304da1274078872306120bec0d680650eaa1d5c39f82cb01b321b401a869d0cd2095a031c87500160344327857f0e5a1ccc9b88923116206dc0ff8731177209b424e80f10e5e2eec391855700b2016c4ce8ab105a206b43ab806500c614dc1f9809f00aa03649a78783173e1d1c31e88690d3d1d5e39687310e662ee4136849d01e21cbc5dd872306121d543ab873f0e8221b43e9869f05e218fc1568aed26ae298a43ac72d0e664dc449180d1036e155c2ad8379061a0bec43a879f10224cd23cfc0d10e5a1ccc458873117724dc4491849d01e21cbc5dd87231726164c558860d035a313c61d8065077e1d5c62187410746208402a84f70a81164e18682fb102106de399872d0a920c3c17d8011001a03ac4ce93451756022c61640d18e5a1ccc4589371124603c450f8019036e03444bc85930e7e1d540314593836e006439687310e662ee4136849d01e21c8c2ad85570ee21e7c43680a5010e164c1bf857f027e1a7408b866926d9164e0068bc481a31cb439988b1143e06dc9b88923003207fc3988bb904da1274078872f17761c8c2ad85570aa21524187830906060bec0008003000e001401b80eb133a164c03487550e7e1dc443680a526da022c0448669175600d434e869b0906093c2bf863d0c7e0ddc5cf8aed063e106c0ed8043018603422c9c72d0e664dc449187310ab6155c2a8854906120c0c1f983ed00aa2e4c1f083a306ee16742b685710553086422a8aed00fa2e7a0ffc72d0e6622c43988bb926e2248c136849d01e21c8c2ad85570a9207fc15483f307da0fdc02a8b9316ea0cf42c98a1f0032029c5e387750002000c002874307c2316443983a326da22bc1bb45938e661cb419e872f17761cc45dc855b0aae1524018864f10ea0de49a7859300b6) (ReplayFast.packedGroup 6 0x2bc4928031042622642c98af103e631dc04f8bcc80631cb4397830f061200ac0048557000202bc492800b0062147c2b787330e620bec2d1821b04ae18c42ce859b0cce04ac1a284570c2a193c3068c75013e2f2a327cc7b013e2f5a30acc5b18c218363ce811c8b471cb4397830f061200ac0048557000202bc49280310a3e1cc4599873d0e621cb42ab85490906122431b86888b271cb4397830f061200ac0048557000202bc492800b0062147c2bf8731177a152417d824f1666164c0468baf0906324c2444593893a09b40788723014631dc63a8775044e2094439869c806300ac397872d006231b4000800926e22f7c640809f124900c62c9872f0e5a1cc45de80510ab6155c2c0858316f6288c018837e8b270034015451f8e661cc4154c3610551126e0c783b90bb900be026872f0e5a0c3c2ab855106120c0c10c80b1005e1154578892518e601f45d140698c5e4a02016c72d0e5e0c3c1848557016224940268731177a014400d806917c600b45e343f58e661cc42ab837907ea2dec445884887eb196c2b588b287d70e8c0214069893a0fe40dd80f30b02006c034835b0eb61f643fd43598e661cc42b5859c81b31cbc399817b0bb9019e03d84f507ed00b6026872f0e5a155c2a88313087200b2017c04d0e5e1cb43988bbd0aae15441848303043211545788641174500ae397872d0e622ef4028802f16f616040158c4c805b11545d1402b8e5e1cb42a482fb061e019c00180eb134203b40028007002e01443988bbd005e2dec2c083f50e661c8c2ad830d0056168c45a802d037624941ac86150bc60f940d380d886b31cbc3968731177a09b424d80510b020fd439185570a922134428884f104a21c43b987f90d3a02941ac866908ce1cfa033c72f0e5a00bc5bd830f0ab6155c186830900ea22d40338011015e4c8c492406780a21cbc3968731177a00bc5bd8581189a156c186802f0e661cc42a482fb0b46019c1f280d90246069a06cc72f0e5a2e5c0288ab70bde0faa033c7330e6203642d1402f8e66156c033833d005e147c99a402f80ce1dc42f1833d00a21cb4397864f116a0fe40dd80f30e622ef4391830f0aae152417d8017000600c401780eb144624944d0858304d6127430a884d109e21c43b9869d014a19a43a2451f8e661cc42ad8557061a0bec1bf83790ade20442ce40678e5a1cbc5cb851f00ce4d6c1f5c72d0e66183462740678e5e1cb45cb80670a3e193c45a8733061e155c18480af124a2f1462780190c1a164c51140678a3e01441f5872d0e5e193c45a81bb01e61cc45de8723002e00c451185830c2a019c34fc851104a1d62327c30f0ab60c34946451f8e5e1cb402887310aae152418682fb0bc617bc55b81a712fe049c0078013124a2ccc99d851e809b1cbc3968731177a0144391863b0c9e15fc9b8892501e209b424e869f10da21bc3aa884b009a00ac45a81bb07f2185403485e3003600645bd8a230ee22e5c2c987568ee3156c2a4833d07c900ae3998731061e156c1868075005600a42d1404d8e5e1cb43988bbd0c764dc4492826d0c9e15fc391849d0d3e21b4437884b0eaa03c4028876f116a01340278ab7172e06bc1f585ef0c291dbe0dd83f900c91d5e2f78ab68e8b022c39fc489175d199e398872d0d0d147e244851e8c9f1cbc3968731177a014432780010e8a193c00180070e5e1cb43988bbd00a2156c2ab854906ee00c41758a230906160c39f464f8e5a1cbc9b889250e622ef4028830f0ab6155c186866716f6193c1bf8a23001a20ac03a88b48e8b2dec2c08c4c8e83106c05e46678e5a1cbc9b889250e860c4c3988bbd04da18ec0288723061e156c18685810e8231b400d809f116a199c64047438e5e1cb4187855b0aae0c341c0899b16f622d4424800d00e91d061fa858109361fda39fcd111a5e32042308bae8e7b1a3428f46f58c4a1b9e2b685688cb70144397872d0ab6155c186830902ce0dfc511899f16f50bae2bc82ea8a3f1cbc396898f0a3e2eba30bc8250f01178631285688a6f1ccc398859c8a3f023464444f38ae615a224bc5790ad10bbe3a28786855f1ccc39781078ae61762063c58304d64be430b405780a21cc43968b590b06279202acccb1a7a089c66e40518e661cb42a8830f0606015c02880d312dd014e2d886e680a3015c3968733061a0c2418182fb020e021c028931712462f0c04f8bea80a303bc397872d0e662eec27d82af01921cb4399801705de2e7c27989230e5e2eec27d82af0e622ee424e826d07ee01e45768107010e1c8c2ab85510a920c3c184830305f61dec3c0873d0e861fcc44384970c76113c22a82130626031c02a831f16ea014437981db16aa1aec5d9841b1756022c4ce805301d62c641ad40c78e5e1cb43998bbb09f60abc00b82ef173e13cc49187311772127413683f70aae154424b863b00f22bb41848303043211542be83130efe1d043ff80c707260ca41b183930ab615241cb897b26ce0f7a24bc7810e86221c39687330e7d0bbe39687310e662ee43978bbb020e021c15784fb0aae0c3c18482ef092e03bc136807b1711031e063851f0e661cb429b8bb309ae041c04387330e5a155c2a4830f06120bec000800701d6120c4ce8bab01160bba0dbc5b30ad1031e399872d0a3e041c29b8bb309ae178432d87330e5a147c0db87311772)))) (q (q (ReplayFast.packedGroup 6 0x7bc5104a65886207cc531cb5b0829289e0c88a238c22182a41bc42f106d28860ea8a1fa53e041250ac24503d1281612293689407189c24b499b8d26220e958885f0ced21e6216841490ef208c448486f8afa0cb242bc6930862191a429c635052a079a427d2bf0829211693e8336906f105441ad2cd0639206631392f28ecb07543b280928f971c0433941b9859e4c9a063c1b9018d0e5e15c83968e5703bc99740678932019a384cc93133506be39581ae805b03c4016402f89e200ba2cbc7310b2d1a76394869c819303bc06440cb81de032a383c7250e111a6e392870681e71ca434d406581e60192053c0f1014d028e07880a2814b03c405246f38e4e1bca309c72b0c251ef63e587bc8ed71f2c3b547638f961d8a3a8c7cb0ea11da640c87688ec320643b0474f90321d3a3ffc84f0ffd204e43788128f8b21bc3e248179106205a3fec8830ff91f2644187c89063211442b475f908a1d7a413c879106d1d2e43c874a904321dc429481f90ee20d22b0c8310ac115064138540903b20842a047d5903e15023e9c81d0a810bc63ea82f081db1f4c17840d781da035a4cfc5b9133d168e29285a28cb71cb432d45178e5e145a3b7c0f30edd20be395882e93d309dc9ab407781f601da03ac0fb00e901ce07d807281d703d407540e781ea039a311c7330c4502c607c80b0815703e405540ad81f202b24efc5b325811abe39886ae8e431cb439046ad8e621ab2355c7310d551aa639886a88d4f1cc435340e581ea0392074c0f501d11c7e396871e8e3b1cb438e471b8e5a1c6a38cc72d0e311bfe39786fe86fb03ec1be47d785e2150495b87d68f9b1f3417847d985e21f643eb48b380d601120d4c0db0185068e0d182f70351053e0a788b28ee316a43b8483f907e17cc32749bba4fa1e2a4bccd2708be34722f8c5f10bce01423cfc7310e5a1a2410d879e92e31cc439685570a9225e241fc9710e621cb441f479f8ac220c494888190e861e7a4dbc5a90e061cda4dac5a91a450fd6397872d07e9268666f82271a89267e397872d09b618b4371499da4fa1ed24cdc7310e5a155c2a4830905f6093c241868c931f086c22b875892ff15c410c497b88ce0ce24bcc63124f61a22428c85119a525c6398872d12e24a1c01a49718cd619c458b496f8d2619da3c0c7330f0225bc2c3858316b925be3998731172216145af492789ae0e42492c63d153d248e397872d09aa1b8a45ac7b5254522c619c88af8cee1fac431c84510c521f6422887c91531ccc39889b51526160c548473989b61ce241fc83f171d20ae4158d448ff71cc43fd47818e661cc43c048698e6221a44ef480d9a2234f422f8d2e8ff71fec40689bb0b0226c244cc1371361222e1868303031e0ea42eb482b9a26117c69848118a92155c24487311a2634e467b834b105620445b7858313d9221e08287898ac24ddc3c448818e621cb40288bb70b06286a3fcc7f918ad1d163a287430e5e00d43a286b7165121ee399872f00a22ec435b8b4c90eb0ce42fc887390821fa2391c7330e5a1c8a438c72f0e5a2dcc5b586b516e1218696e811e8eaf1cbc39687570e862d2c35a8b4890832184420486da4e61f723abc72f0e5a1d5c5a347378d8a1cdc43d47fb8e661cc43fd486b999a337c1128c8290d3160c59c485199ce0894645484d8d6e4b82419c5a90e0617ee43088410bf520ae6a284671905209641288331a312096415882490972e5454985ed172120fe589866d171920ce687846318f520ae22f846718f9204639988108f0f1e1c63a8927045232f2412cd3708c23222408ca1517522db23bdc7310e5a0144513877b0b0a2de2404c6c5101210623fbc7330e621fda406c5830b0a2a123fdcaad1372161c54147f985f60c241288c4f1866315461b870303291fde55189b70b062a823f9c21b25211af635c86bd00551f4622f87a3993210623cfc80d08311e1e4938227046231da3c1d2c502391e065018a050b0227a23bdc7310e5a289c5104775844a4a423b8c7030bf5193e398872d0c9e1dc4336866b14e51dc639687310c9e00d43378aa48eb721e441f405586120bec128805500691d66972811e8eaf2e9435b8ba68eab20cc2b047458e5e00d457d86b515fd1d0e35f86bb00551cfe396802b15561aec53e45f38be617bc028473d8ac249fc19a472394fe2d842f68b5c8ccf15442ab845506120c0c10c873118ca34846938ced195634940fc84390d262b7a32dc5270e41193e53b9289154518563d1817886fb10340e6807486f70dec2aa837c8b470fec9a04593880613fc2af41af835e184a28bc6590a0e1bfa069c0f701a50e5e1888201031d0c3e318842681b315bc45440af8aea0ca2026c575065900ee250852b07fa157a018c5af0c1d00be18a83ef072d00b6249808b014500ae057802b00021cbc396804d0aae00c42a88455174600ac187855b061202c4492802d12e201ec62f8bc7001a0de4630834d16f500b602683090e5a1cbc2ab80310aa211545d18731177a164c3208af1061e02c4492802f0056156c006874306f22dec28b802d14ca22d401d80d88b271cb4397830f0612155c0588925009a00ac5f18c73013e002464240af8056000405743f58c5a1b92057c02b001a1cb4397855b061a0c3c03b88b507ea00c6015804d0e5e1cb4187855706120c0c000800b0012) (q (ReplayFast.packedGroup 6 0x34d2598c42d087231aa546c7330e5a2a7c54c85eb151929ae54d8a9d0c7e299a377c3130e661cbc2b285670bb2175c2ad85510c5629ac1dc818b06120c0c10786ee94d7159439787330ace175c1d486250c56189c3dc806b01a2004c5358b1580221e1a535c30305f60a643978b31006a2c545358a790d6e309a58ac0350e662c541e887f8934317942b047b981a201ac2b2872f0e66159c2eb8d23136233dc9c089a1199a045c66f839306120bec9c38d4504a21ee469886331a8e31be14285ad25651ee667b87b9085e31ba3dcc40f19ee0c749c287df1a8e325431387b8999b004c666538780d218b43128d311a8e350c2169385863a1f8c3ef87bd192a07643a184169343034469189b119ee18ac6a185650e5e1ccc2b385d7072618dc698842d063a1eb431a89a11a8d4e0e1ac8d38a70303442b2872f0e66159c2eb8d23136233dc1c9806b002621ac31a862b0c6e351c6a18d31085a0c749bfc7ad134316b42b0486b999a086c398872d134221ac23f868ca5931adc964537d82024a9e953878aa6f74ac4413858ea6ef00340354c43832630ca5f0c63d1a952c063a887ee80d701ac58093770ad6310c39887330b3a0c34184811717c205729bbc7310e6615ac2ce859b0e5e156c2ab815906f2330c9a7c5dd268f0ed46064cc383163032580c06b16023032621cc430016331a580c06b160215d42ad8557076a0ca41bf8be18002310a2f9c5f30e661cc43968aad0bd62ad2580c55b01a2152403583df0aae0ddc580872317bf3484686834b19d92f762bb85d69797346c682834b1a812c0603589f581a2348a24dc7330e5e156c2a8830d0606126a035c0d11362277c03589f113ea306a541c133027633340028be093eb155c2ad83770e4627ce186830906060bec60c8c0906964d1a4f8c5b307520e323c0c7fb0be61e02391c7330e5a1c8c2f98a830bd62a224f3c5ab269d277e4d885b30e661cc4397855b0aae0c34181856b0b3617642eb859d06f20ea40ac818e80d715242ad80d107ca26c4580806a936315d44ef497d86961d4a408c4ef06691d4e19a8bdd0fc906d61a5937880d7155c2ad837700d6152406883e5077616cc399872f001601640048001109206d44f985770bae15a41c1881113621d4c66188eb8b561cf23a9c9b10aae0c24983830d06060bec3a98d1118fe49bc4be8861011223aa4d8cbe11a7204dc66648118aae156c1bb87330e5e1cb44d889f713ea27c44f785ed0d6a20443168d46836b0344399872d036a279c4d889f713e20ea42f68c1a80d715242ad80d107ca16cc399872f0aae0e4c2eb85770aea0ddc0359377001600040da89f3993a32c4659875383261fea0dac1b517be04cc5e541b5826204ec66540d18e661cb4068406b8aae156c1bb87330e5e0e4c2ee87310e5a0c3418183d70b66175c2bb8573031e4ddc3a9806b109206d44d889f713e627d44f889c10bda18fc6a147538aae156c1bb8753000221229bbc30d0612226e0b3800502bd1d4e399872f13e227d444d83f109ee1dbc1ca87fd0ea54dd62d9838ca6e709d4356537189fa138a9b7c4a7093e0d0a9b6c35f06554dae31984d90849162e349858aa6b70d142cf53578d2219da9a9c99d03a931fe6408c7f06214d3e0c992eca693118c20a5345844e04729a0c23102394cee22b93398852108a99ac4d917d12db60bd8b6ca65f0eec19c532985fe0c141094c15845207620dec2b9037a0c42608cc1518220c42985c5b503324c2a993c6930b1d4c9631386590dd14c6611381d4a62f0444989c12b02350d8e1b18164a5f310b481d4b498c6a08145a452f383d6044a967c227256f047409592b6a583218c3cc52b7979a044a946cf6f069a35ca944cfab069a35e2943c21b02394a061a68dcca4ff117c19b527ba64a1c1a938c27702c934de10481e4997b118c5de4cb582ae082c5454c8b8ae205641b4859e9913004c0068f809907004c0068f9e98f70dc498f4c778436079263ac6e90dca0b8432d4c7384ea1aaa636c31904b31f84080425584b20bd412a4c6186960c6262dc6ed0c89316622b8336989f04dc08e4c378ade0d8419447f584fe1aaa0adc15b0d550d6e1ad87f5103930ae1a2832889971304265855e97eb4a745d84beb888a108a5f4c633084d2f8e036804097bb4a0c18c4bd78fda0ce25e6c1eb03a92f1e1a28324978b16d45014bc3817a03dc067855e977b10c420a4bbb8c4e1b9a5dcc22917192ece1b1832a976304c40804baf87f60ca25d5c34d1b512ea60068ba780223d425d2c231023d2e8e4278864973f20a419b4b9b8ade4c7c194849f0a0a157a5cbc59f0b3609fc5cac4a30d552e4e25a8418972307c40824b8f8ade15a25c6c1f103a92e2e1a2842906552e2609892ec96f719dc2c3811c96eb086c0f44b7386960cda43bc8770e0d2dc61a8833696db04ac0884b6b86ae371a5b0c1eb16bf1a4c3234b5d909e15825adc329065a0d142148b55866e2d36963841496930a2c0f34b17851a2c5a59cc20b028a2a2a599c1d500fa1052596c1f303a92ca62be81149633101c03a4b1785260c42589c50f0586034a57fc7110c0d2bc61d9832c95db1ef40ea4ab785be03aa558c345066d2aae0f58662954b0d3419b4aa388be118c8454aa1885a10c480f4a91a2ae10bc8154a858276040253fc12b020129f695f878e94e7) (ReplayFast.packedGroup 6 0x19b6397872d0b5a351c3718739199917ce2d5803500d617cc33586930f0e0f440098c428cd714dc2b5806b01a2004c93745f38a6e15ac03580350be619ac4f88c188cd70f4462645f3905a210401a806b0d2617cc3c3877107a2315c397873115660da431d8035136216cc01587330e5a155c2a886e309aa0e0c22585dd153605ec321888686d314dc2b5806b005600d42d9833f01a232cc1b48cb919621a4c3c383d1186114de01a85b3005615a21b4c0d100d600ac01a85b3067e32cc2d58309060626c418682fb19461cc439680690d0e32bc22b8359885a2d7202ac7310e5e29aa028c7db063500d601580d10ab6155c2a88549061a0c2402889f50cda00d42d8805506d214dc0ae8359070215a42b9844b26ee0f8c6218781151a2cc467a4537800e01aa1b4c055006a16c40afd2e3198d00d6336806b0e661cc41868309006a15ac29b859b06d201540ae40358cda00d465d89f5005601ac39987310e5a0c341848d4100aa334c0af819302661fec4dc8a1d137a17ac454833b0d0e1fdc3358d4c8cdb00d42bb802b10a1193e0c9811a867f15dc2b4419581a204ac5419382806b27d4358806b01a21ccc397855b0aa2152401a8703001a004c1f18c43032a17ac5578c550d6a01a426e8aa6832b1ac439785510a92349c54a80690d6a13745474035832a00ac035866d067e003401a463d8e621cbc327403580d2004431e81db002600d46198c55046230b231ec2fb061218f40f2433f85f600ac03580d10e621cb42ad85570a920c341848745001a0044003801307c64c1c03a825718861a1c47688a3067e4c8c39147458a9200ac03587310e5a155c3448b2f00561cc4396868900d6034400685490ab60f8c41f8d268cdb065401581e900d6004c336473f905e1a7c3b7466d8cda01ac18482fb0022095a336c1950d6201ac2a8854900d2091c26e87b90e7d193e2b9865e832b03444da802b032a1fe469341958cd201ac18482fb109a01ac334870300260652028c06b06120bec327884b0cd22134492884b0cda01ac01585750ad216c418182fb0c9e0a6406887310aa21524009805110d6337c3a2828509ba2bf417586931a85014642589250cda01ac38187b900a12496015857510a315a42d88d2c909b004c128484b805615d42b485b11a5a349c327802b0aea15a42d3802b0ff3227c10d8cd90ef70a14948466d80d6147c690464f80d600ac2ba85690b62147c06887310e5a0c34184830305f6193c00986890cda34e469e8d4119961c0c01a8231002231fa336c64f0e621cb401586891a4e27d4035864f002600ac2ba85690b62147c18683090ef61fe402887031a96334c9428cbb02be04cc50e866d135d1fe64fa806b00261ee60c98cc68ef7034403580130d2600343bd47878be61ccc398872d10951dee2f987310ab615241f18c431525193e01585750ad2169c068864f048e086c6918cc703264d7a377c193023d193e035830905f6004431ec01304ad160633a836390c64a82015c06b002600ac37780d117a6159439787330ace175c1da8bfd0f72064c0154195962a00d202ac01300d500ae03580130dde159439787330ace175c03587310e5a155c2a8863d00562ad402a80690c4a1dec03583a10a3e3484028c51f0e621cb455a8051061a0c241b140558e621cb431e8ab500a21bbc035830d0612015467f851f06c634f202ac64f0e621cb431e8ab500a21bbc2b2872f0e66159c2eb806b061a0c240ca83a10a3e1e1c02a83638b0616044de836315111e1e2a885490c5618dc26e8d250e621cb455a802b0c7e1a4c5348d4103be1cfa0cac7310e5a2ad401585570aa2065431586370ef733ec2258924832b32fc18482fb04a2065466a464f8c7a1bbc18482fb0c5a18d43bd8251197e33540ca8cfe8c7b1bbc3dc87330e621cbc2ab855106120bec32786270c6618b431a82510ef632fc66a8cff089633ec1138a7114ee18f453c477b8aca1cbc39985670bae0ed4035851f074218d431686271a4a0c2417d825117fa1cc466c8d271a42089c3498a768c9f1bbc2b2872f0e66159c2eb864f1a0a0e84696464f8f72193c31886ef0aca1cbc39985670bae1c0c67f83a11a4d193e035830905f6193c008824e8c9f193c008806a8c9f1bbc3dc85650e5e1ccc2b385d700d61cc439685510a92193c03486250d1a1dec42688510ff22abc55686b50f0e2a9c66a83a109b91fe642884570e661cc439785eb0ff22acc54a833b0b362a1c2c08ccb1902089466e47f98bd61cc42a885490d6a1fe45548a9307061372426cce1190a089466747f98d6a18f43c38cdb08264afc4d047878d6a4b2463e822519911dee39987310e5e29dc53a8a790bd629bc19d859b14da16046a08d2f1a76337435a92c88c9f1ccc398872f0aae15243c38a7714f21dec381864f1a0a121420e82eb17c229c23bdc7871a9a33944268cd08ddf01ac068800d00261bbc31980690c6e1fe2377c06b0026003437783130f721ccc39785650ace175c06887310e5a156c2ab85510a92112c58e8c6b18862a6454d8a9d151a2a7c1f18383067a2a5c2cd8a810d6a16046a045ed8e661cc43bd85ed173a282c2c38b6498d71bbc39a4b319a5e10b469d4b1d8aa20c4c2ab86ef089601ac008830900261ee439982fb0c5a18d41298787006a1cd4538cb1d0bda29c239acb310e6a))) (q (ReplayFast.packedGroup 6 0x161602d87310e5e075c94b81eb1a4a15cc313865e8977016c0358d2d0b621ccc3978575268e175a175c12b25e501ae03584bb05d60a0c2d6927500b600ac0c887330e5e05e40bd934e893716bc2b442eb8aea016c1758d270d26126c3818d23268e4d9a18fc7310e5e229c18f866085d716b4358805b0aa215243aa87911a4a0bac2c184dd02f6330c02b8a7f1955160e399872f0bba0c7c577449b8b06154402d86b10a92126c26e87310e5a2d6414285ad2562217c66c86750c6e2dd22c1c05b1a4d12ee2c1806a80af12ec02b45838aae156c2bf844b06ed07fe01587330e5a0c3417d81a103fe067a02bc0570e86220225dc7330e621cbc25d87430d6a2d4c5ab858313c512ee397887b0976160c50c86b713b912ee398872f176a1adc5a7449b8e621cb45db874316b101ae035844ba6ba00aa11ac7330e5e15dc25d419580b61ccc397855b0aa20ee45ee849a80d701ac0ca857500b600ac0c887330e621cbc39685ad0eaa349c3d5869316ee2de438186b71a4605e42d792e8832b016c35885570aa2152469282eb09ba120443889791a1901ae0358194834f4a0c18d41958b5a016c015819102161d5494187ab19da34940ca817b198605e46558285110e33640f5862b0c790656399872f0bba2bbc1c98429062d01ae02d8d2700b600ac0c887330e621cbc396869316ee2de435986b702161d5494187ab02f205ec2ee80d119d9016e03585ad00b501ae2f881a70aae156c4d8819513be0ddc035863b0b6615442a48585046a35042f9844b090220345988b62846b16cc4d8806b032a277c0d385f100b61af411a85f30ce60f5c62b42358b0a016c2f8802b0b66065439c81170aae156c4d889df06ee01ac31d87330e621cb42a885490896120439a8b6316d22d9c5b288250a361a4c34c85e50b06021c34d89eb111e04843e28b03059e08d239ac06b0c761cd40d345858be200ac2d981950e72069c4ef806b0c7626c439987310e5a155c2a8854910922f2c2f9844b09021d146888d0f1a3210b43498b9d17422e642c28671141a2c7c0a3926c8e8b16cc4d8806b032a277c0d385f100b61af45e585f30c760eec1a5880d1a5e2cc4391cb4d06711af62ab855b06ee4b6c35e85ab1a720d2c68946bda5b618ec2ab85510a9219cc2f9844b090216ac698882b0e4519ce2d58d468be300ac2d981950e72277c4d885130ce6016c3ab86bd25b616b43a285f11a8d1d5e2d68bca8d7b00ac2d981950e72144c18182fb0ce60a6402d85570ab626c44ef83770e5e1cb43ab86bd167a1acc59d4757877600ac2d981950e72144c33981a719ce346c19a87e5253a4a0c068806b0b661ccc39785dd0bae05ec2bb8b9119751d1601585b3032a1ce4289805b0ce6277c4d885ad179600ac2d981950e72144c3398d1b11d6351a39cc7330e5a0c3417d81a1033e0f5c303467386060bec3394723885a2d8a339c3f5133e0a5a02dc1a7136206544ef85b30e661cbc02d85770ce6175a02dc1a7136206544ef87330e5e016c2ee867387260ea4085928313e60c6202dc1a7032a277c015830d0606063c4f883bb00b6313461d866d86961cf20d3c9b1032a01ac2d987330e5e0c341818723194a069c2b286730bba05ec0c789f1071e1ce4085929d0cd91ce625a83bb19d21cbc396830305f616b468285f30dca136c679829712e24b6467f4673936219ca391c9b10b661ccc39785770bae19ce1d48c048cdb4d6462f466b8d2619ca2f9c63312450da622a8422834f1ccc39785b3111617620cac02b0b6606540d342af87a227c20cac7330e5a0f3c303406b80560c3417d8369055e0da41dd89b100d6065467d89df1a2a34ec29bc34b0b5a1cf21b4c5b300564b6c0d3838d072601ac0ca85b325b6350c2d489b119f6277c68a81b51a7506562d9802b061a0bec0ca92db0069069e18682fb001a004c0d3419580560c3417d8195055f0f3c1e881a4832b16cc39787330ae6175c1c186b106060bec1b4862b05320ea418686250c52155c2a4830909021d5c6048c1108be3092035c5b30e661cbc0358573055e175c1d48195184d0da62d9872f0e6615cc2eb83a9055e0c34181833f031d065618683031032063a035c5b30e661cb40358d430c0e0f5c62940d187260c62035c5e300ab00ac18682fb006b069400581a0805701ac01a8537005615cc02a802b0a6e15cc01a89f1184101561e88c52805714dc2b58035136216cc015806b01a21cc439683690be619b402a8d45032a01a43438d3108ae10b420a8805253a4a0c391810080ab19ac2d580548cd701ac01580350b6617cc06889b10a6e15ac1b4866d0c761ccc398872d0aae154469e866b00d21a1c2258d2f1662115c54f8a99109e26822f6c45710f101561b480d100d600ac01a85b3136214dc2b585f30cda042c94e92830e46221c542810103d607c4095813300aa2f940028cd080ab18ec2ab855100d2112c39c842d00aa0c6c1a285ec8e73336c2898cc88e470da4068806b005600d42d989b10a6e15ac2f9866d0e661cbc186830906060bec0bd85dd07260ea418e8c25085a01a4608466d8e621cbc3968cf719ea33fc2d58069113e1a1c679821b08ae1d5495092e7192a106425a86e31a0a1e7c66a8513256a32fa2f9c369006a16cc015806b01a21ccc39785f3032a19b43aa8791020205ec2ee83a91835) (q (ReplayFast.packedGroup 6 0x163a58fc18b02292c761a6851e962f085c14482528353036c0d48b158176140c0694afd84de15dc089448b86960cd2243c48b0a8a121a577c53501d5038e31b8afd03d2038c16c80e908ee2bba57ec63705be026c0748aef8a52109a0c3c1890306085a0c0c181030e085a55ac42d15671054557d2cd06352ab6170852d0d0a1c8228bc2bd0a2d2aa63d6883a954f0f441c64a9f8b6e0f5c1c64a9d89461a9a54dc46108292a662008a978a4a0f9254ac3a903160112549c57d02251d4e1a68752951f05242b8827b02252a362bd85e0951310b44534a878a4e1b7438e4a83895a12a43a34a818a6229fe170871c94f715f4437838f0652129c29284fd07fa0c424d7c523135d29e628680d294ef14240694a75822a09dc0884a7182aa044a537c357063129b624f848894d710243114a698a0a0c4250ec1110572044a50cc14902212836344868f1417128c35749f58a621c7a4f9c7510fc527a61a6831893c7027c01349df8d262776425858e937b1494295842693730d2c18d49b589aa2fa24d8c82f012526be2508592934309d49b986af0cfe13ca4cfc4ff077125e6217901c92e30ad405b9350924b09c4475409b85be026c491c52f01d523ae0e182b3042d22a621c831a914f227c18e48a387260c7244fd2cd082d222e23092d6910303ec07b83010616063c66b887b8752010a438c299017521ae098811b17ea1e4a434c6370845218615e85cd0a2e21ba428c5d90bb60af4426c50b0dfd180e1ff86030382188a425c7ed107521262028622907f025419c882f8ed61fba415c49f104b14ac188477b8b5a1dea406c70d0d0d1fee36e81e88ff30b6429480b901cd1fde939927d066e19bc08e47f38c6a07923f8c2bf26a11a0e3418c728f73128c3564485893e106c24247a98b6a2eea3d3c47d0c5e108a3cfc0790926028a3c3c2c504ba1f3a3c2c3a126e907360e68076897704dc2c784bb023912c625880ac8f031bc4051475789621aba3a2c8cf138a01ec495474389aa0e3a39cc3b506511cd630c873305ca181a399c6190c151cc627f850508491cbe0238043038a01d2396c6190bb51c262db83a7071906f62d89310805700ac0de46bd80562e6a35ac02b1785132e01584ca8d3700ac58b45938056164a01dc02b00750e5e01583968abf00ac99b43118056157a10bc02b0621085610b82fd042917c636185f110fd1a661dd83908ce70e4c333c3bb071919865b681788c87192420b863fa57e216231eca7d082d17c63d581788b4b228418d4583874603622adc12b0225155e0f983628aa322243834549826e046a28fc46704621832289c22503a9112e31f878902050fd699887d487bb10b418d4363a5420c7e94781d4861b1eb418d425984b20c6a184c3630cf10c0e381880885f7135c1c741ffa5060c720cac3a30719016e114888280af20840854035844e1d62015c05b00ae00d41a2802b03fe02bc0ca41ff80b6015c01a802b181a0ed40cad35d17bd057e5d68784829f04cc08d4069828e044202bc035068a1ccc39887f0806b00ac1868057006a147c17d83030e661cbc2ba80690bb2175c1da818f0b4a06840ca83bb00b6064466392df1a1901a6034803500ae15d439987310b3a04ac02d802b061a0bec2d385af034216946928cab0eaa1e44632806b83f2040a034c057006a15d439987310b360dc42ce802b0b060c7c09189e8806b016c01a8d2080af00d402b805b1a41015e01581910e661cc4397855b0aae0c3417d856b0b3a166c095844b029e0de40d081590b5e06549b385d907760e4c0bd805718da327496f8ca680af053c67492df197d015664a8416806b01ac2bf805b0ab6155c2a8854907ba00d402a815f07ea34b469282850612015c0ff84dd00d218bc96983768613073c02d802b0e621cb41848d1d0c5e324c090868886130fd402d8d2d0b5a0a1401581910e661cc4397872d0fe61a24346856508ae17640bd81790f521e9c95f928f082a075c321864116ad07fe3998869166d057e0e7805b0e621cbc396830305f60a0c14c82970c5a1b8c3438689096a136422b821b257a347202ac03500d6016c01581910e621cb4186830305f601540af82990a2618c40d081ff0d12065410d83bb1a1a2184663415f80b60c24289815f0be10c2602d8cd880ab01ac02d802b061a0bec02a830903410156035805b00aa07fc184c51319b101560ca806b006a0fd418480550afe016c015855b0a920f840cd8a7a861300ac0c887310e5a0c3417d8ce70a2618c40d08cd303fe1a1c34481951a36115c10d83bb0eb101561fa83dd00b600ac398872d0ab615442a483090606015c26e80690c5e0cfc343847d00aa06541f0819b0e1208640f3403580560c3417d85af00690f7602d802b0e621cbc396830d06060bec2b9862507ba1a1c32e85f30b5e16c40d081210a260a6431e80571a5918f62a88549083613722f9c62509e517c628981ff12e11796975811a89774b9c41e41958e661cb40d6406b80b612ec0358d2d0b6215fc0ca8d1d0c660cfc2b485730ccd161610d81eb03c908d62148b5e832b016c67685b10e5e1cb42a88549081e065411a8cab0bca1f8c3d687910f7a161466c86350dca1b8c14a84de8b0b16c402d872f0e5a15842c2828302de1b94082862703e234922f2c05b0e661cbc18c831b072610b42eb85731a49) (ReplayFast.packedGroup 6 0x334e2528342996332c42b28cd103ca4ccc11d824319a633562d68cbf1fb1334e2b1870d0516334c1e788ad0c1e07040cf4cd398722cc610b81850c3a2cc2658cc6b196632ac2308cd10b5a32c44298f4e99a3158c6644cab8ac632aa667c56b1fa133361c68391072612d44534c09871a30241c84cc38aca330c7cf81e519963daa44ec4d517f11c262b183cf08f20d0c1c687090722100c44e4ccb8aca158c26b892717a6109c1e9809b08da1ad2661cfa50ac610b46618fa90b5a332664d8cc7828232e625a8cb89987214c7b54cc19f3632fe1e789f09977158c0a080f919730e4c1c74cb782663f42659c42d085e3d22658c5631ece40042308caf885a32ae20a8807100a49f49418ca7863a19cc19c4c09896a0e4c54441b98e4a06e2136c0f104d92c5e16a8b16818f1ca40634b318b622cc2492c57b12491e1e14f878694f729ec1c64beb87f630221fcc62917d506ee0dd83f895fb09c457e44df8742137a631c5b526291e7e133879e8ca319446314bd58b662f520b1c637084d05860b1830502c122b62da88ac96770dbc59d44dd8c561372405c62f10151cce2d78732890b148c24247358b5e1cd250cc57114311d0e2dc874298ab18b4981480d8c5a20322cbc27f0b2d168e2bb85a2857f0b6c62a403f857e00fa0e2c4a903892c7e2bb8b1e95df0b9c577475785021d5a341c4a30d05073620681cc8e7315d439c44b1850212c2543c2db150d329631b81e8994715f41944c9d8c6e079a64bc7f70b1d324e2168b4da4fe117c5a64c8f8c5634da643c3570635321630c859c99030ac410c4c7f9e8a3e340358ff29813153c2aa83fd06520c9c2bc844e8d3f0bdc182824e89cf13c41ca43f987f2019434f8c0889cb139c2a184e498fb10c464d4c7988ce0cda635c63104920792632c62b0cc5318e15e827b18bf1bfc2a686ae98af140437f46cf856e1b3c37f45a38316044216ec1bf05ba04840cf4073880201d40398047000e168a62ac6dd18a7149c38f4c4d8b8e15a2621c62d037930ee31985689867189424d47fd8fa61ff41ca4c318b5e17ca616c10b10421922613c45f16b530962d88bd49847064402f4c218d8e2e3a60dc5af0c32182260cc62f08f2109a60bc631262130462d79310981b0f5c43d4c098376184a603c5bb0ad13016381867897fb03d407b80bf17e2323c5fcc5b307520e3a5fac15902212eb62b686a10b3512762b686a10b3900d622f803484db09b424e9354861f18c40f48685061d1f0e3e182328fab1f54409846892ff2eb407641e3848e18c40f28631048e16d438681e30d124c0c13d84a30ad219544bf86ae97db18c40f441e385162cbc15e81e297cf09bc12b4be588be2ef2548caa115212f8628187f097bf0a240f34bdd86962e7a058c279095602c2224cce303e232da01fc03f14f1071613d86570d5d01de0e28076888f111c224831097ab0e841c741a7834e0cca5e9c38f07f60e425e5c5b10c4e1bdc3744bc9904e1e2a5e1c3ff0c4521860c58577163e0ed42ed88610bbd2f06314833e976f0c6c3ef8c95154d2ed62d585609743249c26b8b9d8ace109a5cdc1e704de07a25bac3a30715249616a8115124a2a2a415c3fb0c661cc43198be91056109259dc43d263d2a9e2178416913b18bc264847906224dbc211487b8b6e0e42405c291048607a22a5c75f0f19137e3c28525071d137611d820303c503e62a9854b10f6103c07c84df09ba202c605488186c215bc2cf48378292167a405c0fb01ee010407b80f50176062c141829511022dd4654405580aa1faa3f3c7e7100d0e1e19c92c7082503e61c380f907060eec43d84b509022f9c96b846100122fb21c3c80b01f20e0c1c38aa709022f9a405c0f90706301c240c0fb01ee010a00dc89d0036235207cc80b0ab221ec41b800d00120c2c00085b309020c1c00581650aba0dfc4f880f8915b1c3430340f98ab2103c2a5848317da301c23080f906a22f0207cc0fb01f222b44898b3b13d9225e1048a8a901703ec07a883700be06442d9848101ee325c60b84db01762ddc69f828302f616b440548718506075a41bc9f117cd120643889f109011cee2318836890321ec07d80f5096a2f9c006800100be06440058480860716a418144818012301c5cd840f0ab2152c240873b0832201c93e9273184603ec07c8337173a2f2400e801f112d2e765d28bf88e772e7468b8c791982118c39d811a973b2e6c20c880724e6046c5fc4b9b88be11846434871a62221ec2a9854b081e18b4270862d0c6203d407b830105f221c25ccc461044a4af25c8c34516f304ac2d04781800e156407d855d01f20ddc3c08036913704c4636487b913621ec183830106160be460884d717e121ee07d80f710f52dde07d80f70081226e44d8c3e96eb03ec07b804102f6318c0f78b6d943e075a44dc89b01f603dc0218c0a96d307bc0eb4b678d42197a5b2c62f0ad1226e605800b0002003444d8b59876a33aa44dc39301f603dc2ae855306260ee4020817b0316226c3c787ad06322f641a68d08913733145ec8bb119511e06183830b113514863c080ca85a7148416980d696af15b435085a096a718ac0f24b4fa5064a7418d807d02052cee07d80f90256006401b8bc0834f069c3f24b3786ae0d2c5ea4b3187521774369838e965f18d414586e495530d5c349831b1552))))) (q (q (q (ReplayFast.packedGroup 6 0x15ac3aa8791000e360c0988c7e9a2f3f8c6288f5a9a1b04d41c38fde99bb0e1c7c48d171f39334626c8426870f0e1c09a8cd11a1a337269ac09f0101337666e856302820e4c17d856b1a323dda686c89d19f716ac2d68ffc99bb104c6868cdd1f35334609a8d230ac21eb4668856b19f63e32682c34d063533467c385610fda33ca1c3c1351a0a33447c48d171a6a3f7c2d583870ad61d543c880111ebe04cc0358f329a6b3f7c2d5856525421d547f0928f25ce114c7d780071afe079409892869a63117c5ae4d179a2e3f32668c1351a0a34c46688fe91fd616ac95085610eaa20c43d68791063634d432381030b0e15ac7f34d3782620472668c13519a216ac2b58d0f1fe134d60fc8f429a633e2c6688d238b563e3a682cd051f393456348864699bb15ac66e8fa09a1b15843d6856b06360d2c7d04d059f3e104c6684ce589fa14141c744138b563e8a09ac4131fc2104c66f8134891704cc628438780223d8a09ac48b026a104c1c38fcd1fc63e7466782310ad63f74099811d0f361eb468a4cdd8ac21eb46824ccf80223d6a384c70916bd3146118811d258225ba209c387082632fc6224c2998a210e46144cc1998232cc7f54cc1885a3372622cfd508723cfa209c387026a122c2b28cc10826115c6228cbf1faa33946678f590006109c6be8cd502623432667c4570aca08c46678cd5084d333e3aa92e7023a04cc6674ce59f9e118c7ac8cd119ca105c25a8bf899cb201c4029273253a000c6be8131176205ac08d44139982104c6728bf919ab135466a4ce58ac605041c9838d05f63392622ccbf1fad104e2b18d31188a158c2098d231fa9104e2098d351a6e000c0088d7d02622aa46674d37997e3d6269ac415100e49cc0ba8ba48827158c9508141192a0e4c20984b5071d34c67eb8fed1a470f3c1c8838d096a0e4c41a8412870f04d4245838719b2348c697ccdf1fc134b62b58ff29a4f148c2444d23996610a42b28ccb1a463fac69384570845349e2b2856b1fe604cc1a5860d0436089c0f28fb69a4732cc21484391a46115c2b28d269a4710e4665856b13e20eec19c87e5103e348c7a24d2788463d0a692c46f0845332e7ff84391e952e4e19c861387762e4c1c843878c260e1c6658d178ad630d2665c56b075227c41dd8d1d069a0d2c6c18ff51fce1d0c7fb80031ebe119c2d68cca870f15ac1c38d171fba0d2c18d84ef24fd348e099834b264d345e7ff8ff51a2e33fa1c3c56b0ac60ea44f883870776117c7fa8d2186963476408831a9a370c6c2778336870f0e3c1c684b507760e1a68bc1f91e95184e7d38fa50ad63e841a5831b0fbe20c45af81f91e7104d62458f91026a3e1c65f8f88826b338c7c9856b1f1a1a4c7c085e3026a3e221f8c34b192504d62b58f8d069633cc3f29283103e208418b858f0b12191409a83f10c2613dc97b839499db13543a1882b0721332e11885630ac21d5418487ed25ce1c0419c8ccb1749329e2b187ed0f5a329a245c48b19da15ac7c48d1719b2343c7f984391e89336666c8fa49a2f15ac7ce8d171f9934660998d119a224bb268bcfdd026634543ee87e30f5a49cc3c88561029e05ac0804d15990e344e0038d7e9a1f04cc68781751a231d543c881690201343e099814f25da1e4c94e8171020134363aa879100d63cfa682cc87000e35da3cac795082933ee64380071ae933de23c84228a274c84049445383e2144a228c4530a9a1142676c48b1fc215ac2458f9d1f1230d466fc4391e8132ee08186410b1d30d67ee8133069630d412c831b02d61f6a655d2eb020530d61a5814f185f21b418d4b3188c22f72384c8310f19122e5988cab091630d465d8709185e33544f883cf1fb20a1494d47099faa31443848fea986b30d47d887091f59122e6558b3119da122c44e853797f2136c7ba448b8a6e40042d685610fda15ac4f8848b1fe514de67b83a90ad627c41dd853703e2337c214843919f616b47a64cfb83e215943aa85610f221fb408183390266115c2118fe699bf15ac67d8cdf19ff04cc1a585a499f70eec2b292a10eaa158441887910fda1924323810506721bb4348817b08ae1a1c2ff85dc8a6f3eec29b8fb299ef3e0c7ca82850b5a33d694a8f3699e715ac4f88f8d09170eec2454ced9f023e947cb8f9f113a3ea4675c2850b5a4a6a674c21b19cf1a443454ce388723cda66cc4391e7132ae6558ce317f212d426d8cd90ac6105c4029283063a0e4c1c68ce5879e3dc2671ccab19aa334466cc42d197e3f52655cce319ca2fe426d8cab085a3dea655cbf9096a3344655841708ae201c62a927304363362672cbf909b63daa671ccb30ac60ea41c7838d096a0eec6688417100e15ac93e833519c30d2c66fc5ad1fed335e1a681310b49332e1dd81910c1d0e9e1d38310998718fc3234cb188c232aa598ccb11662330a65dc89d188b32fc7e74c2f9f0e30bc3848f8a9663159465d81e5266608ec1218ccb19b60a2c44e8c451661332e6658cd699bb10e47a14cdb85360ea466e4cd79e8610e47f54cbb8aca0794999821b0476090c66b8cbb10a622747ba4cbb8ac6336c1c78cdd0536135c05b8fef0b5a1d5465d92e7023a04c410b8d8100e2010a66ec2ff05660ad40394cdb87260c740a087dd24e633660ba811e80e7158c1c7838d00e6012266bcf8b19963da2658ccb31961) (q (ReplayFast.packedGroup 6 0x154573cf890ad630d47ce40558ad607ac5fc84b500aa2b9c7cf8fe719fe3f3a573c1eb113e3e6c7e881330c7a040a44fccb1113e0d2c1a68ae59ebe000c6c1405597f212d47c58f8700aa33ca56fc24926d12b7622f931915b34aec20a4995869a16924c5c995063904d64c58134958f16ac3aa4a7f96fa25ba4c5c4290aca3304212898b1fc210a42b28cc1084a337c4c5ccc109ae262a4c6c8291549262e79a84391ef52626023840700810e9e1ce83a68fe31fc402243699ade10e46c34135826a004c1b4405b8d26016a4c3cff5190e36224c2c6d3056e1bfa452c5610f5a229418d49839ec63d7c7b28d71104b04ec554473f93e20eec2b58ce11a391ad62d58fde8b0f0e445e9882486d304d40078135176e15ac1b48d270aca1cfc2c386b5084e34ec2b583130aca1adc24f878108aa1cc428485071306188c2ee817b020a1e349478faf03ae0a0c0608f729307061402485dd00e20df235ac587176e159435a842691ef150c2a284548f03153c2aa84548d6b161c39f83130f02127c22a85430a9e0f8447b86b51ee5260638686e292e71d84041809f1afd1e065db85870d6f159421245cb8aca158c30385c70dc5161e39f8135176e0da42b58d271a760c4c2b289870b0e172c4c58b17094e12a49368f5b24de3f322e5cd3b0836148c24492751fba12841a58acc8b0f34ec2b583130aca158c3c0898b09fa2c5c2aa8545094e12ac25483e115ba161c668800500ea23dc35b8a87016e181c2e485cb009123de2b180eb15de0b8c30746b79a7602ec06686ff12e61adc7aa82851ecd1ade47b88c91302260c5608a7f0d6d260e19884670b4a3fd409d8d8893033eb43bd8fd88d6f23ec5738f4115d2027c35b8d8a92e72b245638ac513060cc47ac458787c234ec2b1937101ca161c543860f0c0e06642e485cb052e0ad4024800506f9161e2b589890e263d3c47b88c90b0e23f65608981011623ba2c3c25304e22b7c47e8973130a26342c383311fa123f604588fd11e62b644674adf959e2b9456c89c693072b244c1808b11e1039629480e48f0315ac20d85230912128456680050f0235047e84ad98b0e3dda4c4c5650ac6181c2e386e4930f1cfc09a8bb706d215ac6938d3b062615944c4898b09fa2c5c2aa85590a8a12a41f0868b0d0e092c56f871f19a23dca47bcad9130e022c47b4adf8aca1a2c11e824b04362034271800515ba085c03a818d019a01241c9831d0fc62bb47d74add8ac618740cb860a9317159421149898e7e04d45db83690ad6349c69d841b1fba00143c0c31306f62b341a583571af91cfe09a8bb706d215ac6938d3b0aca27c45fc84c909ae039439f8add0f0215541f28b37131212ac7a788c99192262c04488fa93132b6c4c4808f1e9d2b7669d856b0912106c2518adf15ba3f547eb86931fa11cfe09a8bb717f212fc4f8836909ae13242b58d271a76159439f87810aaa0f9459b821b0d1631262548422966f2fe44f88d3b15ba33541b18fac95bb0eec2b58d1d114b0d341a580051b051e061898b168e7f106c236878108020ffc1fe88a515ba2b3439f834b1ee11e06189837706221e045668b371891349e7c88f871e6e3e347c1834b03e60c6c3f187df0f5a1ef4418856103ae192435c8f89113a3e521b4c56b0626159464e800f03ca08dc1c38d4705aa2a1c3548d4d1a4e21a47fc84fd094e15542ac8cdb1a8a0da47db901d24da49d49378f5aa4eb3f5c7e98fd10b564a847ea883116bd49be2338fe2a4db2b3c9368ae49a4f15ac2b2800f070e35340f282370d520c4c6a38c9d05aa349c20d84a119b6407456f8acd24db3f741a58fd50d263f5a80ecf4103f23f827dbc5630c3a181a6a6cf871f1a3d447c9834b08ce346a464c08f011a232258bc4231a9a109a1b4c2d5042e2c5c145836899b7135426b8cda9e930b8c0754d278aca003c1c38d271a8d34ee69d8f4903de3eda7fcc86902c6353627e84549a97040c18fc31f0f190da627185450a460da26a3c163084a127c22a8543091135161f085250a56058a6a1c18d030a085a6a0c34d1b0534fe29583e4976f04d40098bb69a7b20c43234d3b83e207e479d4bb7976e3f6c7e7856b13e23f9c665c3bb1a41227e44f831a976f04d46658fd51e922edc2b58ce31a73003c7b14bb78ad63fcc5fc834b096a2eda665c13519963f342b58ce31a1b003c7ad4ce39536338c7ee4ccb826a332c2b58bf9096a343479f8fd103f234be55388051a334a74941882102060c6c2c386469a1b32c40078f331ebe2a9c671c34b155d32e618e8cb9082d332e7c48ccb022e3222665cf8b1f0e32c40078f50985309fc3574387848e079209ac135070e34bc63f8cd9198230a46718ccb08723fe42d48d0c999722746654ce3885215946718ff92542218c211845708f211ec7ff8f6304623014686c89d2001338e214856508723d1c95088630846115c23c847b1e963ccc1188c05113a3d32614ccd9113a30a466584391ff216a48004ccb9e8e16a47a64c29913a10a42b28ce31ff24004950856110c61fb42118fd51852158c22b8339066e0eec1a68391071a361c25f84c9073a000c1888f6308da332c1188c0499c710a42b284391e8e15843aa87ed25ce108c22b856b13e20eec19c8fd119bb064c0a74c7f99c63e421c3cd0d0b560e1c7c48f9d1a320e1c7c48cdd1f3a) (ReplayFast.packedGroup 6 0x4f5e082816d03ad41be2d585ad20dd4f562d690caa7a71ef49e8c28503ad4f3e3d68c86a79b1c84371406380c603ca2a5c54b02054f2e2179392a79314b438f50fb845243ea61dc5b518754f061128229239d113635093c10cbe141c226431f863e4b8a9c7d38f0d0d1e565d284630f291dde3bb889295571a445554c05a542218c60253c78a121cba9e2c62527814f0e2dc9314a7831a8433153bf883212d41c553bd819e1cba9ddc09f03d6020a4f9c357026e321c4f989e2909f118c42753b98d421a1a980c63526014ede1d38311098e0e2a984c5b926114ec6958823124e61bba2adc55b02394b1696293b0a76b1b8c9d9c2db0e414ec6112836305d604729d7c6650cba09ec3dc53ad8ef6448287dd081044a43ea9d5c5b918754ea62b2847f0d154e9e3ff8772a74b22943454211875e08426a0c09f1a814e8e2b58f06a743027c0414d2f86ae278a696c5731a59332e1ab8cca886b04ec97143db8ae634ba1e5c3db07960c421aac355086a0c6a9cfc4db17f14e7626d838ea73715cc8e15399850a07625d1cba312dd4e5e95f8864a72b07ac1b1539388c62d729c8c19325c14e3e34582e113e94e361148c04a7170d4404f8137004d4dde2179376a71309d4357538785b2039a9c2c5750aee453a40ec7ff10394bae9758754a7071bb432453818aee15cc2b591829a3334643d951d38ae615ac8e9416f820a05bc0eb525b8ae6496a9bbc5730ad641b29bac56b2231493e2b58573249d4cde2bb9336915f22bc63c53678aea3bda9aec56b1e394d562b98f20a50b4a140998793253a4b8a915c5752455448e2b5857322454d3e2168a9aa58f260c9638a9aa68f1d743d953378aea3aea68ac8211a294af621792bc81a3260c93787e5096a4a0c068838ea66710bc2168e7ea0b715dc82d53318aea3a3294fd29f03ad4c9e0f78e7ea64715ac76b530788622a6a4dcc42d1371114e22992ab25094c0e95581d4a4b715ac92d52f78fc61e443de810502da4a5a979c131254f4a9c971410d82ca0432975c79125c54ba626d8390a5c707bc08152df844a4b6e09892d7a54e040a6a6c3931a99199e1c9866706694b561a587ef0fc60cd43398c609f6f13541c98fb6a59b1a442c752c98266040a915c5730ad648aa942c1332509434e85d856f21a54af6216906ca50b089408e527583d6040a937c46125aa260a4f4c42d0281204640889e8a4db0d2c6f05241a28604dc8934cbb827632ea82dc5750ad6454a80ec34d085a34727fcc3511af52e1e1148b869f6f0e446a6c3bb12f9351e0fc84311a81152e2a5808290ff1ef443f4d45813e07e4218813b1a83020c2a5806a9a5f15ac9204d27869a22a2691c79100d5348641489829a2f0d344c3c42d130d33ce580898299c70d34217898699c30d3419a4cbf905232fa66fc42f19b704ec04f8357190e27cc0134cd9848e1a2a66ac351199704ec4f14cbf88c20ce263fc42d085e416a3f3c4610fce2a6a625c3bb1a392ede2188b5c963310bc573c34b130f0c6c277898388c20cda286c5430a9a120a039c041008a14349a8405580aa004c0394211876e0c4209ac52526e101ce02a81350aca01cc10889830852108c22b847908f631fc66c89870266345c7f049878ad63f724c1c13500aa01cc10881eb130e2b9c003856b13052b9e1088f9c930f04d40398f8904232b9c5fc4073998204d402a807304223e742b581eb000e260e62285a51fba0d5c6bf4211826a01547c48073998215ac65f8bf9096a07ac58c8bb7000e01cc62281030f161e3c93987ad1896004408e821b0422260c118898684231594347868b057e09ec0f4821098970d044f84c45826604c46c14bb79f4a3e842098bb696333e2c6918c9a86d3010458c804680ab04d41b48054914b09ec357473f8bba0df402243698ad61cfc2b288a508521094211845703d631fc6228ae7000a0da41a683370fca4a740818f41027610e47f94ae7842a01cc26b84d504320bd41378ae6914b312c4528fcc99630d5c65848a58e7e312c2b58215001e2294665821904de329466882951ee533462d68fe499970c4c2b282f305760ac465282471ee6351c05d84cd01d532c609d85a498971cfc0398c4b17f1329e1a58d409897085410c82f5046e336c652407387520bfc15d818d00e530e61588ca493130aec15c89891871311e2128c35084d30e617f82bb057201d40204c35893e115239fccc10e7d2abe3a7878e8e7f1cfc5578fcc976f34640854b378eba020a557c56b0e7e003c7ed8ce31eb5227e12381288e7f2fe425a89f1077615ac0f5873f1f0e3f547e78fd11a5e3cfa39fc89f1a423f9a097ca9b069a2aba02ac13500aa04bc39f8fe10e7e337a573c29b19491cfe2b28429084a07ac26a8c7f15ce1cfc7cd4ae78aca10a4211845718fe07ac2b589f107762cdc21c8f3906721f9494e810302663d12097c13500aa04bc7c38fcd18723e6c0f5856319da1cfe7ec856b1fa204cc081929d08b716b4085412f825e2b9a1fac34b00a104be09a805503d62edc2b583a913e21d0c1dd8b3707ea33fc66b8c4b188e360c0018f5f0e7e04ba1facd211f4104be0a0810b0ac24a749418821194e040c18d86470c92119c22d8465025e0d1c34e84f707e92ede2b589f119963e3202accc100a92cde7d28ff302660d2c08189bb0669015609a80551f9a))) (q (ReplayFast.packedGroup 6 0xc1e5bb83070901063e0c78b76987f18cc0de4049831e0122605c0f501ee02f2422c8450f690c7e0f7831e97fb16c49694bd9874202ba4cac42d13292d6607c80bc932f0d8498f46e18dc22eea4c8c01f0105260634488cb8bfa166a44dc62d052d2256465808f12251f1e3e38b05011626423e3c08d0112265a2e2c1490251157634984ba8ab316bc5b2418f831e062c60545538c6a0a5a185c5af067d0c0631982978b620cfa0c7c29706160c04240818e852f0a5c180830b16b2063a1dcc1d1023d0e0e316898085f3007c44a4297860e154c2ae831307720c042e285d501ea03dc17c855907062ff405e829b26120a5a2acc0f907210c1e0c58393075217542e8817b060e000461f430799520c1c0098bd9062615642ae83791a120d34636812b02761f1a183cbd919520c1c185815d198a226c1a283570f8f167c68f469d8f8e1a72a64c7e30fbe1eb43de88310ac2075c35c8648944315c451054c78c620792a62c1c302c9530e34486db29830b6c14d54bf828a0804089856503c952f62b785a0974710c45d146ad95061ab2a5dc3450b41212e1a8858f10960cda632c2090af63192a5cc34b1a35521631b82d9290952de3ae93a0815b129405654b5905e0cda61cc24718725172639c4ad18e552ce29381629417058ca4b849f0a5612223dcc489162d196e31b865b28ba07141048a0b10d1196e35687b9189112ae390865b0a5a058a252c4a50956108aa58c6310d12522ca57c4a3114952b602683769a670a1486c4bf58ae22fd240bc49f0a0e0c423e9c2bd0dfd03a6073800901d1083e109820f0c5215ec32e44bd8fa6205c25e4cf98aee0442677c1c3031d31c620385dc98cf15f40884c5d98ba33bc63384391a6531766388c5d086233e2638c42d085e31c2a55c509089d52a615d80d2a94f0aec53b54a5888651eaa51c815032606baa50c5af0c3a21425bdc85f24e649f422f822716f649fa362c7710e061b12a4fcc4f026e4d8469748fd919223f2a4ec56f06d6167aa4dc4fd0a4e0c422f2c1310bca040a0a5c197029604a2a4cc637084e30d4a4bc637084951b6672946ca92b080411d9482a92715dc2ec5491841215ec087548f84921a3aa46c7a708fa09246358003108702c404e46c58d8a21f4421548b8c62091c3474be7994a2f9c64e52f9a5f2468c8d48431205d4be6a4592f92069522e21c842f239952261dd8784a90f02eca42c2df03d11f3614f87cca90718dc0f254818c6218d438d47cd84ca1f32a3fc2ff26a12496315820903ca24940f34b4f8e9204c45a78026a8fb18a42118579135d51ee3148424824f1a84312800b024e048c344849d0c020b940e081a4a8f307543da927d18f116fe2df8a18a8ef12b43534aff87b22bfaa3ac0430802013c3974c8b8ae2322c0ac85bf022150ee2b5943aa8e7176c2eb9471858251be28386fea8db127c2c349818b6a2602a35c4fd093e148c18849af86560cb44d7842494d30cac194849f14d122864508318a8d30e8c1945467885e40a29fbc56d27ed51962b88568a8c70f44974405980b2030aa30c3d7199950a611293f12851517e1a681310c1906e628d81b899db16e46764b678ada2d9aa04c56d281151763178386990b15ac64244df8b66137a669c1930b564d7a257c4af19a5516e22b8345068551661b28592a8af10bc81b53eb822a4fac08854558c4e16c42795453885e3d02a28c5a7067d513e37b86e2a89b313ca25c86d190d51262d38754a88f04cc9be53ed844a4fb2a22c5b9177528860ac81129147075451087bb02f61eb44514cb9901e1f8c65c5443896a21eaa20c1f31e7d4186217842d20c150fe1f7872a96cf18945b353e5a7ca4d6a98ec6f7263950f622f9433106950ee30c859a8ccf1fb4333543983f24fbaa1bcc4b106950d61a58b54a8670eec39152cf8fd61fbc94792e7259d156e22f855aa6b749f4939833526b6046aa18c3910daa181aa17c42d16a950ae376942aa85b203c3f1842d197150ae0bd85dea73b16e49ce52e98b724ba2a14c225284f4ac4948927302e6047a0b7c78f0f7605baa12c12b0c1903461a580d096fb2df433b455b8cc21054403880f24e61ef42ad9318a8470d2c099860ca8430d14a0fc6910b41507611292b695b3064c30a47b781de1eda2adc1eb03a2156a3dbc0f10101198622f8ad92545185630a81eb03ae1ed43db92730f4a198408d461582260454095817b0c2a046aa0dc49f0d1550660898115028a060295dd2bb154d505e2308b5ca82b16b45ae541388be1052a08c3d70e65503e2db85e0a81b16cc37a540b87ae20d2a04c6250d421972a03c5a70ad150160ac85a2a80716b491d54018dee175a360c7030d814ffe20093fd839201d29fdc52d0e314f6e2d993daa7f316ac2d690d4a7ef18ac2b453f584122c7a9f9c6190b3d21fe43f86c4a7e305dc0ba92e0a6b704ac9ad53ef88722d7a9f6cb1f0b464fae0f5812b25514fa61738720a76316ac9d848a39146177a9f3c22908c6298a602c5a918094f9630885f8a7c70e4c2d9838e941f283c59653b58dee4ed45e54835885e0e341c88393096a20d28e0c5ab238120d641a8aa6a7c3027c049444d8c4a11329efc5ad1c6549862d685ab24c149362d6924ca7bb14042eb53db87860f3418883a5098e0e3a331c1eb259a198a9c8c225050a4e429ecc7910f7a) (q (ReplayFast.packedGroup 6 0x1c8c3209352915f0ea4a6948738b8a0b5416f80ba8f0f548c17180ba8e3708a4a3c46db828a08f409446cb8d26119c11488ae8c0b091c977437d8b5e15dc4f883a903162a541eb837d0bb5180610b818105cb054c088428b84ae050c10b425385ee08fc0b241c184a60bcc1094121846e0b9409081c10c0218140cb821705660adca4941c18f0e0b94a40823703821c7c9e4871b0a8a091c66c8a19191e1aba0e0c78705ca048414581c10db61b2ca4947c990e60ce2090c2e5046e0484a40878703ce081410b81bf19f104861728237032e085c10281e705ca08dc0cb8217040a15943e4812103c11f2611b8197042e08140c3810e8f0f0b9411b818685170a2c10b81a1046f08dca5f429f8aaa4caa143c5a90ac1057e3178479162d035e14f81d10f0e1f24143406580ca057c06b426184c2023405146ab895a1aaaaaac3610ade11e43178343132e0f2c21348eb85aa0454089827111d51ace3598644a83712a4a0d5553895220329a3c1d5268e4e82aa8c3b501b1533621494cc933b25ec4ce8c14aa9f18bc2128423097e11b4188554d89ae0e8c1cc839f087a0c4415a8a798a5e14cc5d042b5818602f415a8a7897d72fe44f8852507522f642ba8beb009a129c9a18310a6f706fc0ae82f5033d0776349937a83b7076c0ee8c74aa97089c6275549874242d2940c3a1153d204e409888ea22704dc62795490b1d31c65808026881b10346384b6b96d60d2c9404b6b96d6444aaa4c21b0d22550a16cc0bd05b20302aa3c60b2a56181a5e4c3570276040c5e4858eaa8b089c2ae55438aca11f4345554188ae4ce418d48a1869a04c4450553f86ae04ec4504d4da5d235349ce46738fda1eb419a8673063120561a58814861b313c25d879b0c820c3240ac3571c411dce40a8772aa73159426b9539084d54f699d896eaa77015c323404b809602eaa9cc5650ac6135ca368424aa6f13542124c2b96ea0e8c1dd838f066a158c6155535884612fc01d553382c651b4a4b453d92f6119c3f58863271914e605c80e32919148629e85390a411bc637880ca811f0b9c0475531856e0a642e392f0aa5f01ec27a8520aa5b1c342da8608898b16e426246bf8e4a0a7c35f927a85230a4437582e103d10f8e29283e2aa570b9438e552983de07cc873552788820132a2dc227254d28be216841528b60c6a1f4c51d07d2208a4bbc1cb0b3229aa43bd2fb01950b1e28a887681af0b1c06b4975918e236c03d8a2e918f01fc03c88e285b30b64075408f8a6a039a01ec4070079022e463808b11ae023c468408b8112022c4ea48c792ee231c0468974814f099c05355258c5e11d4213552385620b5c10b55218c62126aa8fc619035954763c2857517aa157c5ec551b887a0c425cbc563172d0cf619e83fd06fd54661c6855f071d545e414927eaa2b08c42338092a8fb1114a3e4b87970e30529f9c56b27e5544e25683fd0621490692081310276466aa88d01b026e409aa87cdff06963802a86c1331b2549b66ed926d1bb1542e1a8835723c1542684f90a708be428aa83ca0709e227f2a82c34d169d0f261e48310aa070ed41965501896a0302a7fc193037553f608287e1063553ee2088cf1087553e6202859a95232a448a8917b08724092a7bc5ff13e948260fc8e70898b13141c7506da0da07bc0fc9208a0db41b40f89048814f01f405354f59d6a0a1475154f385e2185c06554f18bfe1b8a5d7c27901510f2e29284fd087a0f2c188855f175d02e6a46847d059a02e40b154ef8a5214bc0b14b338f6a201c59941d3844e074a9a8c50f05864d42a76cda11bae37940f98d909b43368470581f91b2936860f881ef1b4153ae1fd94e986d60ca209ac423026a109aa73c62929cb11144d746bd8ade0ca41d686bc862f0d2c18b49af935e108aa71d2e50235249609b8aa88093012449249af809226ba534c04914d1205e0248816a8db0124a3645878092161aa3ec04928f9526e024949aa8d70124a35545980925162a0cc049283108460248210a7b701249ed53b780924eda1e5c049079533b60248cec874f01241d34d438092350a223c049088d06060248180830f01240c3482b809220aa475c04911d529ee0248a7a8057012401546bd80921af2265c04909951a6e024869a8b2701242c9403b809200ea1cbc049072d157e024855e8623012418842178092085aa70c3990719537e1d085750f0a0cf41944c0b874201325f6c3d10f090b361248bec80ef1c9416782cc807b00f403b4bf198ce15c465185d10b3d03ee0c181cb18cd03e62bc85e081ef16c498a404981f2012207ac4792669012660580f501ee03ec02483eb17e1537625a8bd4809303d45f883b50091536e1e78784a9b315d49804c038aea318a5acc3a10b66175a240c5b70ad10c1e21492c6831f16dc97840f581ea03dc5ac8bf1060e12040c78c028903300c1d48480809303ec07b80488ff718b4a4582470ff54c762b9931ca9af1e4493a4481890203d407b830701f202f45f844818902300aa6ac6290ae606daa69c5b30bbd2f1e20b833508522f1aa68c57309354a9695280a2984b135461254cf89ae2f52a66c3450e8d532e316868a98470eec611531fa53a01aa969c4290e8d347e21488689a1304c4081479d8f3a047a662c7eb10c625ba654c5b3171d31b62ba85de96ef24e445c807d1279) (ReplayFast.packedGroup 6 0x6e4481417f80f205fc81690272056407c32288590f5a4afc6438417096e0fda140c0ef050225d415382ab058f2a44836813302764be400294ec854f237447488e111c6237c392851b059e096e27880c987de206a03bc0d70c46178c2e787570ca219a437f8c5709d21534283850f0b2e1abc087825b00ee032445c88db11ca238c4738975058d03260648a5f127e28c452e8a3b059e0a9c4ba851505db4bf413ac877111903262498275146624e451482a112ea032213ac275127a25045bb82c7882205fa13ac493054e25d40bf8275055728e409c8a5a84eb09d42088a3c8503268c4d689a5135624a446689a9118e123c09cc2a101931ddc13040778b9a173c62b86ff09d21534283850f00ee096c17a810f0a8619a40648139139624ac4e389bf138a1d1446787250556146c247808d050104e609c8935126624c445b841100fa05fe812906903e2411a09cc2a50bc604e403f80cb0ef21df43bf888905a21ffc017817f11a2235c46c82a1859e1c2a0bfc4990146021c04580eb001a52b44f68261139d04e60778a0913a6281c50888d50a2a0b3c04684930e4a01e4290881a819317342e78c570dfe13a4283850f04b6043c2f181b102721c9406482a501fe0a84077817f0f624cb430b87cf01960b3c03f807912050a8607f82a50362178c1968a9112ae230451a8966819319a4064894d1296252445d89430a2a123c20882cf011a4bf44098468819303bc15580c90e4a096c17a861705e254c431f413982722bac5708ae9129e23fc561848f08221444155807b011a31a4140c5210e5504e60d880ff027225b44b4896b118a104403e902482730a940bf87b10c2e032c03f8079124101de0878077170628044b28ad714aa2e145c080ff058d01de12d810f0bc601dc516893b149e294c4d388c714a228dc07782a7082206e4812813920c901de14082a100ee251c4b188bf12aa0a9451a407781de0aac1768ad5157a2b4c47a8077091e01ec168826085db0aac077872501fe0bb45868b7f059e01fca7942ed81de06e45878b0b058f01fc2089024854327f44e189d1125e0a9407781b885030bb40d889fd13a227ec49788d304eb0234247952e83f73b1c9938eec81af0bfc1828c5e814f16ec62640a58b8e0294354864b180d02962e386ed0d220c1417e825b050209ec13f82750c4616ec2e685cf0bc615a4087864b28ee1a9c2a6848d094612a437f86cf064a1ac436386330c6a1b3405380a503f6035c56589cb15a22b5c5758ac315c22ba415082c503620fbc27683150a22104467887d681af0fa406b8b0916222cac5908909058e2c9a1f4ca01143628444fb8a1711b20b1e1f7831500fa53ea06bc1b101fe035c5a28b3d16a22d2c5a08411062a454206bc1d1058a328406b41fb81e2242447f88d9121e03fc0e88c9e814b07ec16380a507d210ec33884491a9110ee07888d11206241c07f841119590fa6152851b0e4a0fa40d881b909d62bec57a8af712020fbc18a807d087513ae39282c90aa21f321f4c7250a761c1c44888930fb206ac1f484eb09da13c450444eb93fe13ac4fd43e98e4a208c1f483ef13f2180c4d9453b85920b3c4e640a58a361c9431f8707112214ec05289c9138613b41f788228a7703c429d853f11de23d447c831519f902960d8851b0c7e1c1c44987250fb20a84478801f014918fe16482cf1571029628d87250e0e223c44982d10fb20294150808d15710b1e39282c7036218fc5718ad511f62b2428a84ed07de03c416482a10fad0b1e39289d513fa541c46b8a13059e0fbc07882c68c7f0a940d880ff0c7e2be459189050592145407886be8c7f1c94167863f168e2cfc486851509da0fbc07887d68c7f074489d9147228210b420a863f0c8907ee3928915160a2b3c5b18913166a27b4078807d036203fc0fd49158e4a146c48a8abb158a270447982cf054206c4078927a922b24544ec89cf13d648144f74915854a06c407f891514562c0c51a8910922b2c1c48a8a3581e206e2515c51b082245f4656867115e60b2435f40a7814e28fc5198a6114be29545228a4d14b60744208831523c9029e0538a35148e28ac5248a41240a292a053c7251486239452b89ab14a2297451880f1003e13c41f78515177e029a521ca59148533f628d8725059e19c467e881a9487293c5298a37148628b4902c4110ce207449024a598a361c941f795791472238c52c82cf0ce203c4276881aaaf30fbc62e802f09e22072abbc4a1080611d4a04850b062155d625084a3287555ce2a38555090513be63084ef16e5348e01d832890b707e45af81331a46216aab8c5b9071155be1cc8310aadb0d2c454556b82664b5aab4c4a9038a4dcc0f25567901a30c424d89a118a955963508563175a16840e5815ca89f189c2d8944eaac716cc49355618992557e2d99532aabb1114a3d54e187865382aadc4df088e0f1c3c24c49869631e24d0c56b0aca158c3418c4913415566345868905b64f22aabc427084a534e23994bf88820c4202bc05716bd190e21881f90c852f860218be10089524e123936890e302140628871018152061958bad080a111aa3cd45d048e078c0f482bf29614d4e2b2932b869655045b952ef878e0e327a4c53300ba3d22966d2d1074633e62b1838c87b34b3434543c987b20f2266cc1eb16a522c622f88b10672)))) (q (q (ReplayFast.packedGroup 6 0x29f45de47cd8d26118c1148b7d17711f261d983268f8b1d543e1c17702e22db23d8c43125851e7e2d692228f0f07bc94f92e28eff1ed40ea453b8a763e623bec4bf06211de635086a90d160b84629466583e21caa32fc65f0cca12a49b947778436531a3b8c351026e209c64b476f8c46055c0a982168e431c7c31687208b2b129ca4d45038a0625c2016c4090b2a00b23b6c09313c2047a3a2c1e711d6531a39ec6a10ada12742d0840906f10c5e1a5831726760cda395c13b0205195632a94ae8e4b0bdc3c346cd8ac62602226c56d0899171e2e394828a4318ec29044d38d9a134a385c62f0d150a2e138828a838309bc0e04707aa16543a378c247296118fe2d8863e8d9b021c87d46038c062ca2360c5a90d811b26318948e8d8f15cc4d0425385ea094a362c5b90ad11afe14794868cb708dc32d46178afa185a052c27701491aa631293b88cff18cca9b467d8ade53aa338c57516b1199e2da8afe8ca315b49e243878c620e1a325c501130914d629a93e88c8716dca18463f8c4e4ed2093c127025118f6345852d0d11188e10686fd16cd185e39c83b50316168c58f89772636180a019c40b00664ff2301cc670afa013465185170bba177c2d789768b9f0d4409b8c7116e1171e001800910d2038c42142918c6a0a449e645bbaae651aa2a8d27d0aa20cda286c68f0d121434ab9852f0b2f128c1884551a4e64c84049801f023914fe1d780448a1f07cc287426d8e5209b229dc1931f89148603d84310872479228dc42f1a61145674d82251ddd143e0f791888a0f0f5c97441fb855607ec9048eb889f304dc8c044f5aa1213d48dc8461239d13d62318467236113ae86882272161134e83b8227210112ae2148b5c82d705ac2b0449989962fa2249c4d30621123629693b288d31ba429386e484a3076c63a82d504a100ae16b802a814b070c99e406780ce0294a884449838e188a21dc4ff0a460c421fbc0791c2e04cc6f643e988f20d0a18aca1f252d0c3eaab84cd06210be612482cd08fa0afc178c6370d1d0bb638694c085c7148c244854d09c508f6125823d042d081e1018207042d0b4626c936b10a60a549b48659264a014c17085b5061e12aa167c87f18290b262dc84d507110b1e1d0857526962f62161c5a90d890aae0e781fb03e607c473642a78d923082150c3cd07860c44254954e853b18bc21342818c8650ac31e935884eb0d2c0da86670ac109962d1802915290986095849c84bf0d4439e425d8fc61e443ee9273023a040c12dc21b19b102a613e80a88467119c04f8351136231e210fc4d116e907462be92c4837305641b88bf082ff135c17d838b0ace0f341e18425084e0b6424f8509062104e61b0856f0b3612a44cb41078f921dc2078c40301df12b41bc40d7826e0d4423089830c1a1f94115821f0e924a7440f8025150a040c2c681b30ede0a944bf40cb8dee041a064c7430b723eda053c2e312450296098813b206d01f603e900f217610bc867407d80fa403421c90b480ff04ec836407d886210b480440799bb2454c09b912880ef20a463c40679b3a54346c8401da25244c41a5912a8033006417c88aa8033007400c8910805f4ca4087402d814a00b431680a6805b029433486910ca2029c2b385650c4a18c4317867d0cf619fc3ab85cd0b9e035c31185e300ee0bcc14e82fd056e0b0c3578545091a12a4256832500ce00b40178079019201fc03e88c2819301ec06481d1166a032c59f40c9961a032c582407ba08e412c216904080f3317403c807f019201ec065c3152082415482981f1022a2a8203dc4f500f6246458486f104c101ee27a851b00f6032c579407b89ea01ea064c07f019224745888b4104ce098404682c503a21f0c3b640c989ea01fc28d80c915ea032e16482ec819313d403f807b84ea0a8203cc07900f6259445f895500fa04e203cc96112a6256c03c88bc80f713c41f7831500f623144ac895f00fa0744820407b8e4a146c40d82c9059e2542017cc5d05860adc14e807b04b60a0456b88ff15862b4407893a7005d01ee56a894b11f62b3c278807b005e4bfc065402d8bc600b40648ada805b178c016895712ce25a4460895d00f3097415082cf011a074444787c5046500b62f1817f005a03bc48889211236242c1f787250a3613e4164881a805b178c03c802d170204e4585402d80f2099c27c80cb07ee1df400b82d102ca1e7c130802d0016021c075899282ff2dfc48f8b6316362d0c27c826700f207441fb904906ae4102033c32505860a74376810f0372019c52b8adb140e259c48f826501fe05fa033c2c3056e019c16389fd13aa24cc4ed89ed00fe0aaa033c2c3053a271c560894b11f6019c56741b985860adc14e86ed0372032462e825f04b7253c4a389450e4a146c31f825a84bf0a044e588ff15862b44033c25f003e019a140c4f50e4a146c31f92fd111a4bec140807b01950a0647a957911e503c603d8260819323e45698949157e2b8456680f109f20b3c392851b019106e60dc828112ae25a449888c112ba0a84167872501e2222449e81b10f990a0662e82c7125e24dc49684f10e4a146c29d80c883730a040dc807f09ea0b1c1538a0113ca275c4fb82ab83a20c5482042a78a3614ec17641b9837227ec50888d513d613e4392851b00f250fa0dcc0ef0362099407f817f1242) (q (ReplayFast.packedGroup 6 0x190407e856b0de62304123945d187207a40f586f1000a315c16d93c905da54e426183110c36086418283970bba0e4c789953f09de357a460c5650846115c0b582c51dc63bc42d68bdc8de71594212857302d619fc772856528f1190632086f30aea15cc4608ed09073159441d88390f5a218ca9e831a91870e6c1c648c19d9e0d2c76d8e6f087207e41fa817129f9190632086f3288e4ad4939817125611bce991856b1e2615ac783856b0aea3be41ed816b058a158c460935d085a3334a1683bb116e1c8c09886f31ac923062b588c28fff16b495846418c821ffc99148858b5a1cda40ec6a504311ffe3ff856b1d5a54e478947ff8ad615d477c8f07043615940b582c503ca07ac1ed935d085a335c6b286f311a23ab23fbc27b04311bce23080031d29190610d816b0aca19047668ed10ae615d476d8ecf0de63b7c2d68bdd07ea115c214842d08463b52379d3691d4119060b586f30ae6086c09985650fee07947768ee3069617bc3c587dd020626e418d8ee70c8227749a947f7826607ac081878b253a17bc771845b1e1e4da475345efa4e6046c0c8882724fa15942b1834b16e60cd42c7858d08ae0eec34887f70c2217bc345860b1e551bce10d857511b205ac77085159d4a04cc9b48f010b5a1d543c884f180d639ca273c5751ab90b2e43c939712dd05ae165816b11b207c42b588c10aea139c767813302061e2c3c69273251e4a5c0b9811a89cf05ac2ba82ab8016395a151c0051ab905ae2b588c105960a8c155857302d63b6c0058e62891f1f8c3f7834b066a0cdc630831b0a320f9c27384f1091e20720b5c2251d320044785834b0ac605ac3398f1682d704cc3c7879b020205ac08d42ab8ad6230415185730a2a3b6c16585650ac60cfc155956a8a2b0a8c2b588c10ae6004c785877b1e623c5c6a68eb0854723942b588c105960a8c099813b0a2a3b4435cc0071ab1145600980051abd112e74480111da10a8e151842908950a8e2b588c105962394477835303e2352c081878d251e4a5c418878f0f5a159435c840f084614541518439002639d235cc8f3089715ac46082cb11ca23bc1a981f102061e34947929710621e3c3d682a3863a191c32482a308961ae427b86f3110a1ffc1ca48f3887210b473c48ef83e2352c081878b104e1e3c3d683dd0b4a10a4477801311e3002c72c48ef8436159428a84231daa089c2c7869111e5145628a822504523b4476a84791db9145628a8f0500223a4a28ac51500221e9c76882271e1914560e78e891d1e089c23c851491cb0b2c0f8856b11820d2c47283dd2ada0c6c21488f511e2086c47781331cdd23c60f88565171a352c3da813324fa23c476a48f5859615ac460834b11ca0c6c214956d07ba159447a88f908ae108c73c48f9908a2e3247ac2cb0ad623041a588e5063610a4ab683dd03e2086c47488ef82061e2c93e88270b1e1a4434988ef11e7159434584231e4523c621188ef88ae2dca474c13b000a3542472c2cb03e24bda165c56b118215942b1833f0ae64cdc76382cb0696239c3ee927d16e60cd422b83bb1d7e0e341c88393096a2a247608423136a10a447248e7aada39b2471c0071aad0b2e2b28563067e15ac46093370596355c3a8c0071d790b2e2b985650ac60cfc763835705961eb44548e6c859715942b1833f0ae63b1c1658eb70ea2004c75e88e30ac1239676582ab2991238e75f80c90b5a3b2a3a8c5730aca158c19f8ec71d8210b43a88ebd11c315942b1833f001a39423a8c3570ac634741dd8ccd1d7d0b2e1ab8565026e551476482670f3620ec08e858f043608943488e8727521a2caa18ebd08ae50bc760426786ae15943f687ad190e0f742148ec126a6108c23c8ebc81db0d5c09d92ed0eaa4ac42b087510f224b9c41387ad004a009c5d88c4f0b1a29bc0d983f304ce0a94a5182cb01d9237e93e8b7291bb04cc46dc23125ad23662b985751df9235e1ed872b0f161d2c93e813b0aca32c46978429085e4d54211845716e215cc74c80111e1523562b98d689197158c46545fd8c5e108c213856d0dea1aa43bc86a1087e17f4a4d83730b35234e29386a911ed16d631a81e90dd2014c2da8aac91a34da4a0a8f28919b15d477c48c7a92e3274a5380c0918b54e40c748c191823c4c2ba8ef907b61ef42b1942d1e3a230ea9c8eac918323042ba8ef90f220f6c2b18ead1e2654e4a16935c91830f6c39381f127ad22fe0068e5e9177003c74a48b9aace1c34456846d0b96186c26547278aca158c2b5833f1d851a761a683dc858b15ac77442638c8e0b14131869c8c8b1c9c394864487b70f6c92748aba5ce046a1edc8b90fc648ac8918d2d2a720034000925b07b622ac1a69377063522e69c0879125ce22e48e988bb11562ec409888bd82d2046a45dc0011a5922e60058d2c916f4b9c3c885650206161408e48ab8ae615ac720488d8aca31ac124888c912709dca91489184e209dca41488f8aca07ac63b830c89071284241414d829a158c35285bf0b391cb62d7856b0e5909e61d48a9e84e70eeca2140b38aca09cc13c81e48087017c00493870166010a2c0c6930b0122363868c5518c61954344487f97a621fc1c7488987aa0c4220fc43f08da107a43fc3a5062121de2d992f081272ccc04948438b72280a411c1370c9d206e1d18a9e90271d849d047cf80d6) (ReplayFast.packedGroup 6 0x4b9c0d741f580263b5423c800710d210a427340ed800e10b4009856303ea105c25a80ed03ee321c18e8393071e35820fbc7dd0fc649cc3c881ae81db10b40098d5906ae04ec64380ed04b107d6403880524e64a7494181af190e35620d9c5ab1db106be2b28133256a02ce2c281028147028c2ba8ee101660d5c09d82590aea3b8464380ed8f5a05c42b040b38aca10a42168cf71dcd009e2ba8573058a0a8c0b58565004e30045ff8eed1dc23bbc34980b31dce004474580ed1ab60d5c09d884b1792209441c858f10ba07dc0fa8429086e10cc117883b107a1094211874f0f5a1e442f38457004a29bc5428ef10cd60fcc0d987050fad03b600382a281673b84776842d104a028e0038d5a804f0b140138133027613bc15140278546001c0598573058a05ac2b2848f11b23cbc6b483570c823b6c35c86970d2a03b4043840d043607940f581032a7e235c3c5929d0e9649cc413810b004a009c0a7858d07e6028c2f48773035d10361ab8c4f26fa4b5c3cd8793054a1d3c5a781fd004e4a943e040ed8ae63b6c16288d9183a307c74c840d11ba4df40b880ec8c8315cc0078e9919be39fa247c0b30aea0b14151848f1dfe1f9c74684630c811f9e00882a28d73159425d858f043620f4a6b81e4891f0a8c00880b3058a123c74d8d6b1a8a3a02247c42d0aea0b141518aa91aa6118c3f3848e816702cc16282a326ce4d5479186b900263b52425c81f253a0d5c09d8cbb15511ae609986b902061e3441893ef1cf11ae60fc8e7881670b1415180b3027604cc277c0130d71038e0068e5681670a8c00982a3058a038c27788bb0aca109405984bf1096115c2b988671e2d212e151801100263b4c1188e9081670b1415188bb002215d42b98565117e02cc10d81e503d61034349884b1d9e2f2435c484b858a1a4c2b2821b03ca07ac151801104624cc45e480071aa5103674c82311db502ce45f82a301c611cc2358311058a13bc45d8565084a115c008857310ce236474c8edb268223749be879b0f2607ac0bd87ad253a207ca4181e705aa192c12b840d016609c446183190726212a461c8d9068a0d5c01b88d490cf25bc42e8867253a4b9c035811d1cdd22fe00982a290731a4c41c858e91770034732488f82161d5494e885ba5ce040c08e81eb0ff7086ca4146418916004c76744ef8546001c21480e308ae0a8c00885750ae60b1427781330c821f9c46c8e991ad2512c9a047e7858a122c99889251aa513be21482a3002215d416284ef1dfe3a6c6b58cdb1d0113be1518011085215cc16284ef058a15d4151848f80261f9c76740e3854615d42b982c510d2004c003842901c6123a3f3c8251ab1190677f8f2f1ad6186e1ab888f196113be46c8e991ad2336c73f448f9dea3c5c6b08ed3124a3c62071c565084e21a427e85750ae6158c26480e306220f0c46140e3801a54e407189b510d210a40038013002203f42b284a5091e13bc74c8e9b1d12216c73444ef8afe03f40b084e70266022c16a825705fa0a6a273ce6f1d9e336c6ac448f8aca079c0f48be704de0bcc10c42c58ad622fc151c64105460b149ae93a307b6123c21685630ad622ec3f383bb199a3c4a247c56b11990b161518641058a13bc24793670c36003c998846109ce091c2ba8efe89cf186c2b281e5000a07ac27387c78e5626ec5b8448f89de0a8c3208573091e3c840078e9926662b9a247c4ef058a0a8c320816b0aca1f1c7738c13181e3c8c12381e5000a07ac6b1872b0f22123a3e3c34b0afe10b44c387c7001e3a2a3e3c565001e3a6c12381e5000a07ac46844ef858a0a8c320816b0aca3b8c7868f050ae615d41238f0b1de60794216800503d632c46af42c5854619040b582c51dc63c142b98575001e3c2c7798e8f0d2610b42319349100e201442f929d0cee086c3e342c58546190416288d926ce1a4c22f8707000a139a162c2a30c8215cc1a582c51926003c74986930696261c2338707000a358a162c34b0ac63c84007845f1d3213bc9378393096a0e3c78b42a38c8205ac2b282c5054615cc3fd83db1dda3c2c797834b001e3a6423388e509de346c3c7883b072610a4212884b0276001446a484b8aca040c080858d03d605ec30881e70c9617723fdc2c50c821fec0058e648ff715ac151864102d61fec45d884b1dc60d2c4728859287239c2472c5650fda1eb4aa083369097003c747834b10961fb43d683370636230622b8d1e90970d2c00786931076163c09d80051aa51fee2b586410ff6002c72f47fb8546190434987fb08ce0d2c5b98d1b0fca10e440f88e90b1d1fee75395391e051f1e2b281e5000a07ac3958d5e85470b1432088d9001e4cc42ba8eff1de615ac77c84670d260a8c383c13b10950b1616287070aea3bca383c641058a186c005800528ba236431d800f266207ac123856b0aea0dec3788ef91aba2bbc09d872b06a21e2c93e874b066e009c22b87c68c3705ac2ba8ee0858b190400282c48bcf136475142c591820c4c0b5861b058a3b8c6ad87070276321c68e87dd0e96209c012858d07ea179c0dd461b91821904a2e81eb0c3615ac3fd48d19d2a32c46a947fb9d5a32c46aa47419872106ca4587fb2981186e320945d1872186c53b82470aca506c0058573001e15ac37888a515de1d0434548c18852186e2b2842308ea11b422b84250ae6))) (q (ReplayFast.packedGroup 6 0x344f884ff0022019c2f384e1011600c4577871d150e0bcc58a408b879e16dc1c684ef0726001c008801300fe019c0c8808b214636d4866854910da29ba045c3cf0b6e0e3427789f10726001c009807f00ce179c78e808b1c7a37cc71d8ba524e61ffa045ca6f0fba49cc2a48c8280cf179c1e785b7001a249c00886750b2617a426480e500260e341b3855508d612bc34a954f08460d9425685650c5200444348255000e022c30786070c3a17442e6819f10d20bcc17a8066811721a4a95871d0c160bcc17a82f70ba21734033c20f02ca23f408a808b29da019ca9492408bd30f3c43d4593879e00442db89270bd10d9e1e7887b099216dc1c685e70d2e164c20283e92a8d01fe03f86790cea302c2f383cf0b6e0d9c2a386b907d217bc1c646b9879e16dc201838c86cf004434a86b906ce1a5c1b290b68d730f3c2db842107121ace239846b0c351a5e264877c8d2b0f3c2db834308d621ec21d838c86cf0d1400884c9097e553c18890bd08d60d9c0098869084636bc84e90ab0c52551485d4679879e16dc1c6807f0022552203fc00d00fe19e41d08fc08cf30f3c2db838c8c370e9430d407f8cea536c2db83cf124e13bc04385e7001a004c003887b071a132425f80e50736553c188846b095e0d0c4348423095a09542b286290cf2183c303861d0ba217340cf886905e60bd403f4679810e21a412a952b0e3a182c17982f505ee17442e6807f841e059408a88fd011601fc03c4675879e16dc9b7887b071a3394264861b87360c422f7c4052a8d179e1e785b719da0e342f785e713e20e8477b45e78bde0f3c676801125d241f42f78ced000e00346c085ef079e33b42db838d25d2003427790190bce4f0c2e488ac8bcf320c2f38fec8bdf186c33a80070bde0f3c974800d002613bc2178f771ae627cc7b54675879e4ba42db838d001a0e847b74641801a3cf230dc3cf25d2003479a45ef879e4ba400885e9801a3d3a2f3cfe70462527a2e5c231174a4b0433c452d8872050203fc07f1b411456098807889e304dc2c642e585ca085a277c3cf0ad61ccca8f861909de13c4a9586430d8913c61e7951f09de15ac2db887b071a126ca2c867b287513be1e7852710f5139e0a18145042d123e0a181450af65064242c20d042d10de1d082c717aa0cb49a1955b089d10ce2d38687081b345408543f3875a01120fac98317162a6a0b5c5650ac607d41ef816b2a6a10920fac565137905ae67284a7062103b61a59516814710b466188788113009c2b9816b0aca158c19f8eb901123b040fa80a301da3af4230845f1d0e3b2412482cd18d60b1634582b10fed03b601388e08147009c99b80a30aca158c19f80891d8210b439382c501da3af2162c027266e028c2b28563067e0224760842d286a1c9a0fac027266e028c2b28563067e0224760842d0e4e115c0fa94351d7907d622b81f4845f07ac0f2821b059507d60139337014615942b1833f01123b04216872701db21e44029283190e238a044c0270aca158c19f80ed1d6e08bc2b28563067e009c0768eb701120fcc24f816b1d72003c0fa84851d0e3b2416293370e4e0cbc5ee8a0b091216b42d5852d1d96172c76243f3804e003c74381f51d920b1499b872700263af45ee85ad1d7e26d476542c588ce08ba044c02703ea3b240b58eb9001e3a1c05193370ae61c9c2b585650846109454e8089045f004c75e40898a46115c3498565065e0d2c5b984890fd612942508863122e25bc044821b13321fe40f441f5804e05ac75c93370ae61c9c2b585650026091ca2e8ebd000a07a43788d5705061c040fa84250de612d44428eca83eb10a40e28c870c0a1f7422b88de81db05ac01385650ac60cfc75c80ed1d0e07d476480090a7107d601393370aca158c19f80ed1d0e028c0fa821b045e10e4736422f82d6009c75c856503ca07ac0088ebd01464cdc3938b5f045e21620fac5650ac60cfc01380ed1d0e004475e816b1d72028c99b872704ce115c68f80270e4e4cdc05185650ac60cfc0768e8700223af413384571d7e028c01387270d26004475e9337136a3b2c736956d0fba1f7c3d6885f10621584359867481db009c2b28563067e028c99b872701da3b240fa8429124a355c3a882a38462119c133ccc516e507d6118802701464cdc39385650846115c628896f026e21946ab87ed16e61d42076c0270aca158c19f80a3266e1c9c0768ebd03ea108c22b8b730fca4a0c47341f58aca158c19f802701da3af421481f500023942117c7ad11cd07d60518027266e1c9c6ab8137190e099c3ee879b250e17ba076c0270e4e05ac75c933708f2001c4348d57085227cc73640a3804e15cc2b28563067e3b1a013c16b05460b142b980271dda15cc0098edb035e04cc3aa80a3043605c49be40a38ae6004c76d81330aca07940f581030f1649cc0ba814e804f009c2ba82c5054605ac051801301da3b3c28a857500263b3c099821b023a1e4c94e84f081db0a8c162802702d6028c0088013065e03b40fa844b1d2611e400388691aa610a430d41f585460b14013816b014603b42ba81f507e6001c11743f3835e20f40fb813306ae321c2c68cbb0eaa1e2c3a59273004a053c0ddc5e9037508be2ba80ed03ea04cc2b9857f0aca358c23c8869045e1e2c93992b504360794a0d93a4845f01ac6a841af8f22) (q (ReplayFast.packedGroup 6 0x11ec83d823108ae446431b84ef223a51444cd44ef8c6e15ec5e08209191e13bc2e1865e83ef07dc880890921bd241e80b928511e7004483d48ef990e21b42a441f7a1be004c0fb44f38ece24420fbd117002241ec31b84a3223243c4099888f0b4e15a40fb84f3223a234c2118429000e321c6e448d388ae11e4245911e89e7445c251911921e204cc31b888f0b4e13ca251d117122a440431b84a3220e55541b08b8f11a6265c6518445087a0c3c202867d172e0d0a469c01120f6405c0038dc92aaa447c86f890d02624d043c9947d253a01ac88e44a3921a0c4c88b8915220223bc86f88f30c6e15c42b484791832108c02488d309fa1e0425193710db21a1a479c8ef21be445c48a91010c6e15c42b48c8b1b92169c189801120f6158480b88f3120e446c211842700924c0448cc8f726e123ce008907b2762447a477d117122a4404008907b022e0c4c477911f08f2001c3a68dc891df004408b88f3223a4fdc2d3888f026223ba48ac9151219245e88e890f83e6243a48ad117002241ec11289150c664eb2489c2251225245648490df0ae215a42d3890921be004483d85712589244e2ab901692234f8480b4909800e372448481f1002241ec96f890c921f10e49a3490d802643c2485d2a7202d242688b911d0c52405c0f794d122364f64563482f862608946279119013e005c887811d023e0d3409589090f762cb488e8825223e31e44179514904b18a437a86a90e7a15342a28825083d24260c8834d013e1fb43a7876919c2008c04883bb00c20354481c05f1ee523ee83d90f10f361e649738761251e241c47d8903293e440488c8b2d12124472127c6a1049e1aa2484c6290ae251242b4424f8d160b8465a824e920f1da43f6845727c22a94118910f08f2447a481c79b0ec223ec434949f085244649d0857103d609123a6d01721e2441c88b874d0ebe23ec69b8793169e0d34480d10f11ff00347b948fb843608948808869290610a49dd474da1e204c407e80170f321e343a6934100d64b8c68489e31a5e447c88e910103d60d1488c94c7047623e6ab286f491eb405c0f582b720f64e843af878d1a1123ae2229106856f00247b9428b80163dca129d3a120f50916a4188eb1939079e104857b0c56323c32f8253048a0a2c15b81e691e743c483d9017046207e496d88ef800e3722474c229013e1d923e5d43b2a3e1a443e548e78776083a472d2f10db22222471c70d101a12a444448e19d3e1cac6aa48dd823a0d2c617454b83de152a401d2af0239165e29185968e5318641f242ef962a030a169c80305de0b4a0f6c12b0c9d018e39481f103da018a46cd2e50239235e5eb856091ab18bc212946d053919561a892dd0a9116462c886548c7f513c298863e91a310b4a9d48cd894a02aa461d4ef26e122fe0c5872c9177089c981811e91131a1c9c4868e8b2b18bc3438595053922162d98c6c8ff30d743fc94e08efb1df417d48798c5e553c264842490cf2e7417d486587fe1e1201dc579088a0fe401d8324858315d42d9867117aa0b042ed45878aea20f2200c44110ca161c3e48be10816100467c83288b0f10f422081630b0e2dd401d87f890cb135ca9c81631a462dd2425c327065a05ae1fe816a907b16cca3943c7878e2222160c2c118ad20ee0c98f9c86770d7c19d483997861e120bfc4d705f60e2c93c817e904b1b64271408b8a8e022a250c4a7094221a23ffc5430a8a113a34bc7910e5517be34b838e893316dc1c6838f078a1a5a1c4c57506490c3e22094d309320c3c09a834286bf10f41af832686770ceca708389079a17ba19dc33b0ace108c3fc835d0f92109a3fcc56306511416282951a8fcf000470f47d782c621a4266951a89470c4425184a9267d039e02f8009290a039a3e4c43d0d2d100e21384210c5223da150c62f05424e3a1bbc40306ed1f061d182b48efb159c2124773893e52fa19dc46b08e6181c19d83890ac61dca19dc47308d6181c1e1833b29a60c9a3b9c47308d6181c3b9835d06511dce239846b0c0e1a5c1c54389a9c21a5c1c44751807651a2393c31119ca553a0bfc3d102fd1bce11485e88d8b15e431493af0a02557235cc3110d2a1ae42b7837e8d6f110435b86948d7311043e4469588822bc233cc35d065519d613d8b948b97064c2e54607873e55ba21dc61b0b6621fc303838c874b0e942d993db07190e962d983a5073610ec2c3460787861a5a2f7d52706210db61d5836d015d17a653f8b2c8bcf00347e045938c52534228acb5d1716545a286c5750c664c3a260c6330882130421244f1887230b2265c6330622132c23b842689df08242bd811487ef2bbc28643cfa7c24ae45de4031802200c203cc07907ed00c61e789f1006101e603c851502764692257c12b268100c601883cf0b6e00341c683a11cad03967678d5d026e3be2018c3cf0b6e0e341c9887b096a004c018800d01ca2a247298e4d1cc650a41c0c0491ca9039607285ad000e004c0068d4f1ca639441b3c1311a2103962f3807f801a399a018c3cf006221ea033c1e905620792018c01100ce00347ae83cf0b6e0e3403f8313000e13bc1cd808b006227c4033800d1e3a360403f83cf0b6e0e341c9801300ce29bc3ee927301c9083e2a48a2709e103960448ed5031e313c1128ee6811715142918381068500c61e785b7071a) (ReplayFast.packedGroup 6 0x4404a418407220e128c2be8c8f295e19d423d911e8b9f027c2e7447b8c6e11ec2b446758442446488b90f10a02440410d84a3191e447431b81f7221e115ca418407220e15f44d7842903d608c45af907b10aa11dc3b8877306da3722251d1170cea447c110821b21e21404880948308ae44640fb910f080e441c25194af0c6e11ec33ec57525e119d622b82212232086c88b90f10a0244040fb910f2906101c88390df09464474245869320f61c1c0018dc88947445c31b841d8af25392203c1eb16e61f9494e92832592437c647911d2ada405a110d0f1083a441c20391010cea445c110911d094613a486f847d0c5e2e3c83d81d18b4e074233ac221223a128c27490df0cea19e658f8ea88ceb07dc8878221094615bc22b81eb0cea16543bf44e9a02e155c0b88a72880f43c420e9107222e15bc31b84a3044213a486f8245135e0814100867908ea1dcc33e836b19461014203949d0b36054c3418217194a3dcca4282d700bd19e688b86370ade07dc8878221094613a486f8245171e169c22b86750b8513a62b79017223a07e496d92d71b9204ac63d80d906e2167ca5e84050d061dcca4184750ce9128e2b78221222e086c28091010c6e520c0338ca5094611f423a8b8f270e11ec3528219135e1dcc33e836b19461014203949d02a6224c48144a38436445c2809101290618dc0338221223e19d4118907b08ee445c31b856f08ae128c4d7877306d653e465144a3a22e18dc5c785a703ee443c10c88910ac252f43f68ab0883b43c420e8221223a128c8808571222e13a4277c47d0c5e13ba274d117094644042808221223a115c0fb910f19a6446c2748dc91442056433a8c8489d30d342748d1a8a03089c112911f08fa41ea251c501222e18dc2b8822108ae07dc88785690946169c34185c28b2b49f42ca45c38ac24ac43f68595a4e60cdc5c8811c8a03086c251c221223a445ca419017087207ac31b857103ee443c2b485a70a0215c422b86751a360d141a685a102b2372220ed117083a447c22b90f10442437c23e84a303ee443ca2f854188863722251d07b222e18bc88e857f21e2086c112910109461094214948303d618bc9ba85690b4e1406206847a8947445c3178c11222e520c652862f00ce0afc40e8688888700047b9441da1be43c422b91170946440411384432236140420e8c108a03437c880822703ee443c110911d03e24b5c095857f08ae405c10a8439157e346c9ba86832975128e8788457222e18dc25185010887445c60284428947445c31b82210cd215fc0fb910f08ae086ca418675094610942148d1b068a4dd42b485a10b4e04ac44744a3a22e18dc25a84a30a03304488d44e98872405a251d1170436329414189b7088730fc8904373954a26ec6844221a22e088486f8373223e110c883844510de55dc3a3444388ae088486f80492202445c1b9911f08fa41ec11286a108ea11b42b681f709d2056428085a10886128a280c373223e088486f81f708ae445c2368049220211f483d822509d22fd42b686290ad2170ca0444e98626443c6e4873d069a50921b9c22121be445c22b837328fa441a1e5c09f2a290dce02491010ada445c314856903ee443c11385a706e637249ca8a2086e7169c4c64221a22e115c110911f08fa11b423a907b079644041128373220e111463d901725e637221b9c6a10ada445c31485690b4e07dc887945f1b9213a4221901706224a9c1b98b7889d34e5432844a386e60c421e5d1170442447c350847508da15b4314856908ae07dc88783cb08860c4423d821b11d6517c6e483730c3e2eb223dc067298632921e5d409292e140436884e28693516c88042218442441c186d47d222d08862b691170c5215a42d381f7221e115c1109101055b089c3aa92a125624b9c431927d023a19dc19b812b28410886334856d222e18a42b485a703ee443c22b822120f608c4156842508520c3468d42ad987e0b8a110c1f7221e115c88b82210852346c1a2856d0c5215a42d3888f055a04ac10d85a10cae0792110d11708ee07dc88784570ada18a42b485a7292e08845cf830d868a0ab6950888f10c604aca0f8676844312d42b691170c5215a42d381f7221e3234648821b044208b40f28ca503d60a0c370912109c62e7c39b84e902164a84447834706921c142a0929d10fa04b43ec8105055a1b0a0fbc013222e128c0fb910721e244640038dc928fa447423d857d061a44041e5911f0c5e0044277c56920f6169c48943cb844e552c3cc928f165a405a186c57d061a51f488e91190c6e21a40b182450ad210a421e83cb03d622942d3834300ae0d742ca911e88f7128c88c90f1000e437c0b0847b120e440223dd11703ee441c251830d28fa447488c80071b9204dc4348011085210f483d90170156027c0fc88f5119d0c3623c911f08f641ec118845722320c3488e88d318a2266c86f81370b4e15f46e48569083a2eca186c47908e611ac2bc84450d8a19e418841f7802607dc251911721e213bc88c89092202243488e801120f608940038dc906ae313c1869302921b2424880857b1782169c00892c520f524264348011085241ec0038dc913e6405a277d11721e207dc25184ef2202445c23d907b08f2447c1188457094644640fb8909223a17a62f49016921315ec5e085a7258913be23c911f21e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x405a074cdc9015607dc88790f10642405c074907b044a074488c938b26c2313a0e8c0ab05e2028488b862f03a22e3a074c2f1014237241909117202e43c4055822107f244741f6911901d2086c59681c3a556313a074c7a7087a0fe414e841d15262ca40e18c2902ca1a3417a827d0a4e03a404e441d8f4e071438543ed81560bc488b901704420fe488e81f30f4e10a414e862f171e10cc29383ec8643405c878832120f6441c05580a1044207dc88b88fb105d102688b80a105e218bca3285a7122602aa190c321220d0fb636c93708643445c17887a7085207dc887834d0c5e028418d87dd0f5a49cc41385610b4e519488c91130ad10bc622180ab223e02840fb910f1b920bc419090f1001e41ec1148467202e08cc9f09119264205243da8bcd15250c8605082f10afa3724055911f03ee443c11382b720f6119c2a887b5283a1e6c3b4891085e3447c88382f11b9207dc887834d0156003c83d822906410bc68838dc9223e02ac110911721e2089c1789119083a513488e84290c52108a190c46709e631e2178c0ab223e43c411391071b9207dc88782f1223a405c5078d2685e3445c055911f21e237240fb910f220e0d341108629084610a4178812b185e4d12178c221222e18a4211843f014215c40fb82f106420de4204859c864302842b885a085e3195c54540ab8886445c110910110d2058c0fb910f1b920c8420382f108f641ec10d90f101564464627879b0e9e4e2c80b43218442445c880816310d218dc050911f01564464ab483ed223a1a4c20e90f103ee443c6e4911906a2445c11088690c6e003c83d846718f22dbc93e837b0642501c958441d83ee443c6e483510cea15721f6c6370af608246478c9d0cbe0b5436986fd053502ae88080ab222e02840fb910f1b9215c480b911d0c6e15a42d3830d220e0c2c18fc6171d510c363ed8d268157440402480a181420c7c88b830d0c5e437c11081f7221e0a7421184290156446480b81ef07da441c1fc843d11120db4a4d43ed99fe094e00290f08157088488b830d0c5e108c214829d01420c7c86f84a3223a07c40559107171e169c2748ce92a7502ae80b831f222e0884186829d0142128c88e857f0c5e108c86f8313162e506c10d86c4814307dc8878dc9015644641a890df02760c7c88b830d0c5e19a41108c8d1922108c214901703de4b8c2a587c719621e2c3c7878d013e0284883927d0e961d8441883f9066a0094042911d0a320fb43ea84fb0c9102ae1868dc9063e073c88b862f21be08840fb910f084610a480b81ef04a6441c5c783f9087a169c10a841d21e2003c83d80ab268e086c464808f0d1d107609892ea84a7341466b87e321e21d8c0078252863f0c3486f8221222e4404434816308f643c4289911d05e2086c18f911902664ad43c9929d08390c7e88b8221061a4404178821b21be144c88e831f10d2058c23d90f1085218bc2e39107171e0dc42d3901703f24b5c095840d2979171e88b82212202144c4348163062623dc61f937085e3058c4348ca505e2149c15f870d26e1144e18f9117061a4404110886902c611ec878842921be07dc88783f9220e1a0c251c5fd0dea1b64354440782c621a417c8249291a3154461431fa22e0c34880822110d2058c23d90df1b920c7c203907a88f7091c3a08ca4880f445c110910110d210a48788131080e447480b81f91a81101e110911707f21d3218fc2490b8d0c3623d800521be101c88f831f220e0c3488e81f7221e372425181f10452119c5dc871b1a961ed400f8512863f11ec002831e8d8b07c421c8b2d0aae4dd43d985a7114620849c1431f880e07dc887911f21be37241a6831f223a07c438d84a3a0f6003c23d431f83ee443c1a68221222e405c0f784a3223204ec3e38bc90cde0c7a251c6290ada15a42d3933900a1101e23d911f21be101c362911d222e088488088690852128c883901703f21b4488c87090e551b4688b822110d2405c2148637171e003c2d3907b10261582251c1f7221e445c110910110d210a425146c5a22e088488083f9220e001488b822110d210a40fb910f1b92128e1a68d1b08ce128a23dd0df21e2447c221847a8d8718dc6084683a23204cc1a5825d063511ee6e481310cea04743cd87930f5a4a74341847b22011a0e098890a88f708840fb910f222e21a42148d05220e111423d46758442445c10d8231044e41ec2e3910089e713cc3f545e9800a0524a3e873c8b9f15cc3838aab0f8d15068809117029215c40078113143a41ec114911f0c5e51940a6821289df10a402844a3801e41ea015c5c500562862110c28b0441101e0028dc884cf4ac42d393750ad1088622b911721e2088488c840704ce440425191070a02437c2be8541223a17a4277911e8a83128c88390f10442446420382672202140486f857d29ce445a280c1331215128e1339101080e088488c81f7221e43c422b834b16e6508c30687e50fd6437c0959283251e1404251911c8a032f345454267880e088488c81f7221e43c422b911704ce447c23e907b202e173c2a044a39152405a23dd11d083b01ac80b4267a22e18dc0fb910f083a437c024911d04ce25bc883885d0afa20844d7824508522d8220ed1170c6e07dc8879423256a441c3cc886312de107488e4407844244640fb910f21e2115c88b821b0a02) (ReplayFast.packedGroup 6 0x440487881fd00c615bc074837101b2437c31286a1290252f431e90170256086c953422383fa018c003910f18f610a42b780e9004618c497885a7044644742b092bf153641ec1668c6b04920ac40f5840d2985088e07480630ade4bc42d3863103fa001c8878c7b08520dc406c80230d42520431e8249282e41ea0fed0df01d243c46e482b720f607f488c94292202088c2d380e90cfa018a111c1310eaa1e0c3c8821b0e5608760f594c683fb0adc83d90f121be372409880e900c607f48808225043a088c88e81f125bd088e31286a10dea5594a5e82f504e209dc31e86890d9a2d9c153871e843b018c8788023068a0d8488784610c1907f615b907b21e2437c6e4813101d2018c0119017013e351c88e81fd068a0d844f18cf3221d07f6350856f25e218c4ab294bd05fa09c4a6184dc837304c497581750bc903ce350881c81d3018c8788023223e03cc074857d037244040fb910f176610a410e907b26924f9c40381eb24e612bc54941b981d203cc88f806321e2008c10e907b08c608c480b81b9223207f45d1911c83fb15f4104889714e204ac356934118ca1e6c214884e81d3447c87881fd2202089c86f80e9223e43c40fe9101044e008c86f80f300c631ec0038429221e117c80b81ef14c507f686f80630046447c87881fd223204cc10e907b08c608c42458783223a07462bc81d0843b000c07941fd81e6008c88f90f100c60dc463d80070852443c22f9413100e49cc42f800320f608c49a0867702561a44a5e40f3a23e07f407941f78afa4b3c0fb41fd9b9207f410e911c8443117c1a889df16e10876878802300c623fc887845f043a0adc83d82310aa2147c403834525a6105210ec8ff221e008c22f806302562a4c80b81eb08622f945aa8805003e2cda0fed0f11b92012488081fd2232552c3cc928f263207ac33c41fd80c643c401181fd02564d143cd87ed257e07dc8878997002210a49a4907a83fb018c8788023152607ac98c87b524fa07dc8878361132e195ca5e41f78afa156ca66927e81e743c46e4911f0046437c0989017037644741a480630af243c409880f303a318aca0341bb886207e403587cf25ae1e343378d3c829b118c11893e1027b27849a040f38f061d5410d879124ea2d4a031c44300c503a6280911880c7441c87880231b9204f4079806301d24474216814d2232513411281d0829b008c2168dc911fe443c1a683dd0f5a15842d394650c5a4484a6481f3202d03a6031802301e604f48838dc921e2053488c81bb221e03a457381d1856e41ea0ddcdc9220e053488c8137151a169c3c1822511e505362bd862500461a84074814d221e0d345aa84570d16086c18d87dd0fc649cc3de92b68357188c3b782170c4212720a6c6a10af618942b485a7029a1e0c1758362829b086c112868b08fe41ea031c02301e6372488390f121be04c4031911d03e2265496f88f3221d018e88390df21e2372409880f3027a05340b0806327e21e0a031cdc9220e053488c83570c4a04c40118669081e32341128223043a41ec008910f06f6018c21485cf082227bca2a84e480c70d5c0988cd7190e23bc55982590fba11640d5882700c6163a0a6cdc90262053431286e70b4e1e0a0a6c6a10c4a008c10d82250d1641ec22b847f221e0d341b98ab303d610a432840f3827a441c6e490f10046440431880f3223a10b40a690df0376086c124944d20f644642b890170ad2169c21686310eaa1d8c9d081eb0e8906ee6e48023085a074488c8357026e321c47787dd0f5a1d2c4138561004a06ec2c641d19b92053486f90170c620744887830d0b4e51920e8c023202e531c0f5842d0c623724008907b27421d7c3b0875d0fbe21644028a2f0c8e0d04673414d804610b4318814d04365134098811d24e6099a0a6c023085a18c4a6381eb1a121e3c3c692bf1062191c34885ed0d1503ce880813d220e012431d91010cd23724878802321be053410d824920f6074488c8357289a511c66f956b097610ac152826901e61efc0fe41d1a1e2372486f863103a21b9a074c0e9004507462d3808e829b43c46e490df026218c401194c703d6080c80b842f1962169488c83452aca1b9a09ed107223e3724480802308be0d345aa80e9885e405a055c18729210286113934524e64fc49584091869a324a047c1312562042c939929d023a096c68440238046094c05582f10142023c2be91170c5e0244074907a811f008c12981f7221e441c0479119069602ac048907b044a405c09e911d141e22a209ec0a10af602ac048907b0142445c178862f01d3501c96240918006008a047c0a10046445c178862f0156073c110800521e2000c83d8409049e4472011d11705e218bc05581cf01420884074800f20f6008c2be8569202e169c03283f9223a07cc2ab821b0d161a3c5418757114a023c47e40658c5e15f42b48149029a2a4c50e947d0425008e88b822105e203a4007907b1b9218bc05581f7221e441c1a681d106f6405c04f827d122e088417891170c5e03a4007907b1b9207dc8879107069a07441bd9017013e09f488c80ab014215ec2f085a7013e0d3433681b517ba4ac494883e708ca1d2c9908d2f0046024409e806484fb086c345868f0962023c44a41d19b92441c88b822105e203a4007907b0156073c05081f70292209488e8541121e)) (q (ReplayFast.packedGroup 6 0x6e40d780011b8a06bc2e98279221906be000832f0b7206bc3118da7042a11845b5942f0f6508562bf85b91b4e118423884dd0d9e0852238c5ab27620d643df41af80020cbc2dc847116d619cc0d7847f0b8e17f20d7c087039e18d42f681af1b1e10bc3c64471800213142dc847108fe17f4311c1310cbe05c468845fd9b1e502c26e447f8b5611fc6e18d8f03de4f643aa447f869a11fa238c5b90bda363c3318dd308e2092435194ca8373009c01a800d0642174c13c9114835f41fc88180030bda373201acf6f004e00d42dc81b91ef217f40018f4f28523db43668f77069604cc96a851f035e318c7be45fda51a35cc33985c78262197c3cd88bc842b373c6e687a91ba106e60dc8f77042a3d3c001928d1ae611fe33981310c4508562d5846127620d647be86f51ef506e62e392d4806b00d47b880311ef100d65fc84b50b563dbc94594551ef5009e23f939d0742009c0dc821508fe4e74283805925d20eec2fe83930b723aec762897d03263b0c01a86791d9117f61c9913b228a25f42d59143288a27a48a3447f804e3a7a10ac0271ca106e601381b9001a3af20dcc2150efe06e210ac02703724e741c98f850e823cdc217876883733da4013c0270efe1ddc10a80011cd63a8c6aa81ef0371085631a8215004e1ddc2dc80011aaa04c423f864f25023aba23fcd5517de2fcc3cd87930dfa4a747598b8f1d5a035c470847f1d0908563bb800d1d4d017611388b0804f1ddc01380590bfa4ba426d939d00ba0eec15a80d501b63b84746822508c220fa02ec5fd004e4e741c992e90776136c3bb897d00b20ad406d805d0f9e511499981fb042a262a3e7cee928523a5210ac40f266607ec10a845102d2299a2fec027273a0e4c3bb92e907a2141c7848ef30b5617f40a0405989b64ba414a8058804f1ddc2dc8ea50f9e3a9c73585b90cc63acc2dc802726291f3e1e888351cd51efe6e986f51ba11ecea2a8dd08f1b04cc46e858519fd1dde727939d0742393c04c85b91caa395c725842f03de4f6465c4759844a11843ac409989b64ba42dc80990eed1dfe1d0939c8eef18d414a87770a621baa3bbd369052a2adc061476f802239623b4c31d0eb71eb45da409989b64da414a809901851d5e21794368e9b33341a68c4a8e833e1c384c0311f1d1c162b086fda57e1fb422f8b928dc3002484946d9869a19ca369d01f18fa455a368ca9102811b3e1eb8c088d9b1ea402a93008d8b0eec65f46ad868a086c3ce4683a8aa2a4233fc88d18c5187609b89e6840f081c30e80ca899f08c423388d8898b16e4262838d0722133c1d344c587aa0f1c1d384c48c432e947f6461f8c3e0f920cac3a3032a18841c740758e5e51fc03a467d9a86011233cc56b262919de98a8efe8ceb15d41d08bd50f0a12d41dd8bc68ccb2f543c284b507764b62012c58d29fe0092331c42f2879197e1a68bb10ce61e3a2f6c5b902620d34339878f0f3617b46844653a8262e2c93f464783d61fca311c79b0c9d18860278be08abf0e8c0ca838f0ade157c194460d83e2221a2fec42d28aa3c2a2f6c1eb023a086c3f945e59c42174e2d58193171111ce7e780011c410f0e26a85b92a650a469d589b508e6135460c867f0b720a4440b85d307860b222e7c13306a21f1c2c2860c8b8f4b9c66e45c39b9600047ba45bd83de4f422d2c82919c1163e2b786250b1d165611483628b1f1a8412c455b84524a422a8c6190bb115360fc88868a9718dc21945418d2604ec2c741bd8c6a06f216bc00505360bd417b82d702ce227a28cc6a10431137626e8dce8a2b1b3c0f045138c521b9a280c4230ca6203227dc827256112c6a3e8479096213a2279c7890cc90f6610d83d889c718bc2a6854509c6107a274d47d08f218bc60c8423087a12ec9b844e584361e0a26ec0011ef112ee2938888896318c44718868895f2c044f144ab8c6255640f444a3885e404a24ec225054d122e5c48dc485e304cc1784135859a0924aac408b88f218bc60c813508464dc4003808a8907086c2e1447f83d631aa23dc1eb0eed119631688b8880f11f420344438eb64f921afc63708550c96a4183e719490c3e095941e85532e3c1b0856f0b7a187c1af830f064904e644082a902721fd2219c575093510ae3aa8791026202cc153415ba7e6056ca1d441d88be093a18fc85f063d10363998a811835102631594d087db3d3c0008da687cf019c14d82f504310d26419879686433dc40008dc6863f4d5c2ca42f184ba3182175cdc300023db215bc1330f050a9e0988782854b15f40c3885116510a2e30b85af10c109f61a8951684e3117c2be8514815708dc0554269a57e07d2133d4b71009096e230824e84b31a2c31e800f2ae6120c534425388be1452127c3b516b5088e1a6805083fb1d5408580510f22207c21486630205008e145802281d3117c552408da7e631cc6424063885234c2011c063004615f4074808d0b5e318c031802310c23aa2046c063063e008e0fe911d21e2437c11191190266008c129907b202e1f3c6a381f9011a4b5a0fec1fd0046094c83d8007221e093c12c83451a410966127825320f6008c03181fd0af2001c887846109560caa127c0630af203a42d385e0844707f486f806321e2008c63d80070852443c1119101049e44740f8825320f611841128a6284a7000c0fe424f8446) (q (ReplayFast.packedGroup 6 0xd0405f80310c6e3ff47e58f7f09ae05fca4b9277072610a40c98f67063a21b45d2476788d6004c7b5446b86821acc05f43a588d60e92359c4d702fe1acc0b14719a7f652cc38c470989ae54ca2c2c4d702fe525c1c98766852302fc1488340817f3e241a087090c6e3efc05f8c110022004c7ce8f5b0c6e3f7441b8fe308f221a400384291afe1614a264837826608c466887828b0b161465847f38f3e1e0a384cf890682008c2da863700263f7c7ce8fe50b5210ac6894341868200c47d783410062004c0508fe5002200c47ce80311eb608943bd455b8ef63f9223fc7ad115240ca1a0c3411f6a0d04009885d0fe63eec7c18f9708fe156c7dc8c1909ae3db22adc5a9106d0d06009885d0fe60d04384849d9f023e549c88ba88683004c1a0849d00223d8224ed4291f450d06009885d0fe621842d48011000e12742ad92b124e6219c26b817f0726050421484250842159c1a0892690cf3d3c6b982251a6d156e7a9855b1832135c7b5449d8b523e647ab849d1af5156e2d48fa7050a156a430cfa90022001c7b38d8b044a04c49538f4c90bf1aac2ce485d9f5e333c00987f31f3a3f949c88fde90ab07bc81947f399da02fa261d08d05ba428205fc01301433e740508f88813707a404d80be87cf0f9c0f243e982c6246443443c983e644d21aed01b03e240ea045d555011611e4a3e95550c5e004460c84230986133421e87f311120d741f483c90e3e4e3c17a86ae909f089c9f5483f850a4aca274c12b0f050f8e31b830a81eb11e4319816310d2012407a8c3f0afa10f447240f58092057c07a43658226531408a42a980920d9423c808b10d218dc1f184e9087a4e3c44486af05ea27d209cc2a9027120de11882a70cc517be9e785608963168c58f820509cd03d607a863707c503d607a84b089fb10a462d44e98c6e058c434834309fa13349b7831106ba2c5a045c4e9011507f609d835703f90d96aaa815f8c5e519423c804902be0f8c351836511961a1a0f3c14903cd150e21e85ee854300c415045098a86142203dc31300f504d631881348bd3004c2f445878742161a160c3a105811d1631887448e4b0bd439244378aea10da148c03105211f0626b87c0906716cc43f44078172101a417c4d710cd20961d08884873f0e7ca93441f8c5e107a065c5b1019516ee20d85ba86fb09941be481d8ae220da02cc05901311fe61cc87f885bb03f416e4813a3fa18948ff480d8b562b62140c4310501094613782508feb07bc817450989861424a4b47f38622130c21085098a120b623ecc4c329491d9e21481408a93150c06784c305b1009609b8357004a1522049c7eb24fa1d9c04947d58002365a010c09f00411f3e0008dfe88cb11942ac467d876a19f23e5c5b5004514de0008e4285bb343c16e80270a6e188c71647c58002381a3dfc0011b391ece0008e2c8f270024857478d8862515490f477780023802290c0011c4501ee03d8521085e480a358ce1f0ba648d216ec2dd014200040138623285200246d942dd81421ac401382dd0997188c26542dd822e0b723b4c0092165188e0988d1102ea05c443542dd90a64da414a856b0b6209bc31a8c11262a094431182dc8e474f643e246e388ae2a92246c6e3091a1ba2358c02700450c560f883148a6f000405044cb8002380a257c4af13050dce5a6941308be0ab61a288070e46217c1dd87ca82df1ce41da83728143132c013816f055a3f7409989e71fbe02846018fe2855b1da40b784cb004e0ab42b78fdb18763f7c2e986b0855b009c29b856f044e4fc422f82ac8ed31da4013816f05923f8a3b4c4cb004e1da400382271afe04c49538f408ed3009c7e6437386d61cba0b7c0270046132c7df87771f9a05bc7ed933508ae3d040f783730d6335fc001876882df310461e86b11e8207bc21793d9082e05bc3aa477780221da6a148f5a8d9f0d145ab44178f5a4afc18e831b082a105c28884ed092212f61f784bc8d9b38346318e0883b7076c33cc6f705b9132e26580271f5e009c01193690436214c0f5956b1fb9198e0038d788cbf2f2c246944e8c4716c431a86f70dea31d22dad33509b20b444299369052a16d413782dd8df60862046c2dd0119132e01381bd1f5d1306319857506da13044d7843d099517f60088d708bdb30fc7ee45018fda2dc2258d3010c6612c423c85010c6611e40af955308450f8e23c8c1902be108c2aa83e326dd171e35086a9131e1a222e1d4551fc114de6218fe2840f16c410344dd84923152262d4551fa911fe0088f5488e3000c6bf42c98c5a2ff20dcc5b11405009e6768026832b218c3e54027832a009c16481b8867715bc1b7946885934e7c87041b9804e3b040cac195273e065426d92e9273a20ac0dc82c9004e0ad406d94291d250b260dc8027032a4ba49ce84db00b220ac16484db25d24e74415805907a247c41c983bb0ea60004702419599da06e401385b9067644240ca8eaa8677009c0dc8eab055e44442e185b90c4506e60dc889d0372009c29b42c98742479210ac3a1067506e601381b925d24e7426d882b1cb906e60138ced1d5506be4da82c908de11dc30d40358ea636a2013c027273e009c2dc8035035e06e40ca90da837300d48098035037243740d780011b7e0d342dc87568373009c15781af9ed200d60138035081e2faa01ac027006a) (ReplayFast.packedGroup 6 0x339419641618b5a16ac8c640b7816e05848ae913d041e457c2db8411229a408424bd2a1192a10bc6638aa6882344f4810915f0b6e10448b2862b092d1046a6e8c7c841f16dc38490dc82c302dc0b0913f22da083c8b584d3229e0d2ca8b917317ba2cc422b908d059a0924364828318aa1c048ba873708220142269d16b09a645cc44c913e89a7158481192bf0fda2f94329857922e1083e896916d041e45cc8118407211a15843a7938b09a5083e896916d10ce134a0b0c1612286083c893427386a21b82107c75525ce042c40f85b71f060f5c0008dd706a2083a0b0c27302c221642db88990e0a44da139c16104e620ec2db8f8d204e502c8a9483b8ac216dc41d834b0ce520ee2db8f8507ae20ec451c0011bb109ce2db870504e62266318843284e73e4c40d8ec88477158495f8461197e09cc20c42038476080a0b0c1611132450c2b0913b069616dc33948999f06220e40d8eb882c305848bb85b70e12438a0b0c161225e16dc38490d6807700ec3c2482389de21a23d2c0011f0905863d28161104520ee1a8810b0eaa207c973820e862f15843f687ad062d208e7b490db153e0e4c0da47a591124a0401385b71f2a35d41a8845b0ac21d5440f87ed25ce1b86473833482c316dc384816104ea454232ad519065105862db870925023e2a05bc83b0caa02dc8ae916f22da0584269cddd034700047c4416186a2208c3cd8f890fda260c43040b7816e438c05b90e5016e437405b883b0caa1874441800102c102de41d8655016e44f48a1888322762cc484380091f0502de0d184d322c202dc8a98de1069a01442179026816f02dc269c0011f1902de6f091811f1a064c3aa92e7023e086c05b81e90c62461400484d2816f15843f6882d0f4a064c141817902f63b0c1d18c2b016e011a0d1c1a322c61b848aa8b31112f424c44ac0091f1d1b8637088891bc51b861a88f8f0ac21fb44c186e08347068c3aa92e71046376c0008f86912712d49f14889800254720d1c1a3110600044444891885e0142444c8891662279c09b888d801236a2444cdd906a2208c3cd87ed1306221e00490888347220c0b0c1a3032605847c28b3100063d420b0c16106f635d41a888989107547420784368cab20ec32a915d22da45bc4418f88910b00046ee48838002377409b835110461e6c3a7902313c62186004908c8cab218441d8655106e44f48a184d717aa44ec1a585b30ecd22061dd838a90ff0e2c1dd88d690bb135ca4b8163093e1104425d54d0f1919568af916b22f23e2c8bb865522a20d2c0008ddf104621743cd46558002377c0c994890ca910061d1840110964b32430c861107521f65cf88c100a121b62d983c70c360e32435c785058e0cf45ec486190c23da2433c7712561218687190e50002187630e8dbe90bb16cc339483ba24e44b489590d7106e20ea42cc01d22520144217901a907744bc898883b225210dca8e483b966242140048f80906f135caaf478d878e0e2a3b3c6730ac10be631b847d05f2109a1d9c3b3277919be337953a80af10c402b475b8f1a414202bc1f300ad1c662d692568d6710bc811465f801a3f6a2e5c1ef252513ae9e084eb214516160f7906a8ab747ec2e98e028117003404544f9a11a13e4850430f868a0c3a27cc42b1b65080e10181e489e310ac6ae44d38eaa134c97390911046424a269c231276213e43c1448d8b5a471a23ccecb08a63b12235d15522b64224229c7030b9510ee0fc84f0879b51cc19643c9826e4bb2187c75525ce08c49a0830f11050e96142908286bb1ccca95951e86830d740f783c8855316b490042a18b5a49620afc633266a13649b585b1186a1be4246413982a2044207ac06b208102fe3ad831a8117004407a808b006202fc7bc40f58026057c05f8f6b1e9e4ec47be40bf817e022c26b813902c502fe008808b0062004c15080f5017e3dfc7b58f6d1e9e4e447bc42a1811600c405f8f79017e3db400980bf1ed6134c669417f8e062e1a0afc4790c5e022c1a08c190542108a05fc08b017e135c0bf953902722e8421383cd0c520b6401f8a75022a0aec1094139874a022a07ac4791369022e05f80f50c6e057c008857d011626bca3e82451eb63d047f1813908523f840f58fdd16be001c4b9885882bf03d431b80bf08760aa4003801302be00446bf8f5b1e82027c229830b1fc63f947ef871903461c0c41d88ec88a718dc46642a988760aa47f18453199d0aa607a8637017e0c2c15444539fba10ec668875525ce004c7ce8231189e344a21dc0bf01ea0a4631b829681eb3ebc07a8fe519a20a147d780111eb6004c3ba8f9c81eb03d47f1862f052103d66678faf04520d042ad408b817e03d404541398c6e04e21f6c5ad0b56494a1a0c63305230a5c05f4215a66a136432f40bf817e085405f8f8905225554003947d00223f8c6bf8fe11eb63d040fc80131f3a04c446d42919f1202fc7ee80131f3a0a44008947d1eb63f84229854b1f5d0a4600980a11fca02fc0458fe31f123f747ce81331fbe16a43aa92e72682333a09cd47d027102fe1a080bf0d6602fc1a0829107da3df423c8c1910d20a8625f84c905424dbc21d43ed87da3da419780bf07da1d0423580271f2a16a47c28585068111ae64483ed868202fc3b3883708d600c47bc86370b5210ac9d883ed000635ca41bc7670522)))) (q (q (ReplayFast.packedGroup 6 0xd346904411850a05fa1fbc5ab22a242241fb86c525d10fde844913b22b64e440059128867700b4004833b1f090f563f68bb486d7009c7c0433b8b563e2c6ba8f37058b0d3444842c3a2f60c3481241d386d61dca016c1d3005a45ba0e9c02d03a6008a107c5bb091214bc05e41d3858a083c016832f227e0b0c896801d0ade074c8b98ebf0d2a1ce459d836b0fae11d418841d38b6a45d41c281d2858b00b48b581a3005a3774107913f0b560cbc162908d08c2008c7c4800b225a00740c9833b22e2408c1a0c461176d0cee8469023013e1db410d823126d245cc127c6a10955083e127802d041e44b4162908d044a4e44377917500461e6426c928f2046557459691708607000c6ee424f849e00b48b5424f805a0c4c9c282c5211a11841278ebe858b00b405742c3805a083e0058f8883a74234057c0091f1100b6197802d015e309410740af815e2fac76240af805a02bc19783a103a610443a1820e83a700b40e98c25065e083e01d878509be0b04432800b07c9074e5f5857503a603dc7608beb0cca3b220e9c1d317d602bc7608beb1d960a147638bd503f639b425a87b083a70e842ba85b303a65114a00931d10ca11220e9cbeb1d822fac2d985750bc23b2c764828508be5374181402d815e00b48999145004e0584013918d050a1dd444b402d805a074c01d8beb1d6d00b60e98027005a083ca06803b232219948bf420f805a064c0e980af281a00ec5f5820f050a4b841138ec8841f45243329140805b0cbc00e8027005a0b148c3402d83a600ec2d980270af2083c197801d27220a140e9803b17d60e840c980270b5615e4057878517aa137c1dd84b505860cec30888651072112443a844707ca0bdc17f882508ae0e2414c871f035200b484b869f0d190cee1d085b30ce2176c376817b0be10b1601389e719a604dc1128de9000642620e9c0af03a644cc1fb914483db0a1494a41d3815e074c8938341074207b489c939d21ad07b61d085b3050a075c3da87bb24fa4afc33a912f05f6435a0e9c0270b660e840e990eb05f62fac76541d3815e0f5423c833b0b660a140f681d3171e18bc5f58e9e83db02bc1ea8479050a0e842d98193004e16ac17d878517aa137c16083bb096a131c3088865058617e418882c5108e0dbc35192e703da52f219dc0270b56463c1429391067600247c84479a1b20e842d982fb08232fac75c43d5865e00741ea913307ef40a4287802702c246341f3d3d30ea90f561ea8beb1d6e15d42d98027041e2f5416084c710ca20e422482ff0dfe20921eac5b307420bec86b85b307420bec269861d21c5074e809819303e6074c874433ba00a4a5484a42d7844a260c230809285971c042fd41d187ce07a2057c2d705960744057856f1d3e4384968842928d20d14963800f20e902be16b82cb065e02bc2d590e4860f0d1418342d785960014197805902c202bc2b783d5067651a4005836b05ad0f56165800b1ca10b2e0e7832f003a15bc43b81d1065e073c00e856f05960f54a3492d1068a10a48708b4d21d10f561658e9e87670d14a3442cb865e073c00e856f10ee0b2a10fc56f07460ceca3492d1002a0dac10f8447276e52aca3a421f87aa087a1c3c1e9059b1a84aac4135826a31ac16686a50d423202165c05902c20cbc0e7801d0ade074416282cb0b060ceca3492d1068a0dac21483b3070e2d348bc43b3969a45fa1c3c2d700120e1c89792c721090e1e1c28b4d211d0b5e1d9831109a220a461542cb865e07440e7801d058a016416582d6870b119c22942d79d6e3b04743845f08f10b2e33280091f150b162b7917d1d9251a4968834508524b1c84b80091f2507460e886371951074619781cf003a02bc1e18160815f0b2c16281d10742438405783452a2d0b2e16290e9048e18c416594c703d2002c2dc88430de21b74387839117a60f92165c2470c62019c16b81e8858b074402c8005070a0b14165918722fe09f46f4438580b218c40078247070e002c25583f700ce071413d821901f215e419692d1070a0ad2165c1d1059645dc813845f176e460c2bc8ec328d24b44007834508524b1c84842cb800a01640e882cb0c562f543c284b5077610441a883350fd2210497a84dd0cca45e226ec7030bea1b0430886ed0ce110466f18ddf0e06117c44588091b520a0c50a42cb97aa0b040e3c839038e0bfc62b8824858b2fac764403b87420e7c01d41d18aea02de31b81b6803b02dc00e915d2256009c2d69168803b02dc00e913f05960b148b681d10b5a45d48b5914f0696408c3418b1929722d34846845709ba45ca165c01d227e02dc0e883130b5a4e148ba8c6322e60b14165916a844304dc11042cb883a3afa162c5ad0f9645d20e8c5ab22dd007605b841103a2449c370801d0dc244a4162912f0b5a44e4165945522690b2e8988987210a19fc89b845f05961a4c10d864701451b86162912f0aea063c3329136858b16b41e1913883a302dc01381d10b5a452a0e8c02708221b842d6918722fe0b140e8915b069640b43abc5a70ead194e4078652858b009c8bf9187231e20ec8ad834b285e261c22b845f21320b148c8483b804e0e8454f8f94858b31ac12482cd0c620b12370c5ad004e169c38490ea8a87186c24c44d3874215d41b685430659104620885ab226510460138160841f0e845ea84df09c2) (q (ReplayFast.packedGroup 6 0x540a0b7c739076a05bc1b794ab00991c3e2a7934c898b004c7c384c50b7207c46768fcf2a3a3ef4376d3d928591b860f988568dbb18bc21946c5805a458a360d2592476494462490ca8d7b036c05d452b8b5614aa35cc5ab0b5a49a2359c08b0d1d1ab60368072850312d414046a98b5647ea352c02d22791a8ea2a90610eb5112641284490ce11a7e06d84788d1f00b404091628d0702048bc467f88be118474d46478b56545a30ec02d22bd184e0fc93a08bf716bc07c45f986a22e7a2e3c09f120914ae2d6920a8a1f11849508cbf192a184a263d4b527c1127642f859e88eb16b491843d58a9e1554227436b86960d34716434396d60c62040c0810116178c01690dd0102022c2f1802d06d620dc8ae421f801217c2040c21f0bc602041ea85e306d616ac0c9802326d2086c9af421f8bc60d0c10f43d58bc6020410f8027068700347c085e307a9020604084751f15020623a8161098e3cdc10f849d1ca2001c6ba8f85013e10bc5da8b5d00a21d843d68457068a020418e8343018a0e4ca3a44c788ea3e24a6f821e893b11d45d3821e88eb003410f445388c6114a1eac013043f00b48ae802d043e0dac02c90dc843f00b47c3802d043e45741b581cf07aa0074161802d07aa44ac0c9902122be453421791670f2a0eb210fc02d21ba00b41ea836b0002073c00e915d22d2457c23a9167026a087c75e4475805a44ac004908b1546114a201c5b3092d0f56016800b1f0d0dae23a840307aa004c1b58f8888eb00342014411885e17ba201c403005a3e1a201c02d07aa002c895802722b90f561ea802d08063e1c24e8f82880700b41efc0131f0d0f56005800d005a44ac89e9429075b00248454287869a19cc143439d88ce4e3214ec39d25dd074e31789af087a074c14e84cd0d720eb4a7441d388ea074c35e43a7899a0f7a19dc4d711a905fe01d817e8597135c49382fb17a60f9453c852b0f82100a10ac11f0b8e0b2c3cb41a3898e1a2a0bfc78509be0b0443283e4806b119c0bf402d806a068c0168ced22dd057e10a815e834f0d2c079402d806a3e3c0168035034605848b7915507aa18bc19d90e51d8a378c26b834d053a5494212845708da0e9c214838b0776069a1ead15523160cec6f18009069a01dc849424f869a03ce958927d066e4cec02840af8c5210fc69240358346093c0578035211a3e240798885069a008c99a845707aa0cda079c001082244fc8ba85ab065e37741a6800b225a00740c9838522e6208c22b80f2882345d49c8800b225900d6057824f034600d420885f91ed110467b48ced09ae3e542878f511f26119c2088f82806b000401a45bba92e29b40b140358346093c01a85f90b5616ea2fcc4d702c6115ca4b84290b56042c958928324fa14f618e82cf86720e4c4404035834602bc127803500020b3a277c46708210b3e86c8ced21d634cc16784ef0c5e43a2277cced21d60b3c2d584ef096a43a43bd8bb50e6e086c3f687011b7e1b8c34744ef8b5610942148051069a36fa167c5ab0e060b3c25a84ef0ace0e441dd853d20e90b3e1679074806b000401a45f189ae1094213849f091214acab1450f8b66235201ac1a309ae33b4057824f0b56143c01a8dd7210e0d3403b85f1229100d60d180af049e16ac142800b006a17ec31785f88bf7425c9c891368bf3068c2fad539036d00d62fa8567124e0bec1dd83930a7a00d22fac4d709df109c22b84ef02fe2eaa2f9c34d0ecd143e26b90991bd20d342d5850f232217c631784ef89de1092287c3d518f102be28780ae8b7736fc1a6887c8a1f068c004850f1ed2160e26b8bf88a1f0024728424f834600b4127914f2112143c0e7832f1f0a33b4005915b225200741c282c322b1143e676913b0b56456c7c2828521b63aec26b901f252a455c31487d928f6109c21f8457078e05fc1c59159090754941d3424f805a00247c241a3849e068c19dc0011f1d068e12781a300023e2a0d1c33b049e00b428787a5039e0cbc002801d0b76068c2d5846106b217cc2c185f50be200047c8856d0d42120c25545f580023e4a2f9c02700b2435a2c1c0011f020e147ca450f8676093c016850f0b0616ac2f9908708c225e45ae45f38b7650a42f8c0011f0116ee0008f508b07422489d91292722456c297c027229d143e002824e898f115c5aa44a38b6617ca23cd39d09b60ad219dc003049f00b412791551bc645e419d909328ce04ba19dc895049f00b4127833b21b643846df9075094604ba127c02d049e453c8b58ddd1f12002484686b3025d093e016833b049e3e2c7c28f511aea0fde097842f1e6d0b0e2d98c16849f0fdc02c81cf0b560cbc12791511bbe423c8bf834d001644bc00e8193070a45f40798457058618c437a86a104061aa4255956505c21c7c2a3854506f103ce318879d0436531c255806701e5093e1fb8059039e16ac197824f0016007423c846106b2143c6f48dd51bca114c0c9862b1bce1bd4350820309561ab4ab244798b5611e46d4446b885a0142127c3f700b2073c2d5832f211211840059129003a11ac0c991592112376480f809f176e1db48ab821b049d0fde1fb800b098e4504897908f004e4e448bf44c78a5e009c974939d098e3752297c50f1bae37a46ea93911b51143e2d5847889bb4ba49ce84c787760e4c3a94479869a11e4448900488f3) (ReplayFast.packedGroup 6 0x96400f80d10a3200c42db8fcf01323fb43188247000a07946c081eb0bb630447f3409980623f3c294834d0e5e3dd404c8fef0b5a01da2edc69725a91466068801f0bb63fb4123863104b20014a6380671b0207ac7ba949309561a4413d8bc90a323f9a2edc0d10e5e03440098fcf1fd209642d58077069a14a60028d8081a3096400f85290efa176c06887950f4a10b43c385ad07ea003c00f8f6505863d7a3d2c00f08123d8a3cac45f0f0e16b42b087ed154a003c0028d708f0f003c7b34613800a3622068c01f0b6e143c06885ad0c26001468b8d8a8c273fdc9fb90008bb714a401882590bb600c400f85b708123f54216942d0ec600146be86131e7d1df629485b704b2007c02c9301001e1df47a7846101a232bc1ed477d80b200c47b8452984b2007c294877d19f61e1c0078247000a12ac3ca8f611b0a338c7a34795848e1a44a6381eb000a003c46887950d2235c47b18bc90d423d7a3cac00508c22ed45ae87ed085e260c1a68d6e8f0f09643be852919f61e1c3298cfb0dfb15842d986fc8f0f158495f92b124fa2a6c4c1842f069a00146b7477d8a52096400f8059001e3d3c0028d7319c63cd2294c259003e1df4318800f048e0014a63806700263d646be8529095609ec10c86a11e7e337c7e84529802614a23bec259003e004c7eb8fd30a523f642d485db27963cfa2f6c28302f109662f682591f7d17b612c8fc104b217b400f87870f2a1e5c2db877d1f951e5600f87950f2f003c7ab47958f0e3f2c7e285a90b66143a3c3c0591edd1df62d6850e8297052c10b44758b5611d23a1c5ad1e35181622b860484b30964a8e8fda8e5f003c7ae4259800a0962376c2531fc5096600f8259113217b412c951d003e10243a18fe308be1c1c7ee86931fc1163e3158579090109662f6832f003e1bb4123872f04b2163c3a1c16f1cb5096600f8247001e18c47ad832f08c215d412c86910e0f3f743838d7e8e5f007c161886a8ddb17b4a8e8fe30d6a545c336c3450e72396a329c00f1ec917b60098fbd2a3a3f322edc00f1eb114a602c8f70889314a4075440d9132007a046c08d08190f7ea6c801e867719c44328448803f007c7c1801f1f120f7c00f802d0b6e003c0028f511aea54747c2834d07ee3e2c6768f95050a175c7c9833b1ed1175e2338845182913ce3f187ef26550a1e2d69174803f001400f425b83de4f620c6c5ad2099041669d8104803f007c7d78287031a0f7c6bc85d725123eac12d85b709e63eea12dc25b1f55175e00f951d1f5d0a1e0c683df003e35e4197828709ae175c9448fab0bb60b2c3ee856724fa316421345d78d6e3952143c3df003e3ed40c68d790bae4a247d5825b1f7616cc14345d7803e3ec41ef8fb5031a175c7dd85a90cd9175e9ce83a31ca913ce2d685f284b74ba4279939c82771fbc329401f8276007c314818d07be17d46bf947d1f7e0d3412d8f4103de17b212dc0f31fca16a42c98fde803f04ec0c683df04b6007c6bf8fdb1f7e0d34a2a8cd128a6014200fc01f1b023f043068fef098b16b42d985f2803f183437685d7098a158400f85b70e0a17cc6188fc8803f3f1400f8f46898b16b426287228baf16ac2b985b30bc2175a376cd8b050a16b43aa87bd16d235ba12dc13b0af20f7ca8e8fdb1cb6003c12d8f5a8cdb1584323c7ed257e19d22ebc5f30bad17d631485f48c3f54e4240460d8ae6189c26d92e9090203dc31f42638b5a392209dc13b04c606341ef8d7f1fc207c42f68ceb1fc917b699a84570f8e17b20e9c56f03a504ee1ef8263022e35fc7f08fdb03e204ec7df8e5b001e3d6c23087c702de3f72131c18d07be547413184d70c1a2fe40f88e571a9e176c9ec87e28c1b33b46c390011f8e4dfc2edc34d09ae341418c842907261df22a0c34d124e0bec279c3bb07262042131d51d031a0f7c2a081170bb6098c2798ceb1fdd13ce09d8ceb1b15098e6bd8fcb0b5a0a142798315252e395c7e1817b0f7a0ea439682628bb73f1c69d8feb27b216cc6608cb88a834e741c985b90a8207c42ed860d1b020d349ec87e3063118360f886ec8bb74e7c72b45d78e0a3f222a0d39f1cc5098e7e585411f8904ee1a681f1132a1a742168d1701222ad409d87e30fbe11643de8831252e098c5c645418b521d520c6c18d1ed910d62b585db0e5a187a1a1c3510a8107f62d38567049d01d603a87f10e5d06361ef832f004635cc3068f75031a18a41a18f7f0b5a00ec2d985731ede144c0fe8f7686873dd46b9944509aa3ddcaae8f351ede10d43f08342831b35cc01186471efe16b472785b32a3a27c41d48bf91ede0eec14380550cda3de47bb86190e5a175c0c68c568c8f309461f8f6f01923dda306cd730c1a3dec3238f7f0b5a16cc2b9951d0bc24a34a8b8f7c8c8f16e4a2286271eee0d442b98481262a3de43238f7c8c1b18347bf8285252e1ef42d9951d0e8518360f885b90f8618340b692972a3a1ef43a1d42d1edd0d0ea22834307261d0a2e5c24f01e60d2c6c144c583de3d321efc3df00263eb400984c51fb20a142d685cb1e7d1dd6236873c8ecf1cac5578cca806700cc022401f885e07bc3b087ad257e020c042831b154e031400f84b501820a0c3c3475b8b5a0f9a3a8c5ad0ea91ade1d184d72a7220bc35b875116e91d4e1f293b6898b004c7d684c50e6f004c7e6471f8aea))) (q (ReplayFast.packedGroup 6 0x35846a8842f0b7234c498a8d6a835302f40d482231e2216ac78f8eab0a0e3972111cf110b720cbc3a041a9817a06a419c8e7719c6088a19cc34d0eae16ac73e8c631d0239c411393f0835302f40d483388447396c0048e90835306a41628e7083530d3444894291cd2392c34f8e6a817b06a405e8ee6841b16cc1068390817b06a405e85ad1e4902f60d480bd1cf23c441118d6285ff00246da4223861a3c9479082851cba0bfc1118f2285ff0c4ca0786251e3e064c1e492e11e3a086c328941b0899088e1a685d700123a4a0d4c1a9044616b417f42238352088c738435d87ae0d720d4c1a90e86358419cc34d112239da0d4c1a9067250a46a980091a9d0ce61a68891067102f60f580bd0cc10bfe0c682a905fe383a330ceab00463a8c19c842f29ea075c96187b5096a49f46aa85b30d32338205ec0bd0b5a3c942d68f1b035306a42d68757069a35b20d4c5ad1d0502f605e8f1103523b9a106c4d106b906a60f58e791ac63c941a6830d050a3c840eb8e5d0f6a002493e874b1d2631e49c58f23281a3c7205ec1a91dca39dc2178e5b017a0a1478d41a983520834111c42f0446356a106ce71035350a419c842f0cc202f414182851ada3a7418681a9041a3cc205ec1eb03ae4b0c3dd84b50ec2021406280c1017a0ac407082988cc3399c21782850cc2353c732830d0bde398ca068e5e867350a473480091c950bfe1a6875685671d5495892e724fa047c6118338821b0bfc159810c8efb16dc5b24779809e4f522a0c5a70a811d9e65380508eb307f42f947419ac617cc7824737844a200a25dc5450a4612ea399c5ef1fe91c2e2db94608e0f15843d68e991aa61a74747437d86fa11d230fc18b163e16bc30c8850809f187c4f8804f152914862908fd08dff1ecc7ee46b5a7e61aac6424697801a396a344c181022119b6216834b0cda347230fc37d0c3d19b61dd8ccc8c3f27c454a8a9917f103ee2be83b50316168c53a931b01f605922edc5db0c2d17960c98fe88bb70ed445f42e5830e0b922ddc6090c1e10141f045318e6614c460d42a784620a9a2c8c3bb0eb1163627d858c8b1f0cec53582ff0dfd161e2f2923e8aab18442cf41d99b1600246de41c3844a070c0ec454b850a20320fad2b12542325493e81f48a730a142eb45298f361eeca0e45198b6e2e3a0e9c08b03a513ae0e784ea83cf051c0f345098c4a1de2280c08b22d51006045840089a7022c2dd44ad8b66134a0b5c08b02d5126600f937a84071894101441d829644ba04cc0fd0131052e005801e8143007c7c080a109323e5420e814b1f16022c7c3802d0c5230447c685ad034e3e1224cc41d029651f47c5441d9f2a3e4400f814b1f16022c7c3802d0b5a10740b3c08b039e18dc0b3441d9f060a1467a414b803e3e04050841d1f0a007c7c0814b1f0e00b47ca85ad09323e242db83f71f0650a47a880030be635d224cc5ad083a3e140a58f871f22158495f934f1ea23e24001802d0b6e3e1436c8d74883b54747c440a1804e02820a5c32f0102052a1fbc1cf07ed10360188c0b0742161c61b883906760bfca3743f7a7ee00721efc7e313710e662ba841c86474c4c642430f87a618642b585b7190a4fcc25695130c364f7441942ed8b6e18bc2b482ed10f215541cc849885db10f41918498857f186416042bd88ce0c3c03b416798220072068c5ad01e5007e04c80130d1e059c00f840d01a1007e04c808b0d1e007c2a5816683c71584233850082cf02647b4809902ce3e2c0458f8703c63e4c00f802d001e3d4423386371f0a16d430f828717ba30447c641e382ce026400f8f8b01163e1c01681e31f110716847808b2115059e04c800f1f0a3d4400280131aea0fdc7c3414b8e823e22068c0991f1202647c58f9301a20f7c04c8f950b5a007c2c78f910bc61d0422f8bb71e6d0346009868f0133007c04c81c528ba30e41238ca501a2059c147814b003e026406886371822071404c801f28ba115c15f80d1000a078c0f582bc857f007c04c81c501a2078c17642bd9afe1f1c7ee4167803e0714068809903c6008a068c01f013207141238ca528ba07ac0028c390a7218dc04581670b6a556413d80d104321a8415e85091eb10af604c801f0c6e071400282bf08ae091c0b385b528ba14e461c8ca52ab209ec10c86a10d220af438345099f7a35f47e887671e7d059e00f8099038a091c652945d000a30e431b85092ab209ec982889f05360bdc0b382c30045142604c83c399da008a0e2c01f013207141e185b5106e14241768cd10c6e093c0028d7e8a1320dc7df445598223fd21e1c023038a007c04c83c30a123dfc2d684548a13142400f80990c6e12040e2808b1f7a102402a8e588a13007c0e283c30132022c67d8f7108ab18dc7b7824f000a35ca1e1cced0131071600f80990a960f0c0e28d0c878707141e186b51fc619b403b43c381320714176c08b1f99071600f8099078605fa0a5c8690e1609ec0a581c4857f091c6528163057e522a15ed45d19da022c26b85092a4a0af416c8401295105fe045817e83c7091c65281e31872517431b861f09020a6c176819929161a242c8889e857b058ca4b849f0a12517412384ab0cae1152068d47d0fed026606880991fb5096642980cd057a4d945778b2e81a3026468680d104b202640028d7f19c63d02068c7370133) (q (ReplayFast.packedGroup 6 0x3c5c31b80ad0c7605440fb83ed0272038c0aa41f78aee548409c815501c616b411182a10872494415189252196000c9ef40e3806e18dc0fb80f30696038a0fbc36b01e5055601b8ef482a31c2426b85a702c6526422b873110fd04e605686370ae2047401b824504020b94a42828f05dd04761028bde821b022c75340ad815a18dc06880228213060ca5040fb89765492068c57d036d033e93e8272815b02b401b80011c9d02d610b8187027102b614880ad011600dc75340ad806e01c60118ea51d6a13146aa406d869a034202fc28b0bb603ea01bc0370116013a01cc29b05fa0a6c102810c806f012431b808b0a82017c000806d00061524a4c84d9099a01c405a84a1094a00dc2d18b1f025605440aa8205042e0a3c652821b023a1e6c97387ed0fe61d443604037944205645fa8201006e060401c86be80e3012400180010a92526431b808b292a02b4039818117ea07dc64e820508fa085c0848071008a033c01b41f78512140c10b8071008101ce31b824303ed01b602f8541009218dc036829700060aca036c05f0a820124a4a840705c6168c58f8159040a01b403942e3a92a2d2440580738302085c0388072819f12841bb405f8522017c2b88245040a08043008637019e090c0f4828f0045033e17b85410092045c067832307d20acc23b846f031608441b493510e7d033e045854100920024159828f019e3294a01821b09d2168a159c1bf01160b8c1f440cfa90a017c31b86bf051e14a46528c1104360fb406741c9a44248741c29222837f525c47b84d2819f18dc0248541001202d402f84a10ae21e0c095811100720acc22b88690952168202fc57700bd02d604587b880db0fa431b808b05ea01b41718243089e11b41db406d85ea18dca4b88f7093e1394269405f83921504024808b048a081410085170a46060410b811100da2f8c0df80cf294214fca4c80b5074e017a291c2450402045c2914517848a080410281c9022e145c291c2f702ca168a28bc1810d5a085a272c243089e0ede35784aa839315dc0e441cb9f7a3f442f78d7c8393022c2a08049022e091410285a3031604ac93881cb039252841f683b7292e21a462b85230bba08442378014876f145c2ee8041076e30d40b1850309c9153e19b8fdd06962dc46bd45418c6e2ff414544e589ca3292191c08b051e0c8c00a4529a90a0a3c26680c288fb085c0c08138889f090c38a8a0c8647090465241f7851e07a2049c09300ba000472a41c381b60172071c0011cbd036e0008e5a817b49942ac926681270174a1480010006393202ec05d1ab615dc049805d017a036c6ae8c251ac1036e049805d017a35746b180e301b6357a071c1f71ad6318c6b381931a9e35846aa800925d216446a94093817a01746ae80931aa235b42d6828528fa4a546b4409380ba02f404980db801a353a049cd5d1abe35b46b1828503ee20346b580931ace503c208405d8aee0c8c06d805d01c62fb472a40e38386036e191805d01b602f401880e317da10349e18e4b1cc2150473143238d2e017606d832308fa01746128437089d017602e8ee488fb070c02ec0db064602f402e847d0a523094227c3a1058e2f64196844f0ffe153c9a186f906fe55c439486708a5302f406d832300ba11f4612843688fb396c05e80db0646017473b80230012024c78b8e9126d607cc1128429268d017677a8ea50b7233b497483bb1dfa3bcc77b805d0ced11e69b584d9266a1ba437c8c34826f04dc226c35103b90c8e19180bd089a03e4770444d9dca0c8e06d8323089a03e478d854b1e29113620887431e2e39dc0f68f1a88230e8416382bf17b20cb41bf886510790c8e06d80bd1e0239cc77e85ad03d909a660883d7181a5044a8f81910a4e54ac33d832281b702f406d80e301f21a5a049ce5b1e0639dc78880091d220894230809304d214a206dc41101b63954a3e84371dc9104606d81c3817a3b82072c0092155036ea2a80bd01b603e43a18f1b1cb60a140048615101a3a440c880e503863c4a07cc5b3074229ea072cf031cb63c5400485af01f2306c7488f190e02119c5c340db822e3c041428e5701b6039439b80091d19036e77a940d1dfe4ab40c8819328223bea05ec577089a036c05e8d5f1ac23554a318d4e81b7113405e80db1dc6104475194631ca9104677280db889a036c34b8031278611f423c8411044e4fc4a1344119e563a0479385ab082111e6018800d08f2392c73085419cca07cc0c988ba88fb022c72e94631d5511e62dc800d1776398a06dc44d017a3c0ca148e8f08fa3a9c974939d08f20fec06f80db07c911f67818ea70a0e3962226c0bd089a3b8c0068e54889b1134a14800d00223932226cf0f0b5a0a142268ad91e11113673a8f031cb20a142db8c0d153e12d41c981ff1e16503c5e08f0d1e0a4aec951439188fa0ce2111c5ad20c502f605e8223072233b46b04391844602f46768ee5069a008c72d8e77266a002422b83911d21088e111844d1ac107fe22d843903fd113611180bd0e8639dc18681a91e2d0e4611284c6867318a42848426844702f41118d5b1ada353c6aa84d7001230346a993911acd088e05e87590a8216b475a41a98c52093a05ec1a91ac606a405e82231ac216ac6a88757068a0d2c6ad8d671aca318c9f987a91ad604ac6b4822703e64aa2111c1a9017a) (ReplayFast.packedGroup 6 0x4b9c3f684f323f205641808e030dc60ce20a9ccb50af60604344811502a612120e1c0290af6213a0cec1f308720c7454487e3096a1d8c3de8870805300a4049c0390125059602592d082ab05041c985b7153e33247d841518116135c0018001059615242b38c46809710f435b839f07460f1c5ba87c900de2f82019c5a303160ed4019873880833f5c6318fd28053038c020818b006e2c7c99485a304ee084c15d802906d1010658f80370b4609dc10982b10576062c020804b004504762d1818b00be0ed439c88b3006503ee0018f66805300a402040e3806e070a049c0370125017601b805c8073099401c40378aa600da070ce15244a414c907938b2169037692f816520cd033e31a830a81373dbc6608cc8809f1d5408592b125ce207c0674039809e2a542d189f1001a4ffa01bc03927ea038c070809b01ba00c48378039006e00343208f471966064c66485630ace0552070c0e3013603740188039001a038467d8011001a001c018842f2542326c0a08cc90ebe12d41c985630ace0e2c0aa9475032603146c28d351ec1038608b809b01ba00c401c800d0022001c071803706fa14ec95092b10ebe49cc6bd8f571f8e047c5d2809f0862086c7e4821d0105037604d804f007100de01b8bea8073012401c800701ba00e40008e6681bb054401c80e3000216b42b092bf1cae000c72c8e63269e393203fc57d07420cec19694710c0500e601c807f01ba038c04d8039001a00c40708e650022114c72640dd8c620372070c00d1cc1037604d80c78b660cfa05ac0c70bed00e60718039016a037483890571b4a41742168091069a41cc0288631061641ba06ec03901ba038c05a80391e023c3c6b68ce31d3902d62be809b006e02d40708112816b00e407181eb016a03760048e66816b3a0c7988f0f1ada02b474e40718afa104201cc57701f601c40718745022604ac01c819d01ba00244f381fe807301c43a280fb006e114404d80e3022e037408a818902261d140048c0d153e0f5c0548487016a0d941bd82f515fa09fc25981e10c36134401c40b5816a1cd417240fb80e2026c01b8a9301c315f42d98bd9074204742cc83cc80e315dc070809b01c6054407d8071033b39fc7398e751aa20244740407181c2026c071815101f601c406ece631cb2353c73280911cad01c607180e102a200240ff819302a2080410285ad022e4ac40aa927303be4c5c0c380dd00e23a9a07dc5b30b5a0b0c07d8e7d032635441e48e7a81f718c407d85ad001206740ffcefb1ace3c246718e96833b064c0aad2b10eaa49cc3d5811f262e086c0bd85ed03d10426217813881c315dc07040fb822e005472b876f1cc619b472f40e1813608041028037022e03ec0ef8109042e037472785b7181a2a7c1eb819d09fe183c38b84e081bb0bbc07080dd002903ee240809a81c7012404d80e302aa090413280fb006e00c4930906b24c610e4950875f03fd090604d804f02a903ee01b804f01f600347a140fb84ca013c01880fb0b5a116c21c875d03ff1d549738037002200347f485e51b023d749d8811f274211ec7f64165a47e0c3471b415582aa00340b2415582aa00040b2c0371cb9055601b80e301363c9401b85ad0b661d02071c09b01c60554003803702ca00dc2f341658afa4b443fc83a328d24d3400693c682ab038c027809a82a303e404d40e3806e038c04d411d8aee2f641d082c706fe1c3c19640e381f23bda04dc04902aa00347f08155001a3d0404d811d01c641840b285612542326c1ac814100a21d8441884ed0a22054204dc155013600347df415581c6055483081ff20b2088c028834d046336640008f4083ff038c0aa90610462500c91b8d071a1648ec1ac928b03fe01442888491096e0fbc3fe423182aa038c08e906102ca055c107cb5d08c23f8400490c882af04e46958d2902ad059608b83ed0aee168c58f818b0c3e5284100816503ef0004668415786b24a2c028814108ba116427684bc827316b40ff845b06b24a2c028875d1042117422c84b707de04e20aac09b01c61e7c9069051243e10c45ae84610ed23efa08ece771e2e038c08e90611e3616b4296845b19362d74028875d104212e425b815187de124409cc7b70c8a1ff208ec09b1de9038e01b865f01c503ee01b800d1fd5038e01b924d01364864919924920be0c3406dce2b00023f6a05ac5710402055c089409b85161a5c1458f030516026a058c00100063d7204ec2ff1b01026e02480db1cee026c2be809d1cb6002478d8d611d22114c78c874503d63c5c056c43104ce4c1a04ec09b1e2e15f472d80091ac23c54748952108c23c6411883ce81373c4401bc037015a026c14a84d9118d026e05688370136022c01b8f028137038c2be8245040218dc056811d006e26bc53b844101f60274000836d0fae106c04d828f016902762be82450c6e02b408e8037135e29dc05881390afa09141008637135e11040a887d70756180c04e818682a300242be8245040218dc4d7843d0882106c23b809b06220a3c1d581870c0504e60568637023a00dc2be89af14ee0914100844102721f5c1d586030d7e061a09cc0ad0c6e047401b857d135e29dc21e808b041d0276a428241013903ee071857d048a08040248637135e02b408e807305ca061c30183ab01f61412071c0e3106e02b2071c049006e))))) (q (q (q (ReplayFast.packedGroup 6 0x3bca039d20d00bb017404980730002002404e89e7026236bc9d88e1a813b48bc85c82a71c3101ce13c800900e608ec746407380e6489c0c9800117123852049c05d0126027400480010c62035c3aa842b256215849738bcf17a236bc70c927d257e33742308cbf13062a6c20c83bf077a125425b835a81af0b746818d01217e387406b82c32459027616e8029244e027463581eb026a48940998cab19b902760008e150262193c3cd874f05860382049c63100e60024000842b047636ba039c2791ded017616e807300ba07243b4405d800201cc91092191c2604c413e921b00ba1da2039c0010c6203d202ec4672682147c2678799068a0eec0ca404d8096010c0148117030a45440c085b7181a0fdc25a86d28097010c026804b00ba01cc5f580010012024c70f8131247241640a690c08127188c1cc8e3080e70004039881b0b0e0b743118e3b013a38f41c28e3680e7188c715405d80ba000403980931e1a357c73a813103763c2c044862b036d024e000809301c6064c3328d6b0262046c323879a81c719947954093981a002425a867f0f4501ce00082dd1e463c946b1813107421e1454f83bb1e3e064c1a4864e80bb000473b8f111e3235840048131029a3a42025c04300ba00a4347881b0012012a02ec0290d1e4a04039404d809a01742bc83a12ab60cb202ec029004e15d45ea82c1058654840e3404d8c62010c04985790406038c02e8009000204dc24d8739068a013491a90c120b2039470f404d876a01342148739068a4b1c1da804d08521ce41a286310af2126c8638db3032604c49b18d0f16aa018486284570cfa1a84121868a826f19a439c83450af2054c71590c320be03960c9813113c64d8408d405d80123c0c00082dd0c623c442fd8e771e2a3a446b0819308c2027c3b6805d04360e1a071c02918621a3a049c63100860024000809311321ac401481170c46158427c8e2f1b3238ac95f9306812718c401484330d1d012e014811722d600748ae908d0ade07d2021c0430052012c049947d23d6478489d82dd23da478c07182791dc1038e8f3838501c9024e025804328fa024c07181370bea09e400081a3221904f643684bf106504de31480e3043e3a92071c0930c52000407181c281eb10ac70940e38002024c00492211c2641448598131027a0f2a049c029022e06140c085b707ed012e0148093009644ec8f487550f221f3c09880f48097024c071800102b204dc1d1881b02ca012c966816b064d05660148027022e1a9415f801c81c7024c00080e2826f1d543c880291ab607ec68440e381c6188c70140e3805244fa049c0430126038c00081370c6e056413c81a1034718dc2158e1b276200246d741598c6e13c409bc029022e059c0c240e3812618dc09b8029004e000431b81df064a086c0ac92810856038a0acc81b080104de0148117003a146434740938086024c00081370c6e068c0d08637182205620d1c1931712384a09bc637005245648a69157030a30448a981371145024e021809281c71d5497386ef1acd024e0d1835f000200240d1863701c638c46d980931c3d068e014811702ce1a3a049c56f057901ce0148ebe808701cc02181d301263b8401b90fe812701cc02181d30c5e078400082030052045c0498c3105f207fc01b8dc5220a443480a90790c9e1e6c3a78cd513c6068c88541ff8bea3a920f0c029022e007434780798ada1202039c0010086074c014802700e647b489d91e91bfe410422d8131263d01ce039804303a618bc0f081ff0342070c0c9848b0052045ca9c84d702c6525ca92845708da1e049db83790776538c43a812b0aaa01e20ffc62f118a10ac6e241e1805218bc08b801d0d1e15fc82d848080e7010c0e98ee100e623140f086231b8907860148e9e83a712b431781df03a605940258563053a21e20e9c1d31d45077e1cf84d7084a10f442541d380520bb4347862f10ba10042158d5483470d1447c4043800200a40d18043030a0d9c70941c3885638420d0c42b1c310616016914c80e700a477d8d5d0ba63aea021c1a30386010c00080290ab61a3a021c3b5009a1ce425381170046000439c83b50c5e074c039837f067a151c03783f30cfa06145cd81a10085070e00080290d1e35842e98f1481c7343c07141a38dba18bc60881590dba0606014914e82b3343c90d40938052045c04940e388561eca049c12b00f22d5c250873c80bb00a475f8d0f1e2500a60498028806f1f6426b8037083e1e3201bc4d7083e120a014c05d006e411401480e3163e51540f5906304460f9a097c1eb07cd01760ac812f00ba4fb4008812f001a3d6a0acc037025e00347d74153a49630cc923405d825e001c02e412f81c604bc01b91ef163e07ac01494552476500c1f3412f81c6062c09781c3163e07ac014945502a60a841f3925882a7038c0978153005251542bd8c3100123f942a58fde82a700a4a2a8b1f03d64fb4865877907cd04be071812f022e047401b91e30b4604ac0c091f902b2380c58e8152830300dc1a5851f02a742bc0048fae825f045c071811d006e478c2d180290c7647fc409818123ee10bc0ef81530d420564701834d025e42bc12681a283bf00dc0718117023a478c0c08faf23ee47e458c8792830300dc014863b102647fc08b80e3023a478c2d1812b0af615648fd864f0f36) (q (ReplayFast.packedGroup 6 0x1eb43b0802909ae00246068eed1ce207ec7458eeb00d655b421c93592a76020c9d886ef025a05f406c40678086012c82291fd061a380c0008fae80ab00a401680a1022e4ac49398055004e09a400e4055805244fc025c09d0096010c02a8067012618ac085929d011e01cc6888f351ae63ddc09580b3000601e47ba8f4f1ef203cc9d8834516ae3df2049c62b256249cc085929d0ac200a401380d7011e01cc04980b101663d1c7a68d6f1e8a1bbc001821b1e6607a422982cd1e9502ce2b092bf085e34440288a9b282604ac1a28ae516ae36240018f64816318ac6c080e50bca188405840938b6e01e47a284971fcd019e02a8043013a012c033862b256249cc085929d0ac21eb40148027011e01cc0008093016602d46cf87bf0dde086c0f482cd0dfa368a05ad2b10ac24afc2178d1100a2332454d8b5d282604ac1a28563066202d40c98443001236da05ace3f16ae391a059c0010c56038471b8e3b03262e9417f40938c5616dc1eb80790126038a04dc5b31991024e41a87be80cf18ac95892730ac2093c07980d700ce09e40008b6b1b9e0b0c0c98dd3174a00246d340678ac2035c315805d256249cc0598eaf1d5a064c1618eb3174a0024742405580860274025806700aa02d404985670135024e06e8f750ac24afc01480270126000c6608a9b1e9d03762db809b8626026c7ba40b580aa4ac4939810b253a00a40138637064a086c08f81691e6a4d647bd40558ac20c4c06b80dd00aa159c2b2863104ea17cc339834701ea02d42878133020d02d695892730052009c2f2811f01ce02d207ac5f304ea0c4c07a823b021204ce0018132821317cc08340f59b02039e0738fed057a02c202ac56101ae042c94e92bf0052009c039842b00aa3304073848101ea2a6c083800301f63ccc09c8f62820f00a40138d6f1b0e04246c540f59b023fa405893b105863fb2073c029004e3fcc7a28fe702123fda06ec56101ae00a40138cc11cba398c73381391c95019e021809d00ce012a049d2b124e600a42158dcb03a2086c3778e451c9204246cf406781ce4ac49398029004e024c000827900ce159c31885f301ea158433983470be600a401380b50a1e002401480271b7636340848dbc816b042c94e882d108238f46cd8bdb1c72037471d806b26b207e421c953b03261c0c116817d0169019e014802701ce024c0008279256249cc215806701eb1bbc7228e491b3e042471b4067885600a401380e70126000413c831304360794033821904f6002407a81070b66143c099c07d1991041e71e8db501ba0e1471d40f58052009c25540938002039c0148027001203d42b385650c6209d42f980930a1e1c1a07ac42b1aa235a46b181091ad9039e95892730ac200a40138637049e035c192821b0dde039c00082791b9d039e9589273005218dc013856101ae0c9410d811f03221bbc12795610002359c2db83d701ce073430540e58bca047c0a7821b070e3f9a071ca9f00f20e4c1788e3481c3080c0148027022e38dc71a81930d421bd4255956504360d1410a879d06320eec22b83930a120e2a06dc7750671035e3d687ed09ae058ca4b8457085214f2059c05d00f23ab204ec0290096010c08b802d003a16dc1fb802d1822028454f8393062618dc368404b8086012c16e809d0ac21eb406b862b20c20fd468280b281af042c94e82dd085601cc059cd11025608c42b092bf085e504c0288157068a083c059800106d62d5c71840b39fba2d5c7f1409d8086012c04e810b20be541406d409d85ba18dc02e824f01e6223c1a2812b025a08c437f8c1101ae2d5c059800100063d6c7f2809d1fbd035e37f92b124e6042c94e85610ec20b7406b800100063f847ad8fe51fbe4d640fc8439070a1bbc0be953b01060366115826c81af15ac71781f90872507ca9d40b38ada18dc01481171c6235fc00482bd09f102761c28fe2812738ec71a82bd1b69017609984f30f22216a026c55908a9012e0148043009600a401686371822093c07980a106260004936404ba2d6408c2b092bf014210bc54d88608087010c0258fab008654740218faf0097010c025804d0052028416e81171f963ef402e8fc101263f0c1618fc908be027429d8fc5020e0eec4f88e56813b0b0c7e4845f1ede158410687ed265d024e01480a100ba3f04099856113ce395c3f68fc513e208ec1dd8f57066a000c7fc405d8b661c247b7404d8096010c02e804d17d63962026c05d0c6e00ec7ea804d1cb1017602e80930c622fac72e86651cc9024e0498029014210ac5f583a101b2353a049c0930c6218ac2b092bf013a3f9c7a28ff517ca3fca04ec0291a1e0282049c0290142042c94e807317d6397a039c13301660ada02ec6370052028416e8575090205fa025c0431f7e010c0258fcc809b00a40508f3f0eaa10ac3c88d7d00d6554465b404b8052010c050804b1a1e3f6c7ee856f009a18c4376404d805202846878fdd0ade00a4050842b03ea35fc0018f5a809700a405086371cb610ac6878d7f2aa21bfa021c0430096013402e86230f9d017602e91ef0002380409889e71dc6206c8f9405d8996000400492b124fa01743118d0f1b5a381c6ad89830ade0eca02ecbeb1dcd01360258029227644f40168883005244fc025c0430096013402e80732426064c0008b891c2101ce039805d04f2) (ReplayFast.packedGroup 6 0x343c07a41578146055c0a7416b800202820abc5ad02ae00040b58beb1ccd05ae2d680011f95055e01481570b5a16ac0b5918c82af16b40c6803102ae09e44f88bf900060eec25a8fef1ece222c7ec415782fa06340ab84090b5a41ac2d68f31010a399a0abc5ad032a3c940ab8e66832b10242d682791fde16b42d3842f19721e440b89359200106362d685ab030b00047fe417d82fa14aca14800327f105f601485ad02d605f490385850f8505f60be8157025a06062d68fba82fb16b40c69429000640420b5d17f0142055c81641539a1e3ca20a7c5ad02a635b413c8d8a825b07bc3e140a38146052c09680f9014604b401c8163025a05ac01880a30aee00142f1814f0b4e30ec064881902fa37fc70286cd1c1638041f88e0682fb028c096816b007200140188d5f014604b40b580390016395c2d380c9007200146b28577007200142d38819113630ec1a58d6b02fa38e4365800f1b6905f61f88d6882d7028c0968005007216ac6b34071806201c20a7c14f025a028c0b4c03902c7002c0aac5ad1ccd054e2d58262829f15dc984812c8193519431680c8825b028c00280a3001635fa064d4650292189c6428a8f0d69028e0a780c9091a37c409680a31be246f4246815302aa12343168433234202d40a98415000e201c46f91ae82ab46f43168433234202d43868df1237e001ca8f9433235d02d621680b482a7123431684332342115c62a821b0e1a001c8d7846121421b248cb8c63273615dc2b5842d225a46fc5c681f11a31028e8de91c50146117c0a940a3a8aa028a0a9c007235d028e00191c3238a46f485080a3000e054c8d791a1269e261c21682ac814746f485091c3238a46fc34980a3000e465c12a91af090e08a43e683f1164a44b48d08a830d4d028e34986350866468411780a2825b12340118633182246fc2d3812d23424cd422b936b0852022ca5c91ae825b4cd422b936b09b218cc60891bf0aea51541b684c10ee615648e190a120661c448e286eb052a1bcc8cb40c98b5a053c2d38155025a03246768df2819303240ad90ed095a43ca0adcced0efe468a064c03102b243bc87986331822032487a415999da4e7c76a412d806237f48e891bb21fa12b449384d705f604b4a9c91ad0a860eec1c9897d23ae1864aba83750b3612a421041558b5a053c0ac81551bfa22248d64155829e05640ad939f02a9056e0a7815902aa141c3bf8e5682ab055487641598b5a056401885ad02b627c45fc8003077612d40b1939f21de222c83b4163a376222c854415b8b5a3b7ca2a815b010a141c87c415b9f4a3dac9ce805907263e5c0ce8f3882b337f46e085071aed055e2d3940a82ab169c2ba83a1153e19520a9cc7b06e250ec254815a829f053c0008412829f16ac6fb40bfa18a0d2c805842f017d05360a48a9306162fc46428a8f0c9a1aaa09cc551109a1cb209bc5310e3a306a058c7f9016104d65bd88b4826700046fd412d87a6134443d411f84524f82084c5ad107e038a083c0290b5a45740139168820b00a416e802722d903d62d6925081e7500c073c2dd22b90396014916105ba4912071c5ad00f50386040913281bb427c0068f5281b30e3c54b838c81af10b466440c5834e46fa05ad455238502ce3aa876303de10bc975899100a102c626f84471815026e236872680f701ec02180b1016600c404d80b50ba63ed205ac09b008602c433140b380f602c40218367000e380a058c07b0086026c0588367000e00c46c289e7188a0b0c6c493b10bf902c600383671afd026e0068042811f11ac8b8407b808601ce0148055801a0282021c04300aa012c03991f30ba61ddc7d6407380f6010c0258fad04f23b8a021c0550096010c03d808f00e5024e00180011eb1023e049808f08061f5479f4093813610b47ea800106ce3892039c07b0086015402580930c5602c4315808f0eaa1e44039888f06421484095862b0ada12043ec84d702c6525c24f8429028201441c983450716167c1ff83c71a7d02c621584728127012c021805500f6024c05883131a2204c419084730e12135c2db8163292e06fc23784770f0200243a940b18c6210ac3aa879100e60b0c290409380aa01ec0258ea71e0a396400486370be218c43aa879100e60b0c783407b80aa012c6888fcd02621f9a02ac0290086012c02a915f005201ec0354085885a1c2a03dc0a10d1e40842db940a80d700a48ae40558052012c89e915d21ba1c242db868e8097010c025805500d601ec04286231f62343c0598f3a810b00046878623010a38146ca80b5085e0552042c4cb1f5d01ee021806b009601ec0428f6d0c5215843f684d728f6109c2148457059e0502042c07b00aa01ac0258623010a024c31182ea812700dc0048279000238246d693b11c190216021805500f6188c03586290096343c6888ea30f8a04ac10f86cf01e501ee0258faf00aa012c265406b80ce010c025805500d615843b080b1012605ec06b807b02820e4c02380c51e7634ec04240d780aa012c02180670162024c0bd806b0b6627c41d48bf904ea149417d8435220502c62b087ad05ba02c403d8d05000201ec7028d951c1e04e470540b180d6160c31180011b8502767768ee70d3a356a035c06b1ca9024e085929d020901ae16e8ea300d601ec7788eed1ce204e4773406ba56249cc085929d0ac2))) (q (ReplayFast.packedGroup 6 0x2e1c3da851d26420f04169809481e7020403985a70d5203248fc40b988ce19a405a80810aee01cc00c8c790fd64a3c0ba817702e230543548ee51f5e30ec0c5819b090e289205ac08128060aa404b80b9016a05dc2eb40b9810201cc0518345069a0d443cf80f502922fc205ac2a1016a1e7c1458742816b0fb42bb8559249a028c68b8c310e31025e00c93d48103052c039c01d00e60174896817702e204b40be405d8036007402e8e531d42141c0d9405d803a4e7c4f8805d012d006e00e801b0b5a02d413c8fa880e701cc01c8081016b00742d68ede8103007401c81b3007203e404081d31c9d020600e8a9f181a141c1c984b509aa51547528eab15123b6a039c0fd003a00640518017035e465c85091c11da605dc02f8b1f1f3a46840f5800d03ae03cc3da834d0bae49f419a8983238a0eec23291bc803b02e40148073004e00740188160803b041c0e4942900e600a40508027016a0f5c3c28a9f181a13fc05181170b4e00742b5826902aa1e6c10686d9031e44ea039c195005202e4040807302c206148b740738172072401480a1022e16b4a14816722ea01cc8a58c0d07ae2a7c00e84ff058608340aa4167814602e40e494290052045c0c2913f02ce18d48b584330d46453c4f981bd0209072601480190b5a42640c2908c8123515497c40198122006401141c7a37a00a416e916a81e746bc01480f2835f0a1c014848c81e703cc8d741a18aee052a0cac029204506060a5848c827303f40a54091827206040488019153e16b47bf418180120ea400c8e4e82ab169c2b5951f0e6a149c2708b650e3904e604880190b5616b4892411b86de163a048c00f0121037e37d82128123024400c8185012d02460488185153e04e2048c01907520e84048811b28aa00c406f413980323daa08dc5a709aa18cc0d78be9084a20ac1e983c5102e53c42ee40978b5643da048cced030a0064048803913e22fac0a583bb012e046c018945521e6006405190ed21f24074877411b8072052c0c28412812f061467689f1012e0f442d5803902962fac81c91a7239646d421781c6812302440c280190b56003c08d803121ed046e2d38819003203e406fc18525f23a9487981c721dd02460048090812f169c54f83d70baa174432185688123061400c814b1ed501761eb8f6a803301740518017012204e49ce803d0b4e136c5e9939f02aa4ba43bf8ced030a052c004803f056a004406080df012e0f941468cef003102d60d085a90d8902460aa808d0122028c098805d02f62ec43c5927302ea046a048c155029644b40aa814b0146055424691c10122072431a88530b6a07ac8de84330169024602e817b012204b6a2a848c8123073c0bb817c80bb02440aa805d02960604896812d206502460aa8091006200240a58139030a1dfc0e68f988273055400480a1029616b47d480b98c46028a048c155012206149cf814b036502460aa814b03b6006a02ec15500ba02e4048852b014605540b085a70e1249840f2801b026204e423a819520dd076e05181550c4605820cac5a7085e05d44558cb8827316b42d58beb1e59024602e8155001200c405c85ad1fb216b402e81390b4e1c2420481550012007c05180a1017206048e891dd032a46b436c80910f1e477c63582c303d61cac8eb41958b4e15d40ca903e8303028c0aa80090c46028209cc15500ba00240c080b9814606143bf8059273e052c8c984dd036600c48ca405d82aa169c02e83ed0d52214c9b48adf0472076a02ec15500ba023600480a080bb05540e4805d05ba078202ec01102aa072400480a303ca123409885a72806017492680b90ad61cb41c9808d171e1e7c1a688a1063207ac12e8bdf0271023639685a70ad6154428586190c6218ac04688510a2902e6a0180a301ea02e4318862b0542088438c40b98146500c07a81310b4e10cc3cf84090ad21c6445b83de80bb028c0aa81e5091a04c431b86c3017203d4150805d0b9e0d443b8879f08ae1e2c1fc81030e3207ac3fd855c83cb002400f41e182aa028c502863510a616d40f591bd17fa02d68d080b51962077e0de91be83930aa489f82dd0296465a0aac00f02a9071e05185a70e9905560e381c9007200240aa81d3806200e401480f91cae073605184dd1f3507260e38039005206ca0e3c02900123e7200dc5ab0b5a476a00cc0a3002e00c4187945506f6114497c8019003627aa0e1c1eb0e3506fe2bd8b39091e1a220ddc3510d9506de0e0811283470e8421e8388834300b48b4419597aa0e8414041858052009a0bed197062a470a080c63302021e0421241018c6610945f488f7102d028e05180290202009c16e81531bb9055e006915c82a70b74014816a829f0c7c3da405d8c6e0172080c14f0202169c0a987af0d71054e051810102ae05f40a785ad0b4e054c6878ff70a2640020a9c17d04f206342d6815282fb16b42d580290309053e0ab81010b5a16ac0518029029e05f40c2d18d014209e4765417d8b5a16ac0c285ad02fa15ac2408637031a05dc0b883151f7506362b5877d181a13241ae417d8b5a343c7fb82791e51053e0a781578b5a07dc71941018b5a028c0ab8e33249a04040039402820316b40be9223044600a414385ad1a5234ac1f6842f02e2343c20b80f50f1e18641b9935902024964130871882fb00a414387432aa2) (q (ReplayFast.packedGroup 6 0x554a8b41698032010400f8063000a16c406480cf113605a47dc8fb304fa35e20b4c063008200145e2804b003e226c01985b10192399400f80331cbe006422f85f900ae35ba020c019003e018c00285b10192033c2f185771f9e3eb47e88169178a010402580571e7d018e2d8801f0aee4c5403141699f7a058c039406380c6007c7e781691f7a05f60198e5882d300647eb831302c6001403981bd28aa3eb40258359288219bc1b1406382d2018c0ba817d00a20d3430940518032058c028417d82c605de00c8d3082c710b40b1417580323fb40ba8fe706964ac493e8c790e5d05d600f81490b463972031c01f00c63f047f68175029206f40078bf115263ec47ae8345038505d600c81b90096007c7f38693254220c47ed83a1067613f4437406380c63f2400f80331cc9018e00f80630292168c72b8171aa3a396a031c01908be018c7e185f9000a35ea031c17102c6006400f845f00c600cc3a383451cbe00642b0869325424ac43f68863104e0ccc33585eb0b1105c62d88fe91ff605c47e2801904e2007a0b8c01908be007c07683591fe2012c313946482d316c40b3c01f0aee4c520b1d455009501b67ce85b32a3a01b47cc4161885e020a096c0190215034600c856080db01b47cf8f39085e0342083c0191931034600c806d19923e7a041c0191991020600c827480f7006403d40618032020c03080d1003e0524040406180c204840364061810618dc00f823700c20524a3285710b7e1272041c01901060346083806c8107020c02e801f0cb601842be8245040a034404086f1048e12ac38a84e681a3001400c801f010615f41228637135e10a40f580610096042c09680d11fb904b6410875d16be36247a593a10ca5020e090806d00c2012c09680050106329c00c8637049e014421c8d6e81070064090806d003e0014096865b1f8635ec2fc8605010504b600c812100da0184025801f0c6e01740458fbd1fb23f44096821b048e3f5c2c0870306163f4a096c0610096022ca41800503d635f479f8357087222a43f18763001e4e847ac41218032041e0e7807a80c300640e7806100f601b2030c107003d008600c8021087e10a4014806d01b6003c04586290bea51f472d8fcd0b462c7c0c581250cb2195c39f82110c7a04840968d890e663f22010c02900da036c007808b0c5217d4a3e842308ae058472d85a30316011409580611f9a153c3f287491e8235fc0108f5a82c318a4211947b0bea1f640b083af1cb50586314857b0b2e19742e08bc082ab0d341a88fc281b700a4036800501163dc4a3e80db1ede006431485ca8243022c7d581211f5904b60968d83003a35ea096c12d1e7a3f0c7ab8147845208ca096c34d003a3d7c0aa8f4481b704b4a3e805d005201b404580051eda036c0a38fcb1fb23d348018d8b1ece0d340aac4670452131a0a3c05d005201b406d8005011651f47b78f711e9e35cc7be834d0a71036e002814928fa18a404585e901b601e4271412d8052003c0364121803a3eca083cc8f048e02ae11f81e70155012e025951d1fc101960a4808100c9038e114876481b310341d0878505820ffc06c404b8032012c7ea80b91f4a00447b1942900f502e602580131fa9012e7e380b91fd6012c7d28019000a15843f68d87069a260c69c404b803200a4050801b20020cbc02581cf1a760f9a05cc0b9020e3d8c00f8fa5285201740719000820f02e47b18fc7003200a47d280051b0e0d3403b8fff0c5e093a05cc0b90052003c7d240b98032007c7d2805d20023f1c0848fff0c5e000c1278d868147048416d84e7113d025e1a884ae81073f2400c8fc306a201dc3cb406d9ed600647ce806d014216cc2fa80f905f6020c7d2406d80323e742d9806d0c523e947b584d705f62f54041c3931f3214b479c406d80323e742d9808b1f36020c7d2806d1f3209d49888fa0810753547ce406d8032022c7cd806d1f4e0174085881f1f3a12b40bf8d770a320d0c7d0406d80da3e647b58f9d0d6e394a036c05d1f52022c7cd80831aee18bc0364083810615ac5b285b31f39020e0418f991f42022c7cd862f0039020e2568f9c80e700640e5405d80ba022c0398fcc80bb017400f889b00e63f8c039805d003e020c2d18e5a81070064039805d187e3f7400f812b028e35fc1a881dd0b85020611b824728ba227c0248ca5024200ac378407380ba007c2bb93aa80bb006c6768f9c803b00640d3401b80520b7405040198032006c0a5805c803715dc00c80732612006401c801902c6006a00cc0730032020405c83ed012e041c402875d003a020c1f1924c81070fb421884090e310076051809f003a123404181eb163e002c72d410787da15dc2d3830b08124bc431b8719054232f492640b98032088a040c019003a060200cc08102960062040c0730c6a514200cc0190aee01cc31a801d0936470200cc01d225a40cc00c90a100e6028c05c91bd0102337c0ef40b98f9601ca040c073003a12348e094d9234101ce040801300e5020604080b9004503d62bb8113022a062427340b9810201cc0a580390016393a040c073010202e40b4814a8173028c3bf939f11e21374155408180e602e404080f380163f3205cc073003202d60058f5a810302e405a808100e6226c0058fe2817302d405180b906a20d3c079822908ce16ac0bb8c15133a) (ReplayFast.packedGroup 6 0x2fc06240a39da602b405580a32342103c38f95510e7205bc214834506c200248d792c7214102b6051812f234102ae05191a1022a46fc81980190156465c2b092bf021620843aa87bd03e61b8463e8b2d08622ef4a9d864903ae471410d84570d221aeca6591c68157028c8d08127225a02fc2be80ad2142051c8d780070155049e05191a1025e006405d91af2066470c21881f91a624714318953b16ba1a4422b84610d1609248504115825e470a069c019112102fe76985db2342034c8e18115237a028e05380a3017d04567698127022a4682069c13f01a646f209fc40f017646bc8de813f1da5034e04591af01a650147694147803207d209fc5db280a028c8d0412f9da6049c8de871f08521ce41a280bb235e4b1c8508129801201b2093c4450e3d045604591af014e038a081c019238640cc2a680190f1200648e190330872045418d83471a0a0c740fc81032a7600640d8843907ea09ac09f87a1100210ec27b8394822b00643ed410780324a62071c0e3014646f2031d19700c61c8a071c0191be2034c0d491c28147028c6f840db80321d52069c0191be20c3481940cf820e2ef205fd1af0177003403640ad815a000c05540ad815a01248e140ad803246848df80ad237a022c8d78561069611fa056d1a1237e10b400c801107ea46ba055c05f1da5029e000806c814b00649c940a380320b1481940738182112405d406390aa465a02ec02d2255010657780c280570814104863100561bc405181e8804300640f1401f803e01740258013004201cc02080491f590106009802100e6010403180a51fb10086002805d0096007c2bb806101b61f6459c8021029228642d18a1d0226061c069872510e50296039801f014a062c72c40a5803215dc0978114812f02ac6474073865e01740258041012e128c0318fdb012e0174025801f00e6128c04f40738082007c02e804b1672025c05384a3000a396c7df8b1f014a329c0f58f4100e610bc963800f017d029e0a481ab0496049a04bc05d0096007c04b8381014b00e49fa8fae812f0cbc0208063000a007c0e780a5025605240538039163e062c0f5800f012e3f72053c0191cb6397c2d9951d04ea395a052c005003e15dc2d181131cb607aca8e8e57001e39346a7834d019d01ce00c83e71ff9017600280a500ba018402080731b0a362c6bc8285158e1ef40eb81f31add01ce007801900e602b40528041003e029c0aa85610fda0cd419b83bb08ae04a40718f5a825300e42d989271c9d038e00c80a500c202b42b087ed00e631e49588827003e3f747d78fe30c5e396c58f85a303d604ac1ec8362814f017405340ad814a01cc00f81490b46003c056806517e22a4c1a281eb2a3a038c0678f5a81c701847d740cf8e363992056c01f001e05242d18d4f00e6007c0a485a3014a01040568e6100ba018473380cf1f563d5c2778fc8819f006403085a5254207f472783bb10c6249c7d78f5b073a3f8a056c0a5003e05242d1862f018e396a052c01f014a00cc0b840a78c7601fc04f40a5800a01cc00f80a7007200642b087ad254232547df80a51fb5029e72b801900e64a842b08c950f5a3974052d34f07ba0d340078d7080e7004c039409f8066396a039c01f1cb200e47e6402b846e091c31894c7005607a2020c0190026029479f8041013e3f64025807300c207b47d640738026007c00280a5014e05240be8072814b006404f804b0252007c0538149025600142d78577014a156400780ad1ade36041a08d70815b003c0678f451fce3d7c05681f325e23eca067c019019d029600c8129003e029c0a4812b000a16bc0528ff51b12033e1a880ce814b006404f8041003e029c0a4804b0252051409580050b5e15dc0528d831ade15840ee80e3257e0d14653861117ca35ec15286090c16360419487470e2e0fec28240a58032029404f804b014e04ac226801f163e029c0a48e5e814b006404f8041003e029c0a4804b025600142d78577014a214430880e31b063d141868fc3006601c472d40e3803213ec2c5409f803e029c0a4812b0026010400285af0aee164c0b381eb014a082400785e101c6025c6c18f451fea3f9c7d9809f1ebd025e0a38fed1b123d2c04b8f64828f05a46c08f431f62051c7ae4169803215dc22f8bdd02d235e46bd8d7104522bb409d416982d23d5c30183a11eb505a61a8871b012e3cea071cfcf1afa3cfc7d68f591fae027e04f846301c5059e2c9801f014e05240958013000a2c7c0078e5f1c9a353c72e8e59012e392a039cfcf1e7e3ef42178072819f097c1dd8a23019d04a609180a782ea007c094800f0aee05a42d180410222060c0c3823d046e1b6c14c811304f6059c57780a70d1905d600f8577143904a60b4801f0b4601042d7857702ea04a40078197143a0444089830b042e0e5c10582990c72393c1778e5b1e92249a0bac01f02d215dc50e811115fa060c10b4169803e168c179819902520b7c16a816785de393a0b1cfd11f863d7c7fa8ca718f1033e00c858c80a300649bc40418b5e007c06480cf00ba00140288fb11fce3604009804102ce3fb40ba8fc1178a012c0dd872e81db006495840518026059c02e8169008216bc00f80c9000a03b40b1815500a23f220b3c5af02cd058e00c805d02d201046bd81630ecd03b600c817f1af603b46c1417f8032)))) (q (q (ReplayFast.packedGroup 6 0x13c6768045009e33b401482dd003601ac0168009266a4dac24f84d9006601cc08088f707061222027c069009e014c014802701cd014e02380672329013e034804f006616c4022805302de01b403e8009213901f69ce839301060454a2b405380d2013c022939d0726014c0ad404f80d200cc03e804f015b00a416e852e80fb00a401381c6809f00a416e802d00d2009c2d88105009e04bc18184c280d301a40a5860d1136004c08b800f19da4e741c992e9077600cc2d880ad018202fc64a80c3216a01f4a0990bc818703b493e816f12f648a2060c11501da042c93e807d257a25ec92e40ad8066011c02891f1215a410c8fa873b23c101a60d08013000a033407b814b00ae045c0198069008e014477140699e323c4477a836b025500be0c18143005d015e2bb80470316168c58f8069015a29d40a1869b00ae084c005898880af168c0a1818b143216c40654053822a4722028c05100260114028808b002600cc048939d0726042c028801300a600cc767405380a2004c0a0405180ce052c029818b28aa051402b80530ba2052c0028393006615dc06680510167052440e80f10b39015e02985d1029615dc0668033241a18341cd80f700ae00140a4881d01de1672029c14b0aee02cc0ab810f01d64e7426d92e901be16c415a80c10a662c4c2ec80c300a617fc3904157872605169ce8f02821f052c2d89465006615dc03480cd01d6183407b805100ad03ae01980eb241902ce0a58577019a00cc01c80ad241a02cc91940c38526014c17380c2820f002c08981a505ea084a07ac1490b8a003c0db4057a42a4844827920f00ae485a075c1a1019a052ca2a806914320146085805118fe205491e40df85060a3414984e7020e043a066c033187603dc0af40b38726011c2d8814b0aee168c58f8a751432050c34d80b30197189c37b81bf01961b943898848816731fc10988a7019a5402056c04702964c742d88577163e177c53a80de80cf019c89580ad035646c2033c067236202b6676804480e716c43d740678066467c81880a7016637ba019c07300ce00cc3bf82dd02ae006a033c2c90a1a00cc0a5877f065e01cc16e868f178a019c0e3902322e245cc21881f315b9019e197806680e700cc0a5819680b3002484240418002364a019c301006600a40564033802601640208bc507aa002c01985b10efe1ffc1f0930d01ea529c219800f05b21b7c0394041801e15d419683b107560cac02c800501ee0534075814502861a6c020837f03320c4433387110b9a014a020c05901d6050c0a2869b0aea0cb4219877f0b6215149b6800b024616ec36a804081d715d419683ab0e3e0cac00280f7029a10cc3bf800b0026287408885d106fe4c2c2a2829f01d606b436b82ee80b3185c005877f1cb5011e31a8bfd10a64da41378635052a16c402c85730aee15ac10c814b0cf20aec15c8b2f08d206c402385dd042206bc35e801b00d906be429936904de086417981af0296114412b82590d0a1a040008baf096600341bd40478b92011a0d8c08900b316c4429936904de01642a981b10cf206cc0da82b928aa08620dac5df0bb210144cf41b3a6d216c414a863510a609bc2a986790dca0b840a581b304ae0944001885326d209bc6a18009040e262410c41b38b624bc20d8c5b110a64da41378635052a2f2c37586e90df608642bb80c3113618d424d8534835f18d414a82d108f106ae81880ad233e06ac1c9939d008902b63bf80ac835710bc08541a988c2036202dc46700b5069e03d8044834740c40f79194833701ec8ca410783d6041c0eb4199a686124a0b6cc0d096a05b20cbc77f0089063e01d804482a3029c6fc815123b216bc0c791a9008a00c40bd91b6832b4a040224151808a063c8d490f91db6178c0ca91cd011646dc0bf81511bf106560c791a9081e16cc97c8082831f3b6c0c4c045030f00ec5f54141a73e0112021c57d0281006600c80428303006428d40578032015a06bc01901ad019e00c8066811f006404740b3803202ca027c019009d05fe00c875882fb0064382417b803217ca0bcc0190bdd05d600c859482e30064184416f8032143a0b6c0190fa101de00c807682d3006418b41678032093a0aac0191a21050600c8252827f0064975405b8032016a097c019166104ae00c9516824f00641ac411d80324a2a08dc0190aad045600c81b4821700640a0410380324a6a071c0191935036600c8b5c817f006495040ab80324a52051c01902f101be00c929080bf0064959403b984a017c2d9803b01b200ec2d983a1073e4bbc26f82c10622046c0d1405f895a00ec2ba808b082101167698019014646f404591af008a18bc8e28629238618cc02f912d017e0a2c2d191bf234204ac1a581dc80bf006402f80a3237a022c8d780450c5e471431491c30c6e465c08181f12342042caa8871f104208d48df405f814646f404591af008a18a48e18637232e038c8d08ed300be44b40629032808b029c05191bd011646bc02280e3234101160559197014646f4056912d2066008c2da91c70032028c8de8575011646bc769812f0d2a1ce41da91c3068a116c958929d24fa4d6419b802302f6115c022806d00de1f5a055c0ab234240cc056912d025e470c062c0192536042c94e816d26b102b608e8ed28157006405191bd011646bc0e78063225a) (q (ReplayFast.packedGroup 6 0x1a601a8d0f00de01e40038ff700f201bc00882850206012c7bb86230bea11c201ac0fd0296011401080fd029600d48c9806d01fa052c0bf80aa806b001c027803500cf1fd43ad4035850a040c0a8862902ce1d6c0f7804100d9008601a8067004212b40224067804201d403d402180d2019c01a8021012a01b2034c067006a01ec0364067806a01e403d818e80cb022c78140358272008601a800b006a052c032802100ce027a032c00500690086003947d006a052c03f806500e20082032c0b3006a052c2ba947d0292286403285c5030601a2059d47d00fe00d40a581c1024a2a4a03fc00f006901c6038807e806b00ec022808b0052006403c80a08043022c01a8020800f001c1e140ab800237aa02dc02900b501be008800900de00a4016872303e2036c12d92e705ba004402583911e96089c08486ef1ff9025616e81cf28fa012c69d80c50c461d6c6d240798012004203ac003002101be01b805b8252004201bc00f0023004400fc00b003d00d603c8011006a052c01b80750452119c02d817503d6506408981250246036c0b8806f0ed61c04141809501aa0ba203ac011029600dc03a81490b4501d6008814b006e001400580ab00ea3f8a055c011006a002c7fa8fc901560d2c06885670ce63f8a02dc011006a052c002800b00f2022c2b2857d0ae2016c055cff5003a3f2202dc14b0ae215f42bd80ed24fa02e402d816280cb01940a64037802200d4002800b1cb6393c6a794cf02fe395a01ac0110016022c72c8037007200d203ad4cf07460e7c651807508160ff45f08b74806f004404580f2806b052c0084015814230340164011815602d403c80110b6602cc0448b6500290096264813c802b1dec1148edc8023029c05a889d009e004403c808b0186032400a80c7006a0544142817f004900d60bf889d04f2031c02791a7050a00d48768037235503260458015016a004406482790059032606180b50022032401d80b48193227402780bf02fe4a3c2de902e8187030c05a40c78afa0592061c5831b81004604580b50022022c76840b5808a02ae0298079815601e46d980b500a20114311908c816b02d403cc079003e01e4055808b002901e600580c3019200a4055807919da031c2db83d7124e032c1d280cd2176040c84440cd819200a40638c0d099216dc1eb8927153e206c3038b3b1d2a343c74f40c98156030c06385b707ae249c06480cb82fe369a063cced00f2030c05580c7019600a4016817f1b7a33ac6dd40cb82fe36aa063c0c7019300ec84e40c799da030c0558029005a031c6de85d321a9031e03c82851a1e040c86990bb02ca3a6203cc0c3015651f403c80c7213a36bc01486230059031e03c8629018602ac67680c7005200b406486231b7903260618029005a02ac0b380db1b721eac9ec8155050a064c07f80a2818f18a406180ab02ce36aa03cc6290b6e01e454f83d704f20e4c4938e95018618a4a3e816920f1030e06180dd0116002c7ac40c38156022c6d8840f0052188c0e240ab800202ac01480c1800a01b2055c00101560282059cced009d02b600f806c81571c8c0f78f32813b01ec8c9409180f6449a047c08b0335020e29b8ff480fb388c37a8e2680e708fc0f44021a15e380c8fc91ff004247ba035c0d702a205f48ce86f50102466a027c0451dbe013c05d91ba809f01ac02791d080d701ac8d680a702fe37f2035c07300d9013e02791ad017601ac8dd404f809e01b2035c06d0012000403590a880e7013c8e886b721f901ae6fe8ce3207d019e31780c680af4ba41064053a85201ea028c0290089013e0068009237642a4028815108c2013a028c579028d013e067903e808f068c3ad4033800e43b2018c68300621402017c15d09320bdc09b402780f6426a012c0ab205d006e17a8305033e04da009d1af0023160c8774007800e004c01380450b62006c00880250ad64c540178151008e00cc8d5845f081e024406c4047a73a0e4c216819d02ee40f2017c5b1004a15ac0038027008a4c5497484db009d009e00d8011065e00942b580330b62052c02b806710324c5478b8ef5085a05dc78c401380220cbc00d840f0066011c2d880130296015c03380051032478c09692830139004e02380071d9a001c0a04011800e014402380330026464c2d8802500a62eec0a8801b0ad64c548ce842d014a004484d4013800e0144023814b00ae004c771401b804e00942b580470b62006ca3280c9262a189c2b5802f029203d4034ca1d020d019e012856b02920014019939d01661744088401b800e006a027c7a90c7d009e003814b0037056402240078052009c0038117004a15ac00d8c3b038d006e01482dd004e001c28080250ad6033430e400785ba00a4012856b0b62013c00d8067000e4c546f340678036013c16e8029004a15ac0a98ddb1bce00b430c952d115a06441dd935b01d9006e03d8025009e16c4113801b05ba00a40008d9102362eec6f2404f809e00cc056404f80520b74013804f22ba0d34a2a808e809f003400d4025809e01ac034946300ce0b748b6804f00ce01cc03482dd00d6001c0129429111900960348033009e518c035806705ba453c03380ed0e9649cc413802480e701ec0334069803601a4036406b8052019e027832f00a201a4023919b011600cc8c980071bd602440bc404f80d2) (ReplayFast.packedGroup 6 0x7c09d8c270f7a01440ea8009074608a4744401d800e00a4197801f206a37cc8e7806d001213d447490a2802b007c00a8029003a008401c8044804300a4767401d802a00740038051005200e476a401d802a014400e801500a210bc01c80291cdd005600a814b22520114003814b01421074006805d0b6e058480d4015800e00548a8800722d6001c0508021003218742db800102f6377a010c00700610056050800d00f600848a7818522b60a140508019002a12d45cc88868043008c2d9807b28520284010800d003200b404083d7010a00241ed90952122178402b40238142000402a80191bba0d3403d80a120460b5c430402180aa006403d8023030a005487584b5050a047496590e7094643a200dc14f22d9003e6c680011e65002e005801b001a003a005c045004a00842d9800b005600640b7817b200e000c6c9402b801616cc0b080208017002c0c385b3004a0064010816f213a0024007400b805600bc012801901da49f401081cf1d9e3b74074800b00d900be2d9808925e100ae0128021003202fc0768c9524fa19d2012c045065e00840128e6f011216cc9788edd0056054421880a5089500ae02285b3004204b494180bf192a39bc5fb8bfb0c561b9c76b80b11d9e10bc0698aa701b20d54085835309da14443fe4021800e3b540108025808a0abc0364021800e011401291a301a216cc0e7802100d900960038045030e3b52010c0190db2008200dc0fd00320114015802f006a003c01980db00364f640f88151006e013c2dc808102f605f481b80250ada4c5201bc035005600bc01980db27b207c40a881eb01fa003c00d80d1257e1fb43de8285006e00248034037803204bc4c18a9b182a40dc1a684290ca20092019c0670066013a01ac02f013a006401580450b6601aa017c045005e061c766402f803200ac02281871cde03140a89455009e0a145b486470f7500ae0039199000e40d400dc1ef0e45006600c814b005e001c00c814b003601142d9802b233e46c40b09030805700640a581890037006c00c814b0056457470f81a7026204fc82c402f9da200ac7814019805e03cc0148018805f03e401780350b6600e40b08ef2806b001c01c8f04805f00e473a402b803600ac017807b005206148b4877b044a0eb2017c623030a01ec7148d0f050a040c71285b300be01f2015c007005202846878fcf1fa216cc72c855f1f7a058479f4005800a029a00dc0010182000403d80290142036c12d8f3e801701ec00d800b00890086003807b0055006e00d8020804b052c099401b803601ec012802f006a06040a58040806b009422f800b000237ac024812702a100be003802b8002002c6f940258002002c6f7401b80f6000400d8025001637b2012c56f001637bc003800b1be600240a38daa804301ec000800b1bf5006e00580010036009403d8def1bda001c3328df28037001c000801b0016009403d8def004237ca012c07b1bf5008606892bf0f5a1fb4630834b08be0e4c19983bb277d007607188930215006e005800100f637d2009c81b1d99004608c80a2801f02640364007806e0044090804529aa00440908637000e003c012801d008a16cc00d8bf9075227c401c8013099212fc01781d10486350c45785dd0d8e0ffca7b809b0d0d00760088121001e00940228011001e0094090801b1d41004e17a82fd05362e6a007c0350076006c0078ea5002200ec00d8121005643b2007c00f002600740108035806a00de008800b00c100d6008812100890086008856b016d007600e801b00423ab4015c0390295008600e80110242003c31b91d51dae03440b389f10fda37d41dd800312f6429200ec011001e18dc0b386fe8027004431b801c801f004409080110c6e004c010800f005612c40a5400f8026003c0a5402f8022001c3e9864b1939003e010801100260094003809700720a2c0078011000e0aca015c28f00e50096123945d0056052a010c10d00ca006e41b80108033014401c8ed08027022c0098ed08023006400f808f0022006c01481288037006400f80210116006c0129211229a343c8cf40258036006400f808f000e022c012802f006a011c8dd4035806a343c0724035850a343c02f9242804b022c00d8019003e023c00887a7085200948b081790006376a012c019003e023c00887a70852022c01291b300da022c0008def034632c2012c019003e023c008808b1a1e00247e8401b8032022c2b5801b004a2d942d98f02804b006c012402fa25645a46379166804b022c00c801f1da2006400f808f000e022c7878c6f1e19006e00c801f011e0044004808b0032007c012856b014200dc00d85590069006e00b80a10116006400f8007006a15ac30c801b005e127201bc019003e023c0088087011600da012c0190116007c0478011010e18a40578c110d66009401a8037812635f201ac06d0ba63f4a012c01f0032022c00080250d62018a012c02517f1006600c8037003200d403c805b0141006601a808b0032007c893804500723b3201ac03500f601a401a804b01b64b9c9ec81730771012e02f8103009601340378d0f07b501be02585e3000e343c05e404d8b5e001c2b58c1116ca18a4935404b800e0a14687810307b61564025804d18220634314805f24a901361428d0f00be188c041404b87b6012c31481090099))) (q (ReplayFast.packedGroup 4 0x3607f80108017001c16e8004801301ec003c01f00160016002801f00a20014014801f00da001c21b8014800b00240468015000a015434780a11036014c7434009811a4234029800581420034003801f2036107400281510862028400c81a900b1001600a801f01c217ec002801900aa001400c8029003e02ea002c013001200a4002401382d600260098121002a006c00e80430afa007c0368009028e429a00ec007003e473c003857d003e014476a806d28d200241a280772145006e0098121003e44dc022800702421074016816d0141004e010801d0026008c0128007002a45ac8b9902308be089c53291710af22f148ba8285273204d400d4025802a008405092810039008e00f8021003a011405092810029008600e801f005201b400a801f0329004e00a801f00f60244036801300a1007600a802d000e15f4014801f003a466403680511d9a00249689469060e009a00ec00700520cbc00f801d03d62a4c01090351be601b400484f504aa121c85184eb0152171a010c01d03d62ca401480ad0042117c2be8029003e04ec613805100121dac1d18d591d12047c7374021800e15f4014832f003e002427a8b5b007a00fc76e83eb00a10076014801f003a01b4003857d00520cbc00f8021001213d45ad8edd07460142010c57d0052) (q (ReplayFast.packedGroup 1 0x140048001002e036c00387bd01f6000c1428b69001d001e0298006801b0024002800701b6055431187ab00a60044142875b001a1dea008c00b03b1) (ReplayFast.packedGroup 0 0xd0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39770 : (runProg 6 (evenMask 217) (s39770,get4 s39770 0) p39770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 51] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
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
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h50 h51 h57 h67 h74 h85 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u6 := (R u21 (R u5 (R u1 Z200 1) 5) 21)
  have u7 := (R u21 (R u5 (R u1 Z206 1) 5) 21)
  have u13 := (R u21 (R u5 (R u1 Z211 1) 5) 21)
  have u37 := (R u21 (R u5 (R u1 Z213 1) 5) 21)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s39770 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3677,(R Z7171 u7 7),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1335,Z5389,(R Z7711 u37 37),Z1335⟩,⟨(R u112 Z2065 112),(R Z6059 u6 6),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2822,Z6830,Z2822,Z2822⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3874,(R Z7305 u13 13),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1458 96),Z5544,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2236,Z6272,Z2236,Z2236⟩,⟨Z3032,(R (R Z6915 u6 6) u74 74),Z3032,Z3032⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4991,(R (R Z7436 u13 13) u37 37),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1650 96),Z5662,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2377 112),Z6565,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3211,(R Z7000 u6 6),Z3211,Z3211⟩⟩,⟨⟨Z1133,Z5235,Z7553,Z1133⟩,⟨Z1870,Z5801,Z1870,Z1870⟩,⟨Z2645,(R Z6741 u7 7),Z2645,Z2645⟩,⟨Z3456,(R Z7082 u7 7),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3761,(R Z7206 u74 74),(R (R Z162 u2 2) u3 3)⟩,⟨Z1369,Z5416,(R Z7746 u37 37),Z1369⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6092 u6 6),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u118 Z2879 118),Z6849,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z580,Z4812,(R Z7324 u37 37),Z580⟩,⟨(R u32 Z1521 32),Z5573,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2273 112),Z6359,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3080,(R (R Z6933 u6 6) u13 13),Z3080,Z3080⟩⟩,⟨⟨Z967,Z5041,(R (R Z7467 u13 13) u37 37),Z967⟩,⟨Z1752,Z5692,Z1752,Z1752⟩,⟨(R u48 Z2411 48),(R Z6608 u37 37),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3262,(R Z7019 u6 6),Z3262,Z3262⟩⟩,⟨⟨(R Z1196 u85 85),Z5312,(R Z7589 u37 37),(R Z1196 u85 85)⟩,⟨(R u118 Z1956 118),Z5851,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R Z2678 u115 115),(R Z6761 u74 74),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3514,(R Z7101 u7 7),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3821,(R Z7238 u74 74),(R (R Z294 u66 66) u69 69)⟩,⟨Z1398,Z5454,Z7784,Z1398⟩,⟨Z2167,(R (R Z6139 u7 7) u37 37),Z2167,Z2167⟩,⟨Z2962,Z6871,Z2962,Z2962⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4914,(R Z7362 u37 37),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1560 96),Z5592,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2327,Z6414,Z2327,Z2327⟩,⟨(R Z3126 u57 57),(R Z6952 u6 6),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z1015,Z5097,Z7515,Z1015⟩,⟨(R u67 Z1809 67),Z5724,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u48 Z2471 48),Z6672,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3335,(R (R (R Z7045 u7 7) u37 37) u74 74),Z3335,Z3335⟩⟩,⟨⟨(R u96 Z1236 96),Z5342,(R Z7608 u37 37),(R u96 Z1236 96)⟩,⟨(R (R Z2001 u7 7) u37 37),(R Z5954 u6 6),(R (R Z2001 u7 7) u37 37),(R (R Z2001 u7 7) u37 37)⟩,⟨(R u118 Z2768 118),(R Z6780 u13 13),(R u118 Z2768 118),(R u118 Z2768 118)⟩,⟨Z3569,(R Z7130 u7 7),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z353,Z3854,(R (R Z7269 u37 37) u74 74),Z353⟩,⟨(R u32 Z1419 32),Z5502,Z7829,(R u32 Z1419 32)⟩,⟨Z2204,(R Z6200 u74 74),Z2204,Z2204⟩,⟨Z2995,(R (R Z6897 u6 6) u7 7),Z2995,Z2995⟩⟩,⟨⟨Z764,Z4957,(R Z7404 u13 13),Z764⟩,⟨(R u96 Z1605 96),Z5637,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2344,Z6524,Z2344,Z2344⟩,⟨Z3151,(R Z6982 u6 6),Z3151,Z3151⟩⟩,⟨⟨Z1038,Z5156,Z7533,Z1038⟩,⟨Z1847,Z5767,Z1847,Z1847⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6723 u6 6) u37 37),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3418,(R Z7064 u7 7),Z3418,Z3418⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5370,Z7688,(R (R Z1301 u73 73) u81 81)⟩,⟨Z2025,Z6016,Z2025,Z2025⟩,⟨(R u118 Z2786 118),Z6800,(R u118 Z2786 118),(R u118 Z2786 118)⟩,⟨Z3639,(R (R Z7149 u7 7) u37 37),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3701,(R Z7178 u74 74),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1342,Z5398,Z7720,Z1342⟩,⟨(R u112 Z2073 112),(R Z6068 u6 6),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2835 u115 115),Z6835,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z518,Z3880,Z7310,Z518⟩,⟨Z1498,Z5550,Z1498,Z1498⟩,⟨Z2240,Z6288,Z2240,Z2240⟩,⟨(R Z3047 u115 115),(R Z6919 u6 6),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z924,Z5001,(R Z7446 u13 13),Z924⟩,⟨(R u96 Z1654 96),Z5671,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),(R Z6570 u37 37),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3235,(R Z7005 u6 6),Z3235,Z3235⟩⟩,⟨⟨(R u118 Z1139 118),Z5240,Z7561,(R u118 Z1139 118)⟩,⟨(R Z1918 u97 97),Z5815,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6746 u7 7),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3488,(R (R Z7087 u7 7) u37 37),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3765,(R Z7211 u74 74),(R u67 Z173 67)⟩,⟨Z1376,Z5431,Z7752,Z1376⟩,⟨Z2136,(R (R Z6102 u7 7) u74 74),Z2136,Z2136⟩,⟨(R u113 Z2927 113),Z6855,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z612 u74 74),Z4848,Z7331,(R Z612 u74 74)⟩,⟨(R u32 Z1532 32),Z5578,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2280 112),(R Z6370 u37 37),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3100,(R (R (R Z6938 u6 6) u13 13) u37 37),Z3100,Z3100⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5073,Z7491,(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5700,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2431 112),(R Z6625 u37 37),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7026 u6 6),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z1200 u85 85),Z5320,Z7594,(R Z1200 u85 85)⟩,⟨(R u118 Z1960 118),Z5857,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u49 Z2692 49),Z6765,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3524,(R Z7106 u7 7),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3827,(R Z7242 u74 74),(R Z299 u66 66)⟩,⟨Z1402,Z5467,(R Z7800 u37 37),Z1402⟩,⟨Z2179,(R Z6146 u7 7),Z2179,Z2179⟩,⟨(R (R Z2971 u50 50) u57 57),Z6880,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z695 u6 6) u13 13),Z4924,(R Z7374 u37 37),(R (R Z695 u6 6) u13 13)⟩,⟨(R u32 Z1576 32),Z5602,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2332,Z6424,Z2332,Z2332⟩,⟨Z3133,(R Z6957 u6 6),Z3133,Z3133⟩⟩,⟨⟨Z1019,Z5120,Z7520,Z1019⟩,⟨Z1820,Z5741,Z1820,Z1820⟩,⟨(R u112 Z2475 112),Z6701,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3351,(R (R Z7050 u7 7) u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u96 Z1244 96),Z5347,Z7612,(R u96 Z1244 96)⟩,⟨Z2009,Z5966,Z2009,Z2009⟩,⟨(R u118 Z2772 118),(R (R Z6785 u13 13) u37 37),(R u118 Z2772 118),(R u118 Z2772 118)⟩,⟨Z3591,(R Z7135 u7 7),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z379 u6 6),Z3858,(R Z7275 u74 74),(R Z379 u6 6)⟩,⟨(R u32 Z1426 32),Z5520,Z7850,(R u32 Z1426 32)⟩,⟨Z2212,(R Z6207 u74 74),Z2212,Z2212⟩,⟨Z2999,(R (R Z6901 u6 6) u74 74),Z2999,Z2999⟩⟩,⟨⟨Z774,Z4965,(R Z7409 u13 13),Z774⟩,⟨Z1624,Z5642,Z1624,Z1624⟩,⟨Z2348,Z6536,Z2348,Z2348⟩,⟨Z3156,(R Z6986 u6 6),Z3156,Z3156⟩⟩,⟨⟨(R u21 (R u5 Z1045 5) 21),Z5177,Z7538,(R u21 (R u5 Z1045 5) 21)⟩,⟨Z1854,Z5773,Z1854,Z1854⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z6728 u6 6),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3428,(R (R Z7068 u7 7) u13 13),Z3428,Z3428⟩⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5374,Z7694,(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2035 48),(R (R Z6032 u6 6) u7 7),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2791,Z6805,Z2791,Z2791⟩,⟨Z3645,(R Z7154 u7 7),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3708,(R Z7187 u74 74),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1355,Z5402,Z7735,Z1355⟩,⟨Z2084,(R Z6074 u6 6),Z2084,Z2084⟩,⟨Z2840,Z6839,Z2840,Z2840⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3885,Z7314,(R (R Z533 u3 3) u9 9)⟩,⟨Z1505,Z5562,Z1505,Z1505⟩,⟨(R u48 Z2247 48),(R (R Z6319 u13 13) u37 37),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3052,(R (R Z6924 u6 6) u37 37),Z3052,Z3052⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5014,(R Z7454 u13 13),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1658 96),Z5679,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2402 48),Z6580,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3251,(R (R Z7009 u6 6) u37 37),Z3251,Z3251⟩⟩,⟨⟨Z1148,Z5248,Z7566,Z1148⟩,⟨(R (R Z1923 u69 69) u97 97),Z5832,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2669,(R Z6750 u74 74),Z2669,Z2669⟩,⟨Z3496,(R Z7092 u7 7),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3773,(R Z7218 u74 74),(R u67 Z177 67)⟩,⟨Z1380,Z5437,Z7765,Z1380⟩,⟨Z2146,(R Z6116 u7 7),Z2146,Z2146⟩,⟨(R u113 Z2934 113),(R Z6861 u37 37),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z617 u74 74),Z4900,Z7346,(R Z617 u74 74)⟩,⟨(R u96 Z1546 96),Z5583,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2287 112),Z6380,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3105,(R (R Z6943 u6 6) u13 13),Z3105,Z3105⟩⟩,⟨⟨Z992,Z5081,Z7495,Z992⟩,⟨Z1770,Z5706,Z1770,Z1770⟩,⟨(R u112 Z2435 112),Z6640,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7035 u6 6),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u32 Z1212 32),Z5330,Z7598,(R u32 Z1212 32)⟩,⟨(R u118 Z1967 118),Z5864,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6770,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z3533,(R Z7121 u7 7),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z334,Z3831,(R (R Z7249 u37 37) u74 74),Z334⟩,⟨Z1408,Z5475,(R Z7807 u37 37),Z1408⟩,⟨(R Z2186 u74 74),(R Z6158 u7 7),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z2985,(R (R Z6887 u6 6) u7 7),Z2985,Z2985⟩⟩,⟨⟨(R Z720 u74 74),Z4940,Z7381,(R Z720 u74 74)⟩,⟨(R u32 Z1580 32),Z5616,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2336,Z6444,Z2336,Z2336⟩,⟨Z3139,(R Z6962 u6 6),Z3139,Z3139⟩⟩,⟨⟨Z1027,Z5127,Z7524,Z1027⟩,⟨Z1828,Z5746,Z1828,Z1828⟩,⟨(R u112 Z2479 112),(R (R Z6714 u6 6) u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3359,(R Z7054 u7 7),Z3359,Z3359⟩⟩,⟨⟨Z1255,Z5354,Z7617,Z1255⟩,⟨Z2016,Z5991,Z2016,Z2016⟩,⟨(R u118 Z2776 118),(R Z6790 u13 13),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3616,(R Z7139 u7 7),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z391,Z3862,(R Z7291 u74 74),Z391⟩,⟨(R u96 Z1444 96),Z5525,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2225,(R Z6221 u74 74),Z2225,Z2225⟩,⟨Z3018,(R (R Z6906 u6 6) u74 74),Z3018,Z3018⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4980,(R (R Z7415 u13 13) u37 37),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1642 32),Z5652,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2359 48),Z6543,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3177,(R Z6991 u6 6),Z3177,Z3177⟩⟩,⟨⟨(R u21 (R u5 Z1052 5) 21),Z5192,(R Z7543 u37 37),(R u21 (R u5 Z1052 5) 21)⟩,⟨Z1860,Z5777,Z1860,Z1860⟩,⟨(R u113 Z2552 113),(R Z6732 u7 7),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3434,(R (R Z7073 u7 7) u13 13),Z3434,Z3434⟩⟩,⟨⟨Z1316,Z5378,Z7698,Z1316⟩,⟨(R u48 Z2044 48),(R (R Z6042 u6 6) u13 13),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2801,(R Z6810 u37 37),Z2801,Z2801⟩,⟨Z3652,(R Z7159 u7 7),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3756,(R (R Z7195 u13 13) u74 74),Z158⟩,⟨(R Z1359 u74 74),Z5410,(R Z7741 u37 37),(R Z1359 u74 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6080 u6 6),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u118 Z2867 118),Z6844,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u67 Z555 67),Z4783,Z7319,(R u67 Z555 67)⟩,⟨(R Z1514 u85 85),Z5568,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2255 48),(R Z6340 u13 13),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3067,(R Z6929 u6 6),Z3067,Z3067⟩⟩,⟨⟨Z941,Z5020,(R (R Z7462 u13 13) u37 37),Z941⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5686,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2406 48),Z6596,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3258,(R (R Z7014 u6 6) u37 37),Z3258,Z3258⟩⟩,⟨⟨Z1192,Z5274,Z7581,Z1192⟩,⟨Z1951,Z5840,Z1951,Z1951⟩,⟨Z2673,(R (R Z6756 u37 37) u74 74),Z2673,Z2673⟩,⟨Z3503,(R Z7097 u7 7),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z287,Z3797,(R Z7223 u74 74),Z287⟩,⟨Z1389,Z5447,(R Z7774 u37 37),Z1389⟩,⟨Z2156,(R Z6134 u7 7),Z2156,Z2156⟩,⟨Z2942,Z6866,Z2942,Z2942⟩⟩,⟨⟨Z660,Z4906,Z7358,Z660⟩,⟨(R u96 Z1556 96),Z5587,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2307,Z6396,Z2307,Z2307⟩,⟨Z3114,(R Z6948 u6 6),Z3114,Z3114⟩⟩,⟨⟨Z1002,Z5089,Z7500,Z1002⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5714,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2462 48),Z6660,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3324,(R (R Z7040 u7 7) u74 74),Z3324,Z3324⟩⟩,⟨⟨(R u32 Z1219 32),Z5336,Z7603,(R u32 Z1219 32)⟩,⟨Z1972,Z5870,Z1972,Z1972⟩,⟨(R u113 Z2724 113),Z6775,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3559,(R Z7126 u7 7),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z3848,(R (R Z7257 u37 37) u74 74),(R u67 Z344 67)⟩,⟨Z1412,Z5489,(R Z7817 u37 37),Z1412⟩,⟨Z2191,(R Z6172 u74 74),Z2191,Z2191⟩,⟨Z2991,(R (R Z6892 u6 6) u7 7),Z2991,Z2991⟩⟩,⟨⟨(R Z749 u7 7),Z4951,(R Z7400 u13 13),(R Z749 u7 7)⟩,⟨(R u96 Z1601 96),Z5626,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2340,(R Z6504 u37 37),Z2340,Z2340⟩,⟨Z3145,(R Z6967 u6 6),Z3145,Z3145⟩⟩,⟨⟨Z1031,Z5137,Z7529,Z1031⟩,⟨Z1843,Z5751,Z1843,Z1843⟩,⟨(R u112 Z2483 112),(R Z6718 u6 6),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3397,(R Z7059 u7 7),Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5363,Z7627,(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2020,(R Z5998 u37 37),Z2020,Z2020⟩,⟨(R u118 Z2782 118),Z6796,(R u118 Z2782 118),(R u118 Z2782 118)⟩,⟨Z3620,(R Z7144 u7 7),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z471,Z3868,(R Z7297 u13 13),Z471⟩,⟨(R u96 Z1451 96),Z5530,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2229,Z6258,Z2229,Z2229⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6910 u6 6) u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4984,(R Z7420 u13 13),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1646 96),Z5657,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2363 48),Z6557,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u118 Z3192 118),(R Z6995 u6 6),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z5207,Z7548,(R u21 (R Z1064 u17 17) 21)⟩,⟨Z1866,Z5787,Z1866,Z1866⟩,⟨(R u113 Z2556 113),(R Z6737 u7 7),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3451,(R (R Z7078 u7 7) u13 13),Z3451,Z3451⟩⟩,⟨⟨Z1327,Z5382,(R Z7706 u37 37),Z1327⟩,⟨(R u48 Z2050 48),(R Z6050 u6 6),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2810 u51 51),Z6815,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3658,(R Z7167 u7 7),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3688,(R Z7172 u7 7),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1337,Z5393,Z7715,Z1337⟩,⟨(R u112 Z2067 112),(R Z6062 u6 6),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2823,(R Z6831 u37 37),Z2823,Z2823⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3875,(R Z7306 u13 13),(R (R Z483 u2 2) u9 9)⟩,⟨Z1466,Z5547,Z1466,Z1466⟩,⟨Z2237,Z6280,Z2237,Z2237⟩,⟨Z3035,(R (R Z6916 u6 6) u74 74),Z3035,Z3035⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4995,(R Z7438 u13 13),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1651 96),Z5665,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2378 112),Z6567,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3222,(R (R Z7001 u6 6) u37 37),Z3222,Z3222⟩⟩,⟨⟨(R u118 Z1134 118),Z5236,Z7554,(R u118 Z1134 118)⟩,⟨Z1899,Z5806,Z1899,Z1899⟩,⟨Z2646,(R Z6742 u7 7),Z2646,Z2646⟩,⟨Z3460,(R Z7084 u7 7),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3762,(R (R Z7207 u37 37) u74 74),(R (R Z163 u2 2) u3 3)⟩,⟨Z1371,Z5417,(R Z7747 u37 37),Z1371⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6094 u6 6),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2891,Z6850,Z2891,Z2891⟩⟩,⟨⟨Z588,Z4825,Z7325,Z588⟩,⟨(R u32 Z1523 32),Z5574,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2274 112),Z6362,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3086,(R (R Z6935 u6 6) u13 13),Z3086,Z3086⟩⟩,⟨⟨(R u67 Z968 67),Z5053,(R Z7476 u13 13),(R u67 Z968 67)⟩,⟨Z1755,Z5693,Z1755,Z1755⟩,⟨(R u112 Z2428 112),(R Z6616 u37 37),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3264,(R Z7020 u6 6),Z3264,Z3264⟩⟩,⟨⟨(R Z1197 u85 85),Z5314,Z7590,(R Z1197 u85 85)⟩,⟨Z1957,Z5852,Z1957,Z1957⟩,⟨(R Z2679 u115 115),(R Z6762 u74 74),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3519,(R Z7103 u7 7),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3822,(R Z7239 u74 74),(R (R Z295 u66 66) u69 69)⟩,⟨Z1399,Z5455,Z7785,Z1399⟩,⟨Z2168,(R (R Z6140 u7 7) u37 37),Z2168,Z2168⟩,⟨Z2965,Z6872,Z2965,Z2965⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4915,(R Z7370 u37 37),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1561 96),Z5597,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2328,Z6416,Z2328,Z2328⟩,⟨(R Z3130 u57 57),(R Z6953 u6 6),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z1016,Z5115,Z7516,Z1016⟩,⟨(R (R Z1812 u97 97) u115 115),Z5732,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2472 112),Z6692,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3337,(R (R Z7046 u7 7) u74 74),Z3337,Z3337⟩⟩,⟨⟨(R u96 Z1238 96),Z5343,(R Z7609 u37 37),(R u96 Z1238 96)⟩,⟨Z2004,(R Z5956 u6 6),Z2004,Z2004⟩,⟨(R u118 Z2769 118),(R Z6782 u13 13),(R u118 Z2769 118),(R u118 Z2769 118)⟩,⟨Z3572,(R Z7131 u7 7),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z374 u6 6) u7 7),Z3855,(R (R Z7271 u37 37) u74 74),(R (R Z374 u6 6) u7 7)⟩,⟨(R u32 Z1420 32),Z5505,Z7831,(R u32 Z1420 32)⟩,⟨Z2205,(R (R Z6202 u37 37) u74 74),Z2205,Z2205⟩,⟨Z2996,(R (R Z6898 u6 6) u7 7),Z2996,Z2996⟩⟩,⟨⟨Z771,Z4959,(R Z7405 u13 13),Z771⟩,⟨(R u96 Z1606 96),Z5638,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2345,Z6525,Z2345,Z2345⟩,⟨Z3152,(R Z6983 u6 6),Z3152,Z3152⟩⟩,⟨⟨Z1039,Z5159,Z7535,Z1039⟩,⟨Z1848,Z5768,Z1848,Z1848⟩,⟨(R u113 Z2507 113),(R Z6724 u6 6),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3420,(R Z7065 u7 7),Z3420,Z3420⟩⟩,⟨⟨(R Z1302 u81 81),Z5371,(R Z7689 u37 37),(R Z1302 u81 81)⟩,⟨Z2027,Z6020,Z2027,Z2027⟩,⟨Z2787,Z6802,Z2787,Z2787⟩,⟨Z3641,(R (R Z7150 u7 7) u37 37),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3703,(R (R Z7180 u37 37) u74 74),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1348,Z5399,Z7729,Z1348⟩,⟨(R u112 Z2074 112),(R (R Z6070 u6 6) u37 37),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2836 u115 115),Z6836,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z519,Z3881,Z7311,Z519⟩,⟨Z1499,Z5558,Z1499,Z1499⟩,⟨Z2241,Z6292,Z2241,Z2241⟩,⟨(R Z3049 u115 115),(R Z6921 u6 6),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z927,Z5005,(R Z7447 u13 13),Z927⟩,⟨(R u96 Z1655 96),Z5673,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2388 112),(R Z6571 u37 37),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3236,(R Z7006 u6 6),Z3236,Z3236⟩⟩,⟨⟨(R u118 Z1140 118),Z5241,Z7562,(R u118 Z1140 118)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5816,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6747 u7 7),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3489,(R Z7088 u7 7),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3767,(R Z7212 u74 74),(R u67 Z174 67)⟩,⟨Z1377,Z5433,Z7756,Z1377⟩,⟨Z2138,(R (R Z6104 u7 7) u74 74),Z2138,Z2138⟩,⟨(R u113 Z2928 113),(R Z6856 u37 37),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z613 u74 74),Z4861,Z7343,(R Z613 u74 74)⟩,⟨(R u32 Z1533 32),Z5580,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2281 112),(R Z6372 u37 37),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3101,(R (R Z6939 u6 6) u13 13),Z3101,Z3101⟩⟩,⟨⟨Z989,Z5075,Z7492,Z989⟩,⟨(R (R Z1762 u66 66) u97 97),Z5701,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2432 112),(R Z6627 u37 37),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7032 u6 6),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u32 Z1203 32),Z5321,Z7595,(R u32 Z1203 32)⟩,⟨(R u118 Z1962 118),Z5859,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u49 (R u21 Z2694 21) 49),Z6766,(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3525,(R Z7118 u7 7),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3828,(R Z7245 u74 74),(R u67 Z331 67)⟩,⟨Z1404,Z5468,(R Z7801 u37 37),Z1404⟩,⟨Z2183,(R Z6147 u7 7),Z2183,Z2183⟩,⟨Z2973,(R (R (R Z6884 u6 6) u7 7) u74 74),Z2973,Z2973⟩⟩,⟨⟨(R Z697 u6 6),Z4927,(R Z7376 u37 37),(R Z697 u6 6)⟩,⟨(R u32 Z1577 32),Z5607,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2333,Z6428,Z2333,Z2333⟩,⟨Z3135,(R Z6958 u6 6),Z3135,Z3135⟩⟩,⟨⟨Z1022,Z5121,Z7521,Z1022⟩,⟨Z1821,Z5742,Z1821,Z1821⟩,⟨(R u112 Z2476 112),Z6708,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3352,(R (R Z7051 u7 7) u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u96 Z1245 96),Z5351,Z7614,(R u96 Z1245 96)⟩,⟨Z2010,Z5980,Z2010,Z2010⟩,⟨(R u118 Z2773 118),(R Z6786 u13 13),(R u118 Z2773 118),(R u118 Z2773 118)⟩,⟨Z3613,(R Z7136 u7 7),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z380,Z3859,(R Z7277 u74 74),Z380⟩,⟨(R u32 Z1431 32),Z5521,Z7852,(R u32 Z1431 32)⟩,⟨Z2217,(R Z6208 u74 74),Z2217,Z2217⟩,⟨Z3005,(R (R (R Z6902 u6 6) u13 13) u74 74),Z3005,Z3005⟩⟩,⟨⟨Z775,Z4969,(R Z7410 u13 13),Z775⟩,⟨(R u32 Z1629 32),Z5646,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2349 48),(R Z6538 u37 37),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3157,(R Z6988 u6 6),Z3157,Z3157⟩⟩,⟨⟨(R u21 Z1046 21),Z5182,(R Z7539 u37 37),(R u21 Z1046 21)⟩,⟨Z1856,Z5774,Z1856,Z1856⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6729 u6 6),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3430,(R (R Z7069 u7 7) u13 13),Z3430,Z3430⟩⟩,⟨⟨Z1307,Z5375,Z7695,Z1307⟩,⟨(R u48 Z2038 48),(R (R Z6036 u6 6) u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2795,Z6807,Z2795,Z2795⟩,⟨Z3647,(R Z7155 u7 7),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3719,(R (R Z7188 u13 13) u74 74),(R u67 (R u65 Z130 65) 67)⟩,⟨(R Z1356 u74 74),Z5403,Z7737,(R Z1356 u74 74)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6075 u6 6),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2864 u54 54),(R Z6840 u37 37),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3886,Z7316,(R (R Z536 u3 3) u9 9)⟩,⟨Z1508,Z5563,Z1508,Z1508⟩,⟨(R u48 Z2249 48),(R (R Z6320 u13 13) u37 37),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3054,(R Z6925 u6 6),Z3054,Z3054⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5015,(R Z7455 u13 13),(R (R Z933 u66 66) u81 81)⟩,⟨Z1712,Z5681,Z1712,Z1712⟩,⟨(R u48 Z2403 48),Z6588,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3252,(R (R Z7010 u6 6) u37 37),Z3252,Z3252⟩⟩,⟨⟨(R u21 Z1161 21),Z5251,Z7578,(R u21 Z1161 21)⟩,⟨Z1924,Z5834,Z1924,Z1924⟩,⟨Z2670,(R Z6751 u74 74),Z2670,Z2670⟩,⟨Z3498,(R Z7093 u7 7),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z186,Z3774,(R (R Z7219 u37 37) u74 74),Z186⟩,⟨Z1383,Z5442,(R Z7769 u37 37),Z1383⟩,⟨Z2150,(R Z6120 u7 7),Z2150,Z2150⟩,⟨(R u113 Z2936 113),(R Z6862 u37 37),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z647,Z4902,(R Z7354 u37 37),Z647⟩,⟨(R u96 Z1547 96),Z5584,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2292,Z6388,Z2292,Z2292⟩,⟨Z3107,(R (R Z6944 u6 6) u13 13),Z3107,Z3107⟩⟩,⟨⟨Z993,Z5082,Z7497,Z993⟩,⟨(R (R Z1787 u3 3) u33 33),Z5707,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2436 112),Z6641,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7037 u7 7) u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u32 Z1215 32),Z5331,Z7599,(R u32 Z1215 32)⟩,⟨Z1968,Z5865,Z1968,Z1968⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6771 u37 37),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z3553,(R Z7122 u7 7),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z335,Z3842,(R Z7250 u74 74),Z335⟩,⟨Z1409,Z5476,(R Z7814 u37 37),Z1409⟩,⟨(R Z2187 u74 74),(R Z6160 u7 7),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2986,(R (R Z6888 u6 6) u7 7),Z2986,Z2986⟩⟩,⟨⟨(R Z723 u74 74),Z4943,Z7385,(R Z723 u74 74)⟩,⟨(R u32 Z1582 32),Z5618,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2337,Z6448,Z2337,Z2337⟩,⟨Z3141,(R (R Z6963 u6 6) u37 37),Z3141,Z3141⟩⟩,⟨⟨Z1028,Z5128,Z7525,Z1028⟩,⟨Z1830,Z5748,Z1830,Z1830⟩,⟨(R u112 Z2480 112),(R Z6715 u6 6),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3393,(R Z7055 u7 7),Z3393,Z3393⟩⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z5356,Z7620,(R (R Z1275 u9 9) u17 17)⟩,⟨Z2017,Z5992,Z2017,Z2017⟩,⟨(R u118 Z2777 118),(R Z6791 u13 13),(R u118 Z2777 118),(R u118 Z2777 118)⟩,⟨Z3617,(R Z7141 u7 7),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z403,Z3863,(R Z7292 u74 74),Z403⟩,⟨(R u96 Z1445 96),Z5526,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2226,(R Z6224 u74 74),Z2226,Z2226⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6907 u6 6) u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4981,(R Z7416 u13 13),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1643 96),Z5653,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2360 48),Z6544,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3182 u54 54),(R Z6992 u6 6),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u21 (R u5 Z1056 5) 21),Z5195,(R Z7544 u37 37),(R u21 (R u5 Z1056 5) 21)⟩,⟨Z1863,Z5778,Z1863,Z1863⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z6733 u7 7) u13 13),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3436,(R (R (R Z7074 u7 7) u13 13) u37 37),Z3436,Z3436⟩⟩,⟨⟨Z1317,Z5379,Z7701,Z1317⟩,⟨(R u48 Z2045 48),(R (R Z6043 u6 6) u13 13),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2807,Z6811,Z2807,Z2807⟩,⟨Z3653,(R Z7160 u7 7),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3758,(R Z7202 u74 74),Z159⟩,⟨Z1360,Z5411,(R Z7742 u37 37),Z1360⟩,⟨Z2110,(R Z6088 u6 6),Z2110,Z2110⟩,⟨(R u118 Z2869 118),Z6846,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z557,Z4789,Z7321,Z557⟩,⟨(R Z1516 u85 85),Z5569,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2259 48),(R Z6344 u13 13),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3075,(R Z6930 u6 6),Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5022,(R (R Z7464 u13 13) u37 37),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5687,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2407 48),Z6600,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3259,(R (R Z7015 u6 6) u37 37),Z3259,Z3259⟩⟩,⟨⟨Z1193,Z5297,Z7582,Z1193⟩,⟨(R u118 Z1953 118),Z5842,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R Z2675 u115 115),(R Z6757 u74 74),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3505,(R Z7098 u7 7),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z288,Z3799,(R Z7224 u74 74),Z288⟩,⟨Z1390,Z5448,(R Z7775 u37 37),Z1390⟩,⟨Z2158,(R Z6136 u7 7),Z2158,Z2158⟩,⟨Z2946,Z6867,Z2946,Z2946⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4908,Z7359,(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1557 96),Z5588,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2318 u13 13),Z6400,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3115,(R Z6949 u6 6),Z3115,Z3115⟩⟩,⟨⟨Z1005,Z5093,Z7512,Z1005⟩,⟨Z1796,Z5715,Z1796,Z1796⟩,⟨(R u48 Z2464 48),Z6664,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3328,(R (R Z7042 u7 7) u74 74),Z3328,Z3328⟩⟩,⟨⟨(R u32 Z1221 32),Z5337,Z7604,(R u32 Z1221 32)⟩,⟨Z1977,Z5871,Z1977,Z1977⟩,⟨(R u118 Z2762 118),Z6776,(R u118 Z2762 118),(R u118 Z2762 118)⟩,⟨Z3560,(R Z7127 u7 7),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z3849,(R Z7262 u74 74),(R u67 Z345 67)⟩,⟨Z1413,Z5493,Z7820,Z1413⟩,⟨Z2198,(R Z6184 u74 74),Z2198,Z2198⟩,⟨Z2992,(R (R (R Z6893 u6 6) u7 7) u37 37),Z2992,Z2992⟩⟩,⟨⟨Z761,Z4953,(R Z7401 u13 13),Z761⟩,⟨(R u96 Z1602 96),Z5632,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2341,Z6508,Z2341,Z2341⟩,⟨Z3146,(R Z6968 u6 6),Z3146,Z3146⟩⟩,⟨⟨Z1035,Z5138,Z7530,Z1035⟩,⟨Z1844,Z5760,Z1844,Z1844⟩,⟨(R u112 Z2484 112),(R Z6720 u6 6),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3399,(R (R Z7060 u7 7) u37 37),Z3399,Z3399⟩⟩,⟨⟨Z1281,Z5367,Z7629,Z1281⟩,⟨Z2021,Z6001,Z2021,Z2021⟩,⟨(R u118 Z2783 118),Z6797,(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨Z3632,(R (R Z7145 u7 7) u37 37),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z472,Z3869,(R (R Z7299 u13 13) u37 37),Z472⟩,⟨(R u96 Z1452 96),Z5531,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2230,Z6260,Z2230,Z2230⟩,⟨Z3026,(R (R Z6911 u6 6) u74 74),Z3026,Z3026⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4985,(R Z7421 u13 13),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1647 96),Z5658,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),Z6560,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u118 Z3193 118),(R Z6997 u6 6),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z1095,Z5221,Z7549,Z1095⟩,⟨Z1867,Z5788,Z1867,Z1867⟩,⟨(R u113 Z2557 113),(R Z6738 u7 7),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3452,(R (R Z7079 u7 7) u13 13),Z3452,Z3452⟩⟩,⟨⟨Z1328,Z5383,(R Z7708 u37 37),Z1328⟩,⟨(R u112 Z2058 112),(R Z6051 u6 6),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2813 u51 51),Z6816,(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3660,(R Z7168 u7 7),Z3660,Z3660⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3697,(R Z7174 u74 74),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1338,Z5394,Z7716,Z1338⟩,⟨(R u112 Z2070 112),(R Z6064 u6 6),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2828,Z6832,Z2828,Z2828⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3877,Z7307,(R (R Z484 u2 2) u9 9)⟩,⟨(R u21 Z1484 21),Z5548,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2238,Z6284,Z2238,Z2238⟩,⟨Z3044,(R (R Z6917 u6 6) u13 13),Z3044,Z3044⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4996,(R Z7444 u13 13),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z5666,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2385 112),Z6568,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3223,(R Z7002 u6 6),Z3223,Z3223⟩⟩,⟨⟨(R u118 Z1137 118),Z5237,Z7555,(R u118 Z1137 118)⟩,⟨Z1905,Z5810,Z1905,Z1905⟩,⟨Z2647,(R Z6744 u7 7),Z2647,Z2647⟩,⟨Z3464,(R Z7085 u7 7),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3763,(R Z7208 u74 74),(R (R Z164 u2 2) u3 3)⟩,⟨Z1374,Z5425,Z7748,Z1374⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6096 u6 6),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u113 Z2921 113),Z6853,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z590,Z4831,Z7326,Z590⟩,⟨(R u32 Z1530 32),Z5576,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2275 112),Z6364,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3087,(R (R Z6936 u6 6) u13 13),Z3087,Z3087⟩⟩,⟨⟨(R u67 Z970 67),Z5056,(R Z7485 u13 13),(R u67 Z970 67)⟩,⟨(R Z1759 u97 97),Z5695,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2429 112),(R Z6620 u37 37),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7021 u6 6),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z1198 u85 85),Z5315,Z7591,(R Z1198 u85 85)⟩,⟨(R u118 Z1958 118),Z5855,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2680,(R Z6763 u74 74),Z2680,Z2680⟩,⟨Z3521,(R Z7104 u7 7),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3823,(R (R Z7240 u37 37) u74 74),(R (R Z296 u66 66) u69 69)⟩,⟨Z1400,Z5463,Z7786,Z1400⟩,⟨Z2170,(R Z6142 u7 7),Z2170,Z2170⟩,⟨(R (R Z2967 u50 50) u57 57),Z6878,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z671,Z4920,(R Z7371 u37 37),Z671⟩,⟨(R u32 Z1573 32),Z5598,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2329,(R Z6418 u37 37),Z2329,Z2329⟩,⟨(R Z3131 u57 57),(R Z6955 u6 6),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z1017,Z5117,Z7518,Z1017⟩,⟨Z1818,Z5737,Z1818,Z1818⟩,⟨(R u112 Z2473 112),Z6696,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3339,(R (R Z7047 u7 7) u74 74),Z3339,Z3339⟩⟩,⟨⟨(R u96 Z1241 96),Z5345,(R Z7610 u37 37),(R u96 Z1241 96)⟩,⟨Z2006,(R Z5960 u7 7),Z2006,Z2006⟩,⟨(R u118 Z2770 118),(R Z6783 u13 13),(R u118 Z2770 118),(R u118 Z2770 118)⟩,⟨Z3575,(R Z7133 u7 7),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z377 u6 6) u7 7),Z3856,(R Z7272 u74 74),(R (R Z377 u6 6) u7 7)⟩,⟨(R u32 Z1424 32),Z5508,Z7839,(R u32 Z1424 32)⟩,⟨Z2207,(R (R Z6204 u37 37) u74 74),Z2207,Z2207⟩,⟨Z2997,(R (R Z6899 u6 6) u7 7),Z2997,Z2997⟩⟩,⟨⟨Z772,Z4960,(R Z7407 u13 13),Z772⟩,⟨(R u96 Z1607 96),Z5640,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2346,Z6528,Z2346,Z2346⟩,⟨Z3153,(R (R Z6984 u6 6) u37 37),Z3153,Z3153⟩⟩,⟨⟨Z1040,Z5164,Z7536,Z1040⟩,⟨Z1852,Z5770,Z1852,Z1852⟩,⟨(R u113 Z2508 113),(R Z6725 u6 6),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3424,(R Z7066 u7 7),Z3424,Z3424⟩⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5372,Z7690,(R (R Z1304 u73 73) u81 81)⟩,⟨Z2028,Z6024,Z2028,Z2028⟩,⟨Z2789,Z6803,Z2789,Z2789⟩,⟨Z3642,(R (R Z7151 u7 7) u37 37),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3704,(R Z7181 u74 74),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1351,Z5400,(R Z7733 u37 37),Z1351⟩,⟨(R u112 Z2076 112),(R (R Z6072 u6 6) u37 37),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2838 u115 115),Z6837,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z522,Z3882,(R Z7312 u37 37),Z522⟩,⟨Z1502,Z5559,Z1502,Z1502⟩,⟨Z2242,(R (R Z6317 u13 13) u37 37),Z2242,Z2242⟩,⟨(R Z3050 u115 115),(R Z6922 u6 6),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5006,(R Z7449 u13 13),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1656 96),Z5674,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),(R Z6572 u37 37),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3248,(R Z7007 u6 6),Z3248,Z3248⟩⟩,⟨⟨(R u118 Z1141 118),Z5244,Z7563,(R u118 Z1141 118)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5825,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6748 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3493,(R Z7089 u7 7),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3769,(R Z7214 u74 74),(R u67 Z175 67)⟩,⟨Z1378,Z5434,Z7758,Z1378⟩,⟨Z2144,(R Z6108 u7 7),Z2144,Z2144⟩,⟨(R u113 Z2930 113),(R Z6857 u37 37),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z614 u74 74),Z4862,Z7344,(R Z614 u74 74)⟩,⟨(R u32 Z1534 32),Z5581,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2285 112),Z6373,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3103,(R (R Z6940 u6 6) u13 13),Z3103,Z3103⟩⟩,⟨⟨Z990,Z5078,(R Z7493 u37 37),Z990⟩,⟨(R (R Z1763 u66 66) u97 97),Z5704,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2433 112),(R Z6628 u37 37),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7033 u6 6),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u32 Z1209 32),Z5326,Z7596,(R u32 Z1209 32)⟩,⟨Z1963,Z5861,Z1963,Z1963⟩,⟨(R u49 (R u21 Z2699 21) 49),Z6768,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3528,(R Z7119 u7 7),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3829,(R Z7247 u74 74),(R u67 Z332 67)⟩,⟨Z1405,Z5472,(R Z7802 u37 37),Z1405⟩,⟨(R Z2184 u74 74),(R Z6148 u7 7),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z2976,(R (R Z6885 u6 6) u7 7),Z2976,Z2976⟩⟩,⟨⟨Z705,Z4937,Z7377,Z705⟩,⟨(R u32 Z1578 32),Z5610,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2334,Z6436,Z2334,Z2334⟩,⟨Z3137,(R Z6960 u6 6),Z3137,Z3137⟩⟩,⟨⟨Z1024,Z5122,Z7522,Z1024⟩,⟨Z1822,Z5743,Z1822,Z1822⟩,⟨(R u112 Z2477 112),Z6712,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3355,(R (R Z7052 u7 7) u74 74),Z3355,Z3355⟩⟩,⟨⟨(R u96 Z1247 96),Z5352,Z7615,(R u96 Z1247 96)⟩,⟨Z2014,Z5988,Z2014,Z2014⟩,⟨(R u118 Z2774 118),(R Z6787 u13 13),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3614,(R (R Z7137 u7 7) u37 37),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z382,Z3860,(R Z7280 u74 74),Z382⟩,⟨(R u32 Z1432 32),Z5522,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2218,(R Z6212 u74 74),Z2218,Z2218⟩,⟨Z3006,(R (R Z6903 u6 6) u74 74),Z3006,Z3006⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4978,(R Z7413 u13 13),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1633 32),Z5649,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2350 48),(R Z6540 u37 37),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3158,(R Z6989 u6 6),Z3158,Z3158⟩⟩,⟨⟨(R u21 (R u5 Z1050 5) 21),Z5186,(R Z7540 u37 37),(R u21 (R u5 Z1050 5) 21)⟩,⟨Z1857,Z5775,Z1857,Z1857⟩,⟨(R u113 Z2550 113),(R Z6730 u6 6),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3432,(R (R Z7071 u7 7) u13 13),Z3432,Z3432⟩⟩,⟨⟨Z1312,Z5376,Z7696,Z1312⟩,⟨(R u48 Z2039 48),(R Z6038 u6 6),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2796,Z6808,Z2796,Z2796⟩,⟨Z3649,(R Z7156 u7 7),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z3733,(R (R Z7192 u13 13) u74 74),(R u67 Z139 67)⟩,⟨(R Z1357 u74 74),Z5404,Z7738,(R Z1357 u74 74)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6076 u6 6),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2865,Z6841,Z2865,Z2865⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4744,Z7317,(R (R Z538 u3 3) u9 9)⟩,⟨Z1511,Z5564,Z1511,Z1511⟩,⟨(R u48 Z2253 48),(R Z6324 u13 13),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3060,(R Z6926 u6 6),Z3060,Z3060⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5016,(R Z7457 u13 13),(R (R Z934 u66 66) u81 81)⟩,⟨Z1723,Z5683,Z1723,Z1723⟩,⟨(R u48 Z2404 48),Z6592,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3255,(R (R Z7012 u6 6) u37 37),Z3255,Z3255⟩⟩,⟨⟨(R u21 Z1163 21),Z5257,Z7579,(R u21 Z1163 21)⟩,⟨(R (R (R Z1948 u6 6) u37 37) u54 54),Z5836,(R (R (R Z1948 u6 6) u37 37) u54 54),(R (R (R Z1948 u6 6) u37 37) u54 54)⟩,⟨Z2671,(R Z6753 u74 74),Z2671,Z2671⟩,⟨Z3500,(R Z7094 u7 7),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z187,Z3793,(R Z7220 u74 74),Z187⟩,⟨Z1385,Z5444,(R Z7772 u37 37),Z1385⟩,⟨Z2151,(R Z6126 u7 7),Z2151,Z2151⟩,⟨(R u113 Z2937 113),Z6863,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z648,Z4903,Z7355,Z648⟩,⟨(R u96 Z1548 96),Z5585,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2295,Z6392,Z2295,Z2295⟩,⟨Z3108,(R (R Z6945 u6 6) u13 13),Z3108,Z3108⟩⟩,⟨⟨Z996,Z5083,Z7498,Z996⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5711,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2437 112),Z6644,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3320,(R (R (R Z7038 u7 7) u13 13) u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u32 Z1216 32),Z5332,Z7601,(R u32 Z1216 32)⟩,⟨(R u118 Z1969 118),Z5866,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u113 Z2718 113),Z6772,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3555,(R Z7124 u7 7),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z336,Z3843,(R Z7254 u74 74),Z336⟩,⟨Z1410,Z5480,(R Z7815 u37 37),Z1410⟩,⟨(R Z2188 u74 74),(R Z6164 u7 7),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z2987,(R (R Z6890 u6 6) u7 7),Z2987,Z2987⟩⟩,⟨⟨Z724,Z4945,Z7394,Z724⟩,⟨(R u96 Z1599 96),Z5619,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2338,Z6496,Z2338,Z2338⟩,⟨Z3143,(R Z6964 u6 6),Z3143,Z3143⟩⟩,⟨⟨Z1029,Z5129,Z7527,Z1029⟩,⟨Z1832,Z5749,Z1832,Z1832⟩,⟨(R u112 Z2481 112),(R (R Z6716 u6 6) u13 13),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3394,(R Z7057 u7 7),Z3394,Z3394⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5357,Z7621,(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2018,Z5994,Z2018,Z2018⟩,⟨(R u118 Z2779 118),Z6793,(R u118 Z2779 118),(R u118 Z2779 118)⟩,⟨Z3618,(R Z7142 u7 7),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z404,Z3864,(R Z7293 u13 13),Z404⟩,⟨(R u96 Z1446 96),Z5528,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2227,Z6244,Z2227,Z2227⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6908 u6 6) u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4982,(R Z7417 u13 13),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1644 96),Z5654,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2361 48),Z6548,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3184 u54 54),(R (R Z6993 u6 6) u37 37),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u21 (R u5 Z1058 5) 21),Z5196,(R Z7545 u37 37),(R u21 (R u5 Z1058 5) 21)⟩,⟨Z1864,Z5785,Z1864,Z1864⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6734 u7 7),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3437,(R (R Z7075 u7 7) u13 13),Z3437,Z3437⟩⟩,⟨⟨Z1322,Z5380,Z7703,Z1322⟩,⟨(R u48 Z2047 48),(R (R Z6044 u6 6) u13 13),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2808 u51 51),Z6812,(R Z2808 u51 51),(R Z2808 u51 51)⟩,⟨Z3654,(R Z7161 u7 7),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3759,(R Z7204 u74 74),Z160⟩,⟨Z1362,Z5412,(R Z7744 u37 37),Z1362⟩,⟨Z2112,(R Z6089 u6 6),Z2112,Z2112⟩,⟨(R u118 Z2870 118),Z6847,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R Z561 u73 73),Z4792,Z7322,(R Z561 u73 73)⟩,⟨Z1519,Z5570,Z1519,Z1519⟩,⟨(R u48 Z2261 48),Z6352,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3077,(R Z6931 u6 6),Z3077,Z3077⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5028,(R (R Z7465 u13 13) u37 37),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5689,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2409 48),(R Z6604 u37 37),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3260,(R Z7016 u6 6),Z3260,Z3260⟩⟩,⟨⟨Z1194,Z5309,Z7586,Z1194⟩,⟨Z1954,Z5847,Z1954,Z1954⟩,⟨(R Z2676 u115 115),(R Z6758 u74 74),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3506,(R (R Z7099 u7 7) u37 37),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z289,Z3800,(R Z7225 u74 74),Z289⟩,⟨Z1395,Z5449,Z7776,Z1395⟩,⟨Z2164,(R (R Z6137 u7 7) u37 37),Z2164,Z2164⟩,⟨Z2958,Z6868,Z2958,Z2958⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4911,Z7360,(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1558 96),Z5589,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R Z2319 u13 13) u37 37),Z6408,(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,⟨Z3120,(R Z6950 u6 6),Z3120,Z3120⟩⟩,⟨⟨Z1008,Z5095,Z7513,Z1008⟩,⟨(R u67 Z1798 67),Z5716,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u48 Z2465 48),Z6668,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3331,(R (R Z7043 u7 7) u74 74),Z3331,Z3331⟩⟩,⟨⟨(R u96 Z1229 96),Z5339,(R Z7605 u37 37),(R u96 Z1229 96)⟩,⟨Z1983,Z5872,Z1983,Z1983⟩,⟨(R u118 Z2763 118),Z6778,(R u118 Z2763 118),(R u118 Z2763 118)⟩,⟨Z3561,(R Z7128 u7 7),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z346,Z3850,(R Z7264 u74 74),Z346⟩,⟨(R u32 Z1414 32),Z5494,Z7821,(R u32 Z1414 32)⟩,⟨Z2200,(R Z6193 u74 74),Z2200,Z2200⟩,⟨Z2993,(R (R Z6894 u6 6) u7 7),Z2993,Z2993⟩⟩,⟨⟨Z762,Z4954,(R Z7402 u13 13),Z762⟩,⟨(R u96 Z1603 96),Z5634,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2342,Z6512,Z2342,Z2342⟩,⟨Z3147,(R Z6969 u6 6),Z3147,Z3147⟩⟩,⟨⟨Z1036,Z5141,(R Z7531 u37 37),Z1036⟩,⟨Z1845,Z5764,Z1845,Z1845⟩,⟨(R u112 Z2485 112),(R Z6721 u6 6),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3412,(R Z7061 u7 7),Z3412,Z3412⟩⟩,⟨⟨Z1284,Z5368,Z7631,Z1284⟩,⟨Z2022,Z6004,Z2022,Z2022⟩,⟨(R u118 Z2784 118),(R Z6798 u37 37),(R u118 Z2784 118),(R u118 Z2784 118)⟩,⟨Z3633,(R (R Z7146 u7 7) u37 37),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z475,Z3870,(R Z7300 u13 13),Z475⟩,⟨(R u96 Z1456 96),Z5541,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2231,Z6268,Z2231,Z2231⟩,⟨Z3028,(R (R Z6913 u6 6) u74 74),Z3028,Z3028⟩⟩,⟨⟨Z883,Z4988,(R Z7422 u13 13),Z883⟩,⟨(R u96 Z1648 96),Z5660,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),Z6561,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u118 Z3202 118),(R Z6998 u6 6),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u21 Z1100 21),Z5225,Z7550,(R u21 Z1100 21)⟩,⟨Z1868,Z5795,Z1868,Z1868⟩,⟨(R u113 Z2558 113),(R Z6739 u7 7),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3454,(R (R Z7080 u7 7) u13 13),Z3454,Z3454⟩⟩,⟨⟨Z1330,Z5384,(R Z7709 u37 37),Z1330⟩,⟨(R u112 Z2061 112),(R Z6052 u6 6),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2815,Z6817,Z2815,Z2815⟩,⟨Z3672,(R Z7169 u7 7),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3699,(R Z7175 u74 74),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1340,Z5397,Z7717,Z1340⟩,⟨(R u112 Z2071 112),(R Z6066 u6 6),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2834 u115 115),Z6833,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z512,Z3878,Z7309,Z512⟩,⟨(R Z1489 u13 13),Z5549,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2239,Z6286,Z2239,Z2239⟩,⟨(R Z3046 u115 115),(R Z6918 u6 6),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z920,Z4997,(R (R Z7445 u13 13) u37 37),Z920⟩,⟨(R u96 Z1653 96),Z5667,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2386 112),(R Z6569 u37 37),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3232,(R Z7003 u6 6),Z3232,Z3232⟩⟩,⟨⟨Z1138,Z5239,Z7556,Z1138⟩,⟨Z1911,Z5813,Z1911,Z1911⟩,⟨Z2648,(R Z6745 u7 7),Z2648,Z2648⟩,⟨Z3467,(R Z7086 u7 7),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3764,(R Z7209 u74 74),(R (R Z165 u2 2) u3 3)⟩,⟨Z1375,Z5430,Z7750,Z1375⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6100 u6 6),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u113 Z2924 113),Z6854,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z591,Z4837,Z7330,Z591⟩,⟨(R u32 Z1531 32),Z5577,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2279 112),Z6368,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3099,(R (R Z6937 u6 6) u13 13),Z3099,Z3099⟩⟩,⟨⟨(R u67 Z979 67),Z5072,Z7490,(R u67 Z979 67)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5697,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2430 112),(R Z6624 u37 37),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7025 u6 6),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1199,Z5318,Z7593,Z1199⟩,⟨Z1959,Z5856,Z1959,Z1959⟩,⟨Z2681,(R Z6764 u13 13),Z2681,Z2681⟩,⟨Z3522,(R Z7105 u7 7),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3825,(R Z7241 u74 74),(R (R Z298 u66 66) u69 69)⟩,⟨Z1401,Z5466,(R Z7799 u37 37),Z1401⟩,⟨Z2176,(R Z6145 u7 7),Z2176,Z2176⟩,⟨(R (R Z2970 u50 50) u57 57),Z6879,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z694 u13 13),Z4921,(R Z7373 u37 37),(R Z694 u13 13)⟩,⟨(R u32 Z1575 32),Z5600,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2330,(R Z6420 u37 37),Z2330,Z2330⟩,⟨Z3132,(R Z6956 u6 6),Z3132,Z3132⟩⟩,⟨⟨Z1018,Z5118,Z7519,Z1018⟩,⟨Z1819,Z5738,Z1819,Z1819⟩,⟨(R u112 Z2474 112),Z6700,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3341,(R (R Z7049 u7 7) u74 74),Z3341,Z3341⟩⟩,⟨⟨(R u96 Z1242 96),Z5346,(R Z7611 u37 37),(R u96 Z1242 96)⟩,⟨Z2007,(R Z5964 u74 74),Z2007,Z2007⟩,⟨(R u118 Z2771 118),(R Z6784 u13 13),(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3579,(R Z7134 u7 7),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z378 u7 7),Z3857,(R Z7274 u74 74),(R Z378 u7 7)⟩,⟨(R u32 Z1425 32),Z5514,Z7842,(R u32 Z1425 32)⟩,⟨Z2209,(R Z6205 u74 74),Z2209,Z2209⟩,⟨Z2998,(R (R Z6900 u6 6) u7 7),Z2998,Z2998⟩⟩,⟨⟨Z773,Z4961,(R Z7408 u13 13),Z773⟩,⟨(R u96 Z1608 96),Z5641,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2347,Z6532,Z2347,Z2347⟩,⟨Z3155,(R Z6985 u6 6),Z3155,Z3155⟩⟩,⟨⟨Z1041,Z5172,Z7537,Z1041⟩,⟨Z1853,Z5771,Z1853,Z1853⟩,⟨(R u113 Z2515 113),(R Z6727 u6 6),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3427,(R Z7067 u7 7),Z3427,Z3427⟩⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5373,Z7693,(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2032 48),(R (R Z6030 u6 6) u7 7),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2790,Z6804,Z2790,Z2790⟩,⟨Z3644,(R Z7152 u7 7),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3706,(R Z7185 u74 74),(R u67 (R u65 Z128 65) 67)⟩,⟨(R Z1354 u74 74),Z5401,Z7734,(R Z1354 u74 74)⟩,⟨Z2083,(R Z6073 u6 6),Z2083,Z2083⟩,⟨(R Z2839 u115 115),Z6838,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z531,Z3883,Z7313,Z531⟩,⟨Z1504,Z5561,Z1504,Z1504⟩,⟨(R u48 Z2243 48),(R (R Z6318 u13 13) u37 37),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3051 u115 115),(R Z6923 u6 6),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z931 u81 81),Z5011,(R (R Z7453 u13 13) u37 37),(R Z931 u81 81)⟩,⟨(R u96 Z1657 96),Z5675,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2390 112),Z6576,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3249,(R Z7008 u6 6),Z3249,Z3249⟩⟩,⟨⟨(R Z1142 u85 85),Z5246,Z7565,(R Z1142 u85 85)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5827,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6749 u13 13) u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3495,(R Z7091 u7 7),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3771,(R Z7217 u74 74),(R u67 Z176 67)⟩,⟨Z1379,Z5436,Z7764,Z1379⟩,⟨Z2145,(R Z6114 u7 7),Z2145,Z2145⟩,⟨(R u113 Z2933 113),(R Z6860 u37 37),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z616,Z4875,(R Z7345 u37 37),Z616⟩,⟨(R u32 Z1535 32),Z5582,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2286 112),Z6376,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3104,(R (R Z6942 u6 6) u13 13),Z3104,Z3104⟩⟩,⟨⟨Z991,Z5079,Z7494,Z991⟩,⟨Z1765,Z5705,Z1765,Z1765⟩,⟨(R u112 Z2434 112),Z6632,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7034 u6 6),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u32 Z1210 32),Z5328,(R Z7597 u37 37),(R u32 Z1210 32)⟩,⟨(R u118 Z1966 118),Z5862,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6769,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3531,(R (R Z7120 u7 7) u37 37),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3830,(R Z7248 u74 74),(R u67 Z333 67)⟩,⟨Z1407,Z5474,(R Z7805 u37 37),Z1407⟩,⟨(R Z2185 u74 74),(R Z6156 u7 7),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2982,(R (R (R Z6886 u6 6) u7 7) u13 13),Z2982,Z2982⟩⟩,⟨⟨Z706,Z4939,Z7380,Z706⟩,⟨(R u32 Z1579 32),Z5611,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2335,Z6440,Z2335,Z2335⟩,⟨Z3138,(R Z6961 u6 6),Z3138,Z3138⟩⟩,⟨⟨Z1025,Z5126,(R Z7523 u37 37),Z1025⟩,⟨Z1825,Z5744,Z1825,Z1825⟩,⟨(R u112 Z2478 112),(R (R Z6713 u6 6) u7 7),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3357,(R (R Z7053 u7 7) u13 13),Z3357,Z3357⟩⟩,⟨⟨Z1254,Z5353,Z7616,Z1254⟩,⟨Z2015,Z5989,Z2015,Z2015⟩,⟨(R u118 Z2775 118),(R Z6789 u13 13),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3615,(R Z7138 u7 7),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z383,Z3861,(R Z7289 u74 74),Z383⟩,⟨(R u96 Z1440 96),Z5524,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2219,(R Z6220 u74 74),Z2219,Z2219⟩,⟨Z3009,(R (R Z6904 u6 6) u74 74),Z3009,Z3009⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4979,(R Z7414 u13 13),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1636 32),Z5651,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2351 48),Z6541,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3165,(R Z6990 u6 6),Z3165,Z3165⟩⟩,⟨⟨(R u21 Z1051 21),Z5189,(R Z7542 u37 37),(R u21 Z1051 21)⟩,⟨Z1858,Z5776,Z1858,Z1858⟩,⟨(R u113 Z2551 113),(R (R Z6731 u7 7) u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3433,(R (R Z7072 u7 7) u13 13),Z3433,Z3433⟩⟩,⟨⟨Z1315,Z5377,(R Z7697 u37 37),Z1315⟩,⟨(R u48 Z2041 48),(R (R Z6041 u6 6) u13 13),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2797,Z6809,Z2797,Z2797⟩,⟨Z3651,(R Z7157 u7 7),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3735,(R (R (R Z7194 u13 13) u37 37) u74 74),Z141⟩,⟨(R Z1358 u74 74),Z5407,Z7739,(R Z1358 u74 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6078 u6 6),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2866 u54 54),Z6842,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u67 Z543 67),Z4745,Z7318,(R u67 Z543 67)⟩,⟨(R Z1513 u85 85),Z5567,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2254 48),(R Z6326 u13 13),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3061,(R Z6928 u6 6),Z3061,Z3061⟩⟩,⟨⟨Z936,Z5018,(R (R Z7461 u13 13) u37 37),Z936⟩,⟨(R (R Z1734 u2 2) u33 33),Z5684,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2405 48),Z6594,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3257,(R (R Z7013 u6 6) u37 37),Z3257,Z3257⟩⟩,⟨⟨Z1181,Z5271,(R Z7580 u37 37),Z1181⟩,⟨(R (R Z1950 u6 6) u54 54),Z5837,(R (R Z1950 u6 6) u54 54),(R (R Z1950 u6 6) u54 54)⟩,⟨Z2672,(R Z6755 u74 74),Z2672,Z2672⟩,⟨Z3501,(R Z7096 u7 7),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3794,(R Z7221 u74 74),(R Z193 u66 66)⟩,⟨Z1388,Z5445,(R Z7773 u37 37),Z1388⟩,⟨Z2153,(R Z6128 u7 7),Z2153,Z2153⟩,⟨(R u113 Z2939 113),Z6865,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z654,Z4905,Z7356,Z654⟩,⟨(R u96 Z1549 96),Z5586,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2301,Z6393,Z2301,Z2301⟩,⟨Z3109,(R Z6946 u6 6),Z3109,Z3109⟩⟩,⟨⟨Z999,Z5087,Z7499,Z999⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5713,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2458 48),Z6648,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3322,(R (R Z7039 u7 7) u74 74),Z3322,Z3322⟩⟩,⟨⟨(R u32 Z1218 32),Z5334,Z7602,(R u32 Z1218 32)⟩,⟨(R u118 Z1970 118),Z5867,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u113 Z2719 113),Z6773,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3557,(R Z7125 u7 7),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z3847,(R Z7256 u74 74),(R u67 Z343 67)⟩,⟨Z1411,Z5488,(R Z7816 u37 37),Z1411⟩,⟨Z2189,(R Z6168 u7 7),Z2189,Z2189⟩,⟨Z2988,(R (R Z6891 u6 6) u7 7),Z2988,Z2988⟩⟩,⟨⟨(R (R Z748 u7 7) u13 13),Z4946,(R Z7398 u13 13),(R (R Z748 u7 7) u13 13)⟩,⟨(R u96 Z1600 96),Z5624,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2339,(R Z6502 u37 37),Z2339,Z2339⟩,⟨Z3144,(R Z6965 u6 6),Z3144,Z3144⟩⟩,⟨⟨Z1030,Z5131,Z7528,Z1030⟩,⟨Z1834,Z5750,Z1834,Z1834⟩,⟨(R u112 Z2482 112),(R Z6717 u6 6),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3395,(R Z7058 u7 7),Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5362,Z7622,(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2019,Z5996,Z2019,Z2019⟩,⟨(R u118 Z2781 118),Z6795,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3619,(R Z7143 u7 7),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z405,Z3866,(R Z7294 u13 13),Z405⟩,⟨(R u96 Z1450 96),Z5529,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2228,Z6252,Z2228,Z2228⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z6909 u6 6) u37 37) u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4983,(R Z7419 u13 13),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1645 96),Z5656,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2362 48),Z6556,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u118 Z3189 118),(R Z6994 u6 6),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u21 (R u5 Z1062 5) 21),Z5202,Z7546,(R u21 (R u5 Z1062 5) 21)⟩,⟨Z1865,Z5786,Z1865,Z1865⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6735 u7 7),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3439,(R (R Z7076 u7 7) u13 13),Z3439,Z3439⟩⟩,⟨⟨Z1325,Z5381,(R Z7705 u37 37),Z1325⟩,⟨(R u48 Z2048 48),(R Z6049 u6 6),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2809 u51 51),Z6814,(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3656,(R Z7162 u7 7),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3760,(R Z7205 u74 74),Z161⟩,⟨Z1368,Z5414,(R Z7745 u37 37),Z1368⟩,⟨(R Z2130 u97 97),(R Z6091 u6 6),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u118 Z2878 118),(R Z6848 u37 37),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z567,Z4798,Z7323,Z567⟩,⟨(R u32 Z1520 32),Z5571,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2269 112),Z6357,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3078,(R (R Z6932 u6 6) u13 13),Z3078,Z3078⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5036,(R (R Z7466 u13 13) u37 37),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1749,Z5690,Z1749,Z1749⟩,⟨(R u48 Z2410 48),(R Z6606 u37 37),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3261,(R Z7018 u6 6),Z3261,Z3261⟩⟩,⟨⟨(R Z1195 u85 85),Z5311,Z7588,(R Z1195 u85 85)⟩,⟨Z1955,Z5849,Z1955,Z1955⟩,⟨(R Z2677 u115 115),(R Z6760 u74 74),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3510,(R Z7100 u7 7),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z293,Z3820,(R Z7226 u74 74),Z293⟩,⟨Z1397,Z5453,Z7778,Z1397⟩,⟨Z2165,(R (R Z6138 u7 7) u37 37),Z2165,Z2165⟩,⟨Z2959,Z6870,Z2959,Z2959⟩⟩,⟨⟨(R Z668 u69 69),Z4912,Z7361,(R Z668 u69 69)⟩,⟨(R u96 Z1559 96),Z5591,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2326,Z6412,Z2326,Z2326⟩,⟨Z3121,(R (R Z6951 u6 6) u37 37),Z3121,Z3121⟩⟩,⟨⟨Z1014,Z5096,(R Z7514 u37 37),Z1014⟩,⟨(R u67 Z1800 67),Z5719,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u48 Z2469 48),Z6670,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3333,(R (R Z7044 u7 7) u74 74),Z3333,Z3333⟩⟩,⟨⟨(R u96 Z1232 96),Z5340,(R Z7606 u37 37),(R u96 Z1232 96)⟩,⟨Z1994,Z5930,Z1994,Z1994⟩,⟨(R u118 Z2764 118),(R Z6779 u13 13),(R u118 Z2764 118),(R u118 Z2764 118)⟩,⟨Z3564,(R (R Z7129 u7 7) u37 37),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3852,(R (R Z7265 u37 37) u74 74),(R Z350 u69 69)⟩,⟨(R u32 Z1418 32),Z5498,Z7827,(R u32 Z1418 32)⟩,⟨Z2203,(R Z6196 u74 74),Z2203,Z2203⟩,⟨Z2994,(R (R Z6895 u6 6) u7 7),Z2994,Z2994⟩⟩,⟨⟨Z763,Z4956,(R (R Z7403 u13 13) u37 37),Z763⟩,⟨(R u96 Z1604 96),Z5635,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2343,Z6520,Z2343,Z2343⟩,⟨Z3150,(R Z6970 u6 6),Z3150,Z3150⟩⟩,⟨⟨Z1037,Z5147,Z7532,Z1037⟩,⟨Z1846,Z5765,Z1846,Z1846⟩,⟨(R u112 Z2487 112),(R Z6722 u6 6),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3417,(R Z7062 u7 7),Z3417,Z3417⟩⟩,⟨⟨Z1287,Z5369,Z7632,Z1287⟩,⟨Z2024,Z6008,Z2024,Z2024⟩,⟨(R u118 Z2785 118),Z6799,(R u118 Z2785 118),(R u118 Z2785 118)⟩,⟨Z3637,(R (R Z7148 u7 7) u37 37),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z478,Z3872,(R Z7301 u13 13),Z478⟩,⟨(R u96 Z1457 96),Z5543,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2235,Z6270,Z2235,Z2235⟩,⟨Z3029,(R (R Z6914 u6 6) u74 74),Z3029,Z3029⟩⟩,⟨⟨Z894,Z4990,(R Z7434 u13 13),Z894⟩,⟨(R u96 Z1649 96),Z5661,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),Z6564,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3207,(R Z6999 u6 6),Z3207,Z3207⟩⟩,⟨⟨(R (R Z1121 u6 6) u54 54),Z5234,Z7551,(R (R Z1121 u6 6) u54 54)⟩,⟨Z1869,Z5796,Z1869,Z1869⟩,⟨Z2628,(R (R Z6740 u7 7) u37 37),Z2628,Z2628⟩,⟨Z3455,(R (R Z7081 u7 7) u13 13),Z3455,Z3455⟩⟩,⟨⟨Z1333,Z5385,(R Z7710 u37 37),Z1333⟩,⟨(R u112 Z2064 112),(R Z6057 u6 6),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2821,Z6829,Z2821,Z2821⟩,⟨Z3675,(R Z7170 u7 7),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39770 ok39770)
