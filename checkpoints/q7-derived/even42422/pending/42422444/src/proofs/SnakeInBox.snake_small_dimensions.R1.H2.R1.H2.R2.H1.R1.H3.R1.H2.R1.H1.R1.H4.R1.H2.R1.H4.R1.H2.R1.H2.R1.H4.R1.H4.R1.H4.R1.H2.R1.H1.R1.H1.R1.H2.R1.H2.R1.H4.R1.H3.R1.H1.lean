import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s26551 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506553) (lf 90117) (lf 90117)) (node (lf 1378133375436881971) (lf 7379517376979811090472) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436416017) (lf 13288874054) (lf 5436416017) (lf 5436416017)) (node (lf 16309182643) (lf 909835985910022158) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 9298122862643030704144) (lf 1187857) (lf 1187857)) (node (lf 3825541145) (lf 9371909858729212428340) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061571270) (lf 1098960781578240022) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138005018534075) (lf 97866870046746) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 119857371906203) (lf 9297933718055750565916) (lf 119857371906203) (lf 119857371906203)) (node (lf 17114325167) (lf 9372081013107238862932) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 1099005861554978920) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 8560172053591711318066) (lf 3326231) (lf 3326231))) (node (node (lf 57728185999399) (lf 8043555122140730982430) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874309) (lf 141300801323022) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 909834886264160268) (lf 16443547813) (lf 16443547813)) (node (lf 3342661) (lf 127557442535506) (lf 3342661) (lf 3342661)))) (node (node (node (lf 891803995751956616) (lf 3506559) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 11363716799950966136882) (lf 8855364989270316662824) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 185823505580115) (lf 1157560358258262098) (lf 185823505580115) (lf 185823505580115)) (node (lf 9298262528114529304756) (lf 135249460641806) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14228553880) (lf 6715371531134182948888) (lf 14228553880) (lf 14228553880)) (node (lf 34638576115739) (lf 9150548930943806783542) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120901657) (lf 111061681373220) (lf 8120901657) (lf 8120901657)) (node (lf 14093889002893308837950) (lf 91270471270436) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 52228882915351) (lf 7527109337371195686940) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564857) (lf 141296640524300) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 78074720927756) (lf 14967070935) (lf 14967070935)) (node (lf 3408159) (lf 134152364916786) (lf 3408159) (lf 3408159))) (node (node (lf 3959808045) (lf 9150404802561591132190) (lf 3959808045) (lf 3959808045)) (node (lf 119860593524939) (lf 738678859909857306) (lf 119860593524939) (lf 119860593524939)) (node (lf 1621357445551554600) (lf 137452510609420) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3195219))) (node (node (node (lf 122891) (lf 8855139796094808195088) (lf 122891) (lf 122891)) (node (lf 31339772698647) (lf 9372080988917983051816) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564368595) (lf 693631317556019212) (lf 14564368595) (lf 14564368595)) (node (lf 136905775440087) (lf 97866601611286) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 14429659287) (lf 8855364980474223640600) (lf 14429659287) (lf 14429659287)) (node (lf 4094124085) (lf 9372026955618059157562) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439179) (lf 945853787410153522) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162371) (lf 13557334052) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 7896134290838605381660) (lf 1318945) (lf 1318945)) (node (lf 46734143692805) (lf 141303619846260) (lf 46734143692805) (lf 46734143692805)) (node (lf 729169) (lf 7305604284502109274124) (lf 729169) (lf 729169)) (node (lf 3424553) (lf 9003056050843736145988) (lf 3424553) (lf 3424553))) (node (node (lf 103915460010125) (lf 8043681222930297585694) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432133) (lf 111061681578020) (lf 14027432133) (lf 14027432133)) (node (lf 9150666052579047833768) (lf 82472901722126) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3375457))) (node (node (node (lf 112160656195725) (lf 9297915697060171284496) (lf 112160656195725) (lf 112160656195725)) (node (lf 135801968418967) (lf 9371873826633658515502) (lf 135801968418967) (lf 135801968418967)) (node (lf 52232641470487) (lf 801718808124735502) (lf 52232641470487) (lf 52232641470487)) (node (lf 66528440393817) (lf 115458787917846) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 32437673631771) (lf 8043492070646436053020) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341815) (lf 9371900864724097204300) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675162) (lf 13288669254) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3547567) (lf 13557350438) (lf 3547567) (lf 3547567))) (node (node (lf 99517413531813) (lf 9298239962830412316700) (lf 99517413531813) (lf 99517413531813)) (node (lf 179226167328839) (lf 1157540562351046668) (lf 179226167328839) (lf 179226167328839)) (node (lf 1777825) (lf 7305658327697637818380) (lf 1777825) (lf 1777825)) (node (lf 3424567) (lf 135253218738246) (lf 3424567) (lf 3424567))) (node (node (lf 7583703087) (lf 9150566932148176764958) (lf 7583703087) (lf 7583703087)) (node (lf 113813078204559) (lf 11945787425) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 91268994875406) (lf 1974385) (lf 1974385)) (lf 3506545)))) (node (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (node (lf 102816619602099) (lf 9297978760649094119464) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174948559) (lf 1157560357452955718) (lf 16174948559) (lf 16174948559)) (node (lf 66528305913909) (lf 945866981952339982) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10035389090458612408334) (lf 5829873772398985314328) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12416639145) (lf 7896107283534492270646) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061472918) (lf 882790198487318554) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135045111048782010) (lf 8560181047596826542106) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1286173) (lf 8043564128240474112028) (lf 1286173) (lf 1286173)) (node (lf 516153) (lf 9372062999808240975958) (lf 516153) (lf 516153)) (node (lf 14832738461) (lf 2048136) (lf 14832738461) (lf 14832738461)) (node (lf 3490073) (lf 9002902918560800620594) (lf 3490073) (lf 3490073))) (node (node (lf 101716168335525) (lf 7895990176750040891422) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614661) (lf 17248141326) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 9002893890470824935436) (lf 15638257831) (lf 15638257831)) (node (lf 3260743) (lf 135255500439656) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11342651529) (lf 7379382255796850196496) (lf 11342651529) (lf 11342651529)) (node (lf 12685058227) (lf 7896161319033439420456) (lf 12685058227) (lf 12685058227)) (node (lf 119861130461395) (lf 1157559260223012968) (lf 119861130461395) (lf 119861130461395)) (node (lf 69827109511223) (lf 7305604289999667413014) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 30238650343447) (lf 7896026202248525037592) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001394393267) (lf 9298239977124063477814) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564384921) (lf 1098968478159634468) (lf 14564384921) (lf 14564384921)) (node (lf 9445881521099733975230) (lf 7231925407792333471780) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 34636696838159) (lf 9150422815860589019164) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548473) (lf 97867340513330) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 6051207673089068548108) (lf 14967038159) (lf 14967038159)) (node (lf 3178789) (lf 108864805060676) (lf 3178789) (lf 3178789))) (node (node (lf 368651) (lf 7527109338470707314718) (lf 368651) (lf 368651)) (node (lf 14631420107) (lf 882794047985975322) (lf 14631420107) (lf 14631420107)) (node (lf 136904835915977) (lf 1126015364959453196) (lf 136904835915977) (lf 136904835915977)) (lf 3342675))) (node (node (node (lf 42332338626565) (lf 6420178585559972954128) (lf 42332338626565) (lf 42332338626565)) (node (lf 65424633258023) (lf 7822239238048180518958) (lf 65424633258023) (lf 65424633258023)) (node (lf 14295916741) (lf 882782501905924108) (lf 14295916741) (lf 14295916741)) (node (lf 135805995245751) (lf 8560172038198548529174) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118209782210711) (lf 8855401009271242670104) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 8855365006862502707272) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139035) (lf 1107983373995786290) (lf 138003542139035) (lf 138003542139035)) (node (lf 3227907) (lf 9003056033251550101540) (lf 3227907) (lf 3227907))) (node (node (lf 270353) (lf 7896161312436369653788) (lf 270353) (lf 270353)) (node (lf 1459212463588810756) (lf 725157614727577612) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 106390194915959185433296928) (lf 9002704739286475030540) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244331) (lf 135253084520516) (lf 3244331) (lf 3244331))) (node (node (lf 846773498580074636) (lf 7896134291938117009438) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832738445) (lf 882796797234806822) (lf 14832738445) (lf 14832738445)) (node (lf 16980517069) (lf 7305604285601620901902) (lf 16980517069) (lf 16980517069)) (lf 3490145))) (node (node (node (lf 1171471) (lf 7896026197850478526480) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 8855401021365870575662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 945833996200853518) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955257345633878072) (lf 9003056025554968707094) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 50029859659787) (lf 9371657643955939688476) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228309023) (lf 8855392031758801862734) (lf 4228309023) (lf 4228309023)) (node (lf 8389369947) (lf 115462278021202) (lf 8389369947) (lf 8389369947)) (node (lf 3244303) (lf 9076743931454231822374) (lf 3244303) (lf 3244303))) (node (node (lf 125356406571173) (lf 6420223629252828135454) (lf 125356406571173) (lf 125356406571173)) (node (lf 14430052551) (lf 1098955282677243916) (lf 14430052551) (lf 14430052551)) (node (lf 1892581) (lf 9002758782482003574796) (lf 1892581) (lf 1892581)) (node (lf 3375425) (lf 1126035160061362246) (lf 3375425) (lf 3375425))) (node (node (lf 7583703081) (lf 9372026940224896368670) (lf 7583703081) (lf 7583703081)) (node (lf 8191291231262545068174) (lf 1157559256599134258) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175145169) (lf 7748434229762512535566) (lf 16175145169) (lf 16175145169)) (lf 3309941)))) (node (node (node (node (lf 1368201) (lf 3473789) (lf 1368201) (lf 1368201)) (node (lf 133053122248883) (lf 7600959370658021179432) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027432081) (lf 1654913) (lf 14027432081) (lf 14027432081)) (node (lf 134706483601589) (lf 1107996568537972750) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7674638256168252850312) (lf 7895909108658213191704) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622745) (lf 9298086854736732602422) (lf 12416622745) (lf 12416622745)) (node (lf 5973401673) (lf 10335879194) (lf 5973401673) (lf 5973401673)) (node (lf 1711438235534524476) (lf 115459056353306) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 10478164998020239958028) (lf 7379517370382741323804) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 499761) (lf 9372063014101892137072) (lf 499761) (lf 499761)) (node (lf 8523604059) (lf 5534662810227242549260) (lf 8523604059) (lf 8523604059)) (node (lf 3293467) (lf 1098989371699134514) (lf 3293467) (lf 3293467))) (node (node (lf 128105521160357) (lf 6863008537417445982238) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455598217) (lf 141300801388566) (lf 114912455598217) (lf 114912455598217)) (node (lf 1108013067185733798) (lf 8560181039900245147660) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3490121) (lf 16779214964) (lf 3490121) (lf 3490121)))) (node (node (node (lf 110511187435657) (lf 5829873768000938803216) (lf 110511187435657) (lf 110511187435657)) (node (lf 16443154611) (lf 9371900844932887904296) (lf 16443154611) (lf 16443154611)) (node (lf 1744981) (lf 16510099574) (lf 1744981) (lf 1744981)) (node (lf 1684412239320891446) (lf 90170020102166) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1252030385236410391) (lf 8043618169236979400728) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 138001528610971) (lf 9372080996614564446262) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885001) (lf 1044926382142717990) (lf 16711885001) (lf 16711885001)) (node (lf 1056895) (lf 7305793448880598712356) (lf 1056895) (lf 1056895))) (node (node (lf 86441664369572614550765582) (lf 7822320292945868685340) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515681) (lf 141300532838470) (lf 1515681) (lf 1515681)) (node (lf 14966972575) (lf 7748308127873434304524) (lf 14966972575) (lf 14966972575)) (node (lf 3326245) (lf 1107996572161851460) (lf 3326245) (lf 3326245))) (node (node (lf 483339) (lf 8043618172535514284062) (lf 483339) (lf 483339)) (node (lf 14027432139) (lf 945844442769276954) (lf 14027432139) (lf 14027432139)) (node (lf 136905372803273) (lf 135249326424076) (lf 136905372803273) (lf 136905372803273)) (lf 3490133))) (node (node (node (lf 42333143932933) (lf 7526983229984559317008) (lf 42333143932933) (lf 42333143932933)) (node (lf 93694038668630720082395158) (lf 7600959373956556062766) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832804037) (lf 1044912088491556876) (lf 14832804037) (lf 14832804037)) (node (lf 9372063017957968363734) (lf 909835986446893078) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10330573028833030774806) (lf 6198817663272125448220) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8389107741) (lf 8855392028460266979400) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356811) (lf 945863683014803524) (lf 138003676356811) (lf 138003676356811)) (node (lf 3318163) (lf 909834888008990758) (lf 3318163) (lf 3318163))) (node (node (lf 1319057) (lf 8043744272225569259548) (lf 1319057) (lf 1319057)) (node (lf 116561924391109) (lf 725164211797442572) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105567) (lf 7305649320498383061004) (lf 2105567) (lf 2105567)) (node (lf 3195187) (lf 945866985710436422) (lf 3195187) (lf 3195187))) (node (node (lf 104465417232550) (lf 8043735266125826129950) (lf 104465417232550) (lf 104465417232550)) (node (lf 52232104501263) (lf 11141390374) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980418733) (lf 7231862345302922264590) (lf 16980418733) (lf 16980418733)) (lf 3211625))) (node (node (node (lf 43433863667727) (lf 7600959357463881646096) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653868811560468630) (lf 9150666020136072118318) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748119) (lf 1107963582786486286) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812360888) (lf 135249997512726) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10404368998033204142090) (lf 7600815248872875294748) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8523341855) (lf 9298239990318203011150) (lf 8523341855) (lf 8523341855)) (node (lf 6241820701) (lf 135253487321206) (lf 6241820701) (lf 6241820701)) (node (lf 3408145) (lf 135251071254566) (lf 3408145) (lf 3408145))) (node (node (lf 161631833489447) (lf 7822176178857304195102) (lf 161631833489447) (lf 161631833489447)) (node (lf 15503843527) (lf 738678859104550926) (lf 15503843527) (lf 15503843527)) (node (lf 1908965) (lf 7305712370893166362636) (lf 1908965) (lf 1908965)) (node (lf 3506497) (lf 15570911336) (lf 3506497) (lf 3506497))) (node (node (lf 11879686313) (lf 6715398561528040243240) (lf 11879686313) (lf 11879686313)) (node (lf 1712209) (lf 1157552660737228868) (lf 1712209) (lf 1712209)) (node (lf 16846332147) (lf 7305793436785970806798) (lf 16846332147) (lf 16846332147)) (lf 3252619)))) (node (node (node (node (lf 1630351) (lf 3383707) (lf 1630351) (lf 1630351)) (node (lf 31339638579237) (lf 9371846801737359360040) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 14094180434) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618513108) (lf 127552879132686) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14295670937) (lf 7379409281792660979736) (lf 14295670937) (lf 14295670937)) (node (lf 16711622809) (lf 9150539923744552026166) (lf 16711622809) (lf 16711622809)) (node (lf 8120901717) (lf 747687707224096804) (lf 8120901717) (lf 8120901717)) (node (lf 16980599029) (lf 16778477594) (lf 16980599029) (lf 16980599029))) (node (node (lf 8117414157133615939724) (lf 8855256896282189807644) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 401441) (lf 141303619682337) (lf 401441) (lf 401441)) (node (lf 6376054815) (lf 7231763265011608305676) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 9076743938051301589042) (lf 3473693) (lf 3473693))) (node (node (lf 8560081976655523119240) (lf 7822239229252087496734) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7969930299079227113608) (lf 17248206870) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 1126008767889588236) (lf 62129453998121) (lf 62129453998121)) (lf 3539277))) (node (node (node (lf 1006739467) (lf 7379400270195359711248) (lf 1006739467) (lf 1006739467)) (node (lf 16443154597) (lf 9371909852132142661672) (lf 16443154597) (lf 16443154597)) (node (lf 12544200349672429731908) (lf 1157560360539963508) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905775538359) (lf 7305712376390724501526) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10671562903) (lf 8855337958876459368472) (lf 10671562903) (lf 10671562903)) (node (lf 9224227824150620029082) (lf 8855419042361449857082) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398278171) (lf 137450094657574) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105599) (lf 108862657576996) (lf 2105599) (lf 2105599))) (node (node (lf 8191075032088930599054) (lf 9371846795140289593372) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105505) (lf 141302814539880) (lf 2105505) (lf 2105505)) (node (lf 778321) (lf 9076473701182937939980) (lf 778321) (lf 778321)) (node (lf 3260711) (lf 9002956971651933814852) (lf 3260711) (lf 3260711))) (node (node (lf 3020201997) (lf 9371783745845017919518) (lf 3020201997) (lf 3020201997)) (node (lf 112713566560397) (lf 1157559254988521498) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579048063176) (lf 6567716508253387145230) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359067))) (node (node (node (lf 112710479126669) (lf 9297870661063897497616) (lf 112710479126669) (lf 112710479126669)) (node (lf 135802102669479) (lf 9150485876150976970798) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 137448349827084) (lf 1761367) (lf 1761367)) (node (lf 9372063017957162926262) (lf 1044946174291542038) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14564139161) (lf 7379409283991684235292) (lf 14564139161) (lf 14564139161)) (node (lf 16980091061) (lf 9298122893429356281928) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855771) (lf 1107993269600436292) (lf 138003407855771) (lf 138003407855771)) (node (lf 3424517) (lf 108862791794726) (lf 3424517) (lf 3424517))) (node (node (lf 1315079681447624741) (lf 8855419025868775440412) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1630279) (lf 882794047046451212) (lf 1630279) (lf 1630279)) (node (lf 2105565) (lf 90169349013516) (lf 2105565) (lf 2105565)) (node (lf 3326259) (lf 1107996572296069190) (lf 3326259) (lf 3326259))) (node (node (lf 104465350049934) (lf 8855401012569777553438) (lf 104465350049934) (lf 104465350049934)) (node (lf 114912858300615) (lf 891810593559330866) (lf 114912858300615) (lf 114912858300615)) (node (lf 138554573095084) (lf 90169483231246) (lf 138554573095084) (lf 138554573095084)) (lf 3408241))) (node (node (node (lf 9961593105864873598986) (lf 9298059812248247402512) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8120639543) (lf 9372080992216517935150) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164807) (lf 882787999464062998) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204713140467) (lf 1126035156840136726) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 120407194837147) (lf 9297915703657241051164) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325179) (lf 8855401042256591503444) (lf 17114325179) (lf 17114325179)) (node (lf 14832853205) (lf 1098993766927073362) (lf 14832853205) (lf 14832853205)) (node (lf 3522833) (lf 1126035157913878566) (lf 3522833) (lf 3522833))) (node (node (lf 1035927981531660455) (lf 9297915704756752678942) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 44535120453701) (lf 882794047180668942) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007269) (lf 97865930522636) (lf 2007269) (lf 2007269)) (node (lf 3195205) (lf 16510435446) (lf 3195205) (lf 3195205))) (node (node (lf 16174686377) (lf 8855220874082240544808) (lf 16174686377) (lf 16174686377)) (node (lf 5436465169) (lf 1107993269130674244) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 107761669537806) (lf 16577880275) (lf 16577880275)) (lf 3375481))))) (node (node (node (node (node (lf 17314168836) (lf 3539321) (lf 17314168836) (lf 17314168836)) (node (lf 168228903354419) (lf 7822239234749645635624) (lf 168228903354419) (lf 168228903354419)) (node (lf 7583965201) (lf 17248600134) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 108861181181966) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854093) (lf 9298239956233342550032) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639529) (lf 9372026952319524274228) (lf 8120639529) (lf 8120639529)) (node (lf 8191327264458147414166) (lf 1107967980832997398) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144052860663513306) (lf 107762474844186) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 981886983952629915) (lf 6862972507520915324956) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325151) (lf 9150666042126304673878) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 1108013060809736296) (lf 16980353237) (lf 16980353237)) (node (lf 3408153) (lf 107764085456946) (lf 3408153) (lf 3408153))) (node (node (lf 10920940896786848227366) (lf 6862972508620426952734) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 99135754527527676485877828) (lf 945844441963970574) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 7748515293456293724172) (lf 15369543845) (lf 15369543845)) (node (lf 3162439) (lf 135254024044626) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10268844169) (lf 3539327) (lf 10268844169) (lf 10268844169)) (node (lf 11363716799950966136868) (lf 9150512894450206359592) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 185823505596499) (lf 137453047652434) (lf 185823505596499) (lf 185823505596499)) (node (lf 9298276040562678857908) (lf 16778379278) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14228553884) (lf 8855193843688383250456) (lf 14228553884) (lf 14228553884)) (node (lf 4228341787) (lf 9298122883533751631926) (lf 4228341787) (lf 4228341787)) (node (lf 14564384981) (lf 945846090828759076) (lf 14564384981) (lf 14564384981)) (node (lf 140204578889951) (lf 9002758795676143108132) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 34636696870927) (lf 7600896313666168111132) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564849) (lf 141296774742030) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 9002650696090946486284) (lf 14967070927) (lf 14967070927)) (node (lf 3440927) (lf 135251876560946) (lf 3440927) (lf 3440927))) (node (node (lf 385069) (lf 9297978755151535980574) (lf 385069) (lf 385069)) (node (lf 119860593524939) (lf 801725399423000602) (lf 119860593524939) (lf 119860593524939)) (node (lf 1621361843598065704) (lf 8560235083095773691916) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3227987))) (node (node (node (lf 221195) (lf 9297861653864642740240) (lf 221195) (lf 221195)) (node (lf 34638307680295) (lf 8043618180232095678508) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510330785989) (lf 738667313829806092) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775440055) (lf 9076599807470062682134) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 118209782161559) (lf 7896161310237346398232) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124077) (lf 9372062984415078187066) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139091) (lf 1044932979212484658) (lf 138003542139091) (lf 138003542139091)) (node (lf 3187075) (lf 8560235096289913225252) (lf 3187075) (lf 3187075))) (node (node (lf 270367) (lf 8043708243428550230044) (lf 270367) (lf 270367)) (node (lf 1459212463857270853) (lf 135250735857782) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1056857) (lf 7748326142271943819276) (lf 1056857) (lf 1056857)) (node (lf 3457321) (lf 9076843027138708570180) (lf 3457321) (lf 3457321))) (node (node (lf 12684992677) (lf 8855337962174994251806) (lf 12684992677) (lf 12684992677)) (node (lf 14027432077) (lf 945846092506480676) (lf 14027432077) (lf 14027432077)) (node (lf 9150666052578913616040) (lf 9002686725987477143566) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3408225))) (node (node (node (lf 112161729937549) (lf 7379481334988652527632) (lf 112161729937549) (lf 112161729937549)) (node (lf 135802505322663) (lf 8855392014166615818286) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003847) (lf 882783601417551886) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393785) (lf 9076743922658138800150) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 50029859676187) (lf 8855148809891132719132) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341791) (lf 9372026965513663807564) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029609626) (lf 1098987169857306694) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3383707) (lf 1098989370893828134) (lf 3383707) (lf 3383707))) (node (node (lf 125906229502117) (lf 9372026939125384740892) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211393167559) (lf 1044923633632083980) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105553) (lf 909818393589497868) (lf 2105553) (lf 2105553)) (node (lf 3522871) (lf 16778838086) (lf 3522871) (lf 3522871))) (node (node (lf 3288702993) (lf 9298140884738121613342) (lf 3288702993) (lf 3288702993)) (node (lf 122609439694991) (lf 11946696754) (lf 122609439694991) (lf 122609439694991)) (node (lf 1657395039200477232) (lf 9002758783581515202574) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3539313)))) (node (node (node (node (lf 1170973288927690757) (lf 3391869) (lf 1170973288927690757) (lf 1170973288927690757)) (node (lf 133602945179827) (lf 9371765736944066543656) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027448465) (lf 115462278226002) (lf 14027448465) (lf 14027448465)) (node (lf 68727329169461) (lf 1044946173754671118) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10035389090458612408332) (lf 6715317487938654404632) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12416639129) (lf 9298059833138968330294) (lf 12416639129) (lf 12416639129)) (node (lf 9076798001593970114710) (lf 891797397742075930) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144052310303523002) (lf 108861986488346) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 33537051025421) (lf 9297942725255005323292) (lf 33537051025421) (lf 33537051025421)) (node (lf 516145) (lf 9372081014206750490710) (lf 516145) (lf 516145)) (node (lf 1826911) (lf 1108019657879502964) (lf 1826911) (lf 1826911)) (node (lf 3522841) (lf 9076689894855773044786) (lf 3522841) (lf 3522841))) (node (node (lf 92919941079177) (lf 9297942726354516951070) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502125765) (lf 1157559254183215118) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781959) (lf 9076680866765797359628) (lf 16577781959) (lf 16577781959)) (node (lf 3293511) (lf 16779116648) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13490135177) (lf 7600743184681767469072) (lf 13490135177) (lf 13490135177)) (node (lf 134702859460787) (lf 8855392010868080934952) (lf 134702859460787) (lf 134702859460787)) (node (lf 133055269994707) (lf 1108013062487457896) (lf 133055269994707) (lf 133055269994707)) (node (lf 66528440148023) (lf 84672461881366) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 47830836387863) (lf 8855256894083166552088) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001394393243) (lf 9372026953419035902006) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564368585) (lf 1107975677414391844) (lf 14564368585) (lf 14564368585)) (node (lf 1153061709118423230) (lf 97867541135396) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 86441664234464075638292494) (lf 9297996768450533867548) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1548449) (lf 107762945163332) (lf 1548449) (lf 1548449)) (node (lf 17114587351) (lf 6124994649384040972300) (lf 17114587351) (lf 17114587351)) (node (lf 3195173) (lf 1044946177378549828) (lf 3195173) (lf 3195173))) (node (node (lf 3959808011) (lf 7600896314765679738910) (lf 3959808011) (lf 3959808011)) (node (lf 1679437) (lf 1157532866709061658) (lf 1679437) (lf 1679437)) (node (lf 136904835915945) (lf 127552744914956) (lf 136904835915945) (lf 136904835915945)) (lf 3391829))) (node (node (node (lf 24740957921293) (lf 6715326490739862650896) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633258007) (lf 7896026214343152943150) (lf 65424633258007) (lf 65424633258007)) (node (lf 16443416787) (lf 891789701160681484) (lf 16443416787) (lf 16443416787)) (node (lf 140204310323415) (lf 107762206408726) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963870386419859607) (lf 9298239960631389061144) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107765) (lf 9150512912042392404040) (lf 8389107765) (lf 8389107765)) (node (lf 122610245066955) (lf 137450899963954) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260675) (lf 134151425392676) (lf 3260675) (lf 3260675))) (node (node (lf 1319071) (lf 8043735265026314502172) (lf 1319071) (lf 1319071)) (node (lf 1459212463857246212) (lf 1157503178955145228) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1827037) (lf 6125057699778824273932) (lf 1827037) (lf 1827037)) (node (lf 3309867) (lf 16778821700) (lf 3309867) (lf 3309867))) (node (node (lf 3154436111) (lf 9298086841542593069086) (lf 3154436111) (lf 3154436111)) (node (lf 8117504253868195217548) (lf 891803996489564198) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980517037) (lf 7748326143371455447054) (lf 16980517037) (lf 16980517037)) (lf 3514795))) (node (node (node (lf 25840603766799) (lf 9297978747454954586128) (lf 25840603766799) (lf 25840603766799)) (node (lf 9076653869361651925142) (lf 9150548926545760272430) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215052822) (lf 1044913188003184654) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775554793) (lf 9076843001849941131286) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 50031738740763) (lf 6715371533333206204444) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341879) (lf 9298122896727891165262) (lf 8523341879) (lf 8523341879)) (node (lf 6241869853) (lf 127556905926760) (lf 6241869853) (lf 6241869853)) (node (lf 3293455) (lf 127554489745446) (lf 3293455) (lf 3293455))) (node (node (lf 1368103) (lf 6862945487022662680606) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 1107974028415385612) (lf 15503794375) (lf 15503794375)) (node (lf 1990885) (lf 9076545758776975998988) (lf 1990885) (lf 1990885)) (node (lf 3408193) (lf 1044950575827714130) (lf 3408193) (lf 3408193))) (node (node (lf 7583703057) (lf 9372062969021915398174) (lf 7583703057) (lf 7583703057)) (node (lf 936862535504150670) (lf 891820489163980868) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16175145137) (lf 8560090969007209201678) (lf 16175145137) (lf 16175145137)) (lf 3342709)))) (node (node (node (node (lf 1630345) (lf 3506557) (lf 1630345) (lf 1630345)) (node (lf 133053390684339) (lf 7896107275837910876200) (lf 133053390684339) (lf 133053390684339)) (node (lf 16174948553) (lf 2105546) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028053) (lf 137452510625806) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674638256168252833928) (lf 8043483061248158040088) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622837) (lf 9371873831031705026614) (lf 16711622837) (lf 16711622837)) (node (lf 8120901719) (lf 1098962980601495578) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025498824769596) (lf 127553684439066) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10537361549) (lf 7822239228152575868956) (lf 10537361549) (lf 10537361549)) (node (lf 1056829) (lf 9372081028500401651824) (lf 1056829) (lf 1056829)) (node (lf 6376087583) (lf 5682236762817187397644) (lf 6376087583) (lf 6376087583)) (node (lf 3375389) (lf 1107996570953891890) (lf 3375389) (lf 3375389))) (node (node (lf 128104447385737) (lf 7379517371482252951582) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502109321) (lf 1157540563022135318) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 108861046964236) (lf 1908841) (lf 1908841)) (node (lf 3539273) (lf 16779231350) (lf 3539273) (lf 3539273)))) (node (node (node (lf 110512261177481) (lf 6198808649475800924176) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416622757) (lf 8855401018067335692328) (lf 12416622757) (lf 12416622757)) (node (lf 48933972369477) (lf 17248993398) (lf 48933972369477) (lf 48933972369477)) (node (lf 1684415537855774774) (lf 7748380190965030502422) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1252047977422454807) (lf 7600959361861928157208) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 138001260109979) (lf 8043681238323460374586) (lf 138001260109979) (lf 138001260109979)) (node (lf 14564270233) (lf 11141185574) (lf 14564270233) (lf 14564270233)) (node (lf 1056893) (lf 909834887874773028) (lf 1056893) (lf 1056893))) (node (node (lf 105014032031895) (lf 7896107269240841109532) (lf 105014032031895) (lf 105014032031895)) (node (lf 2105529) (lf 115459526557778) (lf 2105529) (lf 2105529)) (node (lf 17114587295) (lf 8559964867118130970636) (lf 17114587295) (lf 17114587295)) (node (lf 3162407) (lf 137452511068228) (lf 3162407) (lf 3162407))) (node (node (lf 1342104577880981514) (lf 8855274911780210950174) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 114912724082829) (lf 1157540563290570778) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803241) (lf 16778362892) (lf 136905372803241) (lf 136905372803241)) (lf 3539285))) (node (node (node (lf 42334217805837) (lf 7822131135164449013776) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407757334) (lf 7822320302841473335342) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443482325) (lf 9396355084) (lf 16443482325) (lf 16443482325)) (node (lf 9372063017957968363702) (lf 108861718052886) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10330573028833030774806) (lf 6346391615862070296604) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12685107381) (lf 9298113886230101524552) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356763) (lf 1044942874817134660) (lf 138003676356763) (lf 138003676356763)) (node (lf 3326211) (lf 7748515307749944885286) (lf 3326211) (lf 3326211))) (node (node (lf 1351717) (lf 8855401011470265925660) (lf 1351717) (lf 1351717)) (node (lf 125358017413317) (lf 738678858970333196) (lf 125358017413317) (lf 125358017413317)) (node (lf 1826977) (lf 909817294077853708) (lf 1826977) (lf 1826977)) (node (lf 3227955) (lf 1044946177512767558) (lf 3227955) (lf 3227955))) (node (node (lf 96768768655502) (lf 8855392005370522796062) (lf 96768768655502) (lf 96768768655502)) (node (lf 12322848423588720590862) (lf 17248337958) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 15369609389) (lf 7305649321597894688782) (lf 15369609389) (lf 15369609389)) (lf 3309929))) (node (node (node (lf 9961448981879765196810) (lf 7822320286348798918672) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 3825655861) (lf 9298239972726016966702) (lf 3825655861) (lf 3825655861)) (node (lf 122609976631495) (lf 137448484044814) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302812229816) (lf 16778444822) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10404369013426366930954) (lf 7822176177757792567324) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12819325111) (lf 9372026966613175435342) (lf 12819325111) (lf 12819325111)) (node (lf 8389369933) (lf 16778870920) (lf 8389369933) (lf 8389369933)) (node (lf 3440913) (lf 16778575910) (lf 3440913) (lf 3440913))) (node (node (lf 161631833538599) (lf 7895963155152276619294) (lf 161631833538599) (lf 161631833538599)) (node (lf 15503909063) (lf 1157515273717448718) (lf 15503909063) (lf 15503909063)) (node (lf 16443580645) (lf 909824990659362828) (lf 16443580645) (lf 16443580645)) (node (lf 3522881) (lf 1099005865984163944) (lf 3522881) (lf 3522881))) (node (node (lf 11879686289) (lf 7379481348182792060968) (lf 11879686289) (lf 11879686289)) (node (lf 5436465229) (lf 17248583748) (lf 5436465229) (lf 5436465229)) (node (lf 16443662547) (lf 909834886398377998) (lf 16443662547) (lf 16443662547)) (lf 3277175)))) (node (node (node (node (lf 1368215) (lf 3408255) (lf 1368215) (lf 1368215)) (node (lf 33538661834789) (lf 9371864816135868874792) (lf 33538661834789) (lf 33538661834789)) (node (lf 50033618231379) (lf 17248698450) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298276040563618513076) (lf 9003056021156922195982) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14295670941) (lf 7895918115857467949080) (lf 14295670941) (lf 14295670941)) (node (lf 1531963) (lf 9298113876334496874550) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 801730902752641060) (lf 5973385241) (lf 5973385241)) (node (lf 16980598973) (lf 9076897047244492931098) (lf 16980598973) (lf 16980598973))) (node (node (lf 1302559) (lf 9297978754052024352796) (lf 1302559) (lf 1302559)) (node (lf 1056817) (lf 134151224172660) (lf 1056817) (lf 1056817)) (node (lf 8523604047) (lf 7305550241306580729868) (lf 8523604047) (lf 8523604047)) (node (lf 3490077) (lf 1126015367509590066) (lf 3490077) (lf 3490077))) (node (node (lf 8560118005452542083208) (lf 7896026205547059920926) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262142083443769480) (lf 1157559254720086038) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 1044946173620453388) (lf 66527500509225) (lf 66527500509225)) (lf 3359055))) (node (node (node (lf 1812045835) (lf 7822122127965194256400) (lf 1812045835) (lf 1812045835)) (node (lf 9002857885867424759972) (lf 9298239969427482083368) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262711230546) (lf 141304023384180) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140204444672231) (lf 909824991330451478) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 100615985504407) (lf 9298059816646293913624) (lf 100615985504407) (lf 100615985504407)) (node (lf 1126004373065261210) (lf 9150566947541339553850) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 52232909905947) (lf 882803392626851890) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105597) (lf 9002902910864219226148) (lf 2105597) (lf 2105597))) (node (node (lf 8191210140627843104918) (lf 8043699236229295472668) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445588753034933305504) (lf 1319048) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778273) (lf 6125012663782550487052) (lf 778273) (lf 778273)) (node (lf 3309863) (lf 9076743947946906239044) (lf 3309863) (lf 3309863))) (node (node (lf 97318390243469) (lf 7600959365160463040542) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738507) (lf 137449759260698) (lf 14832738507) (lf 14832738507)) (node (lf 9150666052579048063144) (lf 7231799294908138962958) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3391835))) (node (node (node (lf 112711552868493) (lf 7379454313390888255504) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802505322675) (lf 9298059828740921819182) (lf 135802505322675) (lf 135802505322675)) (node (lf 48934106587159) (lf 675618018558132238) (lf 48934106587159) (lf 48934106587159)) (node (lf 9372058511608756486326) (lf 13557219350) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7969822190145161576584) (lf 7526983236581629083676) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12684992669) (lf 9298239987019668127816) (lf 12684992669) (lf 12684992669)) (node (lf 138003407790235) (lf 137452107923524) (lf 138003407790235) (lf 138003407790235)) (node (lf 3449251) (lf 9002902911963730853926) (lf 3449251) (lf 3449251))) (node (node (lf 1315075283132653572) (lf 9150566931048665137180) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 47834058006599) (lf 891801246301208588) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810593) (lf 9002749775282748817420) (lf 1810593) (lf 1810593)) (node (lf 3391797) (lf 115462009143366) (lf 3391797) (lf 3391797))) (node (node (lf 1450033) (lf 9298122870339612098590) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 111062621102130) (lf 114912858300559) (lf 114912858300559)) (node (lf 131956697825452) (lf 7305658328797149446158) (lf 131956697825452) (lf 131956697825452)) (lf 3441009))) (node (node (node (lf 13892722831) (lf 9298086833846011674640) (lf 13892722831) (lf 13892722831)) (node (lf 3825639465) (lf 9371765743541136310324) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 111060741849110) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067229403) (lf 90170288537626) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 120409073885339) (lf 9371702679952213475356) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292319) (lf 9298122900026426048596) (lf 12819292319) (lf 12819292319)) (node (lf 14832853197) (lf 1108000966181830738) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 7305793456577180106802) (lf 3211543) (lf 3211543))) (node (node (lf 1384489) (lf 6420241643651337650206) (lf 1384489) (lf 1384489)) (node (lf 48933166964805) (lf 1157533965415399438) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876165) (lf 9002812825677532119052) (lf 1876165) (lf 1876165)) (node (lf 3227973) (lf 2048202) (lf 3227973) (lf 3227973))) (node (node (lf 16174686353) (lf 9150368779262130241576) (lf 16174686353) (lf 16174686353)) (node (lf 7583965261) (lf 137452108128324) (lf 7583965261) (lf 7583965261)) (node (lf 16577880243) (lf 9002893891570336563214) (lf 16577880243) (lf 16577880243)) (lf 3408249))))) (node (node (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 168229171789875) (lf 7896026211044618059816) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448525) (lf 1157559257941311558) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867093) (lf 9002902898769591320590) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44531361898509) (lf 9372026932528314974224) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639513) (lf 9372062981116543303732) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571222) (lf 137449020915734) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144052860663513274) (lf 9076680874462378754074) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 119859250954395) (lf 7822203199355556839452) (lf 119859250954395) (lf 119859250954395)) (node (lf 9371806279240076607646) (lf 9298239994716249522262) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832803997) (lf 16375677044) (lf 14832803997) (lf 14832803997)) (node (lf 3424537) (lf 909835988325941298) (lf 3424537) (lf 3424537))) (node (node (lf 10920940896786848227364) (lf 7379481342685233922078) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 12101532535098593321030) (lf 1157552657113350158) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16577798375) (lf 8560172032700990390284) (lf 16577798375) (lf 16577798375)) (node (lf 3211591) (lf 16778936402) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11342585993) (lf 5756068777307456864272) (lf 11342585993) (lf 11342585993)) (node (lf 12416622771) (lf 9298086847040151207976) (lf 12416622771) (lf 12416622771)) (node (lf 120410953392339) (lf 15570575464) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 1126034056791621646) (lf 2023543) (lf 2023543))) (node (node (lf 116560313417880) (lf 9297915701458217795608) (lf 116560313417880) (lf 116560313417880)) (node (lf 3959840795) (lf 9371909859828724056118) (lf 3959840795) (lf 3959840795)) (node (lf 14564384969) (lf 1044925282631090212) (lf 14564384969) (lf 14564384969)) (node (lf 140204578889919) (lf 9076545771971115532324) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 52228882915343) (lf 8043618171436002656284) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564833) (lf 90170759118884) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 9076437672385918910476) (lf 17114587355) (lf 17114587355)) (node (lf 3490079) (lf 16778674226) (lf 3490079) (lf 3490079))) (node (node (lf 3959791627) (lf 9371765731446508404766) (lf 3959791627) (lf 3959791627)) (node (lf 13826097355) (lf 801725404724740122) (lf 13826097355) (lf 13826097355)) (node (lf 136905372803303) (lf 115458116829196) (lf 136905372803303) (lf 136905372803303)) (lf 3277139))) (node (node (node (lf 1155085) (lf 6198817656675055681552) (lf 1155085) (lf 1155085)) (node (lf 34638307680279) (lf 9372026947921477763116) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832804051) (lf 747674513084563468) (lf 14832804051) (lf 14832804051)) (node (lf 136905775308983) (lf 7305793441184017317910) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12282224791) (lf 8855392002071987912728) (lf 12282224791) (lf 12282224791)) (node (lf 4094124061) (lf 9371864833728054919240) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439131) (lf 11946491954) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195139) (lf 115459727441956) (lf 3195139) (lf 3195139))) (node (node (lf 270365) (lf 8855364982673246896156) (lf 270365) (lf 270365)) (node (lf 11953868503918762827780) (lf 141303754063990) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1056849) (lf 8559982881516640485388) (lf 1056849) (lf 1056849)) (node (lf 3506473) (lf 1126027463345635396) (lf 3506473) (lf 3506473))) (node (node (lf 11611185293) (lf 9298059819944828796958) (lf 11611185293) (lf 11611185293)) (node (lf 14832738501) (lf 11007172644) (lf 14832738501) (lf 14832738501)) (node (lf 16980517093) (lf 9076473702282449567758) (lf 16980517093) (lf 16980517093)) (lf 3440993))) (node (node (node (lf 112161730035853) (lf 7895990169053459496976) (lf 112161730035853) (lf 112161730035853)) (node (lf 135802505322647) (lf 9298113871936450363438) (lf 135802505322647) (lf 135802505322647)) (node (lf 47834326425623) (lf 891790800672309262) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950812216) (lf 1126015365630541846) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50031738724379) (lf 9150296715071022415900) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341883) (lf 9372062994310682837068) (lf 8523341883) (lf 8523341883)) (node (lf 6241869909) (lf 1107994369112064070) (lf 6241869909) (lf 6241869909)) (node (lf 3244301) (lf 137452510822438) (lf 3244301) (lf 3244301))) (node (node (lf 125355869667493) (lf 9372062967922403770396) (lf 125355869667493) (lf 125355869667493)) (node (lf 13893181639) (lf 10805673996) (lf 13893181639) (lf 13893181639)) (node (lf 1712289) (lf 7748380185467472363532) (lf 1712289) (lf 1712289)) (node (lf 3391803) (lf 9076897071433748742214) (lf 3391803) (lf 3391803))) (node (node (lf 7583703085) (lf 9371927861033094037534) (lf 7583703085) (lf 7583703085)) (node (lf 122609439662223) (lf 11946434610) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577380161131920359472) (lf 7231925395697705566222) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3178869)))) (node (node (node (node (lf 1171593) (lf 3416479) (lf 1171593) (lf 1171593)) (node (lf 133603213615283) (lf 8043618178033072422952) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027432137) (lf 1654817) (lf 14027432137) (lf 14027432137)) (node (lf 1675405039931916340) (lf 13557153806) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 97316510998665) (lf 6862891440528599253016) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622839) (lf 9371846809433940754486) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 945840593270620186) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 9076689881661633511450) (lf 2072701) (lf 2072701))) (node (node (lf 51129237069837) (lf 8043591149838238384156) (lf 51129237069837) (lf 51129237069837)) (node (lf 516129) (lf 9372026973210245202010) (lf 516129) (lf 516129)) (node (lf 6376087639) (lf 137455329149044) (lf 6376087639) (lf 6376087639)) (node (lf 3244315) (lf 945866984368259122) (lf 3244315) (lf 3244315))) (node (node (lf 128104447402149) (lf 6862999530218191224862) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 882794047717539862) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 909835985775804428) (lf 16577781927) (lf 16577781927)) (node (lf 3342663) (lf 1126034062831419496) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13490266249) (lf 7895891089861657165840) (lf 13490266249) (lf 13490266249)) (node (lf 12148170917) (lf 9150539916047970631720) (lf 12148170917) (lf 12148170917)) (node (lf 133055538430163) (lf 1157560359734657128) (lf 133055538430163) (lf 133055538430163)) (node (lf 69826975031351) (lf 7231862349700968775702) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47832447000599) (lf 9150404799263056248856) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911276699) (lf 9298276005921082507318) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711885013) (lf 137449960439844) (lf 16711885013) (lf 16711885013)) (node (lf 1153061708849987774) (lf 9002812838871671652388) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 86441664369572614550798358) (lf 9371783744745506291740) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105533) (lf 141300398620740) (lf 2105533) (lf 2105533)) (node (lf 14967038111) (lf 7231799293808627335180) (lf 14967038111) (lf 14967038111)) (node (lf 3260709) (lf 13557596228) (lf 3260709) (lf 3260709))) (node (node (lf 483375) (lf 7822257243650597011486) (lf 483375) (lf 483375)) (node (lf 1495245659191222284) (lf 891801247240732698) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 128108608430249) (lf 9003056020057410568204) (lf 128108608430249) (lf 128108608430249)) (lf 3424597))) (node (node (node (lf 42333143965709) (lf 6862900443329807499280) (lf 42333143965709) (lf 42333143965709)) (node (lf 34638307581975) (lf 9150404811357684154414) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368581) (lf 111060070760460) (lf 14564368581) (lf 14564368581)) (node (lf 140204310192311) (lf 9076680872263355498518) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1253401) (lf 9372026936926361485336) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 9298086864632337252424) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356819) (lf 891820487486259268) (lf 138003676356819) (lf 138003676356819)) (node (lf 3285391) (lf 135250937036836) (lf 3285391) (lf 3285391))) (node (node (lf 1319069) (lf 8855392004271011168284) (lf 1319069) (lf 1319069)) (node (lf 117111747322053) (lf 725162012774154252) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827033) (lf 6567779557548658819084) (lf 1827033) (lf 1827033)) (node (lf 3359023) (lf 1126034060415500356) (lf 3359023) (lf 3359023))) (node (node (lf 11142112670088899641358) (lf 9371873817837565493278) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1695823) (lf 945847192018108454) (lf 1695823) (lf 1695823)) (node (lf 16174915757) (lf 84671925010446) (lf 16174915757) (lf 16174915757)) (lf 3539297))) (node (node (node (lf 43432789811215) (lf 9371765723749927010320) (lf 43432789811215) (lf 43432789811215)) (node (lf 9076626847213796245654) (lf 9298122879135705120814) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748167) (lf 9530572814) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554777) (lf 1126027460258627606) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 50031738707979) (lf 6862945485923151052828) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228243487) (lf 9371909873022863589454) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 1654920) (lf 6241820749) (lf 6241820749)) (node (lf 3326223) (lf 9003056034351061729318) (lf 3326223) (lf 3326223))) (node (node (lf 30239724216359) (lf 7379454321087469649950) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023109831) (lf 1157507577135939598) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990887) (lf 1125991175703281676) (lf 1990887) (lf 1990887)) (node (lf 3440961) (lf 14094516306) (lf 3440961) (lf 3440961))) (node (node (lf 11879702701) (lf 9372080983420424912926) (lf 11879702701) (lf 11879702701)) (node (lf 999913480378695822) (lf 111063829061700) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1153054011328954544) (lf 97866064740366) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3162487)))) (node (node (node (node (lf 1237135) (lf 3539325) (lf 1237135) (lf 1237135)) (node (lf 133053390700723) (lf 8855337967672552390696) (lf 133053390700723) (lf 133053390700723)) (node (lf 14027399313) (lf 141303620386932) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028021) (lf 115458251046926) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12147990681) (lf 8855139800492854706200) (lf 12147990681) (lf 12147990681)) (node (lf 12416524441) (lf 7896161326730020814902) (lf 12416524441) (lf 12416524441)) (node (lf 5973401625) (lf 1107970179856252954) (lf 5973401625) (lf 5973401625)) (node (lf 1711438235534327868) (lf 9003056027753991962650) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 14832345243) (lf 7896026204447548293148) (lf 14832345243) (lf 14832345243)) (node (lf 466993) (lf 88520082333708) (lf 466993) (lf 466993)) (node (lf 6376054863) (lf 6051171644292049518604) (lf 6376054863) (lf 6376054863)) (node (lf 3391773) (lf 137452510920754) (lf 3391773) (lf 3391773))) (node (node (lf 6789194545579406164104) (lf 7527091324072197799966) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595131529) (lf 1157552657650221078) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 9002902897670079692812) (lf 66528037642313) (lf 66528037642313)) (lf 3391821))) (node (node (node (lf 110512261243017) (lf 6715317483540607893520) (lf 110512261243017) (lf 110512261243017)) (node (lf 12685058213) (lf 9150548923247225389096) (lf 12685058213) (lf 12685058213)) (node (lf 51132995625029) (lf 2048161) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204444672243) (lf 91269531746326) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1252047979033067543) (lf 7822320290746845429784) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 855787295844221082) (lf 8043699252721969889338) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711884953) (lf 1098969577671262246) (lf 16711884953) (lf 16711884953)) (node (lf 1056889) (lf 107763145932836) (lf 1056889) (lf 1056889))) (node (node (lf 105014032031887) (lf 8855337961075482624028) (lf 105014032031887) (lf 105014032031887)) (node (lf 1450145) (lf 141301338144850) (lf 1450145) (lf 1450145)) (node (lf 778333) (lf 82472767504396) (lf 778333) (lf 778333)) (node (lf 3211559) (lf 8560235113882099269700) (lf 3211559) (lf 3211559))) (node (node (lf 1417261) (lf 9150422816960100646942) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 1157552657918656538) (lf 121509793849541) (lf 121509793849541)) (node (lf 132506789159081) (lf 1126034056657403916) (lf 132506789159081) (lf 132506789159081)) (lf 3359063))) (node (node (node (lf 81000834017446539126980612) (lf 7895918111459421437968) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107957927) (lf 7896107279136445759534) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443416773) (lf 1098955284020101132) (lf 16443416773) (lf 16443416773)) (node (lf 9372063017957968232630) (lf 1126008768560676886) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1261056277933719577) (lf 6715326497336932417564) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12685107373) (lf 8855401035659521736776) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855819) (lf 13154451524) (lf 138003407855819) (lf 138003407855819)) (node (lf 3350935) (lf 107763280150566) (lf 3350935) (lf 3350935))) (node (node (lf 29140078370853) (lf 9298122869240100470812) (lf 29140078370853) (lf 29140078370853)) (node (lf 125358554284229) (lf 747686058225090572) (lf 125358554284229) (lf 125358554284229)) (node (lf 1810649) (lf 7748371178268217606156) (lf 1810649) (lf 1810649)) (node (lf 3277107) (lf 13557612614) (lf 3277107) (lf 3277107))) (node (node (lf 104465417232526) (lf 9298113863140357341214) (lf 104465417232526) (lf 104465417232526)) (node (lf 1504253957957607438) (lf 1157559255793827878) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 16980222125) (lf 909817294212071438) (lf 16980222125) (lf 16980222125)) (lf 3285391))) (node (node (node (lf 9961593097067841052682) (lf 7896107262643771342864) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3825655849) (lf 9372026949020989390894) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068499) (lf 738672811387944982) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445854497302006923448) (lf 9076897045045469675542) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10404369013426501148682) (lf 7895963154052764991516) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819325103) (lf 9372062995410194464846) (lf 12819325103) (lf 12819325103)) (node (lf 6241755165) (lf 1044950571398529106) (lf 6241755165) (lf 6241755165)) (node (lf 3457297) (lf 9076897053841562697766) (lf 3457297) (lf 3457297))) (node (node (lf 100617059377319) (lf 8043537107742221467678) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575865450695) (lf 1157516373229092878) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15638241477) (lf 7748434228663000907788) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 1108013065238921320) (lf 3547567) (lf 3547567))) (node (node (lf 16174686381) (lf 7822203205952626606120) (lf 16174686381) (lf 16174686381)) (node (lf 5436465225) (lf 1157559257807093828) (lf 5436465225) (lf 5436465225)) (node (lf 16443662515) (lf 7748515294555805351950) (lf 16443662515) (lf 16443662515)) (lf 3309943)))) (node (node (node (node (lf 1630359) (lf 3441023) (lf 1630359) (lf 1630359)) (node (lf 64324987412517) (lf 7822347321140702724136) (lf 64324987412517) (lf 64324987412517)) (node (lf 1522266157846528083) (lf 1157559258746617938) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9298276040563618382004) (lf 9076842997451894620174) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12080873624) (lf 8043492068447412797464) (lf 12080873624) (lf 12080873624)) (node (lf 33539064487963) (lf 9371900852629469298742) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901705) (lf 882795696045457444) (lf 8120901705) (lf 8120901705)) (node (lf 9445872513900345000124) (lf 909818395200110628) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 17044242358287) (lf 9371765730346996776988) (lf 17044242358287) (lf 17044242358287)) (node (lf 96718788214909369626001440) (lf 16778535041) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6375989279) (lf 7748272099076415275020) (lf 6375989279) (lf 6375989279)) (node (lf 3522845) (lf 127555295051826) (lf 3522845) (lf 3522845))) (node (node (lf 8560118009301034123400) (lf 8043600158137004769310) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443753096) (lf 1157560354231730198) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621361844068098120) (lf 13557137420) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3457359))) (node (node (node (lf 106507) (lf 7895909104260166680592) (lf 106507) (lf 106507)) (node (lf 1499191) (lf 9372026945722454507560) (lf 1499191) (lf 1499191)) (node (lf 12544308438262711230532) (lf 639588122027474956) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 140204444672215) (lf 7748434234160559046678) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118208171548823) (lf 9371864807339775852568) (lf 118208171548823) (lf 118208171548823)) (node (lf 1126003273486450842) (lf 9298140900131284402234) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12765570287955625000986) (lf 891810591881609266) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2105593) (lf 9076689887159191650340) (lf 2105593) (lf 2105593))) (node (node (lf 8191210140627843104910) (lf 9371864809538799108124) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1613893) (lf 2105480) (lf 1613893) (lf 1613893)) (node (lf 761945) (lf 6567734521552385032204) (lf 761945) (lf 761945)) (node (lf 3326247) (lf 1126015368717549636) (lf 3326247) (lf 3326247))) (node (node (lf 11879686309) (lf 7822320294045380313118) (lf 11879686309) (lf 11879686309)) (node (lf 121509793849485) (lf 882795697723179044) (lf 121509793849485) (lf 121509793849485)) (node (lf 8855486620552901755048) (lf 909809597630562318) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3539291))) (node (node (node (lf 112711552966797) (lf 7600815242275805528080) (lf 112711552966797) (lf 112711552966797)) (node (lf 100617327796375) (lf 7896134300734210031662) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641470535) (lf 693632417067646990) (lf 52232641470535) (lf 52232641470535)) (node (lf 2039929) (lf 1107996569074843670) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 7822131141761518780444) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 9372026963314640552008) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675210) (lf 111063963074630) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3482023) (lf 9076689888258703278118) (lf 3482023) (lf 3482023))) (node (node (lf 1315079681179164676) (lf 9298140883638609985564) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 179225630408775) (lf 111061480079372) (lf 179225630408775) (lf 179225630408775)) (node (lf 1777873) (lf 6567788564747913576460) (lf 1777873) (lf 1777873)) (node (lf 3424565) (lf 127556637229126) (lf 3424565) (lf 3424565))) (node (node (lf 3288719401) (lf 9371909846634584522782) (lf 3288719401) (lf 3288719401)) (node (lf 114912858267791) (lf 945853789087875122) (lf 114912858267791) (lf 114912858267791)) (node (lf 138554572898476) (lf 909818393723715598) (lf 138554572898476) (lf 138554572898476)) (lf 3457393))) (node (node (node (lf 13892837519) (lf 8855391997673941401616) (lf 13892837519) (lf 13892837519)) (node (lf 3825639449) (lf 8043618184630142189620) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164759) (lf 1044917586049695766) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067229371) (lf 91269800181786) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 120409073901723) (lf 6862963500321660567580) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325175) (lf 9298239993616737894484) (lf 17114325175) (lf 17114325175)) (node (lf 16980353243) (lf 137453047447634) (lf 16980353243) (lf 16980353243)) (node (lf 3277079) (lf 909834888814297138) (lf 3277079) (lf 3277079))) (node (node (lf 26940786663461) (lf 6862963501421172195358) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259987013) (lf 111060204134414) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876133) (lf 9076599801972504543244) (lf 1876133) (lf 1876133)) (node (lf 3260741) (lf 1108019662308687988) (lf 3260741) (lf 3260741))) (node (node (lf 1466419) (lf 9297942731852075089960) (lf 1466419) (lf 1466419)) (node (lf 5436448785) (lf 945864784204152902) (lf 5436448785) (lf 5436448785)) (node (lf 16846315731) (lf 9076680867865308987406) (lf 16846315731) (lf 16846315731)) (lf 3424633))))) (node (node (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 168229171806259) (lf 8855256902879259574312) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448521) (lf 1107994370789785670) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867061) (lf 1126008768023805966) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 82209907429036952849072140) (lf 9372062961325334003728) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639157) (lf 8043618185729653817398) (lf 12416639157) (lf 12416639157)) (node (lf 9076770979996205891734) (lf 738675010411200538) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144052860663316666) (lf 1126007669317468186) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 119859250970779) (lf 7895990175650529263644) (lf 119859250970779) (lf 119859250970779)) (node (lf 516157) (lf 9372026971011221946454) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 16509894774) (lf 16980353229) (lf 16980353229)) (node (lf 3473689) (lf 108863597101106) (lf 3473689) (lf 3473689))) (node (node (lf 97318121824421) (lf 7600842271570151194654) (lf 97318121824421) (lf 97318121824421)) (node (lf 12101532535098593321028) (lf 10805690382) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15638257863) (lf 107761535320076) (lf 15638257863) (lf 15638257863)) (node (lf 3227975) (lf 134155988795496) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13490069641) (lf 6715299469142098378768) (lf 13490069641) (lf 13490069641)) (node (lf 134702591025331) (lf 9371873823335123632168) (lf 134702591025331) (lf 134702591025331)) (node (lf 133605361377491) (lf 17248878696) (lf 133605361377491) (lf 133605361377491)) (node (lf 69827109511255) (lf 1126035156303265806) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1237015) (lf 7379517368183718068248) (lf 1237015) (lf 1237015)) (node (lf 11584834534455804051482) (lf 9371927874227233570870) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16711885015) (lf 11006967844) (lf 16711885015) (lf 16711885015)) (node (lf 140204578693311) (lf 1125991177313894436) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 52231030431771) (lf 8855274910680699322396) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105535) (lf 141298385354790) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 5682272791614206427148) (lf 14967070879) (lf 14967070879)) (node (lf 3522847) (lf 8560181070686570725444) (lf 3522847) (lf 3522847))) (node (node (lf 483373) (lf 7379535385880762466334) (lf 483373) (lf 483373)) (node (lf 14631403723) (lf 1157522971104264218) (lf 14631403723) (lf 14631403723)) (node (lf 132506789404841) (lf 9076743917160580661260) (lf 132506789404841) (lf 132506789404841)) (lf 3293523))) (node (node (node (lf 15944059559941) (lf 6346391609265000529936) (lf 15944059559941) (lf 15944059559941)) (node (lf 30239992635415) (lf 9372062976718496792620) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319301) (lf 801717708613107724) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310421719) (lf 7748515298953851863062) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14429708439) (lf 9298113859841822457880) (lf 14429708439) (lf 14429708439)) (node (lf 8389107771) (lf 7822347338732888768584) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139083) (lf 1098976174741028914) (lf 138003542139083) (lf 138003542139083)) (node (lf 3219847) (lf 127554355527716) (lf 3219847) (lf 3219847))) (node (node (lf 270361) (lf 9298086840443081441308) (lf 270361) (lf 270361)) (node (lf 1459208065542299652) (lf 16778535048) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 663585) (lf 84671790792716) (lf 663585) (lf 663585)) (node (lf 3522857) (lf 134153572876356) (lf 3522857) (lf 3522857))) (node (node (lf 12684992653) (lf 8043699237328807100446) (lf 12684992653) (lf 12684992653)) (node (lf 13758931085) (lf 17248321572) (lf 13758931085) (lf 13758931085)) (node (lf 16175112365) (lf 1125982379744346126) (lf 16175112365) (lf 16175112365)) (lf 3473761))) (node (node (node (lf 918828892453732493) (lf 9297942718657935556624) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7010591510958326464662) (lf 9371900848231422787630) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003799) (lf 111060204978190) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445145505848) (lf 127553416003606) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 32437673615371) (lf 9297870667660967264284) (lf 32437673615371) (lf 32437673615371)) (node (lf 4228309039) (lf 9372081008709192351820) (lf 4228309039) (lf 4228309039)) (node (lf 6241869901) (lf 137452242141254) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 115459861659686) (lf 3211535) (lf 3211535))) (node (node (lf 125356406538405) (lf 9372080982320913285148) (lf 125356406538405) (lf 125356406538405)) (node (lf 127008023060679) (lf 17248124940) (lf 127008023060679) (lf 127008023060679)) (node (lf 9445732885817342951584) (lf 91268860657676) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3350935) (lf 1126034060549718086) (lf 3350935) (lf 3350935))) (node (node (lf 3288670225) (lf 9298239963929923944478) (lf 3288670225) (lf 3288670225)) (node (lf 999913480378728646) (lf 17248436274) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 13577380161131920359472) (lf 7305712371992677990414) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3277173)))) (node (node (node (node (lf 1237129) (lf 3441021) (lf 1237129) (lf 1237129)) (node (lf 1089973376620331187) (lf 7527172394363048755240) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16174948557) (lf 1654945) (lf 16174948557) (lf 16174948557)) (node (lf 1675407238955171892) (lf 1098989369283215374) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 7674638256168252850316) (lf 7822122132363240767512) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622761) (lf 7822347328837284118582) (lf 12416622761) (lf 12416622761)) (node (lf 5973401685) (lf 1044919785072951322) (lf 5973401685) (lf 5973401685)) (node (lf 1711438235534524508) (lf 13557252122) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 10478164998020239958042) (lf 6863008536317934354460) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 499769) (lf 9372063002007264231514) (lf 499769) (lf 499769)) (node (lf 6376087631) (lf 137455463366774) (lf 6376087631) (lf 6376087631)) (node (lf 3277083) (lf 13557448754) (lf 3277083) (lf 3277083))) (node (node (lf 101716168319113) (lf 8043591150937750011934) (lf 101716168319113) (lf 101716168319113)) (node (lf 110514274869385) (lf 1157533965952270358) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 7748524300655548481548) (lf 15503777959) (lf 15503777959)) (node (lf 3408201) (lf 135256305746036) (lf 3408201) (lf 3408201)))) (node (node (node (lf 92919001391241) (lf 9297843639466133225488) (lf 92919001391241) (lf 92919001391241)) (node (lf 134702322573477) (lf 9298113868637915480104) (lf 134702322573477) (lf 134702322573477)) (node (lf 133055538446547) (lf 17248977012) (lf 133055538446547) (lf 133055538446547)) (node (lf 1684415537923154006) (lf 7305649325995941199894) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 47832447049751) (lf 9371765728147973521432) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001528610995) (lf 9372062982216054931510) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564368537) (lf 882796795557085222) (lf 14564368537) (lf 14564368537)) (node (lf 2105473) (lf 9076599815166644076580) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614550798350) (lf 7600959364060951412764) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515697) (lf 108862456791110) (lf 1515697) (lf 1515697)) (node (lf 17114587343) (lf 7305586270103599759372) (lf 17114587343) (lf 17114587343)) (node (lf 3309861) (lf 1098989372907094084) (lf 3309861) (lf 3309861))) (node (node (lf 385035) (lf 7896044219945569435678) (lf 385035) (lf 385035)) (node (lf 114912724082885) (lf 111061480194074) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108474212521) (lf 1126027459587538956) (lf 128108474212521) (lf 128108474212521)) (lf 3473749))) (node (node (node (lf 42334217707533) (lf 7379409277394614468624) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424633159703) (lf 9297978763947629002798) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443449557) (lf 945832896689225740) (lf 16443449557) (lf 16443449557)) (node (lf 135805189939383) (lf 1126007669049032726) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1261038684137005078) (lf 9372062965723380514840) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 8389107757) (lf 7896161336625625464904) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066907) (lf 111063828856900) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293443) (lf 16778559524) (lf 3293443) (lf 3293443))) (node (node (lf 1319065) (lf 9371900838335818137628) (lf 1319065) (lf 1319065)) (node (lf 1026937276964864197) (lf 1157507577001721868) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1827025) (lf 7231862344203410636812) (lf 1827025) (lf 1827025)) (node (lf 3162419) (lf 1126035159927144516) (lf 3162419) (lf 3162419))) (node (node (lf 855780697969049742) (lf 7896161313535881281566) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 44535523106831) (lf 1157552658723962918) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980418765) (lf 6125057700878335901710) (lf 16980418765) (lf 16980418765)) (lf 3178857))) (node (node (node (lf 43433863553039) (lf 8043618164838932889616) (lf 43433863553039) (lf 43433863553039)) (node (lf 9076653869361651826838) (lf 9371909855430677545006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415315) (lf 1098956383531728910) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641238745) (lf 134150485868566) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10404224882845128286218) (lf 7379454319987958022172) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8523341871) (lf 9150666037728258162766) (lf 8523341871) (lf 8523341871)) (node (lf 8389369941) (lf 134153975693428) (lf 8389369941) (lf 8389369941)) (node (lf 3375377) (lf 134151559610406) (lf 3375377) (lf 3375377))) (node (node (lf 161631296618535) (lf 7600815249972386922526) (lf 161631296618535) (lf 161631296618535)) (node (lf 14430101703) (lf 725164211931660302) (lf 14430101703) (lf 14430101703)) (node (lf 16242229476) (lf 7231925394598193938444) (lf 16242229476) (lf 16242229476)) (node (lf 3473729) (lf 1098993771356258386) (lf 3473729) (lf 3473729))) (node (node (lf 16174686383) (lf 7379472340983537303592) (lf 16174686383) (lf 16174686383)) (node (lf 999912930287337614) (lf 945863684692525124) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577896691) (lf 9002812826777043746830) (lf 16577896691) (lf 16577896691)) (lf 3211639)))) (node (node (node (node (lf 1368207) (lf 3359103) (lf 1368207) (lf 1368207)) (node (lf 1482805) (lf 9298059825442386935848) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 16778870945) (lf 16174948497) (lf 16174948497)) (node (lf 136905641074869) (lf 9076743918260092289038) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14295474329) (lf 6862900447727854010392) (lf 14295474329) (lf 14295474329)) (node (lf 16711622825) (lf 8855392018564662329398) (lf 16711622825) (lf 16711622825)) (node (lf 5973385289) (lf 137449289351194) (lf 5973385289) (lf 5973385289)) (node (lf 14020102025498824769596) (lf 135250265948186) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14832345229) (lf 8043600157037493141532) (lf 14832345229) (lf 14832345229)) (node (lf 1056825) (lf 141302814277665) (lf 1056825) (lf 1056825)) (node (lf 8523604055) (lf 6567680478356856487948) (lf 8523604055) (lf 8523604055)) (node (lf 3440925) (lf 115460666966066) (lf 3440925) (lf 3440925))) (node (node (lf 8560118009301034123428) (lf 7600878300367170224158) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443769540) (lf 10805755926) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642281) (lf 9076689873965052117004) (lf 66528037642281) (lf 66528037642281)) (lf 3457357))) (node (node (node (lf 900812294652559497) (lf 6862891436130552741904) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16443220149) (lf 9298122875837170237480) (lf 16443220149) (lf 16443220149)) (node (lf 64327135158341) (lf 2105594) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775538391) (lf 7231925400095752077334) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1252047979033116695) (lf 7896107267041817853976) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1126004373065261234) (lf 8043735281518988918842) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1794139) (lf 1107976776926019622) (lf 1794139) (lf 1794139)) (node (lf 1056881) (lf 909835987386417188) (lf 1056881) (lf 1056881))) (node (node (lf 7010483411371519295630) (lf 9298059818845317169180) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 2105521) (lf 127554154463336) (lf 2105521) (lf 2105521)) (node (lf 778329) (lf 9002686724887965515788) (lf 778329) (lf 778329)) (node (lf 3227943) (lf 115461874925636) (lf 3227943) (lf 3227943))) (node (node (lf 4094009381) (lf 9297996769550045495326) (lf 4094009381) (lf 4094009381)) (node (lf 13758980293) (lf 10805788698) (lf 13758980293) (lf 13758980293)) (node (lf 136904835670185) (lf 6051207674188580175886) (lf 136904835670185) (lf 136904835670185)) (lf 3424599))) (node (node (node (lf 95118293082253) (lf 8043492064049366286352) (lf 95118293082253) (lf 95118293082253)) (node (lf 135802102669491) (lf 8855337970971087274030) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406084) (lf 1107962483274858508) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9150697582724241866934) (lf 945866982489210902) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268893321) (lf 6862900449926877265948) (lf 10268893321) (lf 10268893321)) (node (lf 12685058221) (lf 9150548940839411433544) (lf 12685058221) (lf 12685058221)) (node (lf 120410684874907) (lf 1098986070345678916) (lf 120410684874907) (lf 120410684874907)) (node (lf 3416479) (lf 8560181054193896308774) (lf 3416479) (lf 3416479))) (node (node (lf 29139809902597) (lf 9371909845535072895004) (lf 29139809902597) (lf 29139809902597)) (node (lf 125358554316997) (lf 801729253753634828) (lf 125358554316997) (lf 125358554316997)) (node (lf 1810641) (lf 8560027917512914272268) (lf 1810641) (lf 1810641)) (node (lf 3309875) (lf 1098989373041311814) (lf 3309875) (lf 3309875))) (node (node (lf 855780697969049742) (lf 8043744273325080887326) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12322848423588720590862) (lf 882803394304573490) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 138554573095116) (lf 7748371179367729233934) (lf 138554573095116) (lf 138554573095116)) (lf 3375473))) (node (node (node (lf 9961593105863934074890) (lf 8855337954478412857360) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 3825655833) (lf 9372062977818008420398) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631447) (lf 801723206171246614) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445854496202495295672) (lf 1126034057328492566) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 102815008792731) (lf 8043537106642709839900) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 9372081009808703979598) (lf 12819325087) (lf 12819325087)) (node (lf 8389369885) (lf 14093975634) (lf 8389369885) (lf 8389369885)) (node (lf 3490065) (lf 1126034058402234406) (lf 3490065) (lf 3490065))) (node (node (lf 15503532199) (lf 8855193846986918133790) (lf 15503532199) (lf 15503532199)) (node (lf 1646665) (lf 1157522970298957838) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 8560090967907697573900) (lf 15638241445) (lf 15638241445)) (node (lf 3178821) (lf 16376217716) (lf 3178821) (lf 3178821))) (node (node (lf 11879653521) (lf 7895990182247599030312) (lf 11879653521) (lf 11879653521)) (node (lf 7583965263) (lf 1107993268392067105) (lf 7583965263) (lf 7583965263)) (node (lf 16846348531) (lf 8560172033800502018062) (lf 16846348531) (lf 16846348531)) (lf 3342711)))) (node (node (node (node (lf 1630375) (lf 3473791) (lf 1630375) (lf 1630375)) (node (lf 93091568025198314593337380) (lf 7896134297435675148328) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 185823237144659) (lf 1108000967859552338) (lf 185823237144659) (lf 185823237144659)) (node (lf 9150688575524852891828) (lf 134149948997646) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14228357272) (lf 8855148807692109463576) (lf 14228357272) (lf 14228357272)) (node (lf 4094124059) (lf 8855401025763917086774) (lf 4094124059) (lf 4094124059)) (node (lf 5973286937) (lf 891802895300214820) (lf 5973286937) (lf 5973286937)) (node (lf 1720445434923302974) (lf 8560036937906308562980) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 34636696870935) (lf 7379535384781250838556) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564861) (lf 88520082391052) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 8559928838321111941132) (lf 8523603999) (lf 8523603999)) (node (lf 3359007) (lf 9003056040948131495986) (lf 3359007) (lf 3359007))) (node (node (lf 8560118009301034107016) (lf 8855256897381701435422) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 120410416455883) (lf 137449759227926) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361844068098088) (lf 1098989369148997644) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3162451))) (node (node (node (lf 1812062219) (lf 8043483056850111528976) (lf 1812062219) (lf 1812062219)) (node (lf 31339772796951) (lf 9372062974519473537064) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311307530437) (lf 675616919046504460) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204444672183) (lf 8560090973405255712790) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12282175639) (lf 7822347312344609701912) (lf 12282175639) (lf 12282175639)) (node (lf 1126004372998078618) (lf 9371927876426256826426) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1558297154291458074) (lf 111062620897330) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 2105585) (lf 1126008769500200996) (lf 2105585) (lf 2105585))) (node (node (lf 8191210140627843072142) (lf 7822347314543632957468) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 46734412161093) (lf 134151224230004) (lf 46734412161093) (lf 46734412161093)) (node (lf 761937) (lf 7231817308207136849932) (lf 761937) (lf 761937)) (node (lf 3408169) (lf 127556503011396) (lf 3408169) (lf 3408169))) (node (node (lf 11879686285) (lf 7896107270340352737310) (lf 11879686285) (lf 11879686285)) (node (lf 13758980237) (lf 891802896977936420) (lf 13758980237) (lf 13758980237)) (node (lf 9150634525732254580904) (lf 7748308128972945932302) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3318163))) (node (node (node (lf 94568470151309) (lf 7895963147455695224848) (lf 94568470151309) (lf 94568470151309)) (node (lf 135801968418983) (lf 9298086850338686091310) (lf 135801968418983) (lf 135801968418983)) (node (lf 65427317907539) (lf 738668413341433870) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440393833) (lf 137452510691350) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 17044376608779) (lf 7895918118056491204636) (lf 17044376608779) (lf 17044376608779)) (node (lf 1564735) (lf 9372062992111659581512) (lf 1564735) (lf 1564735)) (node (lf 8191345281055680184474) (lf 1044943974328762438) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3514795) (lf 1044946175365283878) (lf 3514795) (lf 3514795))) (node (node (lf 1315079681447600132) (lf 9371927859933582409756) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 179226167279687) (lf 945844441829752844) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105561) (lf 7231871351402665394188) (lf 2105561) (lf 2105561)) (node (lf 3359031) (lf 134153707094086) (lf 3359031) (lf 3359031))) (node (node (lf 3288719377) (lf 8855419026968287068190) (lf 3288719377) (lf 3288719377)) (node (lf 122609439695047) (lf 1157552659529269298) (lf 122609439695047) (lf 122609439695047)) (node (lf 138553767592108) (lf 8560036925811680657422) (lf 138553767592108) (lf 138553767592108)) (lf 3482023))) (node (node (node (lf 927837191354318991) (lf 9298113855443775946768) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639541) (lf 9371864822732938641460) (lf 8120639541) (lf 8120639541)) (node (lf 135804116066455) (lf 10067443734) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204578660539) (lf 7305712378589747757082) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 102265185861787) (lf 8043555121041219354652) (lf 102265185861787) (lf 102265185861787)) (node (lf 12819226783) (lf 9372026969911710318676) (lf 12819226783) (lf 12819226783)) (node (lf 14832853149) (lf 15570370664) (lf 14832853149) (lf 14832853149)) (node (lf 3293463) (lf 7748515314347014651954) (lf 3293463) (lf 3293463))) (node (node (lf 57727112241189) (lf 7527046288075924013086) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745223) (lf 111060204920846) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 7305793435686459179020) (lf 16443547845) (lf 16443547845)) (node (lf 3293509) (lf 137455463907446) (lf 3293509) (lf 3293509))) (node (node (lf 32439284441139) (lf 9371729708147047514152) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965257) (lf 1157540566243360838) (lf 7583965257) (lf 7583965257)) (node (lf 16846315699) (lf 1126007668512161806) (lf 16846315699) (lf 16846315699)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p26551 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd481080a0a0d71ae435f8aab0d7a2abc2ca8a8d0b261aec55885630abe156422b8397153a18148354aa788be1ae435f8aab0d7a2abc2ca8a8d0b2e282c2c986bb15621abc2b1855f0ab215ec22b839d153a00d4302849909de22bc58c828501aa1c0c36b880b0d1d1fb622f86b90d7e2aac35e8aaf0b2a2a342cb8a0b0b261aec55886af0ac6157c2ac8333065a1fb42bd857d08ae0e7411d8a9d006a29ec302849909de22bc165827f16321a5c40a80d50e171b8438547ed88be1ae435f8aab0d7a2abc2ca8a8d0b2e282c35d8ab10d5e0ccc2ec85d7202e29ec30382cb0fda0cf41a68a9d093213bc34b880f0db61eb421e47ed8d721af455786bf1556165454685971416164c2b1855f0ab2115c1ce80350141117e35c86bf15561af45578595151a165c50585930d76158c2af85790bb2175c1d58aa7072e117c3bbc6bd0d760cdc199856f0c36163c308c161032d117e35c86bd155e1afc5558595151a165c50585630b26157c1ce8035115e1284142803310da052430186bb15621abc22f861114f60b2c06a87030dae202c348445f8d721af455784a1050a1afc555840303d6052430185950d762ac43578a9d09de035438187050e121b5c36d86df0f561bcc3e28801087a10ec04585490cca001c1a3845f0c661ddc40287ec954f1afc35d85790bae176435c8aab0d7a2abc2ca8a8d0b2e282c2c986af0abe15642a8833706660cf41db834d0c32188c54e85ef0be2058426e819f154e00cc1c7886d090205242019031154941b635d86bf066e0cb40e485d8a0d7004c5a050618bfa4182834c5ff05660852833c6bf0d76175a832c4230f4b000c3d287d50d95418e15980fea0c31aec35c868309b228b239ec73d1fbb3f741af505f866e0c9c00f8019039d41761238fb6a0b71ae42978566a0b316cc33b505783e205840ca4901a0ae0b1c1618900a0af23f4167892aa08710348215035a06a044282ac1cb1abd414e1938551027941462ba8356a09f1154050504d8b06059a825c57702cd41261a680a2a08f17fc10850458be215ba821c34d073129463c2835e8cb3101c2918a510cb2159c1cf84ab06ad41062a885530675294627c84fb06ad26ee3b5831c8cb3101c32c8566930b26ec037806d130926ee4dd806b14a11da63b4831ca07f05840cf465987160fa232ac6550ada196281ec5fb042540ee37087cca07305d413350378db61ff281ac5490e2a20343e149f194160bbc4f8503189ca14348185033829a142402e8118a063123c20d854908721f0c817c80d0f551f2636f87c90a91205e2a487c10dc6205c35047698ed240b640c88168df7201c37d502b901a1d6a814c0f50f461c363f8870ca04f15d41aa502588aa08ea811c5ff042916de2db8676a04307c416b81610391407e0a790070abe0cea80ec11104461c5c80dc7ff0eb940662fb856ea02f058416b823aa02b15c42b74137829604da809c2330312059a807c09d201e028a808c22d0425403e2579006a01b08b404e500b8af615ba804c5ff0add036e0a784b301b5401e0a780da9f83052c17b81368e6b3f0439a500580f2400e80087869fff0b447ff47378e6e40063f886e88d431ac43504fff8d6613dc18e81110ed63ff640687149ff7179418e87dd0fbe1dba7fcc44908593fde1c683749feb16042b74ff38bf615ba3dac8190f693fc63eb8fef90321e6a7f6c23902d13fae39c86fd8faa1bf23c5c7bf0f151b2636480029fd33eb43994fe788d22a827f2cfa30e193f8e2af8551089210ac04f80d709113f86006819c96071afc35e8b028da3000c367c6d10d9d1b5636a873c9fbf1cf41b08fdd8daa1e32363c6c70f0a0d82373c8070dcd3ede7db8172960716642cd8b029fb7118c7ecc3611faf108c7eac7851f83201c3d04a2d8d761ae41968327145a1a1c34185ff05693eee1a586c38eee1b0c360c6c100052ab6004815e9533306c61786bd0d72157c2ac845717e610dc20f8a990c4e2a72516c4b71f763f5c5568c1b17e605ac35e86bb0abe156419b83330af215f42b88457185e2f1c0cb8c27086e00240bf8a2f145a108430387a902ba1cc636a8730955b3f045568fd49faf3f04556857b1fab15bc2ff8be69f833eec7e08c1a9f971afc35d8fc69f930ee41ab4fc18d7615b47e085690ab215447dd84df0d7a3e742b484b7185e3f2c210879f0d861ddc7e44fcb886e3f2a7e9c5850b0e30e42318c049fa33e7c3cf4fc18d761ae42b68fc09f33000c7cc815e9f9f003c0ce4fcd8f7e1e9a7e1c7d50f492ab67dd8fc30be217dc60d8c2f0ab2154426f8fc502d607f4193833304d22ab27e5c6bf0d763f1c5f94aad896e2ab4366877d0ad63f2635f86bb0bae0eac1db83bf17e62d9c21b800706952ab635e86bb0eaa1e941018aad08413f1e1db85d69f8b09246194fc383fa1aec35c8fc1865a0c9c15a86849f7f108c1038fbd8f4e1efc3ab4fbb89aa304a7dcc17f02e12ab6304860b15593ede39a86c70ea2081a7dac5690d7e1af42b1855f0b0e0e642e14fb39f2a1d427d8c2030ea21b1c39a81709f5f0924103474f8e9e3eb640287289f5708741024fa98892028a7d3c6bd0d76112c30c4fa58faa1d527d1c7f10d913e86224835694ef18b453b4f9f900a1dda7cec2310c353e6e0ae80031f331ca440286c09f2f201c3c247498fe21d227cac8070e69) (q (ReplayFast.packedGroup 6 0x221c03d83e895c30cf427786af0c0a126421e87ad0db6203c347433f8862422c570893d0b861ae42b1855f066e0ccc833857d0ae20e5c596860517ea30a419f859714322fc60cb8011033d2cb62b1855f072e1af435c83370666422456f8bf10b3228fc5968011032d2b8649e85c308621afc35e86b90ac6157c588860521162fd419f8add15c20e5a845c57b06ad422635e86b90ac6157c19e833f072e2b7a843c0d51fc20442842c7510fdf201c3f75083831641da840c41f1f7a080a83fc7a5083d41f63658002a0f7160430d4ae78d7a1aec57350798b3628f283bc58102cd41be2cb8a18812f1af435d8097012a1872835c62b160d409611c8581013a00a40b3501d866e0ccc19683270022006c80f4fed8d7e1af42af85630732170435c862315bd3fa635f86bd0b821ae45888a3d15ba166c59c486d8d7e1af42b1855f066e0ccc0ca83990b1216e23adc45510d90b2e30382cb044219a43ad880d0ff53e76199832d204930b61ca83528eef1ddc0ae4ae78bea3e72572c247043d2b8e37086f8958b051480e4a7f8b023fb245ec1fd06660c9c2c4858517aa30e41348249043d170e45e85c30afa419a2e1c6bb0d7e170c2ee4a1b8eee056a49ec6bf0d7630b245ec6bb0d7e30b402286bf127a22f457086b90d7a2b945718c290b2a165c562802d143522f635e86b915ca1aec57386070c0a22f453f4fe18e2a2034381493d8d7a1ae457286bb15ce3f84303893d14fd3f8635d86bf0bba071435e86b915ca2b8c19b833315c2067c50d8597185230b62bc85d695c31aec35f85710bad2abe36e87dc927b1aec02286b90d7a2b945738605117b2b8404d8099127a22f40a284f705a2044425082850e2a2a9636b870301a9170e19b832d039117062e185690b81188e5988b2d06fa2ce230ec6230ad61872546c33706663f820b1c6bf0d7a058c0b085c28e8f1b843a34a7b8d7e1af435d85730c3215b42dc486d8afe0d5a331c08b0cc31bcc36d870501a9117e1af834907073e7c3c1421f8d721af455786bb15621abc10f83830ad215ac2b885790ca62c5c6168c290cc618143038661153a29ec04d8099123a22bc27b82d101aa1e3c3814383843e1ae435e8aaf0d7e2aac35d8ab10d5e157c2ac85510bb2175c22f83830a7a15042498499093a12845528a9d151a22bc1a684570c06025c04c891d0c360b442f78697090a202c06b86d71fd21f644368a0b83d6179a1c1c45f0d7e1aec2eb821f0d721af45578ab10d5e157c2ac8a0b0c0618143038a9d14f6115c04c809b067a0d34457891d151a13dc16883830f1f1b5c405869487071ae435f8aab07fe1af45578285028e1abc2af85510e061e3c3fd80d10706199c05384690c4a12145524a0b843e1ae435e8aaf0d7e2aac35d8ab10d5e158c19c833720d624740a284f705a23ed434b831505060a144058813141622bc36b86df0fb21c6c2f3811107fe100c0228a8d10da00d4049506b843e1ae435e8aaf0d5e41ac33487fb10021b5c36f880b0e1241bc4579075828e0352839c1eb0806179a837c6bb0d722ac43578097012a2a7453d84ef20db0b2c34b506b850a09fc457809514f53ed616884f70cd21a5c3f6c7fb0e872034405445f8d721af4557845f14160a0c20c86bb043e2ac43578c3b153a1fb483587431f693fa62b18339066e3fa27dac6bf0d7a2ce42248fb50b751d0e35c86bf155607a435e8aaf0506087c35781850e821d0c36d86dd0fb61c1c2f3854707fe100c06a8a8d10da00c4457506b8d5e1aec35c8ab10d7a2abc10f841908be282c1418c3b0fda1afc55581e90a82179c3ed86db0e8206127f4c05b012530ee302849909de19a4553c43b205e1fea3f6c45f0d7e1aec2eb83ab0bb206d410f86b90d7a2abc5588a9d154e112c2248c2917e2181c00487ed06952a9e35c8a9d0d7a2abc1d586bb15621afc2dd85c30ada0ddc1a68aa7042e181c30d8c2e954f2fcc1a180090fdb1e04398815e88bf117c2f98fa68eff3fa40b847778e5e1d763df877e88bf1ae435e8aaf08be2a3424e86bb15621d7453d8c2f0c0a2a7404c809b115e247435d86b915620b4427b86bd155e0a140a386bf0bb2058406a87030dae1c54088804520d91d7635c86bd155e1aec5588607185d117e35f86bb0bae176435c86bd155e2ac4199875d08be16b42b786010bfa405c53d86071875117e35c86bf0d7617642eb875d043e1af45578ab11852181c22f8a7a8ebb1af435d85630abe17cc30c856f069a16b43bb8396843f1ae435e8aaf0d7e2aac35d85630abe164c2cb859514162a3410f875d0af217cc2ec85d70c321ddc1a683968ebb087c35c86bf15561af45578595151a165c50585930d762ac42b1855f066e0ccc3f6875d0bb2405c53d8607154e06741cd858f0ade17f461d4aa78d721af455786bf1556165c5058595005a2a323aec6b90d7e2aac35e8aaf0b2a2a342cb8a0b0b26158c2af875c8fdb087c35c86bf15561af45578595151a165c50585930ac6157c300821108be1d762bd802d0739117e35f86bb066e0ccc2ec8161005a067a10fc6b90d7e2aac35e8aaf0b2a2a342cb8a0b0b261aec55886af066e0ccc22f87ed03fa2a9c2ec85d720d60f1c1a68a9d0c0a13bc837819f02a6058453d82cb04fe087c34b875d20e31ffc407506f8d721af455786bf1556165454685971416) (ReplayFast.packedGroup 6 0x1b4591478f8d721af435f8b110046233414284a1028e011435d8b131736034430286070e062bfc3b1ca830dae026c38a80f912c50fa635c86bf0aa20c9c19c813f13d21aec58986bd1622157c241842509ae2bfc3028bb9171604745cd40c18d721af435f8b110046233414284a1028e011435d8b130d5e158c2a88339014e003c00a801d01a21c0c38286d70db61c543e280f912c6044c82989e90182152428e83ed15e5030635c86bf0ac60cdc19c8091110a157c2a883f908020ff45798add0b860fa41dc839880471ae435f86bd1622008c00780bf0182087c32a8b070c562d123afc6bb0d721afc58986bd162218143038aff01322a0a094c6e10ec502e640c875e80470cdc199832d064e407c02286bf0d721aec58986bd162200a401580b90046003451e85c1084e27a44428283162e2e545c281e7025204747ff8bb50226258a38fc6af10161a5a38ecc0517361afc35c855f0aa2307424186dd88ca2c1a305c2850cca035440085418f961c220cbc1e10bcd04be00b81d081f30b4408840f78c0e41b204ac0950c0a03dc21886bf0d7a03e40078011025e15c42a0860b0b0a065c2dc460b97aa2e6c199832704de30e4127821e8a831afc35e86bb0c3229ec2b68197805a16ea097c011001e158c2af8333064e0e5c0cb842718522e545e7857915ce04bc5ef41978022003c19b8333064e00a40cb80a1047208b45cd8bd517d204be1338ae481f30254302812f01f10cfe35f86bb02c715e42ec412f8ac60cdc07b855f0732025419f84310666174c097901d200e030405f821f04f2058c0ce8b39084f1afc35c84270b2a41e2213c6bf0d7241bc56e41638932181421886bf0d7a1ae435783330b2629ec2dc85c1187622f47e9905705962a02097c55f0ac60e6435f86bd014204bc2e0816310d904be2af856307321ae40f2812f1fd1079619b8333207d04be3118a190b2e2ce207cc6bf0d7617642bc8b40812b03dc19f84ef08621afc35e86b91622109c04a88cf0936027c050854101f201141df805d00b2044c523888703ca182c35e86b90d5e158c2a8833920a60fa44f58af50a3a01b42a480870a1e1f1a07cc5410d7a1ae435785630ab20ce419b832d0796046406e860b0dba023c1d48af5110e03e407d89eb1586147403682e30a9204bc37ac3070f811b7635c86bd0d7e2c44357855106720c9c1cf8b0f097a221c0f585e30fba1b743e385490a1a144c58489eb018e04fa305c6bf0d760ccc00680171fda2a3482b85710bb112f62b18339066e12f22a0c6b90d7a1afc588856306720cdc1fb8403165a2bd444383bf097b01ec04744398e0a1ffc3e24095884e1af435c80f7067e13bc04a896505a212f421c450f8dba1bd225ec6bd0d72259435f8b110d5e158c2af833706660cb419380b913d615041cc901f15be030424b83ff1612146481a80450a1e12f22a0c6b90d7a02e44f589650ac61544006854115ea0fa41cf83bf020212f205cc55f0aa20ce419983270172401c006813e8a1f158c2ac83cb0d7a1ae408d860b02020e7c57a44bd8ac615641e586bd0d72143c4f5860b15ea0e7c58780e30a262eac08784370e3a12f437087bc8c171af435c85630abe0ce419b8333065a0c9c2a083990126407c56f8887018200540368b0906b62dea2a0c6b90d7a1afc5888023001a00ac014888715be28fc2e0806d0b322e12287c55106720c9c05c813a88731af435c80f7012a2594168842709de10c435d86af0ab2154419683270d2e204c36f871b021e037421c857915ce18642f885f30572138456180e5161d025635e86b9012e0254542860b087330145fa85630abe10e4015839888731afc35e86b915be0df45a08c2900521702213c6bd0d7205140a38965119e025c04a8b190c162a1207bc33f08621af435c856306720cdc2bd83c706aa2b8407b81470292233c4438031012503de35e86b915c210c42bd8355067e0f1c2af833301ee14dc2a0848f09362c24467842701ba10e4015900688731ae435e86bf16221abc2b1855f06720cdc05380d7018602f4049839b043e27ac443859305d210e2213c6b915c21af407b848f1612126c46785410a6e1afc58884310af60d5419f83c7076e13bc35785630abe15642a88339066e0cb408c896505a2143c26f84e3084e28b434a856f10161b5c3ec871f1fc6024c1cd88870b26282a38fc58d17a5143e35e86b90abe1544587850f0912120c2fc842c8a1f1ae435e86bf16221abc2b1855f06720cdc05380d7018602f4049839b043e27ac443859305d2038c21cc1eb0bce04b41f3c7d7060f206438f40f795c20cfc1db833d09de1abc07b830707ce2cb42a443e7867e0cf41db8ae101ee10c42bd8355078e156419c832d0a720f9c08c843887cf1af435c85630aa2143c587878f13d614741f38af48f1f157c19980f9013e00ac05c90068a1f1af435c85630aa2143c2898af513d601f41f4443989de1af435c86af0ab215443c78b0f09be106421c869520e21eb23c7c4310d7a1ae4357855106720c9c8188513161227ac09d80bd013d0c1e27786af0f1e1f0a07bc6bd0d7213bc357855f0aa20cb418382d1058e0b3c4b28ac3148e40cc06e80fb01ee2c3c4f58513165a152481887c10f862c2437186d70e3e1eac0968439014e10642414b2d8d721af435f8b110ac615441fb840315ea))) (q (q (ReplayFast.packedGroup 6 0x2a0c2c182091f39037e16884f70d261fb433240c38dae18943fd866480b31ae435f83270aa200bc0538339027627a408e8023018601642e183a5097a22140268b4b001a2c8202cc6bf0d720e7c02c8af2818700bc08e80a70212157c19980c301be401c3af90251715037e35f86b9005e037c2b183370672008c0478885023a2d2c02380030d961b343aa80e10212233404e80a9042e08b41008b768187029c35f86b9066e0ccc1968327001a006400b901f119a1d8c05580a907d215dc583821f0b0a19242b740598d721afc1938551005e029c19c813b13d2038456080df024204740118563066e0ccc19680c31012202c40786e30dae1b6c3cd87c30256003400b8093203e065444288cd147a01647f4412b8d761ae435f8b1309ee051401186bd16221abc2b18339066e023c5a58b73110a00141fc80030a920f4c3698493093a3f72061c6b90d7e0c9c2a8802f014e0ce409d89e9005e1aec35c86bf16260b4427b86bd16221abc199832d01ee1a5c5418603047608243af821f01522332017c6bf0d721aec58982d1005e1b5c40584f70d5e1a5205dc58306a9021635c86bf10161aec58982d109ee1af458886af0c0a1a5a041c2d109ee00c60a28110805f1ae435f81450d7a2c44381802f119a128414280d0805f1ae435f803115061fec35e8b11066e0ccc19683270106407c3af809917362bfc1188499005e0a0c0148a3c805f0ccc3af8b9b127a008c5a78337064e0cb480f86b90d7a1afc58886af0cd219940178625110a09ac025821f148a1c242f985d31f4d020e01186b90d7e158c19c83370106221406b809281071ae435e86bf1622030c58384930f861c8435d8b1309ee051401186af01060c2413c821f0176035c4f485190a9204c40428b2081071fec35c86bf00622a0c35e8b1101862c1c24980830ed61aec58982d1028a008c357832d064e0c743af80d70cca18ac10f80bb13d20b8c5608209056a03740958b2081071afc35c831503ce078c51e8a450d721af435f8b110d5e1d7c06b80830cd1030e35c86bf00622a0c3fd876b0d762c4c168814500461af458886af0ac60ce419b80bd018627a410f827905d20c743af80d70132024c57f88850932079c0f18669147a2914041c59303c900c63b587210e061aec35c86bf16260b440a280230d7a2c44357856306720cdc13f878f119a1ef429b8493093a2c1c56e87fd017a030c4f4821f05d20c740988069011e221404180308ffb0cdc199832d064e00ac80f40838d7e1ae42af83330616079c0418a3d026200d44f480bd200d00c635c86bf0d7a2c443de849d15ba124c58387030f1e233413f876b0d762c4c168814500461abc5a780bd018627a410f82e9063a079c51e8035164100be0178031084d04ae3e187210d761ae435f8b1309ee051401186bd16221abc2b18339066e18ac10f80bb13d214642a4812b00d2021404788848f7b1ae435e86bf162209fc35d8b130c0e1abc3fd86650c4a19a4381878f0f7a23323eecb070c56087a3dec7bd0d761ae435f8b130d7a2c44303821706660c9c3ee8b9b0c3a112c3848579043e2b9c80e82668fbb164c35c86bd0d7e2c4410b81090046158c19c83370666035c0498885009a170c3ee8427003606723eec5630abe41241ce47bd80462d3c06b8b208f1f09fc0a284a101a11db635e86b90b1a097c2fd86528e83051c84347098d721af435f8b110abe15445ce848520d51c1618e80d30eda198e3ff870486df1db418e43658aea16e2167c1cf14e9025635f86b90d7a154419c833706660c9c00e8019003e04fc0ce819513d2161c2bb836f0b722c1c1b280ab15e601b45b6405983ce1ae435e86bf16220a1425081470d5e158c2af87050e821ff406980a700ae0e6c2c981830cce05ac31283e880af1afc35c855106720c9c1b2801915e62c8c09f806d13d1008e35c86bd0d7e2c4401188cd050a128402286bb16260cb402c831105a20b3c4b18a45022640cc02b85c3110a0ff416540598d721af435f8b110046233414284a1008a1aec58980950a7e13dc27989630b86017402c8a45110a078c165c1470cc5030638287ff0de5025635c86bd0d7e2c4401188cd050a128435780c1012a006400680170ec6164c16586670cd2189430183e90f1d0b2e35c86bd0d7e2c4401188cd050a12840a380450d762c4c357855f0aa20ce419983270ff6200436b86df0e2a1c2407c80d112c6044c09d89e9015602a4583821f0906099c20c81fd18760b2c3d8caff01362a0a3b1c5630abe0cdc199819d07363fa21f4c6bf0d72157c2a88333064e12241378b07015a087a04ac0c10d721afc01188cd0abe154419c8327027e27a41f48b9101562c1c1b784890c4a1ae435e86bf1622008c46682850942051c02286bb16261abc04a876315fd1c7e2bc8fa687d31ae435f855101820c9c19c813f13d21af45888023119a0a1425081470d762c4c1f48b07015603443c787030c061b5c38f43e98d721afc2a88327067204fc4f486bd1622008c466828509421abc2af836f0906122420c862507d2180c2258665154e2bfa3d5c6df0f610fa62a8855f0d721afc01188cd064e0ce409f89e906de122431284830bf21af458882850942051c02286bb16261abc1f4842d0ec7035430587030c0e1d8a1b7c6bf0d72158c19c833706de004c5798091110a) (ReplayFast.packedGroup 6 0x1af436b421f843e30ca019c55f0aa200cc241800f167900ce38f81cf0f6201a4193833703ae15442b183ed0b0a1af435c83390caa098409f80330f26300a019c0690d7e1af419c8563066e29745348a6b131201b461388650e3a1654048803314a9073e0e78c32883b1c9c3aa89fb0b2a27ca0e7c55f0aa2120438f8069066e0c9c0e787b10dd2087c11e85510ac61c7c03483ed0ada15a435e86bb14da29ac5e98c1b02e61cec60987bf07521e9c25b841d0862181430c8c2e8f63072c5e944278d7a109c3d846e99806118c60d44278d7a109c58186e88f0b1d44403878506b91d7e2a8855f09121af46018c2717e60df43af87b1884e2b5c2cb8a128f37085c30d4793983611945cc4729900a1ca40ad40c38d7a1ae42af855101851c9e35f86bd0e4d1e3e5e98be7048e2e623b5c1730d9f000c367873a8ebf30cc2348b988c5318a43b58c088c531d7c314471f986e1c7c3c7858d0d7215b435d8685056628b45e9478f864e1c7c2c586b90ada1aec61b86850d061af42af8551065a0ad426c8b89002a030e06184830ca91dae5ff8467171d1d7e23184691725109e35f84268e3f1c7c3af476388ca1c6a3afcc370ebe1ae42b686bb0d0a1a0c25b829b17a630cc51690610566306c5f382491f7e118c00c8c028ebf1ae42b686bb186e1a0c5ba8a2d09b62e02314cc2108ca2e72213ca3316062b52011c6bd0d72008c21386290b322b7a38ec6bf0d7a1c723aac5970b322962393ca7113f2166c52b471f802e2e2238eca6b13ee165c534471b86c21c560018785100e1b12384c80714a11be62b1855f001e0e6a37bc33706663f3a36bca211446165450846298d7a1ae42138a3e843f1af435c86d7043e18a43138a4a843f1ae435e86d7043e18ac53746f59fbe05ca374c59514691b8e2b4835283172f4c0c58b3c8dc3047436fc07900063e8c37440d5828a0a0406a45e78d6e07a42cc85e68dbb149435646db8a56120236bca4d14ee29aa0fdc41703f60242366c40d09f6159a2f2c6b70bc91b2e0f085e28d5f1aec14986150ce51a4e16886948d0315c429983030d5a1aac095c5f7025519862ba8c2c8c9315ec1a94607894a14a420385668b87152437a81308223052402684f5022116b60a282cd0096044225ec0031fca03ba24ec5f3089610b221cc285094203462a4843901a112662fb86848927052414284a10cc202221b2c38d06c90fa61dc806087a71be43ba8792859f13c43a042838fc209fe3e586f684f307ac2018086840311541aa41e58bde15cc095c5850add03e62d6856e81bf13dc0f280f8812f0e3c1a9409589ee0b4410040858f961c6a02cc57f0add00be017895f125a03ac474402f805e26e40718abe80af1b84393402f81ca03844f2402984720722011cb3d00261ae435e86bf162200a44b1802f0046025c4668147167a1abc250860b0c4a157c2a88333064e0044007826f09121f72011cb3d005e008c19c86b90d7e158c2a88337064e0034008800f011e2e2c09f888513d201ac167402f8d721afc01489630d762c4c35e8b110c0a181c3d840298d761ae435f8b1305a213dc35e8b1100b22bfc014802f119a128402b402f80521aec35c86bf16260b4427b81450d5e09e2014c029005e029c35f86b90ab2154419c832701ba04ec4f480e101c62b0458684e309be1a0406f88cd0ebe1c7c60a4059805200bc05386bb0d721afc58982d109ee1af458886af0ab2154419c83270c0a126402c80dd027627a40718b0d09be1064349880f0db604aa02cc6b90d7a1afc58886bb1626181416884f7028a1abc1004057828a0a1406a8fe1021d00a635c86bd0d7e2c440428aff09321aec589860500ae016406e82d109ee051408486af021e027c38a802900561b5c51e84270ff60a0c334408580ae016435f86b904fe2c3426b80dd005e1aec58982d109ee0514357855f0ab2021422b86030401021605386bf0d72157c2a88339064e0034009813f090627a458380ab119a1d7c22a871c80af1afc35c8059005e09fc58684d7012a1afc35c808500ae2bfa042c6b90d7a1afc5888337064e0cb4199802f014e407c466828509420514552808480af1ae435f8563066e0ce40118093110a00bc053855f1642015c02690430b85025635c86bf066e0c9c1968333014e407c46685630672008c04988850abe15447f48095166a120c36e8b3084ff12dc2a8802f014e0c9c19c80590212040409f807d0751030e199832704ce163413540598d7e1ae402c8b0d0d721afc1938551005e029c19c813b13d2144c07186bb16260b4427b8145021e1c4c37187b9097d016635d86b90d7e2c4c16884f7028a1abc02c80c3119a09e63af8201821e079638d86df10261a5a061c0590d721afc1938551005e029c19c813b13d21aec58986bd1622157c2ac80ab01522c1c10f81e501862bfc21284e1090a192434240c3850a128416884f7028a1af435d86af06660c9c21886051772043c30e82310e2a030c13541e5805e1ae435f83270aa2029c19c813b13d202a405586bd1622128402c84b70d762c4c16884f7028a0a6c06f8aff0c0a2ee4087861d04621c5c5d386db1f7e04ae3d6843a81bf1ae435f83270aa200bc0538339027627a435d8b130d7a2c44357855f0ab2128414280ab01522c1c10f8425090a189432786490ade037c301860708ae)) (q (ReplayFast.packedGroup 6 0x2f4c0088b3c83172fcc6018c27178e2d9c0dc800906fa09c202ac3bf0749008e58883fb13de1afc35d85d90bae06d41d583bf0316157c2b1839717e6300c6138b67007a0df40038347083a008c19c877b0a360bbc372805507f201bc34f83d50f3a207a0c5c32d066e07245b3817b0d7a1ae45f98c03184e062c1be8007068e1de47cb8f950eea0d7c0b885a308b208f4315865518652c464f780330d7e1af435d85630abe0cdc19685710b7217642eb85bb07320efc0c981c8951b001c51643fb8aa2158c1f689ef07f6005c54649ef8af63f2a3afc37d068e188e1c1835c87f7157c2b1839707f615441f68033002e0054006862313de2f1c2be856f0abe158c1cb875f141f17dc61b49ef866e0cb40a98b11141e0efc0e48b67037227ba1fdc5510ac60fb435f86bb0756175c2be857b07f6005c0068bc716232ce40bf8b2687f71afc35d83ab0bba0cdc19685d70afa0724588807b008a157c2b1839700d20fec006862296230cdc1998bf087f71afc35d8a15142e216c1fd84f304f20eb43c986f0961f0a3433a4b0d82921dbc3aa850f0cc6022418a907489c713e42714b098bfe4042583c4ab09460dd2581c38b06a92bd62fe84d908592bce38a835c95df118c1b04ae78e8626ea572c06f01112b862fe8ff895bf116456ec43108552b5e26c8a349597092c1034ac585ae07b419d4ac396c22d7c19d4ac197662ec419d4abf87ae3fc42f24aa78cbe168a552c4370c1d2a1612482029507085c0b34a818492288e0b8817b144529ee0c981668e73059c30f817b0cba05c4318821f843e1ce2511ca2302cd29de231835e8ed31da434f4a7588b2107a538c395204d29ae7d2907c94d31a2434282fd0db92976272834a94370a34339427194360d1a136c271064209b252cc2a51f5d29560068c7494a315d41c68352949b11142164a4b852e19ca523c5fd0add133626184cd0acd291676981cb1be928fe223842a946b17f42174a2d8d860d1a511c21704052866159871e94170ddc1a749fb8ce617024fcc5f113d715cc2b749e5886210821a1c377068526e600a8e52931310141a949658396257e1278172927b1bec05b47f58e4a0c723e6c7cd0fe924b62ff88bc919f072c0b948cd896e108a45ec5750add221e10e8202910b0ddc218835490db18c42cd8170841f085c14d820e90cb0df41af47df8fbe1a7a40cc239210520361a9835706ee10c4405c35f100f3f5420f47ff8da21d5c10142ab85561ffa402c41101211ffe158833a8ffb12d405047fb8cf215ba3f9c2fb027d1fc610b82048fdb118c2338e2e86df07841b747e784061d3e3a7815e80b317c402c47e5886e107a3efc7c910411f761bb80ba8fab044c03247d18b060d5a3e7c5ff0566084a3e6cfcd083d1f2e38485e68f8f17c47fa47c58bfe084a3e1c11301451f062f187bf955e1dba3dec145206910e60a3843881bf051406f47bb85922b123dcc6b31f69182e35a860a859f126c16746818d721a0204ac14501291ede0a28ffe81ab126c06a46cb8d6e1b2a349c6b30d2503de35a80f6832f1adc0cb47b18d7a41623c8c289207116de35e85b68cd31ad433446678d6a199a087c145021d1a7e358869e8ccb1ad433246918d661a42045c1490115021e0a48086819f051c06740d3828e034a34bc6b30d2d1a3e359868e8d2b1acc34a45e38d6e178a3b3c7cb0f211c963e5872480071d9c00147598ece1d62380c7670e011c463df87108dff1efc37f479d8fbe1e723cbc7df0f2d002e3ff800a8f5b1ffc3db47a78ffe1eb23b0c7ff0ec11e5640687ba8f2720343ca4765901a1d923bfc7d50fcd1c3e3ea870e8dcb1fc43724775900e1f423b9c8050fc91dc640287ce8a931f342a4476f8f8e15223aac7c50a911b663e185488da71f042a4431d8ee20c72362c76f0639002e36c800a80071b4c00145e78d8a000a096c143025902260a480888263050c09843ff87fe179a36ec6b90db909e60a482788e9b1adc8394729851e405a049c151012502460a88090811f05440474119829a046209fc14b027d04ee0a5813a8bdb1afc2f646778d7a19da356c6b90d5919d635e86748ce71af433946718d7a19c209cc14b027104f60a5813c8d571ae435546a98d721aa234ec6bb0d3907ee0a881fa85b70b6c8194727863a152481d87728e3f044c082471d8e521cca37cc77f02b50fbe00c8eb687d70c743ba877283b30fbc2a783ea83a7074c19181d88dc300fc37046f790321d3224cc6bb0d721262376cfc517cd1bae35d86b909b617dc34146e98ece1bb236bc7bf0dd518a62348360806730dc0198c128c0b197c31843398d7e0ce4302859b0b2e2b22302c6bf0d7a2bbc2cc8aca8b2b135c1d44033806615b41b9c6bb0d721354341436b8c621e2410fc7d50fe500ce38f8069066e0c9c019858f0b16075c1b984590f62087c1b580330b16163c2c38333064e1bdc137436b8e3e00cc2c787b100d20c9c19b81d70b0e309c1b5841c86e700cc2c783370b0e0ccc1b980130339109e26d8a2c86e71c7c019858f0f620dcc38f80690b1e0c9c19b81d70b0e1c74613403380661634213801b0c51109e01985510abe163424081770ac61624613855f084e00441cd41cf8dd230ca061c06f00e22152019c71f039e1ec40348327066e075c01980c30b0a1be437b8c27083b1af420e43398d7e) (ReplayFast.packedGroup 6 0x1d3231fc553064a18fc3564eb7866a0c940e84c3b8d2e278a61cc6150c26029261bc5f70d11252e30b894a986705440a5884d03d626ca4f0c14b029a26d407189289257052c0a6892a911b052c0a6814f111a038c44b495b92b603844f049b781c213dc4f1489d829605340a7889d01c2224a3fac0a904ee1fd4098492b925626da617c5fb042930b60dc815a9853051c0a18465016503c638680f0984f0a4c30b8676812707cc0494c21807e000a60bc3b7074d304e0218002981317bc1994bd38bee1a2a5bbc3a7080a0ea25aec5f10d321a225a5c4090bd92c9e2c18fa0946b0bcc0b48b7720ed283e20285fd141e17f451a8b270859096e157825b042922f62d78523074d1c4e2c288bc89bb156c2a9871308322f4c26f84dd16962d725e0c587071a15d42de4b4b82a2053402f814d029603fc0e2829b05662d2c6098bc097a705440a68c17073e01845fa8c17073e05340a8806117a51b1e36387a097a700545e98c17079a1c4c25b8fd908ca30225e9cc21182e0e7c5e98c0b17e9308660b839f1816308260bcc17001a015401e8b1e984300f45ad4c1d86fa306e5ad8013163d305e02a8bf4825f05440a58335064a04bc03f4c09807a2d3254fc14b029e2a7c4ec80a911912fd601e8bf4972b00045ca4bbb829a052c195832516892ec623282471f7d2ebe60480368e272ebc0218bbb1762136c3894bbb8086135426b8bba982b05440a6805e982705440a6814f00be06d43a7821701391d3e000874e981705440a680608e9f1d3c1024baf9816010c5d74b5d807a2d72605c14b029a302c3bd8c168e27135c611410f821e04b4183871298130cc419a8bf0980b15842a9858d0b1e1222601c5f504212ffe535820697eb01045a44bf386fa2cba5f4c1c502d12f9e116904a97bf2154054882c89170a1c2be816681830a1425080d301820222243c48b0a9a121a5edc06b05da04c2064c6010192085409ecfc105ee04f423b8bda8193180417d80c9027a2f6e293842e8dc70ee43714bd5838606f415f41c18376070415f4bd387c20e925e7c23902cd2f1e2c485bc9773163480c4bb588ca107a5d9c40b0a460fb25d5c11301fd2e9e1df81c500c52e76181853302792e6e21880a097330df41a34b95886e2d7a5c9c5250cfe1aa23e8c5830fa20e9c1a984ab0a4613e4203831e894b14842524b918466063e0c78166971f14bc3554b8b8a5e1ab23e9c7d30b452e2623a842e970b0df41a44b8189aa28d2252c4a50c0d2c3e1468b0f0cee18e41994b7b876a0e2c18f4b7785122dd2064c2fb019214b409f4b7583e20b5415f45bf831a16242df4b73831a05925b6c14d029e40325afcb5f06952d9e3d4841e96c301040014b5f9fa210825a7c4651fb12d2e0a8814d06560cd40e48bdb077e01825a2c2b701fd2d060a6814f013d2cf610480fe9673180421545078bb2176c16c85070d3907be20481ef0bd91f4e3c587d2966b15a42ef85d9081e17b2598c57b08920d5c1aa842b085a0e4c2908606965b02dc1b087010f192c9e2518b238a520c7a315cf951f2e0d7c315817096430a3450d86770c72190c80a4b198c8a286a58bc4a70ce926ee23e85f9085516de14b85b684e70b8413989ba96231d0c34a45af876e0e9207cc5af01f12b1625a8676953313541d34a83878e0d4a507c4fb0a0210b2366c06500c207cc04846598aaa045c222c4450146027c14890068047008c56244cd80461332155c0230555181e01186cc8acf008c303433b8046196218fc0230acd0afe011833a857b0af418f82be93df12dc1e683a8933f0eac1e683a48d971b2c4f1492b81c624aa4c0c0390da125f67de82048eef00243bb834892bb05ec0b348ab8c0210ba40bc51f05e2205a448c8df01522242445c8d50156222a3f3c93b138e038455a477b89b204023b6c8d3130203944be4721848e080a375c5f50add1b2e55e80e112b90cfe01f833e8d7f00241a346bb886e0d2235ccfa5040501de02080768ac704c43908ffd0061157e26b83a68ab326bc4c880ad112d15461dc83a48933189435040238046304a213c00906950dce0bf816e866f1b2c10243338af215ba196c23d042e08420e7c17b150500ce1d58346804727bc01983331622109c01181ce864f201c1b041cf8abe158c1cb81cf184e0df460141cf8c06157c2ac8551186e0dcc22b84811836073c35c402380460c9c3b6832d186d0c9e19b832703a10cb6196832709311ae621b8ace8933126437582b4884f27bc5f943738bfa0dca19fc11d00f10cce82f802280671afc35d8c2f0af20cfc2eb83bf186e00cc19b832d0f8e0722011cc130666008c35d86b9186e1a0c213877a8f1f068c397815a8efb00fc36846ed88ae0292372c57d0add1af63a186d88c3b22ac055899e88ff00240ad4333804615ac35d86bf0bae176460989ef17e60efc5b3800708fe1b943bd816b17ce06d41d58333064e283c61982690c3a306c2fe8c368c3b2fcc35e86bb0efa10c421b8c2f0c3a08e410b86ec8efb10645f9834b0efa30dc7e185f115311dee00f8bd28ddb1f9c5e3447f8046007c23f86e58bfe30da23fcbd3047a1af435c86ed0f1e11fc32a46cb9f7a108220ec6cb07f71f5c19cd02d0d3d09c6379818b8cc641d2011cc130d7e1aec19b832d13de2c441fd80230afa01540e485dd0756309c5e3818b02fe)))) (q (q (ReplayFast.packedGroup 6 0x245c486863f02190386042814d00622494081814b11c20b8c0a8883f01c214d4085802f0246022437782c5205a1262162c14d0062249436582c70d66052c47082e3029e224c2b0833102821bc413f8743063a1a4414286030ce6256a091c14b029a00c4088c8e102a220fc19a832500d201ac0ea8908821705340a581030d96038427987e7006223840a8883f0aa60c940888943021601ac4848b8b1d6e1aac2fb8fd0821700c40a686cb01c2052c29a8925058e1acc04288e105c6053c4498151107e05040854111829a00c436580e1029614d449282c70d66021447082e3029e224c0a8883f028201b4085c7f5122e18fc4ad82850d8a143c04440e18d9605340188925058e1acc042814b11c20b8c0a788930206158419881410d2a20244098815205a0fac13b828504fa245c4ad890d0c7e00bc28f86a10f92189424d894b0ce502160a68031124a052c47082e3029e224c0a8883f0206050419a85450a7e0ff420183f90fce25644a185cd0b921b2c4808695102a0fac140828511ee256c2d98b4a8063040c018808501c20a8c08540e182a2052c081803101c2215c0a686b70d6625644f185c90b96271c033804d162902160a8814b020600c4070885703d625640a681e30eda17344e385cb136e1b2c162869310260214088410b8296040c01880e1058a22740a0814d021614dc29e84950936128424f89d713a2256c4e0863d12ea00bc1f58c3a8217052c081803101c222740a6810b04ee0a1413e899d12b6263c31f802f021a1b2c4db86870d26204c404902d0246145c4eb86451812286c4ac412382a2052c081803101c2215c0a087c908061a844ac8625181104362b0832b0ab61abc30a8bd30d39042e0818031058a22740a0831d0a8241d2018c14f1162150c4ad84a10d6a0c3c085815110de052c4d88103028200c455c81eb08060434091811f018100c60a589b10206154c0a68565066a0c9401882f1005e17b435586ad0c2716142d6c5f7202900c60a788b10a86256c250830f0062042c0a8886f0282159419a85ad0b2617b22d6c6b50f7219a455e88030b960fac0f18a428a870c3c018810b02a221bc0a781030ac20cc40a08fa70a862c6c33b85931fca2ae43d885b1006e2cfa2a1c1031f4e0c3c018810b02a221bc0a788b1029626c40a0814d16ba1efc01786b10a862ae40f5810d07d614f424d8815156e1a5c3098abc8a872d747f0430f8062042c0a8886f029e22c40a589b1020605040a6831704ee0a1413e890f12b629f431f802f0a3e0c3c30a86170d962adc27b849b0d2e037c409804b009a1f2452187e70806173455c430f829e22c4142895b04ee243c2b08b208063053c45885610c0600c413b8285121e2c844ad403182a221bc0188a4303c6042c0a788b10206050418785430a7a12842d6895b010a3e9c18e430f82a221bc0188a430096078c0a788b1061e14fc165430f82a221bc0a788b10062290c025810b0e8100c6301810b02a221bc0a788b1029626c4081856106620c3c36586b309ee1c1418a81e703d6283455c87b10b9a256c55a84a107fa013401887bd0e2e048438cc66301a51c1618786cb09ee054443787051572173455a83fd009a0b240a8886f061e1b2c3828ab90b9a2ad4085871902211c1627b86b302160544437814f1162052c4d881030ac20cc40a0814d0e0a100c4ad86771f4e164c3a687e10fc62abc13f83eb1fbe09dc506890f0b6e18fc559802f093e147c3b7430f8216054443785cb0baa2ae455a804d09ea0c3c38c8030861f0544437840305931e5c1d6410b82060c3c18882cd02160b241688a4314fa2af42e58ab902a221bc201814f1162158404582cb04fe126c25087e1156e256c2f28593184d3fa634b83fd0d793f960f584031ff530e60a68151107e249408181e303d623fc2e589588f7f154c19286aa8f27100c3df874c8d530ff402686d90f260eb219cc1031fc62d74301814b029a053c354802f1872052c0a688d705e2144c49584e906721a3a7f1cb5d0c06040c0a5814d01ca03ac354802f0a220b944ef88e7058e1a4419cc3391011277e0a7814d187125660a5814d12b203844ef4fe1957630227efc2810116042c1f54c098ac20cc433a8151029e16cc2d88037168d2aee2b283350cd617b2354c553064a1aa431d8c0892b7040c4ad8aba8d97040c0a5814d0d952a1e17286a092b7052c0a6895a921f040c0a5814d150e2644071890e9fbb115c04f4fd388c620327e8c6890d16154c19287fb0b1a1ab23fdc5cf0ff53f3e2c6856e8207052c0a68103176d3f2e2fc8479085d30160f585e28f8307ac20187c084bb08542b7842f04ba30127e2c3bf074d3f061d583a6986f064c0b2418b83161d52393c6ad186e1aaa13cc14d0296053c44484950942237c31e88e4824f1c2c83a410d824e100c0f58727063a043413f854104f20474069412783d6049a382c1eb09420a141688fc1024f049c09087049f830b4427b840303d612841428727023e10e27dac4f70d253e9e0a589b1029a0bc4174802f0c7e2a1a7d1c5411f43127c83a4f9d89ee1a5a4bac56102960a0413e8975131e185c2db4c3b8ac20cc40a58823102a1a8431286730c06184c61d463d8aa60c9431e86ac9da718fc0174a1b829603840a88857058a158419886af0cea286c4db89e30b26180c34b8811155e) (q (ReplayFast.packedGroup 6 0x100c0f5849281c300c408180cf01c6144c042888d09421ad40a0812101c21524385888d050a128483a40e18062040c06780e3029a04344768151106e100448f85b501c104360818031010a223414284a10d6a038c0a68151106e05044468513024204341fe89210b9224ac2e6890103ce042c34a811f0e32203a090c14d09d2139c49585c9124104360f380c1818215245718088821705440a68837028214fc1fe89210b9a1724480892b07d6205434a40cf810a040c018888d050a12840a8814b029a213446b84eb019e04841fe8403135226cc07bc5cd0eda0b340258740819f052c067896b010a00c4081888d02960544426814d11ae13ac14284a10aa60cac2ad8325024e20543f1869312561a7433c80f71366038480a85850d5903de2cb874c819f052c0a8884d020605342b28335019e30cc0f1876d0b9a26a41fe8121021617b2067c0310296053446b84eb02a221340428103111a0a1425086b50282033c017851101ee269c086812107fa100c1fc89a9136626ac2e685c903de1db44958983059a1a541778ae68243040c018814b029a00bc28888d709d6021444684a10d6a15842a9833102820cac2ad8325029e1f24409869312561a745e9868b0bfe17f421c80a704d612142ac410d8296054442681410b2616d408640f78802062a067c0310296053446b84eb02a221340428103111a128435a8141019e03dc2c9810b021b1e4c4d9410b8aa60c942d386ad0b5a1aaa07bc14b02a221342b2833501ee17b44d940f782821f02067c14b020600c444680850a72033c07089b30296054442682850942301409387e281c3159419a85ec819f052c28689af0a72154c1928593019e17944d985a70d5a191c80a40cf8b26223414284a10aa60c943ed90370cce189435640858062040c2b0833102a2052c0a0814d029e021407184eb01ca213444b89b5019e03dc2db86770f62269c2c980e11366127c35b874d0fc23e8c3e482770a223b4c48740f78062040c04280e3029603944da84eb029a180c5ae87bf13be00bc495851105a21a5c404902d01ee0c2c34f40f78c060214081803101ca038c0a589b513be24ac16884eb0d2e20445578809205a05345ae87bf005e14440678151109a158419880f706121a8431286750b2616cc07085e5136503de3018085020600c407280e3029626d44ef892b05a213ac34b8815029a2d743df802f0d62033c0a083eb01ee0bac48740f78d62052c0a08335064a0fac177898302ea0742067c03102060214071814b01ca26d40a7889702a22134275833102820534192896b0502079c07b860316ba1efc4ef802f12561ac41688697168e203c40a866320360fac06a82eb135a243c30b898d0442033c0fe80a70022099a07bc10300620214072814f0296038c4da8561066219cc33b8585202a18e431b85f70ab2032c5cf40e1880610044d985b1134d021601881030ac20cc40a8814d01ee0ce433b808501c2223441b810d0216100c20089270b62247a085c151029a20dc47681e702160222086c151029a20dc0a588d700d201ac03689031246154c2b28335064a075c00f83ec821705440a6883711da079c14083310ac219dc2c986f304fe198c3f085e5124e16c47d0891e81c30cc42b08031067219dc2c980e10c4a040c0a8814b029a053c075810b11a2043447185b1006e2cea088c271011104360a5814f029a040c01880eb11120544418874d0fae1f84816810d04f22a1c017410d8a820a0483a4085820600c407b83310ac20ce433b8593010a16dc0868151029605040a6888d106e235c493891f01d2144c35b81eb08061d3424f87e104fe1d9c3e4808b070e139c27280071f750436198856100620ce433b8593020605440a58141029a053c07680eb1062222447188d90d6e07ac201874d093e1f84557827f0ece022c1c3800700061e04085876f09ce2972085c0310206052c0a685110a1a00bc31e88de81ef052c0a689e101d62392070c0310ac20cc419c8672810b00c42b08331029a021449483390f61021601881030ac20cc40a5814d01d623947f187b08063040c2b0833102a205340188925107e02140f381eb11ee2564070895b0f6216cc55d867481c300c40428103029a24940a8883f03d6256461c86cb03c623fc2e6893b09e60ff42e381e711ee077c48483150636052c470814f11260cc40a083250942038406980a7015202ac090891712a21f240ba8791102609bc07b890d0416193c2b740e18062021461c86cb029a054441f81e311fe040c49281eb12b2173449d84f306222c4438140c1823a0494068408582960534018811101c202140a68031124a052c47082e302a220fc2b083310282022413f810d0182256c339810b0d5e2d744868b1d05820c72060c14d02a200c441f8085011209fc070892502962384171814f112615842a9833102820c9435a828501820c7405380a901560b0c160891712a223fc486826b04de12142e8820b04b904360a68151006220fc04280890dde40b413f892502962384171814f1126040c312810d12b6030405480ab0242245c4a886a10c9a00ba086c0e1029a00c4492814b11c20b8c0a0810b04fa0c7416182c111fe24342e8810d0c6a048a13ec14d00622494081814b0d6e1ac458e8959005e19e42e281238c7615ba085c14f029a00c4449827704fa) (ReplayFast.packedGroup 6 0x8120d2c1a504091f9e1be86868e2b1c5434347e38ae215e47b947df8012001c6a947db8afa15ec6a74727823a1c9a1b5c65f08d20dac08147d18af215c478f47c1800a00f40dc8f988f7f15e42b88dac8f7b15c42bc8e948f7305fc161471d82fe1c741b947b1886e2ed23d2c03b00051e663438fd517691e4e08e80b68f23119421b88070d0d1e162bd8d2c8e8f1c2c40a418383061d1c3f14773886e2e1224cc4991f661bc23b6c0f50e221d5a3b4d00506b91d060e5905c8e6b057c0d38faa8e4f11a405b472189b60ea238cc37d0f1a1e041ae899f02191bce01f86a9023a1bca382c5790ae23d02378c17f0de1144612385108e0724f43a84511816e1bf437d87890f421442019c3a706fa00ca379d00300e91bc612381708d97033405a45498a9202cc05b870b0d951bbe05980b70d9709dc83a46c780061b163c687a90a211afe2328fd70d0d1ae61be8ca48d5f15c467f40e78f423efc37d80e7016d188e1be862302191aa62328360810306d404080628d2f11943638bb48d270ea41d284b707562d7a289c4650aa20ee41e68513074d1a463d28bb487070d241c1868788ca0d7a334c2bf2082158424143c987920c7a333c52309c5193e1d9831f07b20e92326c4571681192e1ef83b280cb017c40280648c8f0a4c33b45dd8bba07ec0314645852212a4803463f821203ca31ec2d30281171600485c48c73097c0bc4637976a0a944be46359f7a107a08bc11700c918563c28204877b0bcc15f43b387660ef2305c3a916ee2c8a2f1c7810691174629381388b970bfc09f45c9829e053404e45c782ba1ae439641c7838e06fc15f45c59f5a3e7c3b9815d0692166e2cd860c8b7f15ac2b486570ca612a429584828b6f097c10845b5801e317a2d9c4f90a020e9a2d8c17f0ab3093c0b8821f843e18122a2c4210a8712dc7e2453f843a2a120d1c1a302dd11c62388441085514f606680a08a7313542164513896e3f62288c361079a23341d4450d8c460d2227ecdc3001e31ba275c4d51532283c1d444e98e6a05ba273c735083d129e37d80b489330874390449580860a945358faa8927116411e865d0cad122e1d58426877b0ef418f443d89c200ba21cc0431b950ff680380db09520dd21f5c3cd00a90eb66e9801318bd0e1e25b8fc0867311946098b66862b0ddc516431182921aa2070c49b01c10c3e35b8792861705243e043098286205a178cc1d16c50bbe2c08a3484e70b0413942e587122dea171c7d10749037e16880de859b051c30542c58be628fa161c00518590a8e144848a84fb0edc45e40958d66025204bc57b012d00c625080308403100c602419b8afe08020ccc19b065e066213cc57716e509c62bb85be84bb180480840cf8afa033a042c2f9010908862568c2683df15f45f441e385322b120ebc4a71631062e2bd8a8282eb0be45c941418c020852093c58306a504963008212824329dc2318806823f163c2b74097876e025a086c37d0d7d042e27683ac820711a41af40f78bf6098410840e589fa1a72071c1f90b4e2d2a067c1c502c903062b483af06a6101c1d240858cfe14943554031850a199a017c55302960534192810301c600bc393814b029a040c071802f0062030407580e5019e143446f80f70a7214d4042814f11120a140a888310d6a05043df86790ff615bc46d85d10eda013c1d687990546042a07bc553064a192c35640cf82060304151814b029a040c0428031018203940a780eb111212840a888310d6a03dc3f1810d0eda0b0c0f180cf0a7e13a427388e711b617242f188e2819f20540a58141029a152434a80cf11cd04360a68151029620c40a0810d0a920ff420188db0b9a238a086c14b029a043207bc085020600c406080e50296053c0a680eb11120a140a888310d6a0504085876d01ee043627484e711ce175446d40f7820605340a58031018203ac0a080850d6a03940a88831029e2224142810b0eda128407b88e70b961f04471410b8586078c1f540f7810a040c01880c101ca052c0a7814d01d6222414284a102a220c435a8141058e1a541f5881303d6078c3e488e30eda0ff42e688da81c702140818031018203940a5814f029a03ac44482850942054441886b50282144417280e311ce13a41638695102620543e483eb07fa100c0f188db11c617343b640e381820b940188511010a040c072814b029e05340758889050a054441886b50282038c27388db0b921754471876d03d60b0c3b440e3820600c406080e501d6033c1728511010a052c0a7814d1112128435a81410fbd033e0a68151029620c41fe840311b6172447140c18062052c0a68103019e2d7406080e30f7e00bc2888151109a13ac042888d09421ad40a086a90062040c06080e3029605340678b5d0f7e00bc2888151109a13ac042888d050a128435a89a901ee052c0a8884d028226cc201818a81c341d421e902f0e0503060a5814d0206033c5ae87bf005e00c446b851302a220dc3018085111a0a1425086b502820384086892701820c440f188fd0b9a172c4908fe9125503060a68141111a054441b814b11ae144c086892705e2042c060410d83d6100c06040e18206033c5ae80310972127461140cf820600c406780e3029a054441b80e1124e100c0f58085111a0a14250810d023a034c3838aaf0bc504360a8814d106e))) (q (q (ReplayFast.packedGroup 6 0x6449084a718421ea43f5803f0ad615a483e8fa5092615e477744a7892a22c21f2c03f20fa3e9437e8431023a13d214ec22301d2248476b804311260f92111c22313a209ee2c59018844724847794185848e2492074c29d044600240748739002209ec2bb818d030909ee13d8caa853b03a400885890b5a088c004800701d231646568285831a033a111c2850e7203a414e897d044618c4687429d850a1ce411180430c621a4421b8d0a850b15c407485890e72406411181e511da3432111c01101d3164c39c80eb01d2088c14285770b2603ac0c2819304f632da142c0091d4a09ee381828506f61e62111c0e90b261ce4075863100860ce415286d1086210dc3ab8ef5040a3be42b982170be2245a075c0eb01cd06160b38217054a0612074c1e501d10616102893d0ead03a62c9873901d203ac0048585030a32642bb9019197106162c9873901d203ac2c281850aee064c80c8167042e18dc21b8ef6830b00242328ea30f620a943d087a30f521bec3868759040e0814076811d001a373a076c0b3019a000410b81ff11ae0272075c00908ca091c49e873b0eae05cc0b882070406077414e827b030a1d1439f85412056088c3d887910f420dec25340e98e7212f42b985ef00860ce415286d108621d5c3f888f681cf119412380eb01ce03b4074880681d7091c232907d20ca03ac46644bd8e7212f44768921196924ee07680e90e021d6410280b30a7b085c29e44bd8e7212f4476c437067112f602184650d2210c483e86fd001a24846f182a5023a12f40598109019a027a39cc739003e23b40048739136224ec4b585730022252c64f496b802225aa476c739003e23b227ac857097a13d4102497d8b1227e2476c97d11d925ae671843712d524ee0088ce491db23b44d887390b1227e47b448ed93621ce47b282a500861b4424a87571d7a08140c689b48e7326c449d857313be001c00487390b0e275c47690451287004c65c48ed8b0e27e4152801904963edc0e5801318e51ce62b988ed12863b6475c890108621ce24efc93b136227444be89210b0e27e477c49d192423b6249dc9b1127610dc4e8896b13af004c68343879f761ea41c349d1927610dc4d889d1000e00244b588ed9d7a33940c988ec93a324ec21b89b112d6248476e493b936224ec4f089d713be278c4e8824b000e004c4928c5493c7004c65449e18012275e4be89d6927726c47b28edb0496278475d893b000e24946ca49e18496119c00488ff1c0a003467149df8026342a4ebc9211de927460098cb4928715cc4a18ebe9363184c4d84493886e0874306841f0926080a41fc7a90f0220fa4e3c011193d20de3d48781106d27060098cf2936f12dc1d449b5842e412a4d8c9b11ec526ce00f8ef29363004c684476d807e0474123876c935f004467349ad8d32177a4d5c249119d26a61be8120934f0df453b899d8f121e347d2898f8daa2a0231ac4630c69202e21b880a931b0c8c15a498385b60e9a47ec24702e606b410344a7a0ea129a381c465049618c41a0893d0d7e1a1c3ab8789159603ae37e80eb016d18ce1be80430e2918c6232824b123e039c07680e905431c0c56540e788ca039c21142858d2e2ed43d087ef0df6119447e824b054218cc31880b50a360a1434f497d8086247a4bac6210c32085c32e8203210a18c24b5c2a511f923b66cb80cf1d791ce612385f10ade3d8475c84670e7118d631a841f0f421ea47ca875911da2a124aec247144523b610b81ff11d918d623186351f5d256e25186568313059c0b48189038125666b481ef1d452546231841e929708e40c68166928708e453d8ce6927b1e2c7e6868706822ed23d2c0070f4919ae2f7866b0c3124ee4908eda925717bc7e749298326033a2acc6990bad07de23385588123102c0fb8090924f15b434c8b5d0d0a2cd419186dc921f06c40d78fb6831f186c0c7890e924b07bc0678923842e05ec7d8492180860a94466491f88ce092c83e90650dfa3e9405b80eb1595239634c88e516b91c2e152870a922f1a64310470b8492205a142c2850e15243e25686749203119c20f82471201038e07185da887b047407a42b9864a156c19582b9087924363568682921314ac3554903848e092c77448ff807e047447f907c90af00fc08e885720f9205640a865089cf257c23384e68e1741d4385882292031e843d48f950eb205c40e78a848e7315b411c873891ff1bf405b48fd88ce18d456540578d4204c402b882291ef19ac30f48ed92ba05c2472c68311c30be435648d985262c5a3b5c2470ed522f637288bc91af042407748d1800e3552323c6470cad23361238bfe917b15e476543c987860f22458c5791bc522762bc85711c350f962bc8eda87bb0f941ee831e912f136c7e24893886e002410e886e8edb1db4103488d83960dca444c4db074d13d610b81090836029406680b2862313d4188486f8b8a1b02327c73b02e1192e32584d1098e193a42bc70f01e91f36233824b0f9a1812325c3a90c960e9a426d029084120fe1c3834a906f109c1c3c38708411d061528740902f072c7db48158cae0bf45c7428d851a19da409c57b0afa3aca3cbc6d31fde0f523b7c7970edd1c162bd8704900f1c0c1034805816e03ac10346f78afa15e42b88ec8839b1bdc0e648038af215c473447fb8af215c477647f5834e) (ReplayFast.packedGroup 6 0xcf41e5832b066a0d0c0e4814b029a0c941788399073e00bc08088b087330ea426e8a8d163d0bc6426839906860eac436801917ea0bc400385bb829a053c04f84311f750e66426833d06560cd42e985cd0686235c0e488cd0ac20cc42b285bb0b0e16141cc89fa8b77158419886e50b7619cc2fc889291af0cd419581c9179e23360b085c8868721341d583428e53072c0b74343866a0cac0e48343029a40921a1c335065607245b688cd02a205340a785c9013e1ca42188343006d2336006878116ca2e1c0038b6091632db415a43458d860d12449c561029a156c0a785c9013e08e422b486d97e62cda426c3bf181d20de25b829b005d208e15a802e90331134228831e81b3036405048078bf60842402c2970ffb07c40ce44af86fa117a065c4af01951e568268b7502d118f612f863d067118e62c686388d3b22ac3aa84a30a5212222dbc4ad085512a625484af0855151e2fd85b68a7715dc61b45038946140c18f42d985b21a72154c2a90f8912fe36c8795097d0fee1ad838486330d6c1eb430d8a8e0c64186853b07f617923fcc5690bad1fc62c181648c9f260432747ef84121d5404d8104822f305418f83b3022d0ef614383bc8fdb1a645ae86850a4a13e426f47c78fde3e547cb8463049221b453b47bb94b2010c535425784ae08941084119813a028428281188f47161c2b7479189f2149418f443d807e10f23c3c7ed08ca3af23aac60108591bae2d986ea81ef26ec23e826101ee026406547498bf6097c2c6865a8e8b03fc17d821485df180410841298252208a117c5f5045e084417782128e7f17cc215857f0949040e10187511f2e040a39cc18d20951c0e2f886210c3212c4149867488170184205807b0d991bce2b683a7085a10bc28086eb8946182a363c4f90946148418f44a5894a0d52335c7fd0c3d104e20985d68ccb2ddc82d83a8894b0d5c252842c8ae715cc375463783262f9a2f7c5ef030a03a40038c530bde03a40038637048e00346c98d2108ca1b1436a88ce8c6f0614318c01318a517be2f784650d8a1b543ac88fc8bdf03a40048eb901d200242cec013194d150e21b883e8a7b08e483b44f580fa041a074c247121e03a2187c149061d0c2e35b830a86131ac418440df8d66037a253c5730cd50ce62fc85b6859b0fdc0cb42a18536041a11fc5e71f2a233a111c1cb00821daa0e6c0b50a7a080a075c0cd173503a646681ad0ed500ce1118465006603ac074837d0fce1e643c886bf0f061e1c3c4878d086a10cc38184bb0ee2400437e8fa50f4a304c4028001047e0b34008801718cd03a6075803301d2004467540eb81da00cc1118465039a001c075837d0fce1e4435f893d0f121d5c37e8805048e358c771829d847207ba0e6c033044603a407386331dbd03b6019822308ca03b41be87e70f321e4435f87830f0e1e243c6843508661c0c25d877120021bf47d287a5100a08fc0e68c130002002416680171ba90736111846501da0df435f87e70f121bf47d28805048e1e343cc843100663a74004893b0e2903b607480eb067203ac019822301d2005c705803f094e1a42075c22301d600cc0748ede8067088c23281cd01da0df43f387990f221afc3c187870f121e3421a84330e0612dc25d8f9f0ee2400437e8fa50f4a00cc4028001047e005c14e82cd1f8a0a82166cc2908ca047427a80b30dde0f3c16686630b3a1adc3aa42a1987a2064691429d839a088c07687e70f1a11941be86bf096e1e0c7cf8033002e1e2437e8fa5100a08fc00480010f4a1e1c80087710f321c0c219879107520f3400884f518bd03b60e68011039a0a8400b8543044611940748c6b023a0a940768bb50f621c0c680829d1a05150e0e680e905420ce6004801119490a8611182459826078623286c4839b088c23282a102a60ce41be87e70f321afc3c887830f0e1e243c6843508661c0c25b8f9f0ee21c343a486fd1f4a1e94402823f048e09140198001054a081410b87bb12b241dc077858102f604740b485a10b4606d433281b30ff207840e644f588ca047437980790166077c16682cb0806167219cc2a10446119407480dd01d60a9419c8cb1001a377c08e80ed0f62108c77684b714fe260c81240ed8f421e8c3d486fb0e1a1d6405b80ed04090ce6074822301d6010c150846501ba0ce48328431086e12dc77683a714fe08e416d80a28543088c02182a106fa1f9c35f87150f121e3425b800700123e9436a88fd1f8a352a150c0430446119407480eb1d3e002436342238542007c11182a1002632ca111c223030a13d2111c2a10446001c0098019188a1d0461e44f58542088c00484f519321d0400c8c5e89eb004c15043e582d2248c0b242a185420f94249c01119b90a86111800700120f944e38017000200446328c4b023a0a94673849319ca119c12582a0892716343e3849319c50f961f28ed8892710dc2a1884c87cb088c003800909261d041f24493892600340c28c4a8927003464f43e59a36374c0c28dda8447088c1f2801f0925047e2f88579023d124e4908ee085ab0b5415a43e584463d521c3c6990d05088e111801f092600fc15283e5070d124e2498e02866717c4199438780060e1a25ec003106d129e15283e48927005c111429d8b0224aa111c2231242010c48f8ef084470a7449082230afa3a8214ec223053a)) (q (ReplayFast.packedGroup 6 0x1e247e1809f08622ed2027c1510296053442a804711bd01360a8814f175d012e106804f0b0e0cc42c783350b1602c418a856d064a26c4137821102960534831804d00960bc42b285690bda08c4283404f809a013c02582f10ac2154c2b2811700e60c54025800714d501ce03980a5062a0cc419a8b6d17e102962b2856100e60e5c4d88553009e02c44768483009a052c0a68315020213748318a0b00960eac4f18151029e00dc43680a904120294218834480e701340a5814d0162040426e804b075605440a783111676057c0588315041a15b419883250b1226c42c2826f04220c440a5814d0202137425b90630ad2013402582f102f6169c28380030f5204bc0398420825f02c4026804f02960534080839f041a04bc2c4831109ba23b45e68b830687072c4e3420d8ab6013c0a5814d01620c544769063141615840a7820d0ade15e47ee4315809e252c058431192760c52058c0b106210c56026804b05e200240038b530a762c7a188c9e3009e01341df804b05e20c44004800716a6288c58f857d00222d5c14f8b548623012c02683ab0b750b3e1be8a2c82bf0c5401b40b1808624ec03ac03d16a1014e1d58fba809f01342ad856512760f2a025cc0f00a6012c05884b7005e0cac192804f16b2286c4a582b480a7010c0298ba88097303c02583cd136e02c2025c0b1096e052c0a6804b020202c425b88f68097000c3c680b1096e00bc4f1832b064a014c025801917d61c6c354845917de22ac15a4053923e02c2025cb79177a0b3c36490010d823eb45ac89e30656053c5d48053023a01d4025815f042e0462167c04f17d902c602680b1109a2d62058c0b117de01344f189b1066205440a5814d0aca156c1928045079623b45d482cf14362f5c595800d00222de45e48267023a091c46a804710950b3e0588bef0ab615940268045079623b41678beb0032275c14d8bfb09aa00ba167cbfb01622fbc2ad8565009a01141e588ed175200ec26a8b8108b2068650683a8816302c402281a108320cac19a8893039106860d0800d1655068605889e30342001450d8bbd17ae2cac008857d17920a7e12383e4834302c40228419053e2ea44eb82a517ae06845a0429f8296053414f80fe816302c4607429f853610642b0814d0ab6053c2e4809f042e10c422b833704622f5a058cb59009f0efc026c04f11a630d40588889009a0cac19a8325008a0a7c25b802f1162072214fc9e3009e30d4058888917520a7c5bc811d13620cc40a58325059e2f5c1888b2b00222f241338247106a2652188c04f053e30d4058888917520a944eb42cf809e0a7c5bc8c35016222245d4803f009a06d450d89d705362db43e28a5d17790a7e02780b1186a0a7c4f1404d809e30d405888891752278c026811d16f20a7e00c812f074e2a645f583cd096e2d3c5f7404d809e05440a68067009a2d62029c9e320fa1c3c02940b197da013e607804f000e05440a68a35186a1c7402780070012302c4498b52809f278c1958335181e013c02280b1053e047402681c9112630d45b6871c853f30d46078889176d02c60278c35181e22244f1833106560cd419280b116de00641d3803d15322eb425b8a43158106862b0832b0ab6053c22b8231023102c661a8c0f153202c45c1800d166502c646689e30162119460040b1981e0e9c25b804f00764192039c14d029e10c411880a4809f30d46078c0b11122d444f1833106560cd41928043009e2d2400c812f15322d6c1e687631585013e44489b1074e12dc0278a230685013e5a8804313c6179c37d86e70d823eb408e8b1513620cc41958335064a12dc26a834301e2215c56185ff05360a7c3e28215042e08f40ae8f9911fe02c414081a108b61184167807306223eea026c04f0099014e08e80ef106e03c2027c1510296053402788db00962142027c15102960534029804f106126b62bc89ac94d700245114a5d842e3e62521c46520c928fe195832512ff0aec50548d398162d62423c46720c901360a8814b029a25fc469804d108d286e0028a1a946b00240308a22923f052c0a6891e94472db45a94a1b96da2ef2078c11d01e21b22506c3cd0e35282e0178553029605342ad80ff09c120d60a8814d00a2012441a49fb88420d742188a0a93c726c45cb494b829605344a5810086970d2c610878091db135c47649e1854a06ca456c8ad01562a824efc5f70cad275e4d88ba916f2215c5c6415982fe05624e8cb5b000a2efa39ec73d02e5271e367816e91ef23dc01749b593fa289403889789363003c59d49838b0a40524b5c00902b90d360a6814f069a027a4acc57b0bbd252e26b84db114d24ee4268c0a924b0fa4607471d86560c9426a802f0e3a0ad2384c7090ea1248e0a6814f0892027a324c3b70c911936198832b0b9219342c1823a9243406415c491f896e0402487c38d204d19362b0855b0c99229e5dd82b98aa60ae244cc5f70dc902a60a5814f0152229c44c80af116d02a60548a890156264a054c0ad015226fa47ec46508d2307a457c18d0b1205e2454c8ad1152189c45748f786560c9445848ed8296053408048d79f2a2592466c019170d1c760a5814d06560c943bd8b448ddb072c38e45d3884a027a1ccc23b0b9108362b0814d0ab6053c2fa820d0c021bb21a1cb57169a2d44152885685e30eac426855b0aca) (ReplayFast.packedGroup 6 0x49c1aa85cd0b7a17042c284ad0c2e0a4c3394049837a07e43f840478afe24aa017c58d1fe5002e0058c0e805b161c7fb400b805a002c26d8c34805b305c025400b8096002c2a9832b0ab60c9415d8073005d002e025814d02a2303c1f48049005a15844d88553008e122400589e31702013460f8c0708ca28342d7804a809b00b42b089b10aa6011c2448c0f1702278c025814d02a20fa4024800b00a223f40264051805a15844d88553008e12246078b81009605340a883e90092278c5fe846717fa012c0059065096e305a026c71b079a16ba024c04300e9011e026832b064a208c02585530ab60124009802d136215842a98331066a014426a848500b215b42c78587033a011a02cc0510aa626c42b0802d09aa121402580590ad619ec03f838d06a60e7c1ba407f8096159419a85ed1f8d016602884d5009a012c02c864d0add014602580a5009b2db42a989b10ac200b4028848500260cc419a8a3f0bfe007c0ca804786620c944d8826f009601fc5e08047009a1584198867501062a8450285971849020e2b083310cea0c942a986ad0296020c4d289a10c4e30c2041c561066219d44f1814f015622b445488a10b2e30aa023c9e30296053c023861d153d01fe2b283350bda013e2c39014809b278c5e8824f1861011e4f1814b029e2a7c05780ad113d00b60258923176e3064021804b009e17ec0418c0f0e26002c2b081510296159419a8325005a12dc02381d1009a006403f839f001a41f41cd8fc313ca0d42026c04f0106303c023804b0bf61c4c4d880a92012162c010804f16da002c4f1804d06ee1c5460040a9809605340a883e90096160c00586d10e5e2f445b28c250f722f12023c04b0bf61c4c4d885610aa60cc42c6825f00b219dc05489de805b012c02785fb0106303c389800b0ac20cc419a8325005e02c480480590b0619dc01680130032067c0ea863920fa3f0c5a08047086229d44ef402d809617ec3898561066219dc058802f13620cac19a83250cd200b432b40b18b16002c4f18c0108ca0682054c01f0905020e195832500a225fa027c083009d029649182b881070cc40258583065615fc1cc407392461382027c04b1246013c00589e300e62edc60c8bd101ce2f8a039cc010b162482028c9230095013e025858d12462482024c92309bd011e4d88331064a099c016c2090b91002e025814d02a22494005804b13c626c42b085530662052c0a6832b005a011c0028b251246004c5388bc313a2120c0068455009e11942e48b710106047411d80a5167a2e82023c02d0096278c4d885610aa60cc40a8814b06560cd4192814f163e248c0098a7100220e5456189d1090600342188b55006e11945a4817b0d2e2ed406184e8805b012c198832b066a0c944918b6d005a2d5c56180490336011c02580bb086215d44f1856106622dac339890104e22d52024c3250662012c491832b066a00b456189e3071a2d6c1bb814d029e01ca016c02d16da012c491804916662ca44f189b10ac2154c198832504d612145a1846704960292024c04b16da248c023c585015100b60258151029e0e540c98036801700b4024800b0096278c4d885610aa60cc40a8814b029a0c940a7892316da01441358485008d01465b6804b1246160c4f189b10ac2154c198815102960534192814f00a224842c6858b04ce045a028c0b100a1045e241804781060294055888b008e209a058c14f029a027c218809d042e2db4025892313c626c41988325047a099c0088b331652080c3ab8fcd176a007c5974051829e053404e809f04420142052c151029a245402388688107278c0a8814b029a053c0578891008e2f7a028c14f029a027c218809d042e2db4025892313620cc40a5832b066a0c9408080ff096e0a6c04286550cd2004c59983371651002e60d804b005a160c0a9833d13c626c42b08553066205341958335064a0d64511892316ae2b0c2418465101a2c7c008800b16aa099c38b8247122a020c1f285d5154501260168049009602ec21889e3014a014459b892316da11545998b29167e1f345a1804f165e162c054c0a9114d013e4f189b10ac2154c1ac84650906013a028c04b1246004c4d885610aa6120c027814f02a2004c01b801116da01442e440a580962c7c4918013064a0cc419583351586278c4d885610aa6120c5ad8465014902a6025858320310126025802d0b06054c4f1833106560cd419280a90092288c4918ac308ca119c5ad8b6b0b164064453404980960d34024405182c2012c2c189e300a211945e6829f17b90146025858313c62f2c14f8bd8809305440a5814d00a220c402488da80a305440a58051008e2142054c0b10152013a058c02d014a02a602589b106620cac19a832512460da433440a582a6278c4d8833102960c9458f8a2300222d5c1338b55048e266a016c04b13c626c42b08553066205440a5832b066a0c940a780a5000a2d8c58f892300260134561848313a20ddc23286870f061e243b886fd005a215405b889b04ee02a40bf801116a902a62d085a3080607ac25082ca805b012c0528005163e004c4e8832506620cac19a892315862d8c4f1804d06ee1a1c3c686d508ca15842a989b1090605440168011001a2d545a4817f06e601ac42f40a58096278c0a6814f164a248c0098bc313a201341bb80738d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x141422b4065828e050c23285e70df602ca018c231180500060048001019a002400081031936019410b833d0662007c64f8ca3003631d408280ed08ca092c6438cab022624f43ab87e9040a0a6c38f80ff096e046c35f8423064a0df41bd83410f421bec05986ef0a822004018860d03ca32a2082c009066203b42328c870406044c3a882b90df61b2a081c01b0002002463a8065046232a4081800100120cc400f8c9f086e1a5c1e6805519410196004800100ca04148238cac820b00040048105194601942a38cab19420cc400f8c9f003631d423486c50e02005c62f823d04aa1c9c8078113190d0416000813480cb00040048c9b00ca321c00d810518e904d600480cc820b03b4081cca3019b32840d08cac80cb00240008c9b0662007c64f81130f8602740668065003631d480783990516040c6558469049602d437e87890c520f342ca8ca08207006c2c685f9020a109432b40658012000419887c30226027406684311936007c64f8ca3003631d4807839908ca2ed4190832905161e8437d80b50166092c08d8cab01fe16fc5dc82b68003138400f8103000208d465e400182ee007c08184e1095204d466f801b000210dc20c860300661f346458ce50226019480781e3202501960818177003e1384254813519be000421b87cd19ca00cc6458113046605442be8165030e005c03241518b1a06ec0b0815104c60a740bc4135803e15dc39c8279202608b40dd8151197a0bec0c4410389c20a140bb84a9000210dc5da87a11f2e1f9c3d4875909c215f40e280cf03de061c10b822d0206330c0198205191e0a6c08980ff026a01920f1d00f013a09640f185be8953006c63f42ff8b1a2262081d013020505de0bb8cf7003631ec0d08c8482ef05dc17f801718ce11d60d08c7285ff005c634417782ee33da16cc42b0996116a082c5f9085e11d4082417782ee07bc270417789c20b642fe80cf02ee1b9216cc0010c06029c270865905b201a425482ff0afa033c0c385dd078617b42ec44a9838a138217fc28509c10bee1198113053a22bc17982fb01fd0a7619d82ff01fd08d611681ee8003000414e84e0831300cc6454001800233e4270801f0036338c6408189050a34020c4c37d0d7e12dc7e28cee8207062411a807481df31a462d8c6100663172000c01b002e00042748c6e800313840f784e10036085c1198239045a331c00f8ce3050a3404000809b002e07140328187019d0006640837d0002027c80384a90bf2342c12581028003000408481131926047415280ef0e1a1d4c10244e98b0208e422585f30c3e0e6405044e1800e314a26ec37d14ed133620885da8583093c17141fb83f6176a153c575025509ce16081ff04e61d9415341d585a60752144c523080a020a0e0c38d0b0e15d423c85f906ea243c0e0842e839b1bf47d281cc825f0bcc0b48167051204ba263c4ad12b512be1e3866088df10c43ee436f8bf210b421584c108de020a105c5310b2902fe2fa857f0c3e066c0508211053202fc1b740f780aa0efc07b42098412082c534426384b2098c0a844a586a60d54202829e893f322c1be8c8e820b005c089849f084a0406080813f02091286089871f003204fc080449f82261f0c0088302890b116456e834889071c8444483cd07561d7a230c78b0eba0d744cf834684d715ac26b826b085d116e22080828817112c57a43038c8a027a135c56b09ae09ac21640f78226102a064c8ab04d61d52028c051019203da09dc30302750da628b8368865703143f9425384ea05b412941df8802077a068c14709e203420c1c3ff0b32060a02bc51f00e2015a166c2cd00e20bb419543f987ee2afa1ebc3f7059a3fc41eb42fd855e1a2c17e821487d30ba428e8130863709dc24f80d285e3110c1ab856b14990a0e3a6828305e10c5e5868317063604421f3c29700e90f761688f9c8793051427b86bd1f690ef6337808283bf01ac0ef80888767050c1fc806d073714742e14399853212d4803413f85ee04fa09dc53302750dbe01580da86d318b435043198a2a0c621a6c6b706dd043e28c80af021d0bc620182f0833b17e45c441998cee06640ce81f114fd0d1674b8e2b049e39f219dc2d305ea01d219bc5af0af6305c0528648866b02941d34221888e0882198c00718850cae1f38130864b327c35c8c9c863f0a7c1aa431588e6020a188c4c7074d0bc60f580888557112415542e589b241a43f787ce8383148c27c843f0382020c052898880a303dc23e805101fa22aa171c1731fd602da165c42b0cce10ba15fc5fd20290a3e194828f02310ae604e809f042e10c484042ab855610aa117c2d300e9002e005822e8557002c252429f80162062138c00b0a0509ae00586ea84cf002c332423b8016182a110c00b0e7d083600586f283f3002c3c841d580160ef20e8c00b0f2906260058188838f002c1e441c180160f720dec00b0c95068600584ea832b002c1d9415f8016071a0a8c00b0381053e0058bd4829b002c507414b80162cc2097c00b16e9045e00582e48187002c17140238016008a05dc00b099902c600582aa815b002c30340a98016159a052c00b0675024e005905a8107002c18f407580160afa016c00b00fe01d4016407f875e0e9203ac6c7075101ce1db908a80b3001c257405184c230ba026c05b0125012e3f8904d0aee) (q (ReplayFast.packedGroup 6 0x1a1412c854d0aaa09e42bc8619052602c401483bf00d710ac26f402984f205d416b802880571a642bc85d704f205d416b85f10c3219b4091806b0056015e0e38028805709e42f885790d32186414981751256175c336812300d6184416b80750d4a1a1415882db04b213ec14482f70676075416f86250c06142c290812d03da09d40ee81eb00ae029c1cc82390392016c01581290d42207c2878aaf026227141ff89e6826302bc5278a8b03be21aa094cab1015e27b202bc48f00ae05142788129026227b453c8b1300e21adc1fb839a82631ac4350881d10421eb439287c908d60f3c1fb813113cd04a65488af714be1a84094825283d7123c1898809205a0c1c05c87b50d4207ac15c8143015e04c4248846b04a60f3c53042b98d6623a44f482b9139907ae3598a93123a0ae455541dd85ae0a4c03a82df0c06077405381eb0626202481683070d422bb44ee8a6f00e204c20f5ca6d13b62c2c15b8aea83bb0b5c301839904720724022805b0056021c4408a6d15b22c14551818383d6060a043c31301be20444a08907107a237c499850f00e20774200808684eb0b5c149807505be180c18c8309139e2bec57c8a951292050c35983dd03d209d41688ae686330c6413a83690d42253c5338b0115fe0b441298761028a0d321b4c81b103a1d0c3b08253120a3ed45324319953a266452482b7151d0c2616b829300ea0b7c30182390392011402d83091226037c54d4309815e09d442988dd13aa274c0f587b683db0c245148a0312e202bc0f6430985d21a8440d88210e861c941898a37141225e44da8a25015e0fa2174ca391482289c51e88fb091e1acc15cc3f7079107b6518897113ea0adc50e412d84f217c42bc86990c3205d416b82930bae19b4091806b00ea1a9413c85f10af21a6430c82930d0a05d416b807505620b6c04f412387620eec04184d10d460962035c175064617c42bc86990c3219b42eb827900d60f141e080830d461a1412c84d309d101ae2f885790d32186403581230d0903f6247849080d717c42bc856f01fa01ac0ba81ed037e17c42bc86990c3219b431285d70c0618ec2c586430c8209641cb84e1099203ec14480dd07960fc40968afb15b22c2c2758497061104b604a8941122a254c48389570a3a0ba420e40fd80d605d40df85f10af21a6430c866d0bae0ccc31d858b0c8209641cb84e1099203f407d8289079627644e488df13ba26fc4ed89cf07e21adc28d810f892e0f22035c5f10af21a6430c85d708b2138409181750be215e434c861915ea03740f981f103da076c33686250bae180c12c84b10992134c07d8083051202b41f8806b0c8615ba035c507091e043c035812d05720bac1b4881b103e1d0c3ce8313138a262c4e5885900de0c62035c48f028614640578491151628245488a4f155221ac1ad806b0b320fe2087c48f021e0ae40a1851909222a4452782b715610ae615c88d4821f043c09682eb06d2145c247881b103a1d0c3d6846b062627141ad89ca862713bc347412d93da0254474410f891e050c28c82e9092204b402b830709e2043c18986d28a0f141c28c851f015e0ba409687230e4a1d8441083691462094c533451f9226025454d450791ba02544ea44918d6613bc24844e182ea06fc19185f10af21a6430c82d516723fcc270863b04b1140e19184e8882715542ae83ca881b07d42f64397872e103420944e984620b52270c4fb09be153c1e544918db21d0c34743258292124419244b58a9613ec47242e7815e0b32128c27502da0b9c12843018602008a0c1c27502da060a1dec6990be207d405880750d121a1435386a509920ef42ae85e90ce90ef61de85ec89631a642f8868504b213ec29380fd09bd121627d852101050e5e2588396881f08c413c422f84b22d74353822e80af251c4b388e71216246c17580568573265c4c989a3046f14541fa86b3079105d613c8231046e0ae413c8231046e26b42bc86990bb2103c2f8861909c213ec041866f096a19b42b781750d0a13a424244eb89e213bc4aa44e981f6027a0bac175124d13862bc86990be2186412c8b5d05f2048c35642b9935a15e434c85d9081e17c430c82790526153427082590d4e0ae42f5807489c326b42bc86990bb2103c2f8861909a61494342856f0b4a12164c685ec88873274669817f195d0c0e2c5847906e90b3e00382ce84570c0c2154227844e08ac03a440789aa0e821cac57b076e16bc13e838c86df0f7c1ec8083095a0dba1c6c35706a6101c14f40678136019a012c0cf004a2e9a025c193072a012a02fc11300bd0e1e2c3838d0aea16e4256890e822f0f7c1ec829f094a045c1ab41638d32058a197ca9909aa0eac1d483cd0ebd0ca63ce8706864b100436c42fb92262524316894e85731a8c33a832f0bd90ade1768056811f003404742ab83ba2b92154c5150a2e289a14cc4b5053219d214ec9f105d60b9c4ff428b82fe33fa142c3af010509e62f88579122d098e584822d025e411a12cc5f1070d01fe1ec807e84ab08e453f853d100a187a114c37d0f95075e2b8856b0ad2075c2db8b0e83c7195c32982f9121106ee11482a8831310bc216818788e6110c04141778b0608b4097821082cb135424e41618ad605461be848510c904fe1ed83a4826b180415541058bfa0aaa081c52d027d03b62b5842a819b) (ReplayFast.packedGroup 6 0xa42538f7880b7025406e806a808b17c42bc86990c3209e414981750bae00a433784a700ba024c011804d006e15bc2c4802b0b52034403886030106142c02d808f0a4a134409480fd14e20f2c022815f037e0b7c057827503d6021a057c0df0d6602ba07ec1750d3215e42eb808f025200a4253805d0be21864337808309a2149402d850b04f20a4c0498023009a00dc359856f0b1200ac2d480d100e2180c0cd83cb008a037c68380af85f60c4c277808710221d0c0988aaf07fe0c94420408f8d3215e42eb85f10c3200a433784a700ba09e41498175010615bc2d48259045e1a9c0df81230d3215e42eb85f10c3200a433784a700ba024c13c817505ae1c8411882b480b71a042938258809b10440f9804d00b6023a01bc2790be215e434c8619052605d40118029094e15bc2c4802b0b52175c337805d01260344038812d006e020c28580fc806f1a642bc85d70be21864014866f094e0174049827902ea0344038856f0b520a4c2c4802b004604b43d1859307e2153c1d888e5006e19fc0878b0514e62aa44f38b13015e18b415b410f83d204442f287e10ece043c037c06f050504b65668a9114be21ec0c18af081fb00a42f885790d3218642b785a90bae19bc253805d01260344038859301fa2b6c4418b0515fa29cc24b83f503ce01bc1fd83d3011103f62f8869904f215e430c82930052129c2b78589005616a43d185d70cde017404980d100e2164c07e811190f22204435886706b605b476c40fd83d2034c3f087670fae3fbc1fb80fd021f29945368a5b091e0fea07ec3f700de0f5206ac6890a4a1a12069c3f70bc903462bc85f1015716ac2b74093880a0a24049825880e317c42bc86990c3200a433784a70b26175c13c817505ae0a4c30180710ade1e8c2c485a900560174069868504b2008c09484850a420fc42088489014e02ac05e82f700ea076c06a80fd145e290450b8a0911f22294358849704ee289428d80d081fb0c4c1ee88f281ab203c4088663155e179450a88a30636281a069c5930d020c0429586db0106122457a83f10822029c16d80ab815614d406987d90e861a3c512851d12f1034e069851d10ba1d3451040d392ee065c4b440ab815623c4508885d1442287451284f7092e0c3a055c0d3015628ec4fe82cd12f1034e4b889f5059a28aa055c0ab062612444048497060e25b44f98bdb10b501c601485f10af21a6430c80710b5215ba038c5f10af21a6430c80290cde129c2eb817504f20a4c02e807107621c8404184d1045e140c5ae40718be21a6413c85790c320a4c01484a7178e00ac2c985d702ea180c01b80d307e210440388301015603f450f8973142628a451b851d01a903f607e85150a3225ba07ec10f01fa289451d8a1713fa26d41ad83d6821f280c4b889f5143a0b9c51540ab82860524422407181a60fc403880290af200dc2f8869904f2186414984a7178e00ac2c985d702ea180c342802302520a7408882a903da02ac359812d0c5a23ac500810f140504b61748a308223287c51c8a13145228dc519830d0a36035624b849081a700a42bc8037033601c434c85d7094e01742f882790c320a4c5e3802b0cde164c0ba86030106142c29284d30d0a0b6c011829d03da0f2c022815f055e034c50f897313ee28cc787812d0599034e05580df11f618b447540ab948218b45044071805215e434c85d7094e01742f882790c320a4c0ba825916ba239417c854f02be048a02ec5f1096900de01486990af2175c2f88681085612c2015c20914d20bcc134402385ea008a014c6990af2175c13c81750be218641498603005619d414c88d90e06157424680290602071c207819b00ba0efc5c0872105b602ac01b902103b900de16d817b006e01c4088814701a604ec0ea80d50a2a0fd424881df110503564a280d515e1077e0a385150922258453984f100de0c5a0eac953160a035606a87471f6904ee43e894d15fa2be457484010d6604ea069c2810b320ffc67a8c8f1986334c3f080330a82034a088c17b006e07542008111111e231446388c3117e1adc09dc5150791044620081490222232c46481df1181044620081e702921adc2cc83ff1a0633d46478cd30fc210d413f87670f9202241c284bb07a23f6a038c2db00e2075445a88bb116e22e44598149040102ae0f9808f009901c60a382db046e01c409d8015173901c60388ad110e62b3c5638ad314a626f435b84f7015501c6278807110ee2b5456d8ac914ae270c35980ab85da02ac1d940718d6e04444318871109e0fdc176807110ea051c28a80ab0b8504460f48281130a100c0884237907224d44978933126e24c4100c40303bf145407e41dd84a6077c42d8a171426285450884f703b9077e11b81df08021acc1ee83c910222abc1008a330a2a288211bc85f10ba08dc430425391e223bc41988f311ea23e428a83f5029212420efca2f146e289451d84f103bb145418541d5905a20944158829046e20ba0e3c5790d3200ac38182790be2186414c82930cea175c0e38689073e01760ba819b0826017404f41c7805217c42bc86990c3209e4149802b0cea15344704131922218b449c412d849625d2094c0fb05b500a634c85f10d0a09642bc861904f20a4c01586750aba155438188d90bae05d40148323037e13a426d812383360f2a014c6990be2))) (q (q (ReplayFast.packedGroup 6 0x15e0e6805703ae08742b881750af604346af817f02ba1cac397872d1f2a3e947d5816f03561b42086c05701ab15ec0088c4880af015c2bc857102ea073406a81a31ad2004462a410b8f021e341be835d06be0434037851507e6042c276848f0edd068e1238d37003a36541be81df02fe1cbc39d81a302b5035602b81cd0ae205d42bc80d51ad207746ca837d1f721cec0efc4611b3d077602b85790026315206ac0570ae205d42bc801f1b2a36d46cf84831a92010c1528bfe80af03542b88175039a015c0bf81df1ac204260098c4480af015c218810880af073406a821d0b8e15ac0ee84190856015c0efc01f0022312a0eec0d503ba04262b88175039a03540848381043a05743968fa51f561dfc397875d084e183c16384f30d2a0b2440841dd886e0772084c21d0b8e057439587750e5e1d7435d8777086204240ee801f002e346c368803f1b1a09ac6a041dd9b1e04460098c4e821308f42b580570856359412485a30cba079a02bc057048e092c6b08d6508f235aa02bc0571b1e0074698405780ae00744dd8d610492365a02bc1fd1a5634bc124847900ad03560e6821d0ae205d41be81dd0d7601bc21880d503be08f4084837d043a15ac0bf8d650856116408887ca83bf08742b588870b8e1d440bf8f9703be359206ac1cd0ae205d41be81dd00de10c435d80d4821305743958f970eea168c32e865f0212079e2b585690cae10ac6d341df8856042622c886481ab15ac00d8011002e30fc62780f1187a10b408484b701aa31041358c4c83bb073410e87810e621d6439a41cd8ae205d42b4856b0dca15e43ed8d5b188607741be80111a96077c0e687791f2e21941ae8459079a354c1d283a907560ec41dd84b7172a0b646aa41cd86fa15ac35d83491aaa10c40b0842b001e1e2422c8d29048e07320efc56b00061f2c3c086bb06922b7c6aa41dd8ad215ac3728c43002635420d3c1a71f310006008800083af15e42bd8d88815f08c405741d5a0d236ba0e8cd330393003c62841c7834236ba0d8c4630d89069639b833e8333047405bc465016d05d60cc8d9b0af636140ba81450eb21d5c00485431b4609ac6a280430da106660cc857b1b0a05d40048731028a12546a28d9b04d6150c0a44199828a05d410e82050af636140d38aac832f00243988759000606945564183843a010483e8f991f4a1fd20bac56b0ad215c43728d56829315c46d141478ae235da0a2c7e3027704ec020889d001a051209dc14502ea1fec09d87bf028e1bdc0dc8705001215ac0e589810f821cec3a58217119e06cc11e8148827705d43fd81450dee1c14004856b001a227400781cb10061b443b5872f0e761f440b9823d0422085c55681b50ad6085414d86f70e0a002409d87bd077e1f5209dc1cb027505d60088144829308440ff87d0828f003444e41458af215c468041438ad615a445e413d8af218842ef8431091504ee37089ef10ad04c60208342825b16cc255812987c6020a091c043007a3502088c1b103521d3a087c2a50879036e36783728133160c04c823301b60d5207ecdf903963b52078c22b0145037e260808281b3084c097880681ab00fc07840d38fda008a05fc44f0cd502f614b81988173029c3c340b18af2075a057c455017d025611980d881270ab43a2408f8b060742044c5fd0a71021e004833080e315ec7e3406f80120d22036c5f111c901ae2ff82fd121901766098d4480b7105c26640579a72091c6be404d85c209ca022c00901d100de73182491c7900a60e58eea804717c434c85790c3205d401181f5005215bc2d28b4a805305d4011857904f20b5c2f886990c320a4c0fa8075077a15bc2d285ed0aae153c2ae86750d4a190412c82d7047210ac0e4805509bd008e2f8869904f215e430c8029094e175c337802301aa1a2434286dd064605d416b8056805714ac47040238be200a434c84a7006e008c12c852b11c9008e01b85f10af21a6430c8279052605d416b85d7005219bc253805d0126008c026856f0b1200ac2d487a301a201c42c98603090a148433f812907e21204244841915ea029c02d8045025a01bc278806d017a021c21d87b30f5e2b8c557806b11060aac53940878936125c45d406f95a62bf454d887f03062992036c1450c0613c403681e901a61f843d5843b092e296c037887880db279c56d888314e62c4c176806d092e1ac41cd4045814e13dc7da8809101e204418380b90f4e2abc043806b008a10ec29b849710ee295c5ed89c2808b2ba44e98a97008a21f2043c0a7017a0bdc03a81db0bca0b540fe808714c6094454b40878876126c24b88b880b7029c301805b017a0bdc09e807500d2076c043894512c2258c49a8841129a225428d849709de0c5a043c5e50fae1f843ec902d04fe1d0c0448313010e04b2044c0891075021e4b3891b05d6146c34f405b8c06016c043812d10862584037890a810f1a3c1898535129a24fc48282cd11b9016e4048811060e2abc02d806b83d2179202dc9451232238c420804580da0fa201bc5f10af21a6430c8279052605d42eb8029094e0174026856f0b1200ac2c98603006e01141f8854f0762239433f8129010e016c17d831310222abc03580b103b617944b189190c5a254a02dc6990af2175c2f88029094e01740ba804d008a0ec42a788e5006e180c02d40878d32) (ReplayFast.packedGroup 6 0x1de26a80c880d7291c5c0847309aa3f2c044806b04e2173c1ec8406805300a40d08f5b003238542b8901920123e0c3858f16805300a41468019034238540bf81cb04620dcc6d2873b0e661b5c7d683bf00aa0cdc1e68f3700ee020423f4291849e23fa146c1a11eb500a67ae816b00323e0470c84d5003a399c5c0811d1f9611647c4802905810a2674b858b1d150a160048c888507118c83242818022335213cc5ff202901360ff8ba51746013213bc24b0ffd09d61e3908a84e7088423c85f91f9610ac21f84e30a4a06220f1c5fb03c608520b0c4790bf23f2c1658161085509a614d826882c3138c009816084d7085c30a4269842e40f2130cbc106ca0e1c5254253801a3242128c455004508de2188022806b08e40cd8035209d04be2c1899d0b0618d42378a76824b15f411682ef025e04920f8c39303e108c60dc80050dd908be218907e83ab09241238e5c80db0964297806c83131944146865a825310242d740a98afe111c16280a9069d03962bd8071182e03942ed410987b604a2072c2dd01c903b622480ed06a20e3c0ea844908e611ec1a8835707120d8c1b3856b0312042404140ed889203b41ab40df83aa037a0b0c54f02c108ae00f8f2883eb130417841d5887e0e2c1a840df80fe07d406f83df03a907e60fc84290856133c2b581f31606020a104c4050a02116a0fcc4fb03f108062c585f906de20520fcc501085107a62f989ea830f11b423981e903ea11cc23681e907b20d8c0c3835083eb01fc06f83a0821313fc08441f387120d52051c63f014507c61c8808283db093c05841eb8b0e27e20f4c3b50509079e0a483a483bf161c15f41dd8bfa130c52641d7876e15ec1c6805483ab0bc404141cd89ca12fa0e4c583020902ee2fe8083017611dc21741c789ae08320d7c38f033506ae3948cae8213028c084809e8353001c62c41a3842a0b4c1084175801223420b0c54d0a420e741ba40df8996037a0aec01319a105261dd83b10105051e6248005193904463858cc0821b010421c410985220ff2065c4a3019503fe0f883e681ab1a1c4428bb4816304740e582e280af1a345524001800201bc06a857900ae075c6bd8579003e35a40bf8009016208f407f8170816315e400f8d6902fe00242b58211042e25ac7cd872b1f2a06bc1b9405780de02c4009805681ff051c37c40b180de035408680010222004c0a4810902fe15e42c9856b0ad2313c23c8b3901621cac7ca8fb9047a08442638646816315ac4b5821705de084c05880fe8293004c21b801f02c2108425b814902ba109c1d583a7189905763bc87811f2a1cc40ae41618f421e7c7ca8fad188a05762b5817f1f720cb44b5410d80020434623801300dd04460098c46821b01bc009857918aa01bc00e810d18ae01bc61f846702c20522086c10d022201ba084c01f021104360378013021a1164037801d0af2057462b8c5502c303542d88c3e82bb01bc0a4c01f188904360378013189a15ac2178b3909f2132c086808307b20522086c4411671042e21b846720fd03562b88daa80df01740088c5280bb035402e810d0af615e46b4810b1aca35846af837d00de35ac0ae836b1a5505760078c4480df00046ae85790ad6095c2c9815d0862110433b806e82bb06ac6b6406f800235742bd8d5f06fa00242b5856900de14343bc8f9710ca116459c842f0ca211040fc83cd0292358a085cd611abe10dc622800906fa0e0c0078d2a81ab043402e800101aa35c47dc873b0af635fc004817f0ad61ccc7d6896b042e084c6cc82b3034503fe2b58569085e021432840d5821a01747dc873b0f161d7406a80ff0012058207fc0d5021a01747dc873b0dfe00040eb857b1ade042c07f8d8b08d21e140078c4881ff3ee42bd873b0e221b5c3c58c4908b215ac2b48b390882180c2c982570cee10bc32881f901fe0d741e6857b1b0205261d883a481ff15ec22c856b0ad22ce422086030b26095c33b865704c234b421786510a4a0d6c006832b1a320524092809b01fe34fc82a833e829312dc14d867f087a34fc1358f3282173124085800f0f09042e0068d191b0209ac3c98d3e81ab0174086810b02923ee439d8fcd0f1615ec06a836108460f3425b83a91b01035602e810d0216052423280d4829315ec6c141478e7606a4368410b9f721ccc3b88fad0e761d7436a817f0af20df44b5806f0b42168c35b860916d2042a086c5711b3615c42bd8d851b2204340e38145029210dc00484bc821b15c42bd8d85001205140868149086e1a4c1e6832702ba3142086c57104d6010c6a2405d821a01742b88daf0342366a02ec5710af636140048d91047a00040a381450292072469987b10f52075402e415d88ca003c699410d847a00040868d5d1ac215e42bd8d691abe35b42b58211042e41a469d804302ba35940ba8431035702246b1417586fa17143c1835f1ac611645c0415d801210dc437410d800204342bc823d001205fc2b581ab042235ec6b8837d02ea1cac3bc815d0ee601bc6ba86090fa605820d5c00902fe085c4b5872b0e5e05d46b88d9920d2068e09186d082eb1dd47cb856b0ad20df443285a308b2197431586571b6104362bd8d8681ab1e1400780578af63122000c5710af605d402b800101aa002462481d71abe12640078d2c81ab15a42b586e51ab1000602b800101a9)) (q (ReplayFast.packedGroup 6 0x240218c130da21b243ab870d001a311c15280e7040a081c41f86c50436090c21a845d083603cc2b180f4827b35f40f28d7a818300ec02e8029018204f40068146827b0304021813d0556361209ecc130362362c2c28278818300240218c13055606c42a1800d18a2315c0f28c5480770174014813d02b6003406081b900760014368872f0e961d5c0d240c1837200ec00286d101821cbc3a5875702da33020d2cf0302db0b0c152816c82b704f401d800500ba00a40b586d10e5e00340d2815b08860b0a0adc0050076000c0d88005197612540ad41a5801a001401d800303621b44397854302b61ee415b415b8b26341c0a2812a827b017409e800d034233da09ec05d005204f4006800500761b44397815b007606920adc7b91e7d04f600680050076000c0d885ff1306341a037c465023a144202ec06f00ba04f2088c4d515c10176088806f00ba0cdc0218d870396001411881b913023c043a589e0822301bc088813d8086348400286d10e5e1ee470c4111866e010c02e815b1b0d02be4a8888514ed01be0378d2100ba04440378005027a15d409580ae827b34646f280050f7612546fe81e51bf501be03785750256044409e812d188e1c2c62b413d8396010c0378111000a06e44c0874b03660a940968cc480df044402e802906b201bc02e8043022206e400281cb13021d2c0d982a51e0501be6b7870b1b1601bc0954111822204f403b8e14827b0444021813d02b60684627415b8bfe020600281cb0da21cec3a588cf047a020209ec1110086017409e8005025a06846c141118bfe044402182a918da1b4439d874b0396233c11e808118a50446021805d005204440ad80051a41056e2ff89830086044471080030361044609e8005022104f62ff86d10e761d2c0e588cf047a0204088c12d1b0d02060dc87c1041e06ca02ec1bd0052020402e8009022231a41978c6a82230444004828a822333d41188c4e8103010c0de80090052056c0408111018231a2088c6130086002409e811119f50a66018823d119e31b2148c43712a10a362348290837b0024014804300ba06f4060829d1f010a2e02180c0837b184c02e8043001200a40ad81bd051603065c0808908b210c4060428b9bd21eec70b41bd80860024014813d02b601740e5804300121b4439d88cf037a003c01b41bd8ed6257c78c415b80ba010c004802902b6385400480290086056c02e800900861b4439d88cf047a411c10b87c11b49056e26a8755086222ac22c80c18e3603047dd413d9702022422c84310e360d2c060c3cd0756101a02ec043001200a436880030e5e1d2c3ab878100ba0204060815b0bee06f40bf87b90ee604f469141bd9bd6347c15282c3037205b6103816d0365056e021800900061e34368872f02b61ee426e8d2482b737ac3dd8e1c8183020402e804300121b443a5873b0e5205fc0e580c1037236aa040c05d0102056c2d68009015d056e0048585015f38843dd8dec8103017402180810052002400187a9202a17dc00482b9092a10dc4a88f228103161401480430012000c04080090a8606c47c740818ada15a400480230d3210c41a583ab135a1fe40da85a50f363e6202ec043015e05fc02e8e1900ba010c057817f0012000c368873b119e08f401885431b5a0a643e0405d8052010c004800304f201742c2878d0a8602041d283a706220f342688aef01063e3c2f486990ff102062c2814909a202041d48f8f079a2bba02ec2790b0a010c004800306b215742a683ed0a860ea41d284b707563eec218802305063e3a014c05d02b606f4014800900260a3466a402980ba0064014805d002631b41458130805301740ad80290b0e006405282b513f20b0215acc1313f20b12146c3b9071611341a8415b80ba056c0028630805b15d448781170059056e0ad805d0032010c146802900ba0ad400c815b13f20b1c160892d0592387c24a8dec85930ae424a8cc4858f27e46098019058b150c15c8e1e8277072c1b9813a85833d1c24a82791e050ae64fc8593027640648048f8f0e163c8215ac05d00320ad215bc0430da21cbc14582c31b550ad60ad805d0b0e010c14682a9800a314a146c6d10e5e0a340bf87b902623482146c28b026238620d2c28b015d056e009805c827b002402186d100063e6c3978781042e056c0da8699027903060d982a51e3902be00482a880bb0a34004805d001a02ba02ec28d00120174057c39519990176060828d00120174057800f066e01546f88f271c8a0f340e581a506e502be0528df1199a003c72282790e823bea02ec28d000a0024060816b1a3635fc625812d1b2202bc02e90191b2d09a60dc898103963e643a58269036502961dc8551074e15d40528352855b2d842a140c181820a340028d92815f05fc0e5870b06e635c439980af0ee219246ca8377154d0a6610b8299119d0a3601482ad051a0cdc794412d876e1982060c0c1025a0ab60068ce0825b04b4794828d00510aae0bf82a98da23e6c39d821702e20a6611e9046851b380c5b08543107e08dc7af40c180123ca4060812d8ad21b8c1dc83350aa103062b486e31f921544060812c805300a40d0828d05320aa400c829c8553161c7c0429d9b4a08c470a4299877e0dc41d2429782fe04c20dfc699135a1fe40df8b4a81932e04239846d029102061d4858500d9) (ReplayFast.packedGroup 6 0x349c620802d035e351424c8d48825b043469382231a2504366e680db807a06e44c081cb0e761d2c0b981b303fe3e6201cc03b007202961db8888807300ec01880391b9a029400280131881029602081cb01b6043469e80a51a8900e6096803b006235046e48e7f1c52001401c85e71f2a08c44b28e89051224b2096c031018b0074745403b82d6031401d812d02ea03f40ab81ab1a3236ec01e876a8357088c72541759afe37c47228005044504b60968889075600ec062800901d237040208b611f76150c21880231cdd04b60188e8300760314018800901d238aa01dc0c500761c8426d812d00ae3c0a096c0090e42136c02b83cd1af206e40918dec80af17fc15980570a5e1a2a091c03d1302072c03c874b02360a840d94057a0d20acc3f98106807703140188e830062002401d81231a7a344c020805682473734004810d807a015c740403b9b9239fc0918e290bce235c01d40c5801e007467040798082072c36f406f89b641a415980c5020d015e0e586d10e760dcc0148e92807735046e4812304d23a32018c419004201bc018803b00f2003463a8033193900ee20c806f00ae00ec2a681d680f3106400a806e80af0e5402b841900de00c4010801500f234a40198d4e80f30084003800d1939015e0868057182604b202bc10d083200c401080430f76304c3c080571d6a3b1c1be8079173104361ca802108320432037c33700dd04b63d4878d018101be0ba8031004206ac037812c8357374401985b51b6d04b60968e30834b37440038d148173015c6ac8eb501723b1a02bcecd0bee079402b81958a863b2a0bac03102ea00846ec80210e1615ec09f41758042043675a8021006200cc2ce810d193d055e0098146827f3ae413d8ecc821b003c71740b986fa01e416740579d6a1c4c7664031806200840068ca6806300846ec803100420e5475a403180ae04340188021025a00840e5803f01720474763837d07d61da205cc0211c61015e0108dd9021a015c01080b9025b003c65340b9804215c41ac812b1c623b3405c81ec821b00842ce8eb8806300c401083371d6900c6018810d025a05d40108dd71d860df401f8af3133e28b2096c13f006300c40108eb5025a329a018c10d004200c402bc0211d8900c60188d4d0f4a1ea42b8812b1d5e118c4a887e50862008c75640319bb2055c02181bb0bfe000c36887eb0e761d2c0e588cf047a0854018904705360abc10b8225036601d40da8ecb0ae217ac02b85d8821b04340ca80211d6a025c6534195821a00841ca8eb0821b0084762810d027f00847558043027e055e0038d58827f1b4439d813f1bb21b047cf86d10fd21cec467823d208e085c0988ec71d9610dc2cd86ba827f00c411e88cf1bb104360108eb900523aaa052c587125900a62ff804e80430684014802100c501e64cf8af280c7003467b403b80760e941d484d1032900ee1f18109032a0c42014c03b00c600840b581a1005202941ca8f351bea29140bf87290e761b5c03c40a583420e54723800f19a100a601081a1014a018c014800900061c647c040a581ba0432031c0210076029403181a11e6d018e01081a1001204fc70a861300c504fe0d080a399ee003c73040638efa1cec4b28f82804300a401080a300c60e5400a80a3037a0a94021801501460692073c3bf00aa06fc19940a381ce091c23286c50daa1d640b881570405018e1ca803b004200a403181ab001e04fc01082a5008600a40b58c130da21b2436287570e1a081410b80a3088604c46fc41ab835606f60048e4a83570a9402181a598261b4436486c50eae1c3410282171c96028e051883e80c7018c0d5800918c61c2c0d241ab854a010c60986d10d921ea436287570e1a081410b8545014710c420d80a280c7003c03180091b761c2c0de40638b2612543dd8803025639c2010c03b0052018c28980290042018c006813f048906963098cd8827f002466a40638076008400a8029034a0ee42a88311027e0f341f18109053e003403d905106a2018c1bb84b3036a0d740508783042e3eb40ac8c7c834b008400a800d035600a40108015008607840d2800d055631f20f0c015001a31da0d2c00d034a06ae0048c78834b304c0d88613190500861ca802081e737140078c70804300ec0148021048a00240f08df90dd2072c03cc3eb067d008603c802902d603cc0048237004206940d886d50356003c724888d1b7506ae22181ab18c500860dd85ff007600a41ac816b04ae083c01080f500ea02341df815f00c503d62ff825a81e7010c03c802901ea03cc6f282ab1bed03d602185e71f2a304c2a1871901ea38fc0078cc281eb3864467823d00623e1a03cc03b005203d4122821b048a00240f086130dd2010c6fe811d03960fac03c421b801205ac0d8824f0daa03f40b940f581ea002410d42379c6e003c65d421b9c96083e0078cd481eb03d460981b1037b184c0d2ce4d02db003c66c40f58086179c7ca8c130362150c07a816d0256079409d8dee82db390c0078cc881eb010c2f38f9501ea04ac0f2813b09f903d607a8e7502b7003c68540f58532003c73840f382d61df439d81cb02620dcc221800f1c9103062bd83b7182e16bc25b83cd13f501a611b883e80bb305c2d784b7079a3f6a01dc39500ba00ec03481a1001a313a034c03b0182361c02e80690052)))) (q (q (ReplayFast.packedGroup 6 0xae341802b0d11029623184651c990086000802100d30034676402788ce31ea010c06900be00040108e8f004e00146ce40278226009c676406980be00240008f2c80c70f3c1e884970399017e031806900be000405280ae818b092410f89aa815f01040e580ae814b01040e5876b0da21cec4d582a7014902e600e8e568127010436789aa80d3000402f80931be601140348dbc816303a46de409380be000404981cb00821b4439d89ab06e63cc43098f2a815f1dac4e3817f01610236089808c8127010436887570e961cec39781cb0e5205cc049815503fe06ca049c7f51559023626c8ad70ef61c7c063810280bf00040108e8f015e017c04680051ae632fc089802783160f1c0138060811b002477e405f8002008474787cf20d208f410b80af000a002405c817f02e21ccc7d68159036a017c0008d9d078e1f5202fc7cf20d20a1c2ff8ccf1b0206ec089805f0126023403a40b98002008474780af000a002405c82b320d2366c50c8bab09a60caa05ccced1e5a12bc6ce40b19cb2003c67540af800238340008f0f000200847479069047a010411f408b802632fa010c02100c501a60078c66804300840008cec8053396c3788f70804300a40348009004217f4000814b1e5901a6010800100d2003c72d828d057e16147bc40298002004c7aa402180c600840008f6c8043000401082a50052010e0078cec8053205c1238e5a804300040108029015e33b4000835903b205ac0e981cb000a03746ce80431e1e30346088f790bfe06ec12b80f500ea076c046800f1cb604dc08e80b1048209344c38849079e022c13f831d036e057c4bd40438002119402140af800233b4000846303da010e0078e5a80530084000800500123d546ce8f2d19da0e3c0c5402180023db40108029000202bc705804302fe1b443c789c6815f02bc3098e10815f118c5bf8b7d00860a0c38d87cb20fe12ec25c83f5092e1e5a034c2971ee100a60008021005201a2052ce5d0103003c67840698efa1d5c3a5803f01ba072c09880691e1e12547bb40698be2034c14d81b302aa08147874029807e0aac7b880290bfe1df439d8c21007e15c4467823d208e085410b82af1f3206d4034812b0ae21ea43c680811e5a12bc0578d0681031ea47bb82911ef101a60b185eb044d00a62ff803f01023672010c0290042000470440298002008401482971ed500a67a8802903d63c3424a8f6e80430084031c0011c1900860008021007e1b4439d81cb06e63dc2010c03f0da21d5c7aa8029004215c409581eb005200fc368875700c6296424a8f7c80c73bf47888f130216013600e8e3a8077003c72840218af607ac0958f0f1ef214fc7bb4001834200840008ec48063001c11440218062136c3908889029a008400080628043068400080210076225c748403b8002013401d87211112136c0a680a500d234740028c69001e03a46df40698002013401d84db0e4222240a68069076e360a034c001009a00ec03480a589b61c84444814d00ae0edc77f403b8002008401d4069800a036a01dc1a1007501360008031009a222426d8721029a3854390888909b6053400480db1b49013644484db00ae1c840a68f168077350c01d8dca8063008400081a11d2100060008897006239ec000804d07720e9c26881d6809b00c41298031009a0024741404d80623a0c0188001009a37340b5804116c21b4438c85430e76233c09d8c91001e01a40738e9480d304ac1a240398072323a026c04d1d06373402081cb16c2179c41f85431f2a10c44d58373004601a474a404d9d023a0c6e685ff0082072c5b085e70a863e541b9813b0ade3a4c2c38e8a8003000405280b9009a1c8426d806f079a00547558a5508ca091c3628b2d0eb2046c150820681730e54000804d00ae031468a8d4d1a9e01042f7810d0171031600080a5009a1c841e68057007a02e400381a5028e3aa40e5800f01e638b205cc0a5009a1c841e6871b08c602940018001017102960528001009a1c841f08eb8814b0314052804c818b00040628d58821b34a40078086818b000402680571d560eb40868981018a1cec30189ab028604fa086c0071d62004c64e40c596c2065475a404d800200c473d4001872a0004026872111120f34062800d0246361c00a810c8247314c1d5803d00121d7c38d84631a0e33fc357812a821b001401e871b08ca392a062c001009a003439083e119c101be26d8721056613d2026c0010062094a01cc1e5192500060378889076e01bc44483ab0e420f3402b804d007203140868001008234642f78c3d001e3442000c001024634643118d1e82471c6c23286d10e76072c1b981d0821b05ac00481471a3241540078d2d01e7091c23286f480031c6c2318465000204ac69c800f18ad031668b8d6f0082002431180030e3635dc2a18463027901be0188d47009b01bc390804d007200f41e680050da21c6c397846308ca036c3dc8e19000a036c30980f280df0134018806e80d3184c74280691d3501be002810c80af136c0628720809b013401c8721079a136c00281b9007a1c6c232806f00ae048c6dc406f8372001439083cd09b601bc091800f18c103160378056809b00c46e6803b800a00f4368874b0e7606e40e58131119e06cc0be823d05361f04811804c807300c401d8039014a3a2c062812d000a) (q (ReplayFast.packedGroup 6 0xa04038805d002233dc0028ced0952144c629405d80ba0cdc7b6405d802200ac02e857b005d0176676807100ba388402085e71f2e41f47e180c080bb0174038c07101b7007c7aa4071866e08aa037c0710252036a036c4690e122b2a030c7810f1a054201fcb61036100ae0768011005500ce23284631cb900ae0158009006600fc66780f700dd00fe0158033066e018409e402b998a00ac01f803318ce01b4639402b807e0384019802b081633ca070c147007e00cc0708cfd19d201b62bc84db0e422ee403640e181c233cc0708b610af224ac0d88d0e81c30104368875716c21ea42f885790d32008c2188421096e2d7412c829b040a085c30d84ad19da16cc13340b38036396a054c7190289027e00d8dc0808f0414705403f808e319c02086d10eae00fc67780478066011c23a8041013e087426b81c70da23e6c3ff875702f608f47d5817900360a6c083820b0b95027e0d08d0c808f0cdc019804718e631bc10e809f18d208740a5409f8f82225c68c4047830634340c1803311120eac19b8147112e01045b08cf918aa335c0d882cf026e342a019c033198900e636186ba806700cc023803918ce0cdc04f404780660a1419b8e8e807300cc0a380390272011c09e844904e9011e09e81390af60f1c0238bb919e5011e6748fd319e100e601c8009008e02a466d404792fa0944073806e80730a94004833700de335c7e28fab096e1d5c388810f003631e2019c03318ba00cc63380330072011c0b28c72808f00e40198147008e02cc00d80ee816702a46ff404792fa011c609878d18d231ac26e8579177231c2023cdf9008e385402e8e20807300cc24a8c6e806733b40a38033007202cc1ac8b610f02038474c897d01ca0eac54c40e182ca088474340b38072010483e8fa5192600fe10e81a71f5500e60198147092a30840a180390442335201cc33719ad00ce0198c8d00660cdc0a38b61191206c438c82ad00723252019c337028e33dc00d8495054a1df43ab8205043200fc0198c7e807f31e401f907d0dfa0474521869108ca12e407080b2829b370470a80331bf1050e6828719028633fa09dcf4303623cd2089c431086e04ea030c18b078e044c03084150d99052e0cb8542828f007c0088ce0828716240f4413f86fa39b209ec005189904ee0118f0881933cbc79580c91e6104e60048cce8193118c302408d8046113c229808d09a2032206dc0db081a01c209bc145177104d62be814f0bb5039624f8346810f021c2d7827d01ca04a41f6412d8022027a082c589057d040e26b842d085e128c24485290b2903b665380ad9d82004405640df8b0a15c47f940cd8b1209e2064c109075102a61db875a810f0edc04380a8818f02b47604099867a0262056c0c71d4102a605485ae8133204c082408d8212079a041c58b113101ae05080cd0139013e32781cf0ffd01163ac898e806f240c01b8e3280530064022801f009e040c014404f80d6013c711406b80d6013c076406b80d601162c584790bf201140278fcb08561304265820106062c1c05683a480d7013c7c9804f014e01ac0418013192d020e08e804f003e020c0098cca8107029c136806b057a092c02282a5132204e42e883df075101ae02284d70abe01ac2ca842907be0822035c0450abe135c23684730202142411d404f808a013c52384d5170203241b683a0809f15f401440459c1a011400e804f1cbd011601480450b0604d4022804f01063dfc0278f15008a013c014858300260074125801f01323b92027c045039200a2022c9c1008a0234027404d800e3132022cf7b008a00a4026801d1e5a0b947478e5b007e259439d86d1000e08d46ce404d80d6013403580450e163a3c56b847b1cb501ae7968f0f008a029c020870b03961dac747800715ae13646ce84730941013e01485fd0dc900a6014806b1d8200a4035804f00423dea035c3b701bd013e0148045030e2e044d94045803e3b82014c06b1c4600a4022804f018f0004767404f808a00a400f81a11d4d00a60148601009e031c004806b025a0a5c7c5412d803e01ac4a140ed803a39ca063cf4b00d701140148b8100d60db40648406808b0114760408d8b163de2022c01f1ef60084770402980520114792405f80263312022c0291d9e007c014805f1bf2011400e8dc0808b01146f0405f9de63d2c004801d044639ca015c4d7093900a601485fd09aa02245c08fcb08e600ac13883d901920e82014c029011a007c02f8ec0811b1f7c6c080051d6500a600e81a1018e007c076808d0051017e02f8ee081db377402f8dd48053031c0d08e8f003e00fc368873b03be3b8478780291d81031e0d0801f0026031c0108ca0818f3a740048ed08107162c0e080ed0b1611e411081c10bf200747e5842b099e10fc041818907120c0c3558815064219da04fcc5f0012318a04cc3e508922c9c06382db1f52026404f41238352336a08accd9000e315a086c1670ffa05a2081c601045a097400e821105e60a8c13740f58466412a076c27302c1031e009844901da031c58181f3062a07e2063c555018d03961db80e481b317ec06c40f3852a0a3a06ec58704c100d601a853c81b70edc4ac4087876a07d2037c087028d015e03780568043054c01040d38b020952063c1150889020e04184c50852141408040af845e008a029c43100a5) (ReplayFast.packedGroup 6 0x10a027c00f18a6013c682408f9eee013c6ce408b802a01c2044c00f19fd0216737804f1a6901fe03f85ef1ccd01fe72c8d9b00fb001c0744077879a1a4a03ad01900aa0efc071407180aa2e9c5d98fc480a317dc2be802d004e05ac0288a7f0a7a08e434c8023038605ec83d844f0cba03fc05e86a504b21a1414d800f1e5a023426880fd029205bc7db85590e66091c2f087710b3e3922028c02d004e3cfc79b8051042e01c4725824708ca3ec410181810ea23e5c37d8f950d0e1aa405b80b5119e0dfc1fa851d20ea0ca41ea4071804e083a028c0270afa3cdc016816b02ce01440bd8e4b048e05c439d86ff1f9a119405a80eb176901460f7857d02ce01c408680f3052a01ac2ae854d002a014479640718afa05a40e181ef1722035c0a7809d0142046409982650a0a032c22b40698afa17c429e82390d32008c83d844f031e02f2027c37d086e001c2f18003807a001c001402d805a17c429e82390d32034483d403b800e013a016c02d00763d6c0348f550bde26e2034c0271e5100ee0168577007601a4038801500e739840c280e9000e3692038c0710bde00540298e7080e33ddc01a8f7880d3009c79b80271e5a01860138015014a1b1436a8759008a2574726404b801e33da01dc577025500b62bb8027005a04ac0258e031e523d8401d8092809715dc0958027009637e470a8e210c6a10dc70f404b8aee04ac02580611f0626ac385873b0f163a4439083cd0c52028a030c1cb0aee17bc03082490c6a118c04983410e7901862bb812b1ce2003c683404b804e3cdc0258053808a06c2025c0271e9101260078114805b009c016403b800e33844948d92805b3d542bb812b005a3cb401780931ef100b67048e111c1e00b431a4035886e18d2017c00719da24a46ce402d9c1210dc6f9402780c2008401381110131009e0308021004e00ac000802f07dd009e1ca802700c2014c045802700c2014c0178f04804f00ec00c803b00c2160c013811700fe01cc1db829f09a20e82013c04900760184009802d02d600d46758c6719de33a4062801d004d012601d801300d233c2016c03b005a00ec0b58061006a01a406e8a510b9a00742c181d507c900ee01d800d005e0e5466e403b80e2012c034806102d600ec2c881d30092402a01dc07100d2012c0b58061006a00bc7ac8f511eae38047a980c508ce00ea038c02f066e3372025c395009600bc66e4069872a00bc03080831ea900be030802101da01841ca80531e1e018401080ed00c201c401780690b06136c444872116ee0ed41e683e300fa0424252829f020e0ddc04a829b056209ac047402f805e018401080ec805f0e547b68e8f054a01d42c18071025e00540ea8e5d040e1d443ab8f97005d01d61ca80610b0617dc7478f6d054a33b45c8800f1cb6091c2328bb107ca203425b814f0baa1a94341407180ea0e5403b40358be201c401a4075866e383419b8ced1eda003c6068c111cb600fe12388cf007e1cea028c3ed0e4100d622a803501a5012602884d10b062e4402983b700de0e8434d867d0cf214c4007826d060a04d4024807480a3160c028407780c200840158f0f00a717fc0294071833603e429e40659caa139c7b440639c8211947834061872a3dea02ec00f1cbd014e116817704250146028812706ae11440f84051876a0ebc0f8831e806f07f401b4017832203d2002c0170009011e3d28060807f11943c586ff1f9a1aa43438199083e018c211402f9f9a0352015c0c7000b03b40158005007e097c0a0801100a218040428047005e1094029403f807e00ac002804705ca384c30080290036040a023c03f00ca384c015800500ca3a3c038805d007e04b43008c131be601840234071800a00fc0148e0080cb00fc71181a10009017601f8e0d0056001403b806480a703ec078403f80a600fc0594053800a00fc0d08070807f00ac00280a7007e0ce412f8011010a19140a0809b0056001401f808704be050419c80110b1a18f40d081e305760a4c19182f50c72037c0cf403f810e0104053805d00560014014809f0012014c01f845908d22e047c9403f8012010401f8e990c0223fc11e82ef0282068c10b829b05763e6c42b82f502f612dc1068178807f0104053802909aa00fc044409f8056001403b80651e95026e01780fb0ba5021e0088cec810b097c0a088ab010a1d22032c029010d0176002805d005226ba02ec1a10052124a017c02f0ea9014e26b8755007f1a7402983a2805f0ce40ce809b02010016002803f1ed90016002803f1c19001604f8005007e00ac032801b0152397c02e802e8153006c72d805d1771019601f8f79013e00140048065003600fc0088c7a80cb0104231806516c2015c3fb86b10d6a18ba02bc46314861d8c2f3871500ae12ec25c83cf0df60dec08e8548813f036c01fc03f002233da02ec00916c21e343d487e70f62051202bc46520fe211c3e5871b086a10cc1bc83d1097d00fe002802b028e015c711803f00ba00ba01fc03f00e3006c739403f80122d843d4878d0fce1ec401f8f891f1e16242b94057828e001402b858d00224064636805d80122d8415680a880af00ac0a380050012017404f8057019a37343198e1880bb00ac038800916c206c402e4071808200242328b610f1a1ea43f387b1028a40242c480af1f0d017600d8e70800b))) (q (q (ReplayFast.packedGroup 5 0x5c01786e50b2200cc57a8ad70862116423e8f0f1cb63dc40c280591b3900ce00b802f000600a40b585fd0dca16440ee8f0f1ee23a3c01b8d9d03de07140c28e5b08e202ec4dd83c300b6019a017c0271e59005e00181dd0bfa009c00b80331e5a3c3c0958f79005e03a43dd8e5b1d1e11c405d8af515ae19cc2f4843108b2117c1bb85c1032633b201bc007008d00ce2fe844b0a7a08e4055861e800700d401980031e2d00ce01a80330006017a019c033006b15f41314033800600cc0068cc4806700cc0018037006a3c1c2be807102d600e42f8853d04721a6401180bf20f610c405e8f1d1af2003c0318058807337b40208f1d1e4235e41be8007007100de2be8033000600d4038812b006e044c6f38f0b0396139c71c800f197900de2be812b198a003c6f68f2317ca2f846bc8e410082001c02b403580063c3a019c003004e15f41318f02805b08b406c4003805a000c0198019002615f40e2818501720efc0fd8ba68067000c009802d000600d401980e9003a398201ac02702b900ce0038c4e805b000c019802d006a17bc0098c7e806b000c013801319a900ce0018013005a009c0198013199e0134041801919e2024c0584033830a31ea016c01d0005005601e803a8007000c7ad8003004e0054794802d0bde394a016ce51030a03a40038d8c802b000c0078ce0800715f4016816b000601a401980351f020df400a803707ca071401f8e6108d201b40d6873c807f369c03e8e62802b15f401a8f8106fa00fc00a80710086003c6278c69000e26ac230873a8087003c67d403f801e33a201ac1fd004e05ac79d8f351e72092432f8cd1172219c4007848704da3f9c7234033805a000c0b580690afa00fc022803506fa269c01985ef1ce100ce019880b1ef900d602185ef1cd600d4734404582d600b4034857d008a269c025801500e2056c0138049086e0df403b850c809715f44d38080808b15f40218053001e340a021cf73006a3dd201fc02d000605ac034857d004e010c022806100e2012c0298bf917ee37f401f8e4c8097012c10b804f0f8e1d44542404f804e05b2025c57d00c205ac034802702ce003c08682a301e60a5403587210142014c06583cd1bfa045408d8078808b3cc412480450fee0322021c57d004e3d0c79580450275000e016802702d617dc028804314fe14f411c8699004607140e1907b0862113c07f80bd0d4a096434284b705360ac400780031eda3a44730808d0eda0532001c42117621ea40018d3480870144021804b00e5010e028857d005a010c027807f038a061406780751cb501fe04785ef0109013e03f81851ccd010e044804f0116) (ReplayFast.packedGroup 4 0x3bcc00b8ee7002a37847708b61107d005621884370029005e77081a11de500560118eee8027009400b8ba7019e015400c809080170edc061400380160494023801300063c92009c015001600a4001801d0025005601b80150006368400380e900b900562be800b0052005c00e8037001a000c7398e23048e00546d9401d801e00da009c185002e397a005c0130006009c79e8013005e08b400180270066007431b800f001615f47a68e4f1e8a3d3c0b3817b03ed007602180138026000c7c24013805e002c1168003004e00c400c8e230afa07bc016801d00263e4473980410246042c7c94033845a15f406c40318062003401b4031805e002c0198003006e18dc00780311ece381c21b81cb0afa00b40324031801608b40018031086e15f4016816702f600e439d872902e2371c1278e2680731e2c7e68bb5007229dc73c40319cee38947c684650082005c0188db4805f00fc017803f0096012401f80330006003c73280e9000e00946d4404b80063c6a024c03f000633f2023c003008b009c7a54043804e000c66d403f8006009c7a58003006e3c9401980030bde00ee0078e72807304fc72a403780063422019c0031ef500be00180271e79005e038805500f62e9a001c0030342000c092857d002e000c0148f54802f000c2fe802902d6)) (q (ReplayFast.packedGroup 3 0x1a64011806f086234246838cd519fe338400a89a919ed001e00780170022342417f857d000e0edc0888357003e192421883771a0e33dc0908ce0800f003c005818d002e004468482ff0026341c6298d0519aa00f40038019002a33da00cc10b0951002e00780170032004468482ff002615f4005801a802b00a46298cd519c2005467f401b801e059c10b801b1a0e33146298cd518fe00f400382768017002c00b4019801e00d40088d08802f021c0074015800e0cba007ccb3001a32cc00780151da9003e00b8ee71dc2025c1db857b06a63b641ab837708621e640078e34802b3b8400a8009000e00ac0098d66802b) (ReplayFast.packedGroup 2 0xa001c01080030002328401080030159001e0028d09008a000c0568009000e00347118131008205fc3688f8b0e76037c4678f93049e00ea003c0031d9e3c9400480e9007500160078005002e004c00780111a120bfc003897d023e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26551 : (runProg 6 (evenMask 217) (s26551,get4 s26551 0) p26551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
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
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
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
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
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
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h50 h51 h53 h57 h67 h74 h85 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have good : Claims4 f s26551 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5353,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2048 48),(R (R Z6586 u55 55) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2939 113),(R Z7137 u37 37),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z353,Z4892,Z353,Z353⟩,⟨(R u32 Z1430 32),Z5642,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2236,(R Z6776 u4 4),Z2236,Z2236⟩,⟨Z3150,(R (R Z7440 u55 55) u119 119),Z3150,Z3150⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5100,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1607 96),Z5852,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2385 112),(R Z6871 u4 4),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3430,Z7691,Z3430,Z3430⟩⟩,⟨⟨Z998,Z5217,Z998,Z998⟩,⟨Z1830,(R Z6140 u37 37),Z1830,Z1830⟩,⟨(R u113 Z2557 113),(R Z6993 u37 37),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3641,(R (R Z7819 u55 55) u119 119),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z3885,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨(R Z1330 u10 10),Z5393,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6648,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2997,(R (R Z7168 u55 55) u119 119),Z2997,Z2997⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4940,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1478,Z5695,Z1478,Z1478⟩,⟨(R u48 Z2261 48),(R (R Z6798 u4 4) u37 37),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3236 u55 55),(R (R Z7497 u55 55) u119 119),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z737,Z5139,Z737,Z737⟩,⟨(R u96 Z1644 96),(R Z5956 u4 4),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),(R (R Z6897 u55 55) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3462,(R (R Z7727 u55 55) u119 119),Z3462,Z3462⟩⟩,⟨⟨(R u21 Z1044 21),Z5255,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6294,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7015 u37 37) u61 61),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3699⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4764,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1368,Z5417,Z1368,Z1368⟩,⟨(R u74 Z2166 74),(R Z6716 u4 4),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3033,(R (R Z7349 u55 55) u119 119),Z3033,Z3033⟩⟩,⟨⟨(R u67 Z547 67),Z5032,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u32 Z1520 32),Z5749,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2326,(R Z6832 u4 4),Z2326,Z2326⟩,⟨Z3317,(R (R (R Z7542 u37 37) u55 55) u119 119),Z3317,Z3317⟩⟩,⟨⟨Z777,Z5166,Z777,Z777⟩,⟨Z1727,(R Z6020 u4 4),Z1727,Z1727⟩,⟨(R u48 Z2465 48),Z6937,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3510,Z7756,Z3510,Z3510⟩⟩,⟨⟨Z1138,Z5272,Z1138,Z1138⟩,⟨(R u118 Z1962 118),(R Z6370 u37 37),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2679,(R (R Z7064 u55 55) u119 119),Z2679,Z2679⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4797,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1402,Z5565,Z1402,Z1402⟩,⟨Z2202,(R Z6737 u4 4),Z2202,Z2202⟩,⟨Z3055,(R (R Z7379 u55 55) u119 119),Z3055,Z3055⟩⟩,⟨⟨Z621,Z5068,Z621,Z621⟩,⟨(R u32 Z1573 32),Z5801,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2344,(R (R (R Z6852 u4 4) u55 55) u119 119),Z2344,Z2344⟩,⟨Z3339,(R (R (R Z7608 u37 37) u55 55) u119 119),Z3339,Z3339⟩⟩,⟨⟨Z920,Z5188,Z920,Z920⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6076,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),Z6962,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3575,(R (R Z7792 u55 55) u119 119),Z3575,Z3575⟩⟩,⟨⟨(R u32 Z1210 32),Z5304,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2016,(R (R Z6517 u55 55) u119 119),Z2016,Z2016⟩,⟨Z2840,(R (R Z7103 u55 55) u119 119),Z2840,Z2840⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1281,Z5361,Z1281,Z1281⟩,⟨(R u112 Z2064 112),Z6596,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2962,(R Z7145 u37 37),Z2962,Z2962⟩⟩,⟨⟨(R Z378 u4 4),Z4904,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1444 96),Z5666,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2240,(R Z6783 u4 4),Z2240,Z2240⟩,⟨(R Z3156 u117 117),Z7455,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z671,Z5110,Z671,Z671⟩,⟨(R u32 Z1628 32),Z5861,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2389 112),(R (R (R (R Z6880 u4 4) u55 55) u61 61) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3437,Z7702,Z3437,Z3437⟩⟩,⟨⟨Z1017,Z5229,Z1017,Z1017⟩,⟨Z1845,(R (R Z6156 u55 55) u119 119),Z1845,Z1845⟩,⟨(R u113 Z2605 113),Z6998,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3647,(R (R Z7838 u55 55) u119 119),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4741,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R u74 Z1339 74),Z5397,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6664,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3006,Z7298,Z3006,Z3006⟩⟩,⟨⟨Z518,Z4996,Z518,Z518⟩,⟨Z1499,Z5703,Z1499,Z1499⟩,⟨(R u112 Z2275 112),(R Z6803 u4 4),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3260,Z7512,Z3260,Z3260⟩⟩,⟨⟨Z741,Z5145,Z741,Z741⟩,⟨(R u96 Z1648 96),(R Z5986 u4 4),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),Z6918,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3488,(R (R Z7737 u55 55) u119 119),Z3488,Z3488⟩⟩,⟨⟨(R u53 (R u21 Z1052 21) 53),Z5259,(R u53 (R u21 Z1052 21) 53),(R u53 (R u21 Z1052 21) 53)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6310,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2662,(R Z7021 u61 61),Z2662,Z2662⟩,Z3706⟩⟩,⟨⟨⟨Z260,Z4770,Z260,Z260⟩,⟨Z1375,Z5525,Z1375,Z1375⟩,⟨(R u74 Z2171 74),(R Z6721 u4 4),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3041,Z7356,Z3041,Z3041⟩⟩,⟨⟨Z557,Z5043,Z557,Z557⟩,⟨(R u32 Z1531 32),Z5764,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2331,(R Z6837 u4 4),Z2331,Z2331⟩,⟨Z3321,Z7554,Z3321,Z3321⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5172,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1736 u33 33) u50 50),Z6030,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),Z6943,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3521,(R (R Z7764 u55 55) u119 119),Z3521,Z3521⟩⟩,⟨⟨(R Z1142 u85 85),Z5286,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u118 Z1970 118),Z6410,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2774 118),Z7073,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3762⟩⟩,⟨⟨⟨Z300,Z4843,Z300,Z300⟩,⟨Z1408,Z5573,Z1408,Z1408⟩,⟨Z2209,(R Z6741 u4 4),Z2209,Z2209⟩,⟨Z3078,Z7385,Z3078,Z3078⟩⟩,⟨⟨Z633,Z5072,Z633,Z633⟩,⟨(R u32 Z1578 32),Z5819,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2351 48),(R (R Z6856 u4 4) u37 37),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3385,Z7616,Z3385,Z3385⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5194,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u67 Z1800 67),Z6089,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u113 Z2506 113),Z6968,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3614,(R Z7796 u61 61),Z3614,Z3614⟩⟩,⟨⟨(R u32 Z1219 32),Z5309,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2025,Z6524,Z2025,Z2025⟩,⟨(R u118 Z2878 118),Z7121,(R u118 Z2878 118),(R u118 Z2878 118)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3877,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5374,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2071 112),(R (R (R Z6615 u37 37) u55 55) u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2982,(R Z7150 u37 37),Z2982,Z2982⟩⟩,⟨⟨Z404,Z4915,Z404,Z404⟩,⟨(R u96 Z1451 96),Z5685,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2247 48),(R (R (R Z6789 u4 4) u55 55) u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3180 u54 54) u61 61),(R (R Z7470 u55 55) u119 119),(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨(R Z697 u10 10),Z5128,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1633 32),Z5870,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2404 48),Z6885,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3447,(R Z7709 u37 37),Z3447,Z3447⟩⟩,⟨⟨Z1030,Z5247,Z1030,Z1030⟩,⟨Z1857,(R Z6264 u37 37),Z1857,Z1857⟩,⟨(R Z2626 u119 119),Z7003,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3658,(R (R (R Z7850 u55 55) u61 61) u119 119),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z185,Z4751,Z185,Z185⟩,⟨(R u74 Z1343 74),Z5402,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2136,(R (R Z6694 u55 55) u119 119),Z2136,Z2136⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7316 u55 55) u119 119),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5007,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1508,Z5707,Z1508,Z1508⟩,⟨(R u112 Z2285 112),(R Z6812 u4 4),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7522,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z749,Z5150,Z749,Z749⟩,⟨(R u96 Z1653 96),(R Z5996 u4 4),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2436 112),Z6925,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3496,(R Z7746 u37 37),Z3496,Z3496⟩⟩,⟨⟨(R u53 (R u21 Z1062 21) 53),Z5263,(R u53 (R u21 Z1062 21) 53),(R u53 (R u21 Z1062 21) 53)⟩,⟨(R u118 Z1953 118),Z6322,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2671,(R (R Z7032 u55 55) u119 119),Z2671,Z2671⟩,Z3713⟩⟩,⟨⟨⟨Z265,Z4775,Z265,Z265⟩,⟨Z1381,Z5543,Z1381,Z1381⟩,⟨(R u74 Z2180 74),(R Z6725 u4 4),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3046,(R Z7362 u37 37),Z3046,Z3046⟩⟩,⟨⟨(R Z588 u10 10),Z5057,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1535 32),Z5770,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2335,(R Z6841 u4 4),Z2335,Z2335⟩,⟨Z3326,(R Z7589 u37 37),Z3326,Z3326⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5178,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6042,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2475 112),Z6950,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3555,(R Z7769 u37 37),Z3555,Z3555⟩⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z5293,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1995,(R (R Z6434 u55 55) u119 119),Z1995,Z1995⟩,⟨(R u118 Z2778 118),Z7085,(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3794⟩⟩,⟨⟨⟨Z320,Z4860,Z320,Z320⟩,⟨Z1412,Z5581,Z1412,Z1412⟩,⟨Z2219,(R Z6746 u4 4),Z2219,Z2219⟩,⟨Z3100,(R (R Z7393 u55 55) u119 119),Z3100,Z3100⟩⟩,⟨⟨(R Z640 u9 9),Z5080,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1582 32),Z5833,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2361 48),(R (R Z6861 u4 4) u37 37),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3393,(R (R Z7628 u55 55) u119 119),Z3393,Z3393⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5201,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u67 Z1810 67),Z6114,(R u67 Z1810 67),(R u67 Z1810 67)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6983,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3618,(R (R (R Z7804 u37 37) u55 55) u119 119),Z3618,Z3618⟩⟩,⟨⟨(R u96 Z1238 96),Z5328,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2030,Z6548,Z2030,Z2030⟩,⟨(R u113 Z2924 113),Z7128,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3881,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1309,Z5381,Z1309,Z1309⟩,⟨Z2083,(R (R Z6638 u55 55) u119 119),Z2083,Z2083⟩,⟨Z2993,(R (R Z7159 u55 55) u119 119),Z2993,Z2993⟩⟩,⟨⟨(R u74 Z501 74),Z4927,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1458 96),Z5690,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2254 48),(R Z6793 u4 4),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u118 Z3189 118),(R (R (R Z7485 u55 55) u61 61) u119 119),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z721,Z5134,Z721,Z721⟩,⟨(R u32 Z1639 32),Z5942,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2408 48),Z6891,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3455,Z7716,Z3455,Z3455⟩⟩,⟨⟨Z1038,Z5251,Z1038,Z1038⟩,⟨Z1866,(R (R Z6280 u55 55) u119 119),Z1866,Z1866⟩,⟨Z2647,(R Z7008 u61 61),Z2647,Z2647⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4758,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u74 Z1353 74),Z5407,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2158 u10 10),Z6704,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3029,Z7344,Z3029,Z3029⟩⟩,⟨⟨(R u67 Z543 67),Z5017,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨Z1515,Z5743,Z1515,Z1515⟩,⟨Z2302,(R (R Z6817 u4 4) u61 61),Z2302,Z2302⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7535 u55 55) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z772,Z5156,Z772,Z772⟩,⟨(R u96 Z1657 96),(R Z6008 u4 4),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2458 48),Z6930,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3503,Z7751,Z3503,Z3503⟩⟩,⟨⟨(R u21 Z1101 21),Z5267,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1957,Z6340,Z1957,Z1957⟩,⟨Z2675,Z7057,Z2675,Z2675⟩,Z3733⟩⟩,⟨⟨⟨Z288,Z4782,Z288,Z288⟩,⟨Z1395,Z5548,Z1395,Z1395⟩,⟨Z2189,(R (R Z6730 u4 4) u61 61),Z2189,Z2189⟩,⟨Z3050,(R Z7371 u37 37),Z3050,Z3050⟩⟩,⟨⟨(R u74 Z607 74),Z5063,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1558 96),Z5777,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2340,(R Z6846 u4 4),Z2340,Z2340⟩,⟨Z3332,(R (R Z7601 u55 55) u119 119),Z3332,Z3332⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5183,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1765,Z6062,Z1765,Z1765⟩,⟨(R u112 Z2479 112),(R (R Z6955 u55 55) u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3561,(R Z7774 u37 37),Z3561,Z3561⟩⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z5299,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2004,Z6498,Z2004,Z2004⟩,⟨(R u118 (R Z2782 u117 117) 118),(R (R Z7091 u55 55) u119 119),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z3827⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4866,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1420 32),Z5586,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2229,(R Z6769 u4 4),Z2229,Z2229⟩,⟨Z3132,(R Z7397 u61 61),Z3132,Z3132⟩⟩,⟨⟨Z648,Z5086,Z648,Z648⟩,⟨(R u96 Z1602 96),Z5839,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2375 112),(R Z6866 u4 4),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3399,(R Z7632 u61 61),Z3399,Z3399⟩⟩,⟨⟨(R Z984 u81 81),Z5206,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1819,Z6130,Z1819,Z1819⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z6988 u55 55) u119 119),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3633,(R (R (R Z7813 u37 37) u55 55) u119 119),Z3633,Z3633⟩⟩,⟨⟨(R u96 Z1245 96),Z5336,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),Z6563,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2933 113),(R (R Z7133 u55 55) u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z3864,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5356,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2050 48),(R (R Z6588 u55 55) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2946,(R (R Z7141 u55 55) u119 119),Z2946,Z2946⟩⟩,⟨⟨Z356,Z4899,Z356,Z356⟩,⟨(R u32 Z1431 32),Z5649,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2237,(R Z6777 u4 4),Z2237,Z2237⟩,⟨(R Z3152 u117 117),(R (R Z7449 u55 55) u119 119),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z668 u69 69),Z5104,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1608 96),Z5857,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2386 112),(R Z6872 u4 4),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3433,(R (R Z7693 u55 55) u119 119),Z3433,Z3433⟩⟩,⟨⟨(R Z1014 u4 4),Z5224,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1839,Z6142,Z1839,Z1839⟩,⟨(R u113 Z2558 113),Z6994,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3642,(R (R Z7828 u55 55) u119 119),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3886,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R Z1333 u10 10),Z5394,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6650 u61 61),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2998,(R (R (R Z7169 u55 55) u61 61) u119 119),Z2998,Z2998⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4948,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u21 Z1480 21),Z5696,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2269 112),(R Z6799 u4 4),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3249,Z7498,Z3249,Z3249⟩⟩,⟨⟨Z738,Z5140,Z738,Z738⟩,⟨(R u96 Z1645 96),(R Z5960 u4 4),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),Z6898,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3463,(R (R Z7728 u55 55) u119 119),Z3463,Z3463⟩⟩,⟨⟨(R u53 (R u21 Z1046 21) 53),Z5256,(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6305,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7016,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3701⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4766,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1371,Z5459,Z1371,Z1371⟩,⟨Z2167,(R Z6717 u4 4),Z2167,Z2167⟩,⟨Z3034,Z7351,Z3034,Z3034⟩⟩,⟨⟨Z548,Z5036,Z548,Z548⟩,⟨(R u32 Z1521 32),Z5751,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2327,(R Z6833 u4 4),Z2327,Z2327⟩,⟨Z3318,Z7546,Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5167,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6022 u4 4),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2466 48),Z6939,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3512,Z7757,Z3512,Z3512⟩⟩,⟨⟨(R u118 Z1139 118),Z5273,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1966 118),Z6374,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2680,Z7065,Z2680,Z2680⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4816,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1404,Z5568,Z1404,Z1404⟩,⟨Z2203,(R Z6738 u4 4),Z2203,Z2203⟩,⟨Z3056,Z7381,Z3056,Z3056⟩⟩,⟨⟨Z622,Z5069,Z622,Z622⟩,⟨(R u32 Z1575 32),Z5813,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2345,(R Z6853 u4 4),Z2345,Z2345⟩,⟨Z3341,(R Z7609 u37 37),Z3341,Z3341⟩⟩,⟨⟨Z927,Z5189,Z927,Z927⟩,⟨Z1796,Z6078,Z1796,Z1796⟩,⟨(R u112 Z2484 112),(R Z6963 u37 37),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3579,(R (R (R Z7793 u55 55) u61 61) u119 119),Z3579,Z3579⟩⟩,⟨⟨(R u32 Z1215 32),Z5305,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2018,(R (R Z6518 u55 55) u119 119),Z2018,Z2018⟩,⟨(R (R Z2864 u54 54) u55 55),Z7104,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u4 4) u10 10),Z3874,(R (R Z61 u4 4) u10 10),(R (R Z61 u4 4) u10 10)⟩,⟨Z1284,Z5362,Z1284,Z1284⟩,⟨(R u112 Z2065 112),(R Z6602 u37 37),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2965,(R Z7146 u37 37),Z2965,Z2965⟩⟩,⟨⟨(R Z379 u4 4),Z4909,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1445 96),Z5670,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2241,(R Z6784 u4 4),Z2241,Z2241⟩,⟨(R Z3157 u117 117),(R (R Z7457 u55 55) u119 119),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z679,Z5113,Z679,Z679⟩,⟨(R u32 Z1629 32),Z5862,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2401,(R Z6881 u4 4),Z2401,Z2401⟩,⟨Z3439,Z7703,Z3439,Z3439⟩⟩,⟨⟨Z1018,Z5233,Z1018,Z1018⟩,⟨Z1846,Z6160,Z1846,Z1846⟩,⟨(R u113 Z2615 113),Z6999,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3649,(R (R (R Z7839 u55 55) u61 61) u119 119),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4743,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1340,Z5399,Z1340,Z1340⟩,⟨(R (R Z2133 u73 73) u97 97),Z6666,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3009,(R (R Z7303 u55 55) u119 119),Z3009,Z3009⟩⟩,⟨⟨Z519,Z4998,Z519,Z519⟩,⟨Z1502,Z5704,Z1502,Z1502⟩,⟨(R u112 Z2279 112),(R Z6804 u4 4),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3261 u119 119),(R (R Z7518 u55 55) u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z746,Z5146,Z746,Z746⟩,⟨(R u96 Z1650 96),(R Z5990 u4 4),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2433 112),Z6919,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3489,(R Z7742 u37 37),Z3489,Z3489⟩⟩,⟨⟨(R u21 Z1056 21),Z5260,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1924,Z6312,Z1924,Z1924⟩,⟨Z2663,(R (R Z7023 u55 55) u119 119),Z2663,Z2663⟩,Z3708⟩⟩,⟨⟨⟨Z261,Z4772,Z261,Z261⟩,⟨Z1376,Z5526,Z1376,Z1376⟩,⟨(R u74 Z2172 74),(R Z6722 u4 4),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3042,(R (R Z7358 u55 55) u119 119),Z3042,Z3042⟩⟩,⟨⟨(R Z561 u73 73),Z5052,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1532 32),Z5765,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2332,(R (R Z6838 u4 4) u61 61),Z2332,Z2332⟩,⟨Z3323,(R (R Z7561 u55 55) u119 119),Z3323,Z3323⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5173,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1737 u33 33) u50 50),Z6032,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2472 112),Z6946,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3524,(R (R (R Z7765 u55 55) u61 61) u119 119),Z3524,Z3524⟩⟩,⟨⟨(R u21 Z1160 21),Z5290,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1972,Z6414,Z1972,Z1972⟩,⟨(R u118 Z2775 118),Z7075,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3763⟩⟩,⟨⟨⟨Z308,Z4847,Z308,Z308⟩,⟨Z1409,Z5574,Z1409,Z1409⟩,⟨Z2214,(R Z6742 u4 4),Z2214,Z2214⟩,⟨Z3080,Z7386,Z3080,Z3080⟩⟩,⟨⟨Z634,Z5076,Z634,Z634⟩,⟨(R u32 Z1579 32),Z5826,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2352 48),(R (R Z6857 u4 4) u37 37),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3388,(R (R Z7619 u55 55) u119 119),Z3388,Z3388⟩⟩,⟨⟨Z936,Z5197,Z936,Z936⟩,⟨(R u67 Z1801 67),Z6094,(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R u113 Z2508 113),Z6969,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3615,(R Z7797 u37 37),Z3615,Z3615⟩⟩,⟨⟨(R u32 Z1221 32),Z5311,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2026 u119 119),Z6534,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u118 Z2879 118),Z7122,(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3878,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5376,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2073 112),(R (R (R Z6616 u37 37) u55 55) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2984,(R (R Z7151 u37 37) u61 61),Z2984,Z2984⟩⟩,⟨⟨Z405,Z4916,Z405,Z405⟩,⟨(R u96 Z1452 96),Z5686,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2248 48),(R Z6790 u4 4),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3181 u61 61),(R (R Z7475 u55 55) u119 119),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨(R u74 Z702 74),Z5131,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1635 32),Z5871,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2405 48),Z6886,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3451,(R Z7710 u37 37),Z3451,Z3451⟩⟩,⟨⟨Z1031,Z5248,Z1031,Z1031⟩,⟨Z1859,Z6268,Z1859,Z1859⟩,⟨Z2628,(R (R Z7005 u55 55) u119 119),Z2628,Z2628⟩,⟨Z3660,(R (R (R Z7851 u55 55) u61 61) u119 119),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z186,Z4752,Z186,Z186⟩,⟨(R u74 Z1347 74),Z5404,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2138,(R (R Z6696 u55 55) u119 119),Z2138,Z2138⟩,⟨(R (R Z3025 u51 51) u57 57),Z7325,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5013,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1511,Z5712,Z1511,Z1511⟩,⟨(R u112 Z2286 112),(R (R (R Z6814 u4 4) u55 55) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7523 u37 37),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z762,Z5151,Z762,Z762⟩,⟨(R u96 Z1654 96),(R Z6002 u4 4),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2437 112),Z6926,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3498,(R (R Z7747 u37 37) u61 61),Z3498,Z3498⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5264,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1954,Z6324,Z1954,Z1954⟩,⟨Z2672,(R (R (R Z7033 u55 55) u61 61) u119 119),Z2672,Z2672⟩,Z3715⟩⟩,⟨⟨⟨Z267,Z4777,Z267,Z267⟩,⟨Z1385,Z5544,Z1385,Z1385⟩,⟨(R u74 Z2181 74),(R (R (R Z6727 u4 4) u55 55) u119 119),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3047,(R (R Z7366 u55 55) u119 119),Z3047,Z3047⟩⟩,⟨⟨(R Z590 u4 4),Z5058,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1546 96),Z5772,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2337,(R Z6842 u4 4),Z2337,Z2337⟩,⟨Z3327,Z7590,Z3327,Z3327⟩⟩,⟨⟨Z883,Z5179,Z883,Z883⟩,⟨(R (R Z1761 u66 66) u97 97),Z6046,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2476 112),(R Z6951 u37 37),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3557,(R Z7770 u37 37),Z3557,Z3557⟩⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z5294,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R Z1999 u37 37),(R (R Z6436 u55 55) u119 119),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R u118 Z2779 118),Z7086,(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3799⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4861,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1414 32),Z5582,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2226,(R (R Z6747 u4 4) u61 61),Z2226,Z2226⟩,⟨Z3101,(R (R (R Z7394 u55 55) u61 61) u119 119),Z3101,Z3101⟩⟩,⟨⟨(R Z643 u9 9),Z5081,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1599 96),Z5834,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2362 48),(R (R (R Z6862 u4 4) u37 37) u61 61),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3394,(R (R (R Z7629 u55 55) u61 61) u119 119),Z3394,Z3394⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5202,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u67 Z1811 67),Z6116,(R u67 Z1811 67),(R u67 Z1811 67)⟩,⟨(R u113 Z2550 113),(R Z6984 u37 37),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3619,(R Z7805 u37 37),Z3619,Z3619⟩⟩,⟨⟨(R u96 Z1241 96),Z5330,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2032 48),(R (R Z6556 u55 55) u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2927 113),(R Z7129 u37 37),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3882,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1312,Z5389,Z1312,Z1312⟩,⟨Z2084,(R (R Z6640 u55 55) u119 119),Z2084,Z2084⟩,⟨Z2994,Z7160,Z2994,Z2994⟩⟩,⟨⟨(R u74 Z504 74),Z4931,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1466,Z5691,Z1466,Z1466⟩,⟨(R u48 Z2255 48),(R Z6795 u4 4),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u118 Z3193 118),Z7486,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z724,Z5136,Z724,Z724⟩,⟨(R u32 Z1640 32),Z5943,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2409 48),Z6892,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3456,(R Z7717 u61 61),Z3456,Z3456⟩⟩,⟨⟨Z1039,Z5252,Z1039,Z1039⟩,⟨Z1869,Z6284,Z1869,Z1869⟩,⟨Z2648,(R Z7010 u37 37),Z2648,Z2648⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4761,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1355,Z5413,Z1355,Z1355⟩,⟨(R Z2159 u10 10),(R Z6708 u61 61),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3030,(R Z7345 u37 37),Z3030,Z3030⟩⟩,⟨⟨Z544,Z5019,Z544,Z544⟩,⟨(R Z1516 u85 85),Z5744,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2308,(R Z6829 u4 4),Z2308,Z2308⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7536,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z773,Z5160,Z773,Z773⟩,⟨(R u96 Z1658 96),(R (R (R Z6014 u4 4) u55 55) u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2460 48),Z6933,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3505,Z7752,Z3505,Z3505⟩⟩,⟨⟨Z1133,Z5269,Z1133,Z1133⟩,⟨(R u118 Z1958 118),(R Z6346 u61 61),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2676,Z7058,Z2676,Z2676⟩,Z3735⟩⟩,⟨⟨⟨Z289,Z4789,Z289,Z289⟩,⟨Z1399,Z5549,Z1399,Z1399⟩,⟨Z2193,(R Z6732 u4 4),Z2193,Z2193⟩,⟨Z3051,(R (R (R Z7373 u37 37) u55 55) u119 119),Z3051,Z3051⟩⟩,⟨⟨Z616,Z5064,Z616,Z616⟩,⟨(R u96 Z1559 96),Z5784,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2341,(R (R Z6847 u4 4) u61 61),Z2341,Z2341⟩,⟨Z3333,Z7602,Z3333,Z3333⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5184,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1770,Z6066,Z1770,Z1770⟩,⟨(R u112 Z2480 112),Z6956,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3564,(R (R Z7778 u55 55) u119 119),Z3564,Z3564⟩⟩,⟨⟨Z1201,Z5301,Z1201,Z1201⟩,⟨Z2007,(R Z6502 u37 37),Z2007,Z2007⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7098,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z3828⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4881,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u32 Z1424 32),Z5597,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2230,(R (R Z6771 u4 4) u37 37),Z2230,Z2230⟩,⟨Z3137,(R (R Z7407 u55 55) u119 119),Z3137,Z3137⟩⟩,⟨⟨Z654,Z5087,Z654,Z654⟩,⟨(R u96 Z1604 96),Z5841,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2376 112),(R Z6867 u4 4),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3424,Z7688,Z3424,Z3424⟩⟩,⟨⟨Z989,Z5208,Z989,Z989⟩,⟨Z1820,Z6136,Z1820,Z1820⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6989,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3635,(R (R (R (R Z7814 u37 37) u55 55) u61 61) u119 119),Z3635,Z3635⟩⟩,⟨⟨(R u96 Z1247 96),Z5337,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2044 48),(R Z6566 u61 61),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2934 113),Z7134,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5357,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),Z6592,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2958,Z7142,Z2958,Z2958⟩⟩,⟨⟨Z357,Z4900,Z357,Z357⟩,⟨(R u32 Z1432 32),Z5651,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2238,(R (R Z6778 u4 4) u61 61),Z2238,Z2238⟩,⟨(R Z3153 u117 117),Z7451,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5108,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1624,Z5858,Z1624,Z1624⟩,⟨(R u112 Z2387 112),(R (R (R Z6878 u4 4) u55 55) u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3434,(R Z7697 u37 37),Z3434,Z3434⟩⟩,⟨⟨(R Z1015 u4 4),Z5225,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R Z1843 u4 4),Z6148,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2603 113),Z6995,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3644,(R (R (R Z7829 u55 55) u61 61) u119 119),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4733,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R u74 Z1336 74),Z5395,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2110,(R (R Z6658 u55 55) u119 119),Z2110,Z2110⟩,⟨Z2999,(R Z7171 u61 61),Z2999,Z2999⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4950,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u21 Z1483 21),Z5697,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2273 112),(R Z6800 u4 4),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3250,Z7499,Z3250,Z3250⟩⟩,⟨⟨Z739,Z5143,Z739,Z739⟩,⟨(R u96 Z1646 96),(R Z5974 u4 4),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),Z6899,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3465,(R (R (R Z7729 u55 55) u61 61) u119 119),Z3465,Z3465⟩⟩,⟨⟨(R u21 Z1050 21),Z5257,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6307,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2659,(R (R Z7018 u55 55) u119 119),Z2659,Z2659⟩,Z3703⟩⟩,⟨⟨⟨Z247,Z4768,Z247,Z247⟩,⟨Z1372,Z5505,Z1372,Z1372⟩,⟨(R u74 Z2169 74),(R Z6718 u4 4),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3035,Z7353,Z3035,Z3035⟩⟩,⟨⟨(R u67 Z555 67),Z5038,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u32 Z1522 32),Z5760,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2328,(R (R (R Z6835 u4 4) u55 55) u119 119),Z2328,Z2328⟩,⟨Z3319,(R (R Z7548 u55 55) u119 119),Z3319,Z3319⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5168,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1734 u33 33),(R Z6024 u4 4),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2468 48),Z6940,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3514,(R Z7758 u61 61),Z3514,Z3514⟩⟩,⟨⟨(R u118 Z1140 118),Z5275,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1967 118),(R (R Z6386 u55 55) u119 119),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2771 118),Z7066,(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4820,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1405,Z5570,Z1405,Z1405⟩,⟨Z2204,(R Z6739 u4 4),Z2204,Z2204⟩,⟨Z3075,(R Z7382 u61 61),Z3075,Z3075⟩⟩,⟨⟨Z628,Z5070,Z628,Z628⟩,⟨(R u32 Z1576 32),Z5815,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2349 48),(R Z6854 u4 4),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3375,(R (R Z7611 u37 37) u61 61),Z3375,Z3375⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5191,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u67 Z1798 67),(R (R Z6086 u55 55) u119 119),(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u112 Z2485 112),Z6964,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3591,Z7794,Z3591,Z3591⟩⟩,⟨⟨(R u32 Z1216 32),Z5306,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2021,(R (R Z6519 u55 55) u119 119),Z2021,Z2021⟩,⟨(R Z2865 u55 55),Z7118,(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3875,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1287,Z5368,Z1287,Z1287⟩,⟨(R u112 Z2067 112),(R (R (R Z6613 u37 37) u55 55) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7148 u37 37) u55 55) u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z391,Z4910,Z391,Z391⟩,⟨(R u96 Z1446 96),Z5671,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2242,(R Z6786 u4 4),Z2242,Z2242⟩,⟨Z3158,Z7459,Z3158,Z3158⟩⟩,⟨⟨Z680,Z5122,Z680,Z680⟩,⟨(R u32 Z1630 32),Z5865,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2402 48),(R (R Z6882 u4 4) u61 61),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3445,(R Z7705 u37 37),Z3445,Z3445⟩⟩,⟨⟨Z1019,Z5236,Z1019,Z1019⟩,⟨Z1847,Z6254,Z1847,Z1847⟩,⟨(R u113 Z2616 113),(R Z7001 u37 37),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3651,(R Z7841 u61 61),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z4745,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R u74 Z1341 74),Z5400,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6668,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3018,Z7310,Z3018,Z3018⟩⟩,⟨⟨Z522,Z4999,Z522,Z522⟩,⟨Z1504,Z5705,Z1504,Z1504⟩,⟨(R u112 Z2280 112),(R (R Z6805 u4 4) u61 61),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3262 u119 119),Z7519,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z747,Z5147,Z747,Z747⟩,⟨(R u96 Z1651 96),(R Z5992 u4 4),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2434 112),Z6922,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3493,(R (R (R Z7744 u37 37) u55 55) u119 119),Z3493,Z3493⟩⟩,⟨⟨(R u53 (R u21 Z1057 21) 53),Z5261,(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,⟨(R (R Z1948 u37 37) u54 54),Z6314,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2664,Z7024,Z2664,Z2664⟩,Z3710⟩⟩,⟨⟨⟨Z262,Z4773,Z262,Z262⟩,⟨Z1377,Z5529,Z1377,Z1377⟩,⟨(R u74 Z2177 74),(R (R Z6723 u4 4) u37 37),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3044,Z7360,Z3044,Z3044⟩⟩,⟨⟨Z565,Z5053,Z565,Z565⟩,⟨(R u32 Z1533 32),Z5766,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2333,(R Z6839 u4 4),Z2333,Z2333⟩,⟨Z3324,(R (R Z7562 u55 55) u119 119),Z3324,Z3324⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5174,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1749,Z6038,Z1749,Z1749⟩,⟨(R u112 Z2473 112),Z6948,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3536,(R Z7767 u61 61),Z3536,Z3536⟩⟩,⟨⟨(R Z1173 u55 55),Z5291,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1977,Z6422,Z1977,Z1977⟩,⟨(R u118 Z2776 118),(R (R Z7078 u55 55) u119 119),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3764⟩⟩,⟨⟨⟨Z309,Z4848,Z309,Z309⟩,⟨Z1410,Z5575,Z1410,Z1410⟩,⟨Z2217,(R (R (R Z6744 u4 4) u55 55) u119 119),Z2217,Z2217⟩,⟨Z3081,(R Z7387 u61 61),Z3081,Z3081⟩⟩,⟨⟨Z638,Z5077,Z638,Z638⟩,⟨(R u32 Z1580 32),Z5827,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2359 48),(R (R (R (R Z6859 u4 4) u37 37) u55 55) u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3390,Z7620,Z3390,Z3390⟩⟩,⟨⟨Z941,Z5198,Z941,Z941⟩,⟨Z1808,Z6108,Z1808,Z1808⟩,⟨(R u113 Z2512 113),(R Z6970 u61 61),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3616,(R (R (R Z7799 u37 37) u55 55) u119 119),Z3616,Z3616⟩⟩,⟨⟨(R u96 Z1229 96),Z5312,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2028 u119 119),(R Z6538 u37 37),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z2891 u119 119),(R (R Z7124 u55 55) u119 119),(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3879,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5378,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2074 112),(R Z6620 u37 37),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2985,(R (R Z7154 u55 55) u119 119),Z2985,Z2985⟩⟩,⟨⟨(R u74 Z497 74),Z4917,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1456 96),Z5687,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2249 48),(R Z6791 u4 4),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3182 u54 54) u61 61),Z7476,(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨(R u74 Z704 74),Z5132,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1636 32),Z5879,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2406 48),Z6887,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3452,(R (R Z7711 u37 37) u61 61),Z3452,Z3452⟩⟩,⟨⟨Z1036,Z5249,Z1036,Z1036⟩,⟨Z1860,Z6272,Z1860,Z1860⟩,⟨Z2645,Z7006,Z2645,Z2645⟩,Z3672⟩⟩,⟨⟨⟨Z187,Z4756,Z187,Z187⟩,⟨(R u74 Z1350 74),Z5405,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2141,(R (R (R Z6698 u55 55) u61 61) u119 119),Z2141,Z2141⟩,⟨Z3026,(R (R Z7328 u55 55) u119 119),Z3026,Z3026⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5014,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1513 u85 85),Z5720,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2287 112),(R Z6815 u4 4),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7527 u55 55) u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z764,Z5153,Z764,Z764⟩,⟨(R u96 Z1655 96),(R Z6004 u4 4),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2456 48),(R (R Z6928 u55 55) u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3500,Z7748,Z3500,Z3500⟩⟩,⟨⟨Z1095,Z5265,Z1095,Z1095⟩,⟨Z1955,Z6328,Z1955,Z1955⟩,⟨Z2673,(R Z7035 u61 61),Z2673,Z2673⟩,Z3716⟩⟩,⟨⟨⟨Z270,Z4778,Z270,Z270⟩,⟨Z1388,Z5545,Z1388,Z1388⟩,⟨(R u74 Z2182 74),(R Z6728 u4 4),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3048,(R Z7369 u61 61),Z3048,Z3048⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z5061,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R u96 Z1547 96),Z5775,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2338,(R (R (R Z6844 u4 4) u55 55) u119 119),Z2338,Z2338⟩,⟨Z3328,(R (R Z7593 u55 55) u119 119),Z3328,Z3328⟩⟩,⟨⟨Z894,Z5181,Z894,Z894⟩,⟨(R (R Z1762 u66 66) u97 97),Z6050,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2477 112),Z6952,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3559,(R (R (R Z7772 u37 37) u55 55) u119 119),Z3559,Z3559⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5296,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z2001 u37 37) u55 55),Z6440,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨(R u118 Z2780 118),(R Z7087 u37 37),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3823⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4862,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1418 32),Z5583,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2227,(R Z6765 u4 4),Z2227,Z2227⟩,⟨Z3103,Z7395,Z3103,Z3103⟩⟩,⟨⟨(R Z644 u9 9),Z5082,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1600 96),Z5836,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2363 48),(R Z6863 u4 4),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3395,Z7630,Z3395,Z3395⟩⟩,⟨⟨Z967,Z5203,Z967,Z967⟩,⟨(R Z1812 u97 97),Z6120,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2551 113),Z6985,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3620,(R Z7806 u37 37),Z3620,Z3620⟩⟩,⟨⟨(R u96 Z1242 96),Z5333,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2035 48),Z6560,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2928 113),Z7130,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3883,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1316,Z5390,Z1316,Z1316⟩,⟨(R (R Z2104 u33 33) u57 57),Z6644,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2995,Z7161,Z2995,Z2995⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4932,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1472,Z5692,Z1472,Z1472⟩,⟨(R u48 Z2259 48),(R Z6796 u4 4),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3207,(R Z7493 u37 37),Z3207,Z3207⟩⟩,⟨⟨Z735,Z5137,Z735,Z735⟩,⟨(R u32 Z1642 32),(R Z5951 u61 61),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2410 48),Z6894,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3458,(R (R Z7719 u55 55) u119 119),Z3458,Z3458⟩⟩,⟨⟨Z1040,Z5253,Z1040,Z1040⟩,⟨Z1870,Z6288,Z1870,Z1870⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z7012 u37 37) u55 55) u119 119),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3684⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4762,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1360,Z5414,Z1360,Z1360⟩,⟨(R Z2162 u10 10),(R Z6713 u4 4),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3031,Z7346,Z3031,Z3031⟩⟩,⟨⟨Z545,Z5028,Z545,Z545⟩,⟨(R Z1517 u85 85),Z5745,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R Z2317 u37 37),(R Z6830 u4 4),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7537,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z774,Z5164,Z774,Z774⟩,⟨Z1712,(R (R (R Z6016 u4 4) u55 55) u119 119),Z1712,Z1712⟩,⟨(R u48 Z2461 48),Z6935,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3506,(R Z7753 u61 61),Z3506,Z3506⟩⟩,⟨⟨(R u118 Z1134 118),Z5270,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1959,Z6362,Z1959,Z1959⟩,⟨Z2677,(R Z7060 u37 37),Z2677,Z2677⟩,Z3741⟩⟩,⟨⟨⟨Z293,Z4791,Z293,Z293⟩,⟨Z1400,Z5560,Z1400,Z1400⟩,⟨Z2200,(R Z6733 u4 4),Z2200,Z2200⟩,⟨Z3052,(R Z7375 u37 37),Z3052,Z3052⟩⟩,⟨⟨Z618,Z5066,Z618,Z618⟩,⟨(R u96 Z1560 96),Z5785,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2342,(R (R Z6848 u4 4) u37 37),Z2342,Z2342⟩,⟨Z3335,Z7603,Z3335,Z3335⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5185,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6070 u37 37),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),Z6960,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3566,(R (R Z7783 u55 55) u119 119),Z3566,Z3566⟩⟩,⟨⟨(R u32 Z1206 32),Z5302,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2010,Z6506,Z2010,Z2010⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7099 u37 37),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3829⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4885,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u32 Z1425 32),Z5603,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2231,(R Z6773 u4 4),Z2231,Z2231⟩,⟨Z3138,(R (R Z7419 u55 55) u119 119),Z3138,Z3138⟩⟩,⟨⟨Z660,Z5091,Z660,Z660⟩,⟨(R u96 Z1605 96),Z5848,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2377 112),(R (R Z6868 u4 4) u61 61),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3427,(R Z7689 u37 37),Z3427,Z3427⟩⟩,⟨⟨Z990,Z5211,Z990,Z990⟩,⟨Z1821,(R Z6137 u37 37),Z1821,Z1821⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6990,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3637,(R Z7815 u37 37),Z3637,Z3637⟩⟩,⟨⟨Z1254,Z5338,Z1254,Z1254⟩,⟨(R u48 Z2045 48),Z6574,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2936 113),Z7135,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5359,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2061 112),Z6594,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2959,(R Z7144 u61 61),Z2959,Z2959⟩⟩,⟨⟨Z377,Z4902,Z377,Z377⟩,⟨(R u96 Z1440 96),Z5658,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2239,(R Z6779 u4 4),Z2239,Z2239⟩,⟨(R Z3155 u117 117),(R Z7452 u61 61),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5109,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1627 32),Z5859,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2388 112),(R (R (R Z6879 u4 4) u55 55) u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3436,(R (R Z7701 u55 55) u119 119),Z3436,Z3436⟩⟩,⟨⟨Z1016,Z5227,Z1016,Z1016⟩,⟨(R Z1844 u4 4),(R (R Z6154 u55 55) u119 119),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u113 Z2604 113),(R (R Z6997 u55 55) u119 119),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3645,(R (R Z7837 u55 55) u119 119),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4739,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1337,Z5396,Z1337,Z1337⟩,⟨Z2121,(R (R Z6660 u55 55) u119 119),Z2121,Z2121⟩,⟨Z3005,(R Z7172 u61 61),Z3005,Z3005⟩⟩,⟨⟨Z512,Z4992,Z512,Z512⟩,⟨(R Z1489 u61 61),Z5701,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u112 Z2274 112),(R (R (R Z6802 u4 4) u55 55) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3253,(R Z7500 u61 61),Z3253,Z3253⟩⟩,⟨⟨Z740,Z5144,Z740,Z740⟩,⟨(R u96 Z1647 96),(R Z5980 u4 4),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),Z6917,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3467,Z7735,Z3467,Z3467⟩⟩,⟨⟨(R u53 (R u21 Z1051 21) 53),Z5258,(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6308,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2661,Z7020,Z2661,Z2661⟩,Z3704⟩⟩,⟨⟨⟨Z258,Z4769,Z258,Z258⟩,⟨Z1374,Z5507,Z1374,Z1374⟩,⟨Z2170,(R Z6720 u4 4),Z2170,Z2170⟩,⟨Z3037,Z7355,Z3037,Z3037⟩⟩,⟨⟨(R u67 Z556 67),Z5040,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u32 Z1523 32),Z5761,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2329,(R Z6836 u4 4),Z2329,Z2329⟩,⟨Z3320,(R (R Z7553 u55 55) u119 119),Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5170,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z6026 u4 4) u61 61),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2469 48),(R (R Z6942 u55 55) u119 119),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3515,(R (R Z7763 u55 55) u119 119),Z3515,Z3515⟩⟩,⟨⟨(R u118 Z1141 118),Z5280,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 Z1969 118),(R (R Z6388 u55 55) u119 119),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2773 118),(R Z7067 u61 61),(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z3761⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4824,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1407,Z5571,Z1407,Z1407⟩,⟨Z2205,(R (R Z6740 u4 4) u37 37),Z2205,Z2205⟩,⟨Z3077,(R (R Z7384 u55 55) u119 119),Z3077,Z3077⟩⟩,⟨⟨Z632,Z5071,Z632,Z632⟩,⟨(R u32 Z1577 32),Z5816,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2350 48),(R (R Z6855 u4 4) u61 61),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3384,(R (R Z7614 u55 55) u119 119),Z3384,Z3384⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5192,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1799,(R (R Z6088 u55 55) u119 119),Z1799,Z1799⟩,⟨(R u112 Z2487 112),(R (R Z6967 u55 55) u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3613,(R Z7795 u61 61),Z3613,Z3613⟩⟩,⟨⟨(R u32 Z1218 32),Z5308,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2024 u119 119),(R (R Z6520 u55 55) u119 119),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2866 u54 54),Z7119,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3876,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R Z1302 u81 81),Z5373,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2070 112),(R (R (R Z6614 u37 37) u55 55) u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7149 u37 37),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z403,Z4914,Z403,Z403⟩,⟨(R u96 Z1450 96),Z5680,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2243 48),(R Z6787 u4 4),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3179 u54 54) u61 61),(R (R (R Z7464 u37 37) u55 55) u119 119),(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩⟩,⟨⟨(R Z694 u10 10),Z5127,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1632 32),Z5867,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2403 48),(R (R Z6883 u4 4) u61 61),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3446,(R (R (R Z7708 u37 37) u55 55) u119 119),Z3446,Z3446⟩⟩,⟨⟨Z1029,Z5242,Z1029,Z1029⟩,⟨Z1848,Z6260,Z1848,Z1848⟩,⟨(R u113 Z2617 113),Z7002,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3653,(R (R Z7849 u55 55) u119 119),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z184,Z4749,Z184,Z184⟩,⟨Z1342,Z5401,Z1342,Z1342⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z6692 u55 55) u119 119),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7311,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z531,Z5001,Z531,Z531⟩,⟨Z1505,Z5706,Z1505,Z1505⟩,⟨(R u112 Z2281 112),(R Z6808 u4 4),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3264,Z7520,Z3264,Z3264⟩⟩,⟨⟨Z748,Z5149,Z748,Z748⟩,⟨(R u96 Z1652 96),(R Z5994 u4 4),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2435 112),Z6923,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3495,(R Z7745 u37 37),Z3495,Z3495⟩⟩,⟨⟨(R u53 (R u21 Z1058 21) 53),Z5262,(R u53 (R u21 Z1058 21) 53),(R u53 (R u21 Z1058 21) 53)⟩,⟨Z1951,(R Z6318 u37 37),Z1951,Z1951⟩,⟨Z2670,(R Z7026 u61 61),Z2670,Z2670⟩,Z3712⟩⟩,⟨⟨⟨Z263,Z4774,Z263,Z263⟩,⟨Z1380,Z5530,Z1380,Z1380⟩,⟨(R u74 Z2178 74),(R Z6724 u4 4),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3045,(R Z7361 u61 61),Z3045,Z3045⟩⟩,⟨⟨(R (R Z586 u4 4) u10 10),Z5055,(R (R Z586 u4 4) u10 10),(R (R Z586 u4 4) u10 10)⟩,⟨(R u32 Z1534 32),Z5768,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2334,(R (R Z6840 u4 4) u37 37),Z2334,Z2334⟩,⟨Z3325,(R (R (R Z7563 u55 55) u61 61) u119 119),Z3325,Z3325⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5177,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1759 u97 97),Z6040,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2474 112),Z6949,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3553,(R Z7768 u61 61),Z3553,Z3553⟩⟩,⟨⟨(R Z1195 u85 85),Z5292,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1984,Z6428,Z1984,Z1984⟩,⟨(R u118 Z2777 118),Z7082,(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3793⟩⟩,⟨⟨⟨Z310,Z4854,Z310,Z310⟩,⟨Z1411,Z5576,Z1411,Z1411⟩,⟨Z2218,(R Z6745 u4 4),Z2218,Z2218⟩,⟨Z3092,(R (R Z7392 u55 55) u119 119),Z3092,Z3092⟩⟩,⟨⟨(R Z639 u9 9),Z5078,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1581 32),Z5832,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2360 48),(R (R Z6860 u4 4) u37 37),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3392,(R (R Z7627 u55 55) u119 119),Z3392,Z3392⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5200,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u67 Z1809 67),Z6110,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z6982,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3617,(R Z7800 u37 37),Z3617,Z3617⟩⟩,⟨⟨(R u96 Z1236 96),Z5317,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2029 u119 119),Z6542,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u113 Z2921 113),Z7125,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3880,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1307,Z5380,Z1307,Z1307⟩,⟨(R u112 Z2076 112),(R (R Z6626 u37 37) u61 61),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2988,Z7156,Z2988,Z2988⟩⟩,⟨⟨(R u74 Z498 74),Z4926,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1457 96),Z5689,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2253 48),(R (R Z6792 u4 4) u61 61),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3184 u54 54),(R (R Z7484 u55 55) u119 119),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u74 Z715 74),Z5133,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1638 32),Z5930,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2407 48),Z6890,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3454,(R (R Z7714 u55 55) u119 119),Z3454,Z3454⟩⟩,⟨⟨Z1037,Z5250,Z1037,Z1037⟩,⟨Z1865,(R (R Z6278 u55 55) u119 119),Z1865,Z1865⟩,⟨Z2646,Z7007,Z2646,Z2646⟩,Z3675⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4757,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u74 Z1352 74),Z5406,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2144,(R (R (R Z6700 u55 55) u61 61) u119 119),Z2144,Z2144⟩,⟨Z3028,Z7343,Z3028,Z3028⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5015,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1514 u85 85),Z5733,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2295,(R Z6816 u4 4),Z2295,Z2295⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7531 u37 37),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z771,Z5155,Z771,Z771⟩,⟨(R u96 Z1656 96),(R Z6006 u4 4),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2457 48),Z6929,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3501,(R (R Z7750 u55 55) u119 119),Z3501,Z3501⟩⟩,⟨⟨(R u21 Z1100 21),Z5266,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u118 Z1956 118),(R (R Z6334 u55 55) u119 119),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2674,Z7054,Z2674,Z2674⟩,Z3719⟩⟩,⟨⟨⟨Z287,Z4779,Z287,Z287⟩,⟨Z1390,Z5547,Z1390,Z1390⟩,⟨Z2183,(R Z6729 u4 4),Z2183,Z2183⟩,⟨Z3049,(R Z7370 u37 37),Z3049,Z3049⟩⟩,⟨⟨(R u74 Z593 74),Z5062,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1556 96),Z5776,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2339,(R Z6845 u4 4),Z2339,Z2339⟩,⟨Z3331,Z7599,Z3331,Z3331⟩⟩,⟨⟨Z897,Z5182,Z897,Z897⟩,⟨(R (R Z1763 u66 66) u97 97),Z6058,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2478 112),Z6953,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3560,(R Z7773 u37 37),Z3560,Z3560⟩⟩,⟨⟨(R Z1199 u119 119),Z5298,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2002 u55 55),Z6494,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z7088,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3826⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4864,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1419 32),Z5585,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2228,(R Z6768 u4 4),Z2228,Z2228⟩,⟨Z3104,(R Z7396 u61 61),Z3104,Z3104⟩⟩,⟨⟨Z647,Z5083,Z647,Z647⟩,⟨(R u96 Z1601 96),Z5837,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2364 48),(R (R (R Z6865 u4 4) u55 55) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3397,(R Z7631 u61 61),Z3397,Z3397⟩⟩,⟨⟨(R u67 Z972 67),Z5204,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨Z1818,Z6128,Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6986,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3632,(R (R (R Z7812 u37 37) u55 55) u119 119),Z3632,Z3632⟩⟩,⟨⟨(R u96 Z1244 96),Z5334,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2038 48),Z6561,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2930 113),Z7131,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3884,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1329,Z5391,Z1329,Z1329⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6646,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2996,(R (R Z7167 u55 55) u119 119),Z2996,Z2996⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4933,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u21 Z1474 21),Z5694,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2260 48),(R Z6797 u4 4),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3235 u55 55) u61 61),Z7495,(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨Z736,Z5138,Z736,Z736⟩,⟨(R u96 Z1643 96),(R Z5954 u4 4),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),Z6895,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3460,Z7720,Z3460,Z3460⟩⟩,⟨⟨Z1041,Z5254,Z1041,Z1041⟩,⟨Z1899,(R Z6290 u61 61),Z1899,Z1899⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7013 u37 37),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4763,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1363,Z5416,Z1363,Z1363⟩,⟨Z2164,(R Z6715 u4 4),Z2164,Z2164⟩,⟨Z3032,Z7347,Z3032,Z3032⟩⟩,⟨⟨(R u67 Z546 67),Z5029,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R Z1518 u85 85),Z5746,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R (R Z2319 u37 37) u61 61),(R (R Z6831 u4 4) u37 37),(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7538 u61 61),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z775,Z5165,Z775,Z775⟩,⟨Z1723,(R Z6018 u4 4),Z1723,Z1723⟩,⟨(R u48 Z2462 48),Z6936,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3509,(R (R Z7755 u55 55) u119 119),Z3509,Z3509⟩⟩,⟨⟨(R u118 Z1137 118),Z5271,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1960 118),Z6366,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2678,Z7061,Z2678,Z2678⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4793,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1401,Z5564,Z1401,Z1401⟩,⟨Z2201,(R Z6734 u4 4),Z2201,Z2201⟩,⟨Z3054,(R (R Z7376 u37 37) u61 61),Z3054,Z3054⟩⟩,⟨⟨Z620,Z5067,Z620,Z620⟩,⟨Z1572,Z5787,Z1572,Z1572⟩,⟨Z2343,(R Z6850 u4 4),Z2343,Z2343⟩,⟨Z3337,(R Z7606 u37 37),Z3337,Z3337⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5186,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6074,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2482 112),Z6961,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3572,(R (R Z7791 u55 55) u119 119),Z3572,Z3572⟩⟩,⟨⟨(R u32 Z1209 32),Z5303,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2014,Z6512,Z2014,Z2014⟩,⟨(R u118 (R Z2785 u117 117) 118),Z7101,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z3830⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4887,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1426 32),Z5624,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2235,(R (R (R Z6775 u4 4) u55 55) u119 119),Z2235,Z2235⟩,⟨Z3147,Z7435,Z3147,Z3147⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5097,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1606 96),Z5849,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2378 112),(R (R (R Z6870 u4 4) u55 55) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3428,Z7690,Z3428,Z3428⟩⟩,⟨⟨Z993,Z5213,Z993,Z993⟩,⟨Z1826,(R Z6139 u37 37),Z1826,Z1826⟩,⟨(R u113 Z2556 113),Z6992,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3639,(R (R Z7817 u37 37) u61 61),Z3639,Z3639⟩⟩,⟨⟨Z1255,Z5339,Z1255,Z1255⟩,⟨(R u48 Z2047 48),Z6576,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2937 113),(R Z7136 u61 61),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26551 ok26551)
