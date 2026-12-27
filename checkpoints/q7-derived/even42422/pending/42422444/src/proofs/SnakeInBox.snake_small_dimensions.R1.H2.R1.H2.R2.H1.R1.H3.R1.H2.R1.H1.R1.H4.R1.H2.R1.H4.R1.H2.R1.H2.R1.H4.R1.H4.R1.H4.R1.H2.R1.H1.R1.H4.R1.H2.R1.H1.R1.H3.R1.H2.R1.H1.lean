import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s36350 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3326245) (lf 7453232284685629177876) (lf 2113540)) (node (lf 127004935774343) (lf 7896026202248525037592) (lf 127004935774343) (lf 127004935774343)) (node (lf 127008023060679) (lf 9150666019036560490540) (lf 127008023060679) (lf 127008023060679)) (node (lf 1056857) (lf 1044923634571608090) (lf 1056857) (lf 1056857))) (node (node (lf 13758603397) (lf 3440993) (lf 8781596017478249103382) (lf 13758603397)) (node (lf 96218744414351) (lf 7895963154052764991516) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906480331) (lf 9371909859828724056118) (lf 15906480331) (lf 15906480331)) (node (lf 1941739) (lf 945863684692525124) (lf 1941739) (lf 1941739))) (node (node (lf 954862087250813060) (lf 900827139535339566) (lf 93469495181348) (lf 954862087250813060)) (node (lf 3825655833) (lf 7379472335485979164702) (lf 3825655833) (lf 3825655833)) (node (lf 12544200349672429731860) (lf 9372081009808703979598) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 132507192107241) (lf 945838390622994440) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537361557) (lf 6420169582758764707864) (lf 127554758295656) (lf 10537361557)) (node (lf 12819325087) (lf 7600842277067709333544) (lf 12819325087) (lf 12819325087)) (node (lf 104575551798932480008470554) (lf 1157533965415399438) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105473) (lf 7453160223793056235534) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1351813) (lf 3424565) (lf 7748524305053594992660) (lf 1351813)) (node (lf 26940786647049) (lf 9150485864056349065240) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259970569) (lf 9150485876150976970798) (lf 57729259970569) (lf 57729259970569)) (node (lf 1712289) (lf 909817295487451172) (lf 1712289) (lf 1712289))) (node (node (lf 1216014783430770703) (lf 3285391) (lf 765703206453166106) (lf 1216014783430770703)) (node (lf 3288670225) (lf 6863008536317934354460) (lf 3288670225) (lf 3288670225)) (node (lf 131405666967751) (lf 9150566947541339553850) (lf 131405666967751) (lf 131405666967751)) (node (lf 1639371844329504812) (lf 1071965573770756166) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 118209782210711) (lf 7895891089861657165840) (lf 909817292601770020) (lf 118209782210711)) (node (lf 16711622809) (lf 7896026205547059920926) (lf 16711622809) (lf 16711622809)) (node (lf 14295802005) (lf 9372063014101892137072) (lf 14295802005) (lf 14295802005)) (node (lf 138555109966036) (lf 90167872618504) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 86441664369572614550765582) (lf 7822131139562495524888) (lf 945863681806843972) (lf 86441664369572614550765582)) (node (lf 1564861) (lf 8043600163634562908200) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 747686058761961492) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 738668412133474318) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852209157) (lf 3162439) (lf 8560027923010472411158) (lf 40133852209157)) (node (lf 129205167038635) (lf 8855401009271242670104) (lf 129205167038635) (lf 129205167038635)) (node (lf 50033081294923) (lf 9298239972726016966702) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876133) (lf 945847192018108454) (lf 1876133) (lf 1876133))) (node (node (lf 7600842271574581174406) (lf 3187075) (lf 882790197279359002) (lf 7600842271574581174406)) (node (lf 1523892) (lf 9150485866255372320796) (lf 1523892) (lf 1523892)) (node (lf 5436465225) (lf 9150548940839411433544) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574767) (lf 115459526410322) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 972865490711134356) (lf 7895963147455695224848) (lf 7453367402570055188518) (lf 972865490711134356)) (node (lf 4094124085) (lf 7600959365160463040542) (lf 4094124085) (lf 4094124085)) (node (lf 118211661586583) (lf 90170758299656) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 909834881834975240) (lf 2039929) (lf 2039929))) (node (node (lf 1319057) (lf 7895963151853741735960) (lf 945866980341727306) (lf 1319057)) (node (lf 1614019) (lf 9371846801737359360040) (lf 1614019) (lf 1614019)) (node (lf 16980353237) (lf 141297177247764) (lf 16980353237) (lf 16980353237)) (node (lf 3211535) (lf 7748542316153569624078) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11476885643) (lf 3391821) (lf 1071950179869769750) (lf 11476885643)) (node (lf 15906218155) (lf 7379409283991684235292) (lf 15906218155) (lf 15906218155)) (node (lf 1679437) (lf 7896107283534492270646) (lf 1679437) (lf 1679437)) (node (lf 1621361843598065704) (lf 115460130742354) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 29139004497941) (lf 878294296514854936) (lf 1071941381629263898) (lf 29139004497941)) (node (lf 103915996881045) (lf 9371927859933582409756) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027399313) (lf 9298140910026889052236) (lf 14027399313) (lf 14027399313)) (node (lf 140203773452495) (lf 909805195020582920) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 120407060603019) (lf 8043681215233716191248) (lf 945864784808132678) (lf 120407060603019)) (node (lf 16980091061) (lf 8043735266125826129950) (lf 16980091061) (lf 16980091061)) (node (lf 14564384981) (lf 141303216979976) (lf 14564384981) (lf 14564384981)) (node (lf 138554170359994) (lf 1062964968028782600) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 1026919682631073957) (lf 7822203197156533583896) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 117111747289221) (lf 9372080988917983051816) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967070927) (lf 1157554856673509398) (lf 14967070927) (lf 14967070927)) (node (lf 3424537) (lf 8707538824106122330132) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138823) (lf 3260711) (lf 882798995385647124) (lf 1138823)) (node (lf 127005875298439) (lf 9297978751853001097240) (lf 127005875298439) (lf 127005875298439)) (node (lf 118211393151111) (lf 9372080991117006307372) (lf 118211393151111) (lf 118211393151111)) (node (lf 1827033) (lf 1071945232335880218) (lf 1827033) (lf 1827033))) (node (node (lf 918820095555354756) (lf 3539297) (lf 8781713111068560949270) (lf 918820095555354756)) (node (lf 7010555477762724118670) (lf 7379472334386467536924) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15906611405) (lf 9372080996614564446262) (lf 15906611405) (lf 15906611405)) (node (lf 16040943819) (lf 1157554859760517188) (lf 16040943819) (lf 16040943819))) (node (node (lf 47830836387863) (lf 1080973874818842696) (lf 8707745998485074772004) (lf 47830836387863)) (node (lf 3825541145) (lf 6862972508620426952734) (lf 3825541145) (lf 3825541145)) (node (lf 14564368595) (lf 9372026969911710318676) (lf 14564368595) (lf 14564368595)) (node (lf 132507057660081) (lf 738675003700232200) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14832345237) (lf 7600761203478323494936) (lf 7453376426261984362564) (lf 14832345237)) (node (lf 17114325175) (lf 6715425583125804515368) (lf 17114325175) (lf 17114325175)) (node (lf 121510733439131) (lf 1044923633766301710) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056881) (lf 675618017350172686) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 8707908119275567382548) (lf 13221798021)) (node (lf 101716168335525) (lf 8855355973274968883224) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614661) (lf 9371864819434403758126) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876163) (lf 1157552658589745188) (lf 1876163) (lf 1876163))) (node (node (lf 96217938927759) (lf 3441009) (lf 747682208457998362) (lf 96217938927759)) (node (lf 11879702697) (lf 9371765730346996776988) (lf 11879702697) (lf 11879702697)) (node (lf 113813078204559) (lf 9372080998813587701818) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307900154029) (lf 945866983227408458) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 963870386419859607) (lf 7379400270195359711248) (lf 8707908128071660404772) (lf 963870386419859607)) (node (lf 1548475) (lf 9297978755151535980574) (lf 1548475) (lf 1548475)) (node (lf 52232641470487) (lf 88520216551438) (lf 52232641470487) (lf 52232641470487)) (node (lf 138553767657652) (lf 1044926379994693640) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 8191075032088930599054) (lf 9150296712871999160344) (lf 1071964471373447236) (lf 8191075032088930599054)) (node (lf 2105535) (lf 7379535391378320605224) (lf 2105535) (lf 2105535)) (node (lf 6241869853) (lf 882794047583322132) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 891806194237751310) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926016521) (lf 3293511) (lf 765703206184730646) (lf 40134926016521)) (node (lf 1053937981860438154) (lf 9371927857734559154200) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 181425459003467) (lf 9372080992216517935150) (lf 181425459003467) (lf 181425459003467)) (node (lf 15638257831) (lf 1157554857747251238) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361898505) (lf 3416479) (lf 7748542322750639390746) (lf 44531361898505)) (node (lf 1387141674337476628) (lf 9298077833243826683932) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 5436448785) (lf 9372026963314640552008) (lf 5436448785) (lf 5436448785)) (node (lf 1648386740367253550) (lf 1157555961688080488) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 1269787) (lf 7600842263873569800208) (lf 909818392113397798) (lf 1269787)) (node (lf 4094074925) (lf 9150485867354883948574) (lf 4094074925) (lf 4094074925)) (node (lf 972895731106496662) (lf 107762944606216) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16712016089) (lf 107760058925064) (lf 16712016089) (lf 16712016089))) (node (node (lf 1315079681447624741) (lf 9297915701458217795608) (lf 1071967769908330570) (lf 1315079681447624741)) (node (lf 1613893) (lf 7896134297435675148328) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 93469294116886) (lf 1826911) (lf 1826911)) (node (lf 3440913) (lf 8707809036785230168078) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11611021451) (lf 3277139) (lf 7748515298953851863062) (lf 11611021451)) (node (lf 15906218149) (lf 8043492070646436053020) (lf 15906218149) (lf 15906218149)) (node (lf 59928820162629) (lf 9371846809433940754486) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108474212521) (lf 141302814818408) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10182836931263069331460) (lf 900827138058944536) (lf 7453232293481722200100) (lf 10182836931263069331460)) (node (lf 34638307581975) (lf 6346436652957855711262) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839167571) (lf 9298276018015710412876) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017742) (lf 1071934784021839880) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 837756402579759242) (lf 9298077826646756917264) (lf 108863060623430) (lf 837756402579759242)) (node (lf 4228341815) (lf 8855419026968287068190) (lf 4228341815) (lf 4228341815)) (node (lf 14564368585) (lf 1157506477624295438) (lf 14564368585) (lf 14564368585)) (node (lf 1711438235534327868) (lf 1071984262045827080) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 1368103) (lf 9150368770466037219352) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 7527172396562072010796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587351) (lf 141297311465494) (lf 17114587351) (lf 17114587351)) (node (lf 3277083) (lf 7453178241490100633620) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1089541) (lf 3375405) (lf 1044928581971279892) (lf 1089541)) (node (lf 1035927981128999046) (lf 7896044216647034552344) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8486430125394151096454) (lf 9371765740242601426990) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1810649) (lf 747687708901818404) (lf 1810649) (lf 1810649))) (node (node (lf 918828892453732484) (lf 3342697) (lf 7231862351899992031258) (lf 918828892453732484)) (node (lf 8781505959783715618958) (lf 9371720694350722990108) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 43435743043599) (lf 9150485882748046737466) (lf 43435743043599) (lf 43435743043599)) (node (lf 15772246187) (lf 141300398473284) (lf 15772246187) (lf 15772246187))) (node (node (lf 1252047977422454807) (lf 1144052856904466556) (lf 7748524313849688014884) (lf 1252047977422454807)) (node (lf 12416639145) (lf 7895990176750040891422) (lf 12416639145) (lf 12416639145)) (node (lf 121510330785941) (lf 9372026971011221946454) (lf 121510330785941) (lf 121510330785941)) (node (lf 974931) (lf 945840589646282760) (lf 974931) (lf 974931))) (node (node (lf 34636696870935) (lf 6346391613663047041048) (lf 891820486278299716) (lf 34636696870935)) (node (lf 9371806279240076607646) (lf 7896017203845363302440) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967070931) (lf 1157555955648282638) (lf 14967070931) (lf 14967070931)) (node (lf 2105585) (lf 8707556835206096961550) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 765696609114865686) (lf 11208417415)) (node (lf 828759099802173604) (lf 7896134288639582126104) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 128107668906183) (lf 9150512897748741242926) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906709733) (lf 90170758971428) (lf 15906709733) (lf 15906709733))) (node (node (lf 113811198697611) (lf 3252619) (lf 945849390571601946) (lf 113811198697611)) (node (lf 11879686289) (lf 7822257242551085383708) (lf 11879686289) (lf 11879686289)) (node (lf 122609439662223) (lf 9371864833728054919240) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104127393965) (lf 1071967772794011722) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 31337759301653) (lf 6198817656675055681552) (lf 882798996593606694) (lf 31337759301653)) (node (lf 12819325083) (lf 7822257243650597011486) (lf 12819325083) (lf 12819325083)) (node (lf 65427317907479) (lf 141303082745889) (lf 65427317907479) (lf 65427317907479)) (node (lf 8121147447) (lf 108863060230152) (lf 8121147447) (lf 8121147447))) (node (node (lf 1318945) (lf 6420223625954293252120) (lf 909835984299442246) (lf 1318945)) (node (lf 2105533) (lf 8043618178033072422952) (lf 2105533) (lf 2105533)) (node (lf 8389369933) (lf 1157536164841340948) (lf 8389369933) (lf 8389369933)) (node (lf 3514795) (lf 1062942980078141454) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205152083657170948) (lf 3539273) (lf 8707610882799672016918) (lf 9740205152083657170948)) (node (lf 59927477723173) (lf 9372062965723380514840) (lf 59927477723173) (lf 59927477723173)) (node (lf 129207314784459) (lf 7896107282434980642868) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071984270166769830) (lf 141298385207334) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 82209907429036952849072136) (lf 3539325) (lf 909811795043631130) (lf 82209907429036952849072136)) (node (lf 12416622741) (lf 7896161312436369653788) (lf 12416622741) (lf 12416622741)) (node (lf 14027448525) (lf 8855365009061525962828) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735783) (lf 141303082827884) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 50031738740763) (lf 7379508356586416799760) (lf 891820489767960644) (lf 50031738740763)) (node (lf 8389107757) (lf 9298077834343338311710) (lf 8389107757) (lf 8389107757)) (node (lf 5973401685) (lf 111061479538696) (lf 5973401685) (lf 5973401685)) (node (lf 16980467931) (lf 1062958370958917640) (lf 16980467931) (lf 16980467931))) (node (node (lf 99517413531813) (lf 7527046284777389129752) (lf 1062964968700084306) (lf 99517413531813)) (node (lf 1459212463588810756) (lf 8855401018067335692328) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 6376087583) (lf 891801246972297238) (lf 6376087583) (lf 6376087583)) (node (lf 3277077) (lf 8781695092272004923406) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13758734475) (lf 3424597) (lf 7453376400973216923670) (lf 13758734475)) (node (lf 34637770711055) (lf 9371657643955939688476) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082885) (lf 7896134305132256542774) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835670185) (lf 141303217471598) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 99516071190661) (lf 878294296783290396) (lf 747687706016137252) (lf 99516071190661)) (node (lf 12416639143) (lf 6862945487022662680606) (lf 12416639143) (lf 12416639143)) (node (lf 120410953392339) (lf 8855401038958056620110) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372026984762097385646) (lf 747678904554258440) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 981886983952621706) (lf 8855364976076177129488) (lf 1071967773397991498) (lf 981886983952621706)) (node (lf 4228309039) (lf 9150666011339979096094) (lf 4228309039) (lf 4228309039)) (node (lf 14564270233) (lf 738678859104550926) (lf 14564270233) (lf 14564270233)) (node (lf 2089087) (lf 6051198666989325418510) (lf 2089087) (lf 2089087))) (node (node (lf 161631296618535) (lf 7379508360984463310872) (lf 161631296618535) (lf 161631296618535)) (node (lf 47834058006599) (lf 9150503889449974857772) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587295) (lf 93469294149658) (lf 17114587295) (lf 17114587295)) (node (lf 3473693) (lf 765702106538868756) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 2483200005) (lf 3506477) (lf 7453367392674450538516) (lf 2483200005)) (node (lf 31338833174565) (lf 7822320290746845429784) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453701) (lf 7822320302841473335342) (lf 44535120453701) (lf 44535120453701)) (node (lf 1777873) (lf 882795697723179044) (lf 1777873) (lf 1777873))) (node (node (lf 43433863553039) (lf 3309933) (lf 8560027925209495666714) (lf 43433863553039)) (node (lf 3288719377) (lf 7895990175650529263644) (lf 3288719377) (lf 3288719377)) (node (lf 100949364644900102929465358) (lf 9371864826031473524794) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722466349) (lf 1157540566243360838) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 100615582834823) (lf 6715299469142098378768) (lf 7748542328248197529636) (lf 100615582834823)) (node (lf 12416622745) (lf 7379508364282998194206) (lf 12416622745) (lf 12416622745)) (node (lf 14564368581) (lf 9298239996915272777818) (lf 14564368581) (lf 14564368581)) (node (lf 16980418773) (lf 882795691481792520) (lf 16980418773) (lf 16980418773))) (node (node (lf 52231030431771) (lf 6862900447727854010392) (lf 909834884787814468) (lf 52231030431771)) (node (lf 499769) (lf 7379517376979811090472) (lf 499769) (lf 499769)) (node (lf 120410684874907) (lf 725164212334313492) (lf 120410684874907) (lf 120410684874907)) (node (lf 3219847) (lf 7305649321597894688782) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13745036271621) (lf 3195205) (lf 765702106673086486) (lf 13745036271621)) (node (lf 1044936280432255142) (lf 9298086838244058185752) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1044953874296258756) (lf 8855401021365870575662) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1941733) (lf 882796797234806822) (lf 1941733) (lf 1941733))) (node (node (lf 6420178585566483398790) (lf 3449251) (lf 93468824092698) (lf 6420178585566483398790)) (node (lf 16174686353) (lf 9297996768450533867548) (lf 16174686353) (lf 16174686353)) (node (lf 8781587041621250719886) (lf 7896161336625625464904) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9298226494919463764140) (lf 1044950573076250706) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 84628054252200188107210772) (lf 7895918111459421437968) (lf 1044928583179239462) (lf 84628054252200188107210772)) (node (lf 1532075) (lf 9150422816960100646942) (lf 1532075) (lf 1532075)) (node (lf 119311441748119) (lf 141297176444936) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 129753781469192) (lf 8523800663) (lf 8523800663))) (node (node (lf 270353) (lf 7379454317788934766616) (lf 8781713137456840015942) (lf 270353)) (node (lf 1450145) (lf 7896107275837910876200) (lf 1450145) (lf 1450145)) (node (lf 14832853197) (lf 1157552657516003348) (lf 14832853197) (lf 14832853197)) (node (lf 3211529) (lf 882783600209592334) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1663115) (lf 3260747) (lf 909820593284136982) (lf 1663115)) (node (lf 130304007577771) (lf 6420178592157042720796) (lf 130304007577771) (lf 130304007577771)) (node (lf 8043708269824413548682) (lf 9372026952319524274228) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129453998121) (lf 141300533116998) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 114910844559503) (lf 3506559) (lf 945840592062660634) (lf 114910844559503)) (node (lf 1548469) (lf 9371909845535072895004) (lf 1548469) (lf 1548469)) (node (lf 14027432137) (lf 8855401037858544992332) (lf 14027432137) (lf 14027432137)) (node (lf 132507191861423) (lf 738668406630367240) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 87421711769739) (lf 8043618164838932889616) (lf 1062957275608350788) (lf 87421711769739)) (node (lf 12685107357) (lf 8855364983772758523934) (lf 12685107357) (lf 12685107357)) (node (lf 5973385241) (lf 141302814277640) (lf 5973385241) (lf 5973385241)) (node (lf 15772377275) (lf 1062960569982205960) (lf 15772377275) (lf 15772377275))) (node (node (lf 125906229469349) (lf 6862972505321892069400) (lf 125906229469349) (lf 125906229469349)) (node (lf 112713432342661) (lf 9298239969427482083368) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523604047) (lf 945844442500841494) (lf 8523604047) (lf 8523604047)) (node (lf 3277079) (lf 6051207677487115059220) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11611119761) (lf 3359067) (lf 7748542320551616135190) (lf 11611119761)) (node (lf 97318524510375) (lf 6715371533333206204444) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886871749) (lf 7896161326730020814902) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150634525732254580904) (lf 891820489163980868) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 117110136283269) (lf 878294296917508126) (lf 945849391242690596) (lf 117110136283269)) (node (lf 105015642742935) (lf 7895963155152276619294) (lf 105015642742935) (lf 105015642742935)) (node (lf 119861130453186) (lf 9298239990318203011150) (lf 119861130453186) (lf 119861130453186)) (node (lf 62129856946257) (lf 945837291111350280) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10478020867438799962132) (lf 9372062961325334003728) (lf 1071972171444502610) (lf 10478020867438799962132)) (node (lf 8523341871) (lf 9372080983420424912926) (lf 8523341871) (lf 8523341871)) (node (lf 51133398212635) (lf 141298653839374) (lf 51133398212635) (lf 51133398212635)) (node (lf 17114718431) (lf 8707529813608332689422) (lf 17114718431) (lf 17114718431))) (node (node (lf 96218610196615) (lf 7379517368183718068248) (lf 96218610196615) (lf 96218610196615)) (node (lf 179226167328839) (lf 7896161321232462676012) (lf 179226167328839) (lf 179226167328839)) (node (lf 761945) (lf 891801247240732698) (lf 761945) (lf 761945)) (node (lf 3178789) (lf 8560027921910960783380) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 1106053) (lf 3162407) (lf 8560036929110215540756) (lf 1106053)) (node (lf 100617059360903) (lf 8043600154838469885976) (lf 100617059360903) (lf 100617059360903)) (node (lf 118210990497927) (lf 9372026947921477763116) (lf 118210990497927) (lf 118210990497927)) (node (lf 729121) (lf 1157552657918656538) (lf 729121) (lf 729121))) (node (node (lf 13758734469) (lf 3473761) (lf 945838393039405078) (lf 13758734469)) (node (lf 131403384971431) (lf 8043537106642709839900) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027432133) (lf 9150666024534118629430) (lf 14027432133) (lf 14027432133)) (node (lf 15906726091) (lf 1157540566109143108) (lf 15906726091) (lf 15906726091))) (node (node (lf 954862087519248516) (lf 1144021519950659638) (lf 7305793448880598712356) (lf 954862087519248516)) (node (lf 8120639543) (lf 7527046288075924013086) (lf 8120639543) (lf 8120639543)) (node (lf 12544200348022960848916) (lf 9298122900026426048596) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507192107185) (lf 1044917583901540360) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 103914386186389) (lf 6715317487938654404632) (lf 1071986465095663724) (lf 103914386186389)) (node (lf 17114325179) (lf 7895990182247599030312) (lf 17114325179) (lf 17114325179)) (node (lf 12765570287955625000986) (lf 909815644944941070) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 1056895) (lf 7748308128972945932302) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1613957) (lf 3359031) (lf 891794097999233044) (lf 1613957)) (node (lf 57727112224777) (lf 9298059816646293913624) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 7600977388355065577518) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9445732885817342951584) (lf 1157536165915082788) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 87420906365063) (lf 3342703) (lf 7231871359099246788634) (lf 87420906365063)) (node (lf 7583703081) (lf 7379517370382741323804) (lf 7583703081) (lf 7583703081)) (node (lf 114912858267791) (lf 9298140900131284402234) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429788193594314162220) (lf 1157555959406379078) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 118209782145159) (lf 5829873768000938803216) (lf 8707809048879858073636) (lf 118209782145159)) (node (lf 1531963) (lf 8043600158137004769310) (lf 1531963) (lf 1531963)) (node (lf 8117540287063797563540) (lf 9372081028500401651824) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 138555109966004) (lf 93469628743688) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 122608365592731) (lf 7895918115857467949080) (lf 8707908145663846449220) (lf 122608365592731)) (node (lf 1564857) (lf 8855256902879259574312) (lf 1564857) (lf 1564857)) (node (lf 6241869909) (lf 1157516373631746068) (lf 6241869909) (lf 6241869909)) (node (lf 3293443) (lf 7453232281387094294542) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40134925950981) (lf 3211591) (lf 8707601875600417259542) (lf 40134925950981)) (node (lf 129205167055019) (lf 9150548914451132366872) (lf 129205167055019) (lf 129205167055019)) (node (lf 1486237360290627659) (lf 9372026949020989390894) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15369543845) (lf 1044926383820439590) (lf 15369543845) (lf 15369543845))) (node (node (lf 7600842271574514024582) (lf 3219847) (lf 7453376403172240179226) (lf 7600842271574514024582)) (node (lf 1523894) (lf 9371846795140289593372) (lf 1523894) (lf 1523894)) (node (lf 7583965263) (lf 9298122893429356281928) (lf 7583965263) (lf 7583965263)) (node (lf 62129856700463) (lf 141301337997394) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7969822190145161576596) (lf 7527046280379342618640) (lf 7748515307749944885286) (lf 7969822190145161576596)) (node (lf 4094124077) (lf 7822320294045380313118) (lf 4094124077) (lf 4094124077)) (node (lf 999917878962176198) (lf 91270269943816) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 13872528070710259286072) (lf 945863679390810120) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1351717) (lf 8043537104443686584344) (lf 8707908148962381332554) (lf 1351717)) (node (lf 1630403) (lf 8855355982071061905448) (lf 1630403) (lf 1630403)) (node (lf 14832803997) (lf 1157509776696098838) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 8560199055398266290190) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13624369291) (lf 3457357) (lf 93468555657238) (lf 13624369291)) (node (lf 11879686309) (lf 7600770212876601507868) (lf 11879686309) (lf 11879686309)) (node (lf 59928820162635) (lf 8043681236124437119030) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905372803303) (lf 115460130480210) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 46731190542357) (lf 878297595049787416) (lf 765703207124254756) (lf 46731190542357)) (node (lf 12148056213) (lf 9372026939125384740892) (lf 12148056213) (lf 12148056213)) (node (lf 16174948497) (lf 9150666036628746534988) (lf 16174948497) (lf 16174948497)) (node (lf 140203773452463) (lf 945833992576417800) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 120409073885339) (lf 9150485859658302554128) (lf 1044943976610463814) (lf 120409073885339)) (node (lf 12684992669) (lf 8855401012569777553438) (lf 12684992669) (lf 12684992669)) (node (lf 14564384969) (lf 10805493768) (lf 14564384969) (lf 14564384969)) (node (lf 139653681987770) (lf 1071972167417741320) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 1026915284316102788) (lf 7895990173451506008088) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 125907840311429) (lf 9371765739143089799212) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114587355) (lf 1071945232067444758) (lf 17114587355) (lf 17114587355)) (node (lf 3490073) (lf 6051225691885624573972) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 891806194640404500) (lf 1597575)) (node (lf 819750800968704134) (lf 9371765728147973521432) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 127008023044231) (lf 7379508373079091216430) (lf 127008023044231) (lf 127008023044231)) (node (lf 1827025) (lf 1157555956453589018) (lf 1827025) (lf 1827025))) (node (node (lf 918828891648376964) (lf 3178857) (lf 1062931983351250966) (lf 918828891648376964)) (node (lf 8781505959783715651750) (lf 7527046286976412385308) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132676) (lf 7822320309438543102010) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943787) (lf 1071964474259128388) (lf 16040943787) (lf 16040943787))) (node (node (lf 47832447000599) (lf 1117004870861127756) (lf 8781532974780047196196) (lf 47832447000599)) (node (lf 8120639529) (lf 7379481342685233922078) (lf 8120639529) (lf 8120639529)) (node (lf 119311307530389) (lf 9372081013107238862932) (lf 119311307530389) (lf 119311307530389)) (node (lf 9445818464107209818288) (lf 93468823339016) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 8117414157133615939732) (lf 7895909108658213191704) (lf 7748524331441874059332) (lf 8117414157133615939732)) (node (lf 12819226783) (lf 7379508369780556333096) (lf 12819226783) (lf 12819226783)) (node (lf 14832853195) (lf 1157552657113350158) (lf 14832853195) (lf 14832853195)) (node (lf 2105599) (lf 765696608577994766) (lf 2105599) (lf 2105599)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 1044916485330108436) (lf 10134610055)) (node (lf 128104447402149) (lf 9298077831044803428376) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502125765) (lf 7896134300734210031662) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925351) (lf 1062939682818326564) (lf 1925351) (lf 1925351))) (node (node (lf 113810124972175) (lf 3457393) (lf 882798995788300314) (lf 113810124972175)) (node (lf 11879702673) (lf 7379535384781250838556) (lf 11879702673) (lf 11879702673)) (node (lf 122609439694991) (lf 8855355999663247949896) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507057627309) (lf 1157540566511796298) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 963870386017198214) (lf 7526974222785304559632) (lf 8781695104366632828964) (lf 963870386017198214)) (node (lf 12685107371) (lf 9371765731446508404766) (lf 12685107371) (lf 12685107371)) (node (lf 65426781003847) (lf 88520619204628) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135043460841767092) (lf 1062940778772611080) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 8191210140627843104918) (lf 9297870665461944008728) (lf 7748542346939895201862) (lf 8191210140627843104918)) (node (lf 1548473) (lf 7527109343968265453608) (lf 1548473) (lf 1548473)) (node (lf 6241820749) (lf 1157532866306408468) (lf 6241820749) (lf 6241820749)) (node (lf 3416479) (lf 909820592747266062) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40134926082057) (lf 3342663) (lf 7231871356900223533078) (lf 40134926082057)) (node (lf 1053944578930204810) (lf 9150666008041444212760) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 181425459019851) (lf 9371765743541136310324) (lf 181425459019851) (lf 181425459019851)) (node (lf 16040911047) (lf 1071947981584711718) (lf 16040911047) (lf 16040911047))) (node (node (lf 44533509398537) (lf 3441021) (lf 8560199061995336056858) (lf 44533509398537)) (node (lf 1387141674136010772) (lf 9371864809538799108124) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 7583965257) (lf 9298276015816687157320) (lf 7583965257) (lf 7583965257)) (node (lf 1648379043718479918) (lf 127554154315880) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 32437673631771) (lf 7895990169053459496976) (lf 8707809049979369701414) (lf 32437673631771)) (node (lf 4094074909) (lf 9298059819944828796958) (lf 4094074909) (lf 4094074909)) (node (lf 999917878962077846) (lf 141300398063624) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1153058409375531192) (lf 909835981346619400) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1315075283132653572) (lf 9371702677753190219800) (lf 8707908153360427843666) (lf 1315075283132653572)) (node (lf 46734412161093) (lf 8855364989270316662824) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087639) (lf 141298653904918) (lf 6376087639) (lf 6376087639)) (node (lf 3457297) (lf 8781596013080202592270) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13758505099) (lf 3342675) (lf 8707745990788493377558) (lf 13758505099)) (node (lf 15906349229) (lf 8855148809891132719132) (lf 15906349229) (lf 15906349229)) (node (lf 59929625468997) (lf 8855355989767643299894) (lf 59929625468997) (lf 59929625468997)) (node (lf 136905372803273) (lf 129753781903468) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10182981059645284720644) (lf 927848735823216664) (lf 7748380198661611896868) (lf 10182981059645284720644)) (node (lf 65425170161687) (lf 6420223629252828135454) (lf 65425170161687) (lf 65425170161687)) (node (lf 6107603027) (lf 9372062994310682837068) (lf 6107603027) (lf 6107603027)) (node (lf 9372026984762366017710) (lf 78073244532744) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 981871590655615114) (lf 9371864802941729341456) (lf 945866983831388234) (lf 981871590655615114)) (node (lf 4228341807) (lf 9150566932148176764958) (lf 4228341807) (lf 4228341807)) (node (lf 16711885013) (lf 725162012908371982) (lf 16711885013) (lf 16711885013)) (node (lf 14020102025498287898684) (lf 127551268519944) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 30239724216359) (lf 9297942723055982067736) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670170696942895236) (lf 9371846803936382615596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967038111) (lf 738678859909857306) (lf 14967038111) (lf 14967038111)) (node (lf 3375389) (lf 7748326146669990330388) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1409359877) (lf 3391789) (lf 1062942980480794644) (lf 1409359877)) (node (lf 1035927981531652230) (lf 8043618169236979400728) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8486466154191170060422) (lf 8043618181331607306286) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1810641) (lf 1157516374705487908) (lf 1810641) (lf 1810641))) (node (node (lf 1171471) (lf 3178861) (lf 7305649328194964455450) (lf 1171471)) (node (lf 8781505959233624260750) (lf 6862972507520915324956) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197556239) (lf 8043699252721969889338) (lf 61028197556239) (lf 61028197556239)) (node (lf 1941613) (lf 909835987185123398) (lf 1941613) (lf 1941613))) (node (node (lf 1252047979033067543) (lf 5756068777307456864272) (lf 8707755005684329529380) (lf 1252047979033067543)) (node (lf 12416639129) (lf 8043564129339985739806) (lf 12416639129) (lf 12416639129)) (node (lf 14295916741) (lf 9298276023513268551766) (lf 14295916741) (lf 14295916741)) (node (lf 16980582613) (lf 84670314397704) (lf 16980582613) (lf 16980582613))) (node (node (lf 52228882915351) (lf 6420178589958019465240) (lf 7748542345840383574084) (lf 52228882915351)) (node (lf 516157) (lf 8043591156435308150824) (lf 516157) (lf 516157)) (node (lf 14967070923) (lf 88520216461326) (lf 14967070923) (lf 14967070923)) (node (lf 3162371) (lf 693632415859687438) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 7231817313704694988822) (lf 13355901063)) (node (lf 8560118009301034123428) (lf 8043708241229526974488) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443769540) (lf 9298086850338686091310) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908965) (lf 141298250989604) (lf 1908965) (lf 1908965))) (node (node (lf 96217938911367) (lf 3375481) (lf 1044928582373933082) (lf 96217938911367)) (node (lf 16174686381) (lf 8043618171436002656284) (lf 16174686381) (lf 16174686381)) (node (lf 131405532684431) (lf 8855365006862502707272) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298240007368016167116) (lf 1157555959674814538) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 48929945346069) (lf 6862900443329807499280) (lf 891806195848364070) (lf 48929945346069)) (node (lf 1564859) (lf 7896044219945569435678) (lf 1564859) (lf 1564859)) (node (lf 65426780905495) (lf 88520215609352) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511255) (lf 111062083518472) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 270367) (lf 6641584554839210524696) (lf 8560235114981610897478) (lf 270367)) (node (lf 1515697) (lf 7527172394363048755240) (lf 1515697) (lf 1515697)) (node (lf 6241755165) (lf 945844442366623764) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 1071950179332898830) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1171595) (lf 3162443) (lf 747680009434742806) (lf 1171595)) (node (lf 1351112876781576228) (lf 9372080980121890029592) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 129207314800843) (lf 8043681235024925491252) (lf 129207314800843) (lf 129207314800843)) (node (lf 1908841) (lf 107763549347908) (lf 1908841) (lf 1908841))) (node (node (lf 10035389090458612408328) (lf 3359103) (lf 8560235090792355086362) (lf 10035389090458612408328)) (node (lf 1515701) (lf 8043735265026314502172) (lf 1515701) (lf 1515701)) (node (lf 14027448521) (lf 9298086866831360507980) (lf 14027448521) (lf 14027448521)) (node (lf 132507192058063) (lf 130852689199214) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1270046982769180699) (lf 7896026197850478526480) (lf 909834888277475396) (lf 1270046982769180699)) (node (lf 8389107741) (lf 9371864810638310735902) (lf 8389107741) (lf 8389107741)) (node (lf 8120901719) (lf 141300800765960) (lf 8120901719) (lf 8120901719)) (node (lf 16980467899) (lf 1071965570347876360) (lf 16980467899) (lf 16980467899))) (node (node (lf 95119098552453) (lf 9371720692151699734552) (lf 1071972167954841682) (lf 95119098552453)) (node (lf 1459212463857246212) (lf 9150548923247225389096) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 6376054863) (lf 1157533965952270358) (lf 6376054863) (lf 6376054863)) (node (lf 3293461) (lf 1044913186795225102) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10537279621) (lf 3490133) (lf 7748524306153106620438) (lf 10537279621)) (node (lf 61026049777679) (lf 6346436651858344083484) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323595) (lf 8855364996966898057270) (lf 130306155323595) (lf 130306155323595)) (node (lf 9150666052579048063176) (lf 11409473569) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 117108257235077) (lf 878304192388087836) (lf 882798996459388964) (lf 117108257235077)) (node (lf 12416639127) (lf 7379454321087469649950) (lf 12416639127) (lf 12416639127)) (node (lf 981902380739748034) (lf 9150548944137946316878) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9372022478413690945710) (lf 93468420636680) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1286173) (lf 8043744265628499492880) (lf 111062083878986) (lf 1286173)) (node (lf 4228309023) (lf 9372026940224896368670) (lf 4228309023) (lf 4228309023)) (node (lf 16711884953) (lf 747686058359308302) (lf 16711884953) (lf 16711884953)) (node (lf 14093889002893308837950) (lf 765693310043062286) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 161631833489447) (lf 7600869289869380583448) (lf 161631833489447) (lf 161631833489447)) (node (lf 1468220762757857351) (lf 9371864818334892130348) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778329) (lf 141298653937690) (lf 778329) (lf 778329)) (node (lf 3490077) (lf 7231862348601457147924) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 4630683653) (lf 3359023) (lf 7748515297854340235284) (lf 4630683653)) (node (lf 22542605918217) (lf 7896107267041817853976) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 7896107279136445759534) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105561) (lf 882795695575695396) (lf 2105561) (lf 2105561))) (node (node (lf 43433863667727) (lf 3342701) (lf 8707601877799440515098) (lf 43433863667727)) (node (lf 7583703087) (lf 8043564128240474112028) (lf 7583703087) (lf 7583703087)) (node (lf 100949364644900102929432590) (lf 8043735281518988918842) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792233005) (lf 1044943976006484038) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118207768879239) (lf 6862873421732043227152) (lf 8560199067492894195748) (lf 118207768879239)) (node (lf 16711622837) (lf 8043591150937750011934) (lf 16711622837) (lf 16711622837)) (node (lf 119311307415701) (lf 9372026973210245202010) (lf 119311307415701) (lf 119311307415701)) (node (lf 16980418741) (lf 909817289648668680) (lf 16980418741) (lf 16980418741))) (node (node (lf 34636696838159) (lf 7379409281792660979736) (lf 8560235113882099269700) (lf 34636696838159)) (node (lf 499761) (lf 7600878305864728363048) (lf 499761) (lf 499761)) (node (lf 14698569883) (lf 1157509776561881108) (lf 14698569883) (lf 14698569883)) (node (lf 3227907) (lf 7453223274187839537166) (lf 3227907) (lf 3227907)))) (node (node (node (lf 22541129293829) (lf 3227973) (lf 7231862349700968775702) (lf 22541129293829)) (node (lf 1044936280432255140) (lf 9371873814539030609944) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1044953874766045382) (lf 9150548926545760272430) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15906676933) (lf 1157532867514368038) (lf 15906676933) (lf 15906676933))) (node (node (lf 7600770206283894702214) (lf 3473785) (lf 7453367395972985421850) (lf 7600770206283894702214)) (node (lf 12550856885) (lf 9371783744745506291740) (lf 12550856885) (lf 12550856885)) (node (lf 8781650092566125297806) (lf 9150539933640156676168) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298240007367613317292) (lf 1157552661676752978) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 84628054252200188107210760) (lf 8043492064049366286352) (lf 1062942981688754214) (lf 84628054252200188107210760)) (node (lf 1532059) (lf 9297996769550045495326) (lf 1532059) (lf 1532059)) (node (lf 119311441649815) (lf 88520752545800) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800631) (lf 130853293113352) (lf 8523800631) (lf 8523800631))) (node (node (lf 1319071) (lf 7527028270378879615000) (lf 1071965570885075014) (lf 1319071)) (node (lf 2105521) (lf 8043681228427855724584) (lf 2105521) (lf 2105521)) (node (lf 16980353243) (lf 1157554856539291668) (lf 16980353243) (lf 16980353243)) (node (lf 3260681) (lf 7748524301755060109326) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10403045515) (lf 3293515) (lf 945849390303166486) (lf 10403045515)) (node (lf 11611234469) (lf 6641539521041959993372) (lf 11611234469) (lf 11611234469)) (node (lf 8634004080183119200394) (lf 9372080995515052818484) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500509225) (lf 111062084231242) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 936845490254913678) (lf 3539327) (lf 8707908122574102265882) (lf 936845490254913678)) (node (lf 12148056213) (lf 8855419025868775440412) (lf 12148056213) (lf 12148056213)) (node (lf 16174948557) (lf 9150548943038434689100) (lf 16174948557) (lf 16174948557)) (node (lf 140203773485263) (lf 93468017934344) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 102815008792731) (lf 7600959357463881646096) (lf 1071964474863108164) (lf 102815008792731)) (node (lf 16980091067) (lf 9150512888952648220702) (lf 16980091067) (lf 16980091067)) (node (lf 8120901705) (lf 129753177489416) (lf 8120901705) (lf 8120901705)) (node (lf 139654890078426) (lf 1071967769371164680) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 99517413499013) (lf 7379481339386699038744) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377215173) (lf 9372026945722454507560) (lf 125908377215173) (lf 125908377215173)) (node (lf 6375989279) (lf 1044923634303172630) (lf 6375989279) (lf 6375989279)) (node (lf 3293463) (lf 765694409957359636) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13758603409) (lf 3318163) (lf 909809596020375574) (lf 13758603409)) (node (lf 97318524477583) (lf 6862945485923151052828) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980293) (lf 9371900852629469298742) (lf 13758980293) (lf 13758980293)) (node (lf 9150666052579047833768) (lf 1157533969039278148) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 810733705035423876) (lf 878304192522305566) (lf 1044928583045021732) (lf 810733705035423876)) (node (lf 855785096552431766) (lf 8043537107742221467678) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1744981) (lf 9372026966613175435342) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991998988336) (lf 1044916484389896200) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10478164982626875818004) (lf 9372080975723843518480) (lf 115460130390098) (lf 10478164982626875818004)) (node (lf 8523341855) (lf 8855211866882985787432) (lf 8523341855) (lf 8523341855)) (node (lf 52232909905995) (lf 882794047180668942) (lf 52232909905995) (lf 52232909905995)) (node (lf 17114718399) (lf 765694409554706446) (lf 17114718399) (lf 17114718399))) (node (node (lf 127005338443943) (lf 7527091320773662916632) (lf 127005338443943) (lf 127005338443943)) (node (lf 118211393167559) (lf 9298122878036193493036) (lf 118211393167559) (lf 118211393167559)) (node (lf 761937) (lf 909815645750247450) (lf 761937) (lf 761937)) (node (lf 3195173) (lf 738671710668357652) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 1138821) (lf 3211559) (lf 8707610881700160389140) (lf 1138821)) (node (lf 127005875364007) (lf 8855256894083166552088) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007083520135) (lf 9298276000423524368428) (lf 127007083520135) (lf 127007083520135)) (node (lf 106390194915959185433296928) (lf 1062938033081122842) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 13758734493) (lf 3490145) (lf 8707908120375079010326) (lf 13758734493)) (node (lf 131404458746023) (lf 9150341751067296202780) (lf 131404458746023) (lf 131404458746023)) (node (lf 15906513101) (lf 9372026953419035902006) (lf 15906513101) (lf 15906513101)) (node (lf 15906726059) (lf 1044942876494856260) (lf 15906726059) (lf 15906726059))) (node (node (lf 1237015) (lf 981891933633462330) (lf 7453367401470543560740) (lf 1237015)) (node (lf 3825639449) (lf 8043555122140730982430) (lf 3825639449) (lf 3825639449)) (node (lf 12544200349672429617172) (lf 9371909876321398472788) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 132507057856721) (lf 1062931982679457800) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14832345243) (lf 6862891440528599253016) (lf 129753781551212) (lf 14832345243)) (node (lf 12819292335) (lf 8855220874082240544808) (lf 12819292335) (lf 12819292335)) (node (lf 121510733439179) (lf 1157536164438687758) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056893) (lf 8559964868217642598414) (lf 1056893) (lf 1056893)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 909808496508747796) (lf 11074183301)) (node (lf 89464347826477860678582280) (lf 9371846792941266337816) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135754527527676485877768) (lf 8855355985369596788782) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892581) (lf 945846092506480676) (lf 1892581) (lf 1892581))) (node (node (lf 96216999387271) (lf 3375473) (lf 7453232287984164061210) (lf 96216999387271)) (node (lf 7583703057) (lf 7896026204447548293148) (lf 7583703057) (lf 7583703057)) (node (lf 122609439695047) (lf 9371927876426256826426) (lf 122609439695047) (lf 122609439695047)) (node (lf 1639378441399271468) (lf 108862456643654) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 819742003801809030) (lf 6198808649475800924176) (lf 8781596025174830497828) (lf 819742003801809030)) (node (lf 1414164371881811994) (lf 8855256897381701435422) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 1761367) (lf 9372081032898448162936) (lf 1761367) (lf 1761367)) (node (lf 138555109834932) (lf 882796790993436680) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 105014031999119) (lf 8043492068447412797464) (lf 1044942873609175108) (lf 105014031999119)) (node (lf 1564849) (lf 9150404808059149271080) (lf 1564849) (lf 1564849)) (node (lf 6241869901) (lf 93469294100500) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 7748380186566983991310) (lf 3318163) (lf 3318163)))) (node (node (node (lf 22541666230281) (lf 3227975) (lf 8781388851895389683734) (lf 22541666230281)) (node (lf 837765199746654346) (lf 9298122867041077215256) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1486237360290627659) (lf 9298276001523035996206) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16040927463) (lf 1157552658723962918) (lf 16040927463) (lf 16040927463))) (node (node (lf 1187857) (lf 3375485) (lf 7748524308352129875994) (lf 1187857)) (node (lf 1482805) (lf 8043699236229295472668) (lf 1482805) (lf 1482805)) (node (lf 5436465169) (lf 9371909869724328706120) (lf 5436465169) (lf 5436465169)) (node (lf 69826438094895) (lf 1157554862176436328) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 972878685320454294) (lf 9371720687753653223440) (lf 8560172046994641551398) (lf 972878685320454294)) (node (lf 4094124061) (lf 7896107270340352737310) (lf 4094124061) (lf 4094124061)) (node (lf 8191327264458147414166) (lf 11409825800) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445145505848) (lf 1044942872669356040) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 29140078370853) (lf 8855193843688383250456) (lf 8781695125257353756746) (lf 29140078370853)) (node (lf 1663171) (lf 9298077839840896450600) (lf 1663171) (lf 1663171)) (node (lf 14832738461) (lf 738678859641421846) (lf 14832738461) (lf 14832738461)) (node (lf 3375377) (lf 909805197973864462) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13624500363) (lf 3490125) (lf 7305793441184017317910) (lf 13624500363)) (node (lf 15906250925) (lf 7822131141761518780444) (lf 15906250925) (lf 15906250925)) (node (lf 59928551710789) (lf 8855337975369133785142) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789404873) (lf 141301338423378) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 46732801155093) (lf 878300893584719896) (lf 7231871364596804927524) (lf 46732801155093)) (node (lf 1499191) (lf 9372062967922403770396) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 9298239989218691383372) (lf 1728595) (lf 1728595)) (node (lf 131407143362735) (lf 1044913185854963720) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 102815008776331) (lf 9298059812248247402512) (lf 1062958375119978566) (lf 102815008776331)) (node (lf 16980091037) (lf 9298122870339612098590) (lf 16980091037) (lf 16980091037)) (node (lf 16711885015) (lf 17247944712) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 115456640434184) (lf 2072701) (lf 2072701))) (node (node (lf 1026919682362613892) (lf 8043564126041450856472) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8412670172896167502018) (lf 7527109346167288709164) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967070879) (lf 1157555956185153558) (lf 14967070879) (lf 14967070879)) (node (lf 3522841) (lf 765696608980647956) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597579) (lf 3326247) (lf 909820593149919252) (lf 1597579)) (node (lf 1035927981531660455) (lf 7379535382582227583000) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8486466157489772093634) (lf 7896026214343152943150) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2105567) (lf 88521021767706) (lf 2105567) (lf 2105567))) (node (node (lf 918828892453732490) (lf 3211625) (lf 6125057707475405668378) (lf 918828892453732490)) (node (lf 8781442908838841073806) (lf 7895981168451274506268) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1695823) (lf 7896107285733515526202) (lf 1695823) (lf 1695823)) (node (lf 1925323) (lf 1157555959272161348) (lf 1925323) (lf 1925323))) (node (node (lf 47832447049751) (lf 1144026468625399884) (lf 882795694837497892) (lf 47832447049751)) (node (lf 8120639513) (lf 7527055295275178770462) (lf 8120639513) (lf 8120639513)) (node (lf 121510330785989) (lf 9150666042126304673878) (lf 121510330785989) (lf 121510330785989)) (node (lf 9445818464106941382832) (lf 882790193923571720) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1302559) (lf 8043483061248158040088) (lf 8560181070686570725444) (lf 1302559)) (node (lf 17114325167) (lf 7600869298665473605672) (lf 17114325167) (lf 17114325167)) (node (lf 14832853147) (lf 1157554856136638478) (lf 14832853147) (lf 14832853147)) (node (lf 2105597) (lf 7453178238191565750286) (lf 2105597) (lf 2105597)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 1062930883839623188) (lf 11208351879)) (node (lf 128104984289447) (lf 9371864807339775852568) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147973) (lf 8043708253324154880046) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892547) (lf 1157554857613033508) (lf 1892547) (lf 1892547))) (node (node (lf 113811198713999) (lf 3482023) (lf 891806195043057690) (lf 113811198713999)) (node (lf 16174686383) (lf 7527109337371195686940) (lf 16174686383) (lf 16174686383)) (node (lf 131405532717199) (lf 9150503904843137646664) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127590605) (lf 1044946175029739594) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 963870386419851398) (lf 7822122127965194256400) (lf 1044925281423130660) (lf 963870386419851398)) (node (lf 12685107355) (lf 7379535385880762466334) (lf 12685107355) (lf 12685107355)) (node (lf 47834326425623) (lf 141300800765985) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523817079) (lf 91267384262664) (lf 8523817079) (lf 8523817079))) (node (node (lf 8191210140627843104910) (lf 9371657641756916432920) (lf 8560199086184591867974) (lf 8191210140627843104910)) (node (lf 1548465) (lf 7822257249148155150376) (lf 1548465) (lf 1548465)) (node (lf 8389369941) (lf 891801246838079508) (lf 8389369941) (lf 8389369941)) (node (lf 3449251) (lf 945849389766295566) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205143287027277828) (lf 3457353) (lf 7453232285785140805654) (lf 9740205143287027277828)) (node (lf 1053944579064422538) (lf 9372026936926361485336) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 120410416455883) (lf 8043618184630142189620) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911015) (lf 1157555957258895398) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035244966473436872712) (lf 3473789) (lf 8707773014585280905242) (lf 10035244966473436872712)) (node (lf 11363464596172608667668) (lf 7896134290838605381660) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 5436416017) (lf 9372062992111659581512) (lf 5436416017) (lf 5436416017)) (node (lf 1648386740299874350) (lf 141302814392424) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 50029859676187) (lf 8043564121643404345360) (lf 8707908129171172032550) (lf 50029859676187)) (node (lf 8389107765) (lf 8043699237328807100446) (lf 8389107765) (lf 8389107765)) (node (lf 999917328870719638) (lf 108862456250376) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17114833131) (lf 945864778902454280) (lf 17114833131) (lf 17114833131))) (node (node (lf 1315079681179164676) (lf 6420241640352802766872) (lf 8781695129655400267858) (lf 1315079681179164676)) (node (lf 11953868503918762827780) (lf 9150512894450206359592) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 6376087631) (lf 882794047717539862) (lf 6376087631) (lf 6376087631)) (node (lf 3490065) (lf 945833994992893966) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11611119755) (lf 3375445) (lf 8781532967083465801750) (lf 11611119755)) (node (lf 8707709976289488486564) (lf 9150296715071022415900) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249052440094493458500) (lf 9298077847537477845046) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 136905372803241) (lf 141303083253868) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 99516339658901) (lf 963877532842246168) (lf 8560036937906308562980) (lf 99516339658901)) (node (lf 65424633159703) (lf 6641584558137745408030) (lf 65424633159703) (lf 65424633159703)) (node (lf 6107619411) (lf 9372081008709192351820) (lf 6107619411) (lf 6107619411)) (node (lf 8855513644349823500462) (lf 675621309442588680) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 981886983952629915) (lf 7896134284241535614992) (lf 1044946175633719370) (lf 981886983952629915)) (node (lf 4228341791) (lf 9298140884738121613342) (lf 4228341791) (lf 4228341791)) (node (lf 14564368537) (lf 1157507577135939598) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025498287898684) (lf 1071986461069115400) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1324087980348211239) (lf 9371729699350954491928) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8412670172895966150788) (lf 7600977387255553949740) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587343) (lf 1157515274522755098) (lf 17114587343) (lf 17114587343)) (node (lf 3391773) (lf 693635714394570772) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 2483101701) (lf 3440941) (lf 1071950179735552020) (lf 2483101701)) (node (lf 1384489) (lf 7527172385566955733016) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 7527172397661583638574) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2105565) (lf 93469495533604) (lf 2105565) (lf 2105565))) (node (node (lf 25840603766799) (lf 3195245) (lf 7453223280784909303834) (lf 25840603766799)) (node (lf 1450033) (lf 7379481341585722294300) (lf 1450033) (lf 1450033)) (node (lf 61029271330887) (lf 8855355991966666555450) (lf 61029271330887) (lf 61029271330887)) (node (lf 68727060930637) (lf 1157536168196784198) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1252047979033116695) (lf 5829855753602429288464) (lf 8781541981979301953572) (lf 1252047979033116695)) (node (lf 16711622839) (lf 8855220868584682405918) (lf 16711622839) (lf 16711622839)) (node (lf 117112149942421) (lf 9372062999808240975958) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980582581) (lf 747687700647411720) (lf 16980582581) (lf 16980582581))) (node (node (lf 34636696870927) (lf 6641539518842936737816) (lf 8560199085085080240196) (lf 34636696870927)) (node (lf 516153) (lf 9150395800859894513704) (lf 516153) (lf 516153)) (node (lf 14967070875) (lf 141296774594574) (lf 14967070875) (lf 14967070875)) (node (lf 3187075) (lf 765702106136215566) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 7453178242589612261398) (lf 13356032135)) (node (lf 1044931881915957412) (lf 8855364980474223640600) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 972891882211819716) (lf 9371873826633658515502) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15638241477) (lf 93469629751334) (lf 15638241477) (lf 15638241477))) (node (node (lf 113810124955783) (lf 3408249) (lf 1062942980883447834) (lf 113810124955783)) (node (lf 11879653521) (lf 8855274910680699322396) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092566125297862) (lf 9150512912042392404040) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298240007368016167084) (lf 111061479899210) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 31337759301641) (lf 7379409277394614468624) (lf 909820594357878822) (lf 31337759301641)) (node (lf 12819325083) (lf 8043618172535514284062) (lf 12819325083) (lf 12819325083)) (node (lf 103367511432038939215151174) (lf 141296773742600) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69827109511223) (lf 115460130095112) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 270365) (lf 6715371531134182948888) (lf 8707908146763358076998) (lf 270365)) (node (lf 1515681) (lf 7600959370658021179432) (lf 1515681) (lf 1515681)) (node (lf 8389369885) (lf 1157540562887917588) (lf 8389369885) (lf 8389369885)) (node (lf 3383707) (lf 93468018786318) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1269899) (lf 3195211) (lf 882798995519864854) (lf 1269899)) (node (lf 11068532865974057410596) (lf 6198817663272125448220) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 120410416439435) (lf 8855355988668131672116) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528037642313) (lf 141300398899268) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11879456911) (lf 3383707) (lf 8707809043382299934746) (lf 11879456911)) (node (lf 12685058213) (lf 8043744272225569259548) (lf 12685058213) (lf 12685058213)) (node (lf 16174948559) (lf 9371873843126332932172) (lf 16174948559) (lf 16174948559)) (node (lf 140203907735759) (lf 141303217045614) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1270064574955225115) (lf 9150404794865009737744) (lf 945863685296504900) (lf 1270064574955225115)) (node (lf 12685107381) (lf 7896134291938117009438) (lf 12685107381) (lf 12685107381)) (node (lf 5973401625) (lf 115459526115336) (lf 5973401625) (lf 5973401625)) (node (lf 16980336827) (lf 945866977925742600) (lf 16980336827) (lf 16980336827))) (node (node (lf 125905692598437) (lf 6641611576436974796824) (lf 8781713156148537688168) (lf 125905692598437)) (node (lf 117111747322053) (lf 9298122875837170237480) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604055) (lf 909815645481811990) (lf 8523604055) (lf 8523604055)) (node (lf 3211543) (lf 1062927585304739854) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11611021445) (lf 3539285) (lf 8560181045397803286550) (lf 11611021445)) (node (lf 11142328850567662002214) (lf 6420223628153316507676) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14027432139) (lf 9150512902146787754038) (lf 14027432139) (lf 14027432139)) (node (lf 9150666052579048063144) (lf 11409825910) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 117110136316053) (lf 900827138327379996) (lf 891806195714146340) (lf 117110136316053)) (node (lf 12819292327) (lf 7527028273677414498334) (lf 12819292327) (lf 12819292327)) (node (lf 117661972979906) (lf 9371909873022863589454) (lf 117661972979906) (lf 117661972979906)) (node (lf 1974385) (lf 882786895388639240) (lf 1974385) (lf 1974385))) (node (node (lf 33537051025429) (lf 9372026932528314974224) (lf 1044950573680230482) (lf 33537051025429)) (node (lf 8523341879) (lf 9298275992726942973982) (lf 8523341879) (lf 8523341879)) (node (lf 1794139) (lf 1157516373229092878) (lf 1794139) (lf 1794139)) (node (lf 14093889002892771967038) (lf 7231790287708884205582) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 161631833538599) (lf 7896017195049270280216) (lf 161631833538599) (lf 161631833538599)) (node (lf 179225630408775) (lf 8855364991469339918380) (lf 179225630408775) (lf 179225630408775)) (node (lf 778321) (lf 882794047985975322) (lf 778321) (lf 778321)) (node (lf 3522845) (lf 7453223277486374420500) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 4630814725) (lf 3506479) (lf 8781532965983954173972) (lf 4630814725)) (node (lf 57727112241189) (lf 8043681219631762702360) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 8043681231726390607918) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777825) (lf 1157532867380150308) (lf 1777825) (lf 1777825))) (node (node (lf 1215997190170869775) (lf 3211631) (lf 8781388854094412939290) (lf 1215997190170869775)) (node (lf 3288702993) (lf 6862999529118679597084) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300615) (lf 9371909862027747311674) (lf 114912858300615) (lf 114912858300615)) (node (lf 1639378441600868428) (lf 1157552660871446598) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 118209782161559) (lf 7379382255796850196496) (lf 8707773020082839044132) (lf 118209782161559)) (node (lf 12416524441) (lf 7379517371482252951582) (lf 12416524441) (lf 12416524441)) (node (lf 14832804037) (lf 9372081016405773746266) (lf 14832804037) (lf 14832804037)) (node (lf 16980287669) (lf 945846087204503560) (lf 16980287669) (lf 16980287669))) (node (node (lf 52228882882575) (lf 7526983234382605828120) (lf 8707809066472044118084) (lf 52228882882575)) (node (lf 1056829) (lf 7822239234749645635624) (lf 1056829) (lf 1056829)) (node (lf 14698504347) (lf 738678859507204116) (lf 14698504347) (lf 14698504347)) (node (lf 3252619) (lf 7748371179367729233934) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40133315338245) (lf 3293509) (lf 7453223278585886048278) (lf 40133315338245)) (node (lf 102816082665643) (lf 7896161310237346398232) (lf 102816082665643) (lf 102816082665643)) (node (lf 1044953874766045380) (lf 9371909855430677545006) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 15906676901) (lf 891803996489564198) (lf 15906676901) (lf 15906676901))) (node (node (lf 7600842263877932630150) (lf 3506553) (lf 7748515301152875118618) (lf 7600842263877932630150)) (node (lf 12483739828) (lf 7896107269240841109532) (lf 12483739828) (lf 12483739828)) (node (lf 8781650092566125265038) (lf 8043744296414825070664) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 1157554860700041298) (lf 1957999) (lf 1957999))) (node (node (lf 84628054252200188107194376) (lf 6862945479326081286160) (lf 1071950180943511590) (lf 84628054252200188107194376)) (node (lf 12550758555) (lf 9371783745845017919518) (lf 12550758555) (lf 12550758555)) (node (lf 122609976631495) (lf 141297310679048) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986667575) (lf 11409473544) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319069) (lf 7600815246673852039192) (lf 8560235117180634153034) (lf 1319069)) (node (lf 2105505) (lf 9150485872852442087464) (lf 2105505) (lf 2105505)) (node (lf 14832853149) (lf 1071945231933227028) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 8560181040999756775438) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11476787339) (lf 3342667) (lf 1044928582105497622) (lf 11476787339)) (node (lf 130303739125925) (lf 6715326497336932417564) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634058123378647646346) (lf 8043618185729653817398) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1621361844068098088) (lf 141300801552458) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 1220629) (lf 900827137522073616) (lf 1044919783864991770) (lf 1220629)) (node (lf 1482917) (lf 9150566931048665137180) (lf 1482917) (lf 1482917)) (node (lf 14027432081) (lf 9298122895628379537484) (lf 14027432081) (lf 14027432081)) (node (lf 140203773485231) (lf 882783596853706760) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 120407194837147) (lf 7822320286348798918672) (lf 107763548995652) (lf 120407194837147)) (node (lf 12685058221) (lf 9371873817837565493278) (lf 12685058221) (lf 12685058221)) (node (lf 5973286937) (lf 141303082745864) (lf 5973286937) (lf 5973286937)) (node (lf 139654890078394) (lf 111058593857544) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 125906229502117) (lf 7527055291976643887128) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853765) (lf 9298275998224501112872) (lf 117111478853765) (lf 117111478853765)) (node (lf 8523603999) (lf 1157552657650221078) (lf 8523603999) (lf 8523603999)) (node (lf 3326231) (lf 7231799298206673846292) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13758734481) (lf 3375457) (lf 8560235088593331830806) (lf 13758734481)) (node (lf 131403519221927) (lf 7379454319987958022172) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629963) (lf 8855401025763917086774) (lf 130306960629963) (lf 130306960629963)) (node (lf 9150666052578913616040) (lf 909834887673495620) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 954848893111279748) (lf 900827138461597726) (lf 1062942981554536484) (lf 954848893111279748)) (node (lf 1515577) (lf 9150341752166807830558) (lf 1515577) (lf 1515577)) (node (lf 46734814781461) (lf 9298276019115222040654) (lf 46734814781461) (lf 46734814781461)) (node (lf 111225898279995991730552880) (lf 81371779465224) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10478164998020239958042) (lf 5829873772398985314328) (lf 1062977066817650792) (lf 10478164998020239958042)) (node (lf 12819325111) (lf 6641611585233067819048) (lf 12819325111) (lf 12819325111)) (node (lf 52232909840411) (lf 1157532865903755278) (lf 52232909840411) (lf 52232909840411)) (node (lf 17114587327) (lf 7231799294908138962958) (lf 17114587327) (lf 17114587327))) (node (node (lf 100616656707719) (lf 7600878297068635340824) (lf 100616656707719) (lf 100616656707719)) (node (lf 127007486189767) (lf 8855419034664868462636) (lf 127007486189767) (lf 127007486189767)) (node (lf 1056861) (lf 945844442769276954) (lf 1056861) (lf 1056861)) (node (lf 3227941) (lf 765703206050512916) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 1597573) (lf 3227943) (lf 747678909923115028) (lf 1597573)) (node (lf 127005338427527) (lf 9150404799263056248856) (lf 127005338427527) (lf 127005338427527)) (node (lf 127008023109831) (lf 9372062976718496792620) (lf 127008023109831) (lf 127008023109831)) (node (lf 1827037) (lf 1157554856941944858) (lf 1827037) (lf 1827037))) (node (node (lf 774704907479498884) (lf 3514795) (lf 1044917584841736214) (lf 774704907479498884)) (node (lf 131403384938639) (lf 9371702679952213475356) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906480325) (lf 9372062982216054931510) (lf 15906480325) (lf 15906480325)) (node (lf 1958123) (lf 1157552660737228868) (lf 1958123) (lf 1958123))) (node (node (lf 30238650343447) (lf 927851487487967304) (lf 7748515306650433257508) (lf 30238650343447)) (node (lf 8120639541) (lf 6715398556030482104350) (lf 8120639541) (lf 8120639541)) (node (lf 119311307530437) (lf 9298239993616737894484) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507057856689) (lf 82471291109384) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12684861589) (lf 7379400274593406222360) (lf 130853293178990) (lf 12684861589)) (node (lf 12819292319) (lf 9150368779262130241576) (lf 12819292319) (lf 12819292319)) (node (lf 14832853203) (lf 945844441963970574) (lf 14832853203) (lf 14832853203)) (node (lf 1056889) (lf 8707538820807587446798) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 8707809040083765051412) (lf 13221666949)) (node (lf 97318121824421) (lf 7600977376260437671960) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485861384) (lf 9298077843139431333934) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925349) (lf 1044925284308811812) (lf 1925349) (lf 1925349))) (node (node (lf 113809185431687) (lf 3408241) (lf 7748380193164053757978) (lf 113809185431687)) (node (lf 11879702701) (lf 8043600157037493141532) (lf 11879702701) (lf 11879702701)) (node (lf 131405532717255) (lf 9372026955618059157562) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057873069) (lf 141300532691014) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 963857191877664902) (lf 6862891436130552741904) (lf 945846089620799524) (lf 963857191877664902)) (node (lf 12685107371) (lf 9150404802561591132190) (lf 12685107371) (lf 12685107371)) (node (lf 48934106587159) (lf 17247248392) (lf 48934106587159) (lf 48934106587159)) (node (lf 136354744402100) (lf 945847186716147720) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 7010483411371519295630) (lf 8855148807692109463576) (lf 1062957272118689860) (lf 7010483411371519295630)) (node (lf 1564833) (lf 9371765736944066543656) (lf 1564833) (lf 1564833)) (node (lf 8389369947) (lf 141298653888532) (lf 8389369947) (lf 8389369947)) (node (lf 3326211) (lf 882798994982993934) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40133852274697) (lf 3260743) (lf 738672810179985430) (lf 40133852274697)) (node (lf 1053944579064430763) (lf 9371909843336049639448) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 181424653697099) (lf 9372062977818008420398) (lf 181424653697099) (lf 181424653697099)) (node (lf 15638257863) (lf 1062940782329954342) (lf 15638257863) (lf 15638257863))) (node (node (lf 26939175854089) (lf 3391869) (lf 891797396534116378) (lf 26939175854089)) (node (lf 11363464596172608667668) (lf 8855355975473992138780) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 7583965261) (lf 9298239987019668127816) (lf 7583965261) (lf 7583965261)) (node (lf 1648386740367253582) (lf 1071984265468428392) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 972878685320454292) (lf 7379481334988652527632) (lf 882796794349125670) (lf 972878685320454292)) (node (lf 8389107771) (lf 8043681222930297585694) (lf 8389107771) (lf 8389107771)) (node (lf 999917878962176150) (lf 17248370696) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 13872528070709319761976) (lf 1071964470836232200) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 10773132750418941878276) (lf 9150341748868272947224) (lf 1044946172144058442) (lf 10773132750418941878276)) (node (lf 1728707) (lf 9371864816135868874792) (lf 1728707) (lf 1728707)) (node (lf 16980353181) (lf 747686058896179222) (lf 16980353181) (lf 16980353181)) (node (lf 3408145) (lf 8560235084195285319694) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10537279627) (lf 3359055) (lf 7453367393773962166294) (lf 10537279627)) (node (lf 12684992677) (lf 7895918118056491204636) (lf 12684992677) (lf 12684992677)) (node (lf 59929625469003) (lf 9150485880549023481910) (lf 59929625469003) (lf 59929625469003)) (node (lf 128108608430249) (lf 127554758647912) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 46732801187861) (lf 878301993096364056) (lf 7305658340891777351716) (lf 46732801187861)) (node (lf 31339772698647) (lf 9372080982320913285148) (lf 31339772698647) (lf 31339772698647)) (node (lf 50033618231379) (lf 9372026965513663807564) (lf 50033618231379) (lf 50033618231379)) (node (lf 140203773255855) (lf 1062927584632881160) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 120409073901723) (lf 8855355968876922372112) (lf 1071965574374735942) (lf 120409073901723)) (node (lf 1564735) (lf 9371909846634584522782) (lf 1564735) (lf 1564735)) (node (lf 14564384921) (lf 725160913396727822) (lf 14564384921) (lf 14564384921)) (node (lf 1711438235534458972) (lf 1062977062656868360) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 1026919682631049348) (lf 8855220865286147522584) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7822338331541218279556) (lf 8043618180232095678508) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967038159) (lf 88520753332246) (lf 14967038159) (lf 14967038159)) (node (lf 3195163) (lf 7231817312605183361044) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 106661890015364) (lf 3424553) (lf 945849390168948756) (lf 106661890015364)) (node (lf 1035923583082487942) (lf 7600896311467144855576) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7896134315035445444742) (lf 9150404811357684154414) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1826977) (lf 141297579900954) (lf 1826977) (lf 1826977))) (node (node (lf 918828892453683332) (lf 3309929) (lf 765702106941521946) (lf 918828892453683332)) (node (lf 8781505959783715651726) (lf 8043555121041219354652) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028197556295) (lf 8043681238323460374586) (lf 61028197556295) (lf 61028197556295)) (node (lf 1925291) (lf 107762945015876) (lf 1925291) (lf 1925291))) (node (node (lf 1252030385236410391) (lf 1144046259834699888) (lf 7453376408669798318116) (lf 1252030385236410391)) (node (lf 12416639157) (lf 7600842271570151194654) (lf 12416639157) (lf 12416639157)) (node (lf 14832804051) (lf 9298239994716249522262) (lf 14832804051) (lf 14832804051)) (node (lf 9445818463007429755056) (lf 909811792090447880) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 17044242358287) (lf 6198817661073102192664) (lf 8781541999571487998020) (lf 17044242358287)) (node (lf 17114325151) (lf 7822230227550390878248) (lf 17114325151) (lf 17114325151)) (node (lf 122610245066955) (lf 1071945231530573838) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105593) (lf 7748326143371455447054) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 6051225692985136201750) (lf 13355835527)) (node (lf 128105521160359) (lf 7822347312344609701912) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035271) (lf 8855364992568851546158) (lf 128107132035271) (lf 128107132035271)) (node (lf 128658297356482) (lf 1071946882073083940) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 113810124955787) (lf 3506545) (lf 909820593552572442) (lf 113810124955787)) (node (lf 11879686313) (lf 7600896313666168111132) (lf 11879686313) (lf 11879686313)) (node (lf 131406606491847) (lf 9298077857433082495048) (lf 131406606491847) (lf 131406606491847)) (node (lf 130307497500845) (lf 1157552661139882058) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13745439023113) (lf 8043483056850111528976) (lf 1062939679932645412) (lf 13745439023113)) (node (lf 12819325099) (lf 7600896314765679738910) (lf 12819325099) (lf 12819325099)) (node (lf 65426781003799) (lf 141302814277665) (lf 65426781003799) (lf 65426781003799)) (node (lf 8121147479) (lf 107763548585992) (lf 8121147479) (lf 8121147479))) (node (node (lf 8191210140627843072142) (lf 6346436649659320827928) (lf 8781560015069509140550) (lf 8191210140627843072142)) (node (lf 1548449) (lf 7896044225443127574568) (lf 1548449) (lf 1548449)) (node (lf 6241820701) (lf 909815645347594260) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 1044928581568626702) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205152083120300036) (lf 3490121) (lf 8560036930209727168534) (lf 9740205152083120300036)) (node (lf 1417261) (lf 9298275989428408090648) (lf 1417261) (lf 1417261)) (node (lf 129206509478091) (lf 7822320306140008218676) (lf 129206509478091) (lf 129206509478091)) (node (lf 15503777959) (lf 91270270599206) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389090458612408334) (lf 3506557) (lf 8781559990880253329434) (lf 10035389090458612408334)) (node (lf 12416622757) (lf 8043708243428550230044) (lf 12416622757) (lf 12416622757)) (node (lf 7583965201) (lf 9372081006510169096264) (lf 7583965201) (lf 7583965201)) (node (lf 132507192090799) (lf 1157555961956515948) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 50031738724379) (lf 8855220860888101011472) (lf 1062940779444273190) (lf 50031738724379)) (node (lf 4094009373) (lf 8855355976573503766558) (lf 4094009373) (lf 4094009373)) (node (lf 1777753) (lf 141300532297736) (lf 1777753) (lf 1777753)) (node (lf 17114833115) (lf 1044943972181000200) (lf 17114833115) (lf 17114833115))) (node (node (lf 1315079681447600132) (lf 7379472332187444281368) (lf 1044950570190569554) (lf 1315079681447600132)) (node (lf 1459208065542299652) (lf 7896161319033439420456) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8523604059) (lf 1157532866440626198) (lf 8523604059) (lf 8523604059)) (node (lf 3522833) (lf 8707908115977032499214) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13758603403) (lf 3391829) (lf 882787998256103446) (lf 13758603403)) (node (lf 1433647) (lf 9297870667660967264284) (lf 1433647) (lf 1433647)) (node (lf 12249124504285802504260) (lf 9371864823832450269238) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 132506789159081) (lf 130853293531246) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117108525703317) (lf 878288799225069596) (lf 8707610890496253411364) (lf 117108525703317)) (node (lf 11437260579666835849238) (lf 6715371534432717832222) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1522266157846528083) (lf 7896161339924160348238) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9372026984762365821102) (lf 738671705165299720) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 981886983818403978) (lf 8043708236831480463376) (lf 1062960574143234122) (lf 981886983818403978)) (node (lf 8523341883) (lf 9371927861033094037534) (lf 8523341883) (lf 8523341883)) (node (lf 16711885001) (lf 725164211931660302) (lf 16711885001) (lf 16711885001)) (node (lf 2072813) (lf 129750291808264) (lf 2072813) (lf 2072813))) (node (node (lf 1324087980348211239) (lf 6715425574329711493144) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1630279) (lf 8043699245025388494892) (lf 1630279) (lf 1630279)) (node (lf 14966972575) (lf 747686059164614682) (lf 14966972575) (lf 14966972575)) (node (lf 3440925) (lf 6125057704176870785044) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 4630585349) (lf 3457325) (lf 93468421439508) (lf 4630585349)) (node (lf 26940786663461) (lf 7600959361861928157208) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 7600959373956556062766) (lf 1646665) (lf 1646665)) (node (lf 1810593) (lf 141298654019620) (lf 1810593) (lf 1810593))) (node (node (lf 43432789811215) (lf 3244397) (lf 7748371185964799000602) (lf 43432789811215)) (node (lf 3288719405) (lf 7600842270470639566876) (lf 3288719405) (lf 3288719405)) (node (lf 61028197523471) (lf 9298077849736501100602) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930605) (lf 945864784204152902) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 87421443301511) (lf 6198790635077291409424) (lf 891802894092255268) (lf 87421443301511)) (node (lf 12416622761) (lf 6862999530218191224862) (lf 12416622761) (lf 12416622761)) (node (lf 14295916693) (lf 9372081014206750490710) (lf 14295916693) (lf 14295916693)) (node (lf 16711852213) (lf 93469494509576) (lf 16711852213) (lf 16711852213))) (node (node (lf 52228882915343) (lf 6715326495137909162008) (lf 8781560013969997512772) (lf 52228882915343)) (node (lf 516145) (lf 9371756729744811786280) (lf 516145) (lf 516145)) (node (lf 14698569931) (lf 725162013311025172) (lf 14698569931) (lf 14698569931)) (node (lf 3195139) (lf 7231862345302922264590) (lf 3195139) (lf 3195139)))) (node (node (node (lf 891803995751956615) (lf 3178821) (lf 7748326147769501958166) (lf 891803995751956615)) (node (lf 1044936279962468516) (lf 9150512885654113337368) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1044949476249747652) (lf 7896161322331974303790) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638241445) (lf 141298654036006) (lf 15638241445) (lf 15638241445))) (node (node (lf 113811198697607) (lf 3424633) (lf 1071950180138205210) (lf 113811198697607)) (node (lf 16174686377) (lf 9150422815860589019164) (lf 16174686377) (lf 16174686377)) (node (lf 8191291231262545068174) (lf 9371873840927309676616) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368015970476) (lf 141300801126474) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 48929945346057) (lf 7600770206279531741200) (lf 945849391376908326) (lf 48929945346057)) (node (lf 12550758555) (lf 8855274911780210950174) (lf 12550758555) (lf 12550758555)) (node (lf 119311441748167) (lf 88520618311688) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440148023) (lf 127554758180872) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 270361) (lf 6862945483724127797272) (lf 8781695123058330501190) (lf 270361)) (node (lf 2105529) (lf 7822320299542938452008) (lf 2105529) (lf 2105529)) (node (lf 14832853205) (lf 1044923634168954900) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 7748515294555805351950) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1400971) (lf 3244363) (lf 891806194774622230) (lf 1400971)) (node (lf 11879686315) (lf 6346391615862070296604) (lf 11879686315) (lf 11879686315)) (node (lf 8634058124478226456770) (lf 9298239976024551850036) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 66528037642281) (lf 108863060975686) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14026940559) (lf 3441023) (lf 8781596019677272358938) (lf 14026940559)) (node (lf 12685058197) (lf 9298122869240100470812) (lf 12685058197) (lf 12685058197)) (node (lf 14027448465) (lf 8855392030659290234956) (lf 14027448465) (lf 14027448465)) (node (lf 140203907735727) (lf 666610811518697480) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1270064576834289691) (lf 9371765723749927010320) (lf 1044942877098836036) (lf 1270064576834289691)) (node (lf 12685107373) (lf 8043708244528061857822) (lf 12685107373) (lf 12685107373)) (node (lf 8120901717) (lf 127554154201096) (lf 8120901717) (lf 8120901717)) (node (lf 17114554555) (lf 1044946171204288520) (lf 17114554555) (lf 17114554555))) (node (node (lf 99517145063557) (lf 6715398552731947221016) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907840344261) (lf 9371909852132142661672) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376054815) (lf 1157536164975558678) (lf 6376054815) (lf 6376054815)) (node (lf 3227927) (lf 1071934784559497230) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13758505093) (lf 3359063) (lf 891795197510860822) (lf 13758505093)) (node (lf 91277957943850287122137102) (lf 6641584557038233780252) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121509793849541) (lf 9371873831031705026614) (lf 121509793849541) (lf 121509793849541)) (node (lf 8855486620552901755048) (lf 17248370806) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 117110136348821) (lf 981891931620196380) (lf 909820594223661092) (lf 117110136348821)) (node (lf 12282290327) (lf 7822176178857304195102) (lf 12282290327) (lf 12282290327)) (node (lf 119860996235458) (lf 9150666037728258162766) (lf 119860996235458) (lf 119860996235458)) (node (lf 62129856946281) (lf 909808493555515400) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 51129237069845) (lf 9298275985030361579536) (lf 1062964972189745234) (lf 51129237069845)) (node (lf 4228243487) (lf 9372062969021915398174) (lf 4228243487) (lf 4228243487)) (node (lf 51133398278171) (lf 93469294051342) (lf 51133398278171) (lf 51133398278171)) (node (lf 115457138711701987074490430) (lf 7453151216593801478158) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 100617059377319) (lf 6863008534118911098904) (lf 100617059377319) (lf 100617059377319)) (node (lf 179226167279687) (lf 9298086849239174463532) (lf 179226167279687) (lf 179226167279687)) (node (lf 1056863) (lf 1157532866709061658) (lf 1056863) (lf 1056863)) (node (lf 3359007) (lf 7748371182666264117268) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1220741) (lf 3391797) (lf 882786898744475668) (lf 1220741)) (node (lf 57727112241161) (lf 8855337958876459368472) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 8855337970971087274030) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105553) (lf 891802896977936420) (lf 2105553) (lf 2105553))) (node (node (lf 1216014782356914191) (lf 3244399) (lf 738675009203240986) (lf 1216014782356914191)) (node (lf 7583703085) (lf 8043591149838238384156) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300559) (lf 8855419042361449857082) (lf 114912858300559) (lf 114912858300559)) (node (lf 1639378441600868396) (lf 1157554859894734918) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 100615985488007) (lf 7600743184681767469072) (lf 8781559996377811468324) (lf 100615985488007)) (node (lf 16711622825) (lf 7600878300367170224158) (lf 16711622825) (lf 16711622825)) (node (lf 121510330671253) (lf 9298276037806919712880) (lf 121510330671253) (lf 121510330671253)) (node (lf 15369674933) (lf 1071946878649925640) (lf 15369674933) (lf 15369674933))) (node (node (lf 86441664369572614550798350) (lf 7600770210677578252312) (lf 8781596042767016542276) (lf 86441664369572614550798350)) (node (lf 96718788214909369626001440) (lf 7896026211044618059816) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8191345281055680184474) (lf 1157515274120101908) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3260675) (lf 8707601871202370748430) (lf 3260675) (lf 3260675)))) (node (node (node (lf 22541666164741) (lf 3342661) (lf 7748371183765775745046) (lf 22541666164741)) (node (lf 129204361732267) (lf 8043744270026546003992) (lf 129204361732267) (lf 129204361732267)) (node (lf 1663051) (lf 9150666020136072118318) (lf 1663051) (lf 1663051)) (node (lf 1876165) (lf 909818394999078950) (lf 1876165) (lf 1876165))) (node (node (lf 7600842271574581174410) (lf 3539321) (lf 8560172040397571784730) (lf 7600842271574581174410)) (node (lf 1491124) (lf 8043681221830785957916) (lf 1491124) (lf 1491124)) (node (lf 8781650092016033906830) (lf 8855401035659521736776) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574799) (lf 1157555960211685458) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 828750302635278484) (lf 7379454313390888255504) (lf 93469629399078) (lf 828750302635278484)) (node (lf 1548349) (lf 7527172388865490616350) (lf 1548349) (lf 1548349)) (node (lf 122609976631447) (lf 88521021014024) (lf 122609976631447) (lf 122609976631447)) (node (lf 69826975031351) (lf 891820483057057800) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1319065) (lf 7822176175558769311768) (lf 8781596046065551425610) (lf 1319065)) (node (lf 9445588753034933305504) (lf 9298059825442386935848) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832804045) (lf 88520619114516) (lf 14832804045) (lf 14832804045)) (node (lf 3326217) (lf 891790799464349710) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13624270987) (lf 3375437) (lf 1062942980615012374) (lf 13624270987)) (node (lf 12684992683) (lf 6862900449926877265948) (lf 12684992683) (lf 12684992683)) (node (lf 8634058124478159274122) (lf 7822320307239519846454) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1621357445551554600) (lf 115460130095137) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 15944596496389) (lf 878288798956634136) (lf 1062934182374506522) (lf 15944596496389)) (node (lf 1482901) (lf 9298140883638609985564) (lf 1482901) (lf 1482901)) (node (lf 16174948553) (lf 8855419052257054507084) (lf 16174948553) (lf 16174948553)) (node (lf 131407411798191) (lf 891790796242665480) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 102814874558603) (lf 7896107262643771342864) (lf 909835987789103174) (lf 102814874558603)) (node (lf 12685058205) (lf 7896161313535881281566) (lf 12685058205) (lf 12685058205)) (node (lf 8120901657) (lf 130852689133576) (lf 8120901657) (lf 8120901657)) (node (lf 139654889947322) (lf 1044950569250865160) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 810742502202318980) (lf 7600842268271616311320) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 125908377247941) (lf 9372062974519473537064) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070935) (lf 1062938032812687382) (lf 14967070935) (lf 14967070935)) (node (lf 3408153) (lf 8559964871516177481748) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11611119749) (lf 3408225) (lf 8707809041183276679190) (lf 11611119749)) (node (lf 105015105904807) (lf 7600815248872875294748) (lf 105015105904807) (lf 105015105904807)) (node (lf 14832738507) (lf 9150548930943806783542) (lf 14832738507) (lf 14832738507)) (node (lf 16040960235) (lf 1157536168062566468) (lf 16040960235) (lf 16040960235))) (node (node (lf 954862087519273109) (lf 981891931754414110) (lf 1071950180809293860) (lf 954862087519273109)) (node (lf 3825655861) (lf 6862963501421172195358) (lf 3825655861) (lf 3825655861)) (node (lf 102762089264516544363790356) (lf 9372062995410194464846) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 111225898279994892218925104) (lf 891795194289242120) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10478164998020239958036) (lf 6198808653873847435288) (lf 1071984266072408168) (lf 10478164998020239958036)) (node (lf 12819325103) (lf 7379481348182792060968) (lf 12819325103) (lf 12819325103)) (node (lf 50033349713947) (lf 891801246435426318) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153061708313116862) (lf 7305586271203111387150) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 127005875314855) (lf 7822239225953552613400) (lf 127005875314855) (lf 127005875314855)) (node (lf 113812943986823) (lf 9298140892434703007788) (lf 113812943986823) (lf 113812943986823)) (node (lf 729169) (lf 1157540563290570778) (lf 729169) (lf 729169)) (node (lf 3309861) (lf 7231871355800711905300) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p36350 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4054940917885d305cc00b801500220ba404380892212096c886847b224144268b9847b22b9224e176927490ef0f1c94046a38672093229ac6870c5d0b9e01d818f223a49942ba803b0072063c92f82ed02e603140098017002a004424682e72212124c248857f03e220243d087d9022214944498009001a015c29a80910d4617dc20a45358a6a21dc8a84893810e0224449825b04c244ba449c6a310ef0f0c29a915c8d4743d413491648a6b121c8bb928120250b9e01d926b05ce0d4c9328015002606e4063803b0072063c92f916f0a6a110435245fd8c96191c89545f78c96461a29ac015002606e4063803b0072497c8b782ed02e60314008927905d3015c02c917285cf49942d48015002606e4063803b0072063c92f916f05d20b9c0b992870bfa05fc3da87ed0fe221dc3d587af1056218c939803b031e44743c486010bee00ec01c818f24be0bb406480c50026005c00a801122b249a43ca88930d46442429a9263022114d6248857f0a694566220846ca23b02843e1879d100e07c2884d283010e02248ac825b04c2442423d911ca507015c02c928321ee4a3616d900c881b0f0c206527b8d0e1ba2932c03b031e49ec01d803924be0b94932528b8f0617643bb527ba4f6055a944c7830eed17f63f588290bf94a1e3c285b5073e05fc415928591921fb2455c7890dfa0e7c45588ad105d45be1a782531026205c3d587af10561fc42fec5fd24e545668ac8269090243da8acd16f08f64562941c05700b243dc8a9916f0c8609a40f352818a2a13da93fc1570fd21e8442c844aa4f349e4044527d878210b4206527ba40a1f9a93cc4610d4949de02b825b010d49d608787d90f4220240f9527385ce0ba41cf52718c8218ba937c8d510cd49b64608892a4d7224c3ca9269900607c2933c2e303cd499619182c2a4c71f643d0880903e1498640f88210f561eb441587ef073e17f62fe817ea4bf07b4087880924b322843ec51db8f221e343c58d010d8233e23fec2731af102c60f487910f1a1e2c30a860d07760ea43fe86870eb61d742ba833923b61ba4375848d051202c405b84ad0b3e0f1c007801124b1212643d8848a4b3397491cd21f08951e6e3cd8000a3b71ff4343878d0f161d7419c879124b21bbc137875b0c4a191491c86150c1a167c3c792231b4e48543918e1723b60b1400c81f1039a49769128802a4b31ff4343878d0f161d6c2ba875d0672191492c92391cd2123472e844b10aa1e6442183f5083e351a92dc053245947d63c8878f23e948e63fe86870f1a1e2c3ad859724711ea63d4883ea4b31ff4343878d0f161d7419c864b1cb1495e00092558f4a1e8a929d20707e949463d4880ca49f20341fc924d8f52212a925c18f02ae02843f388c30f81492630f860d0b2e12dc923c541006604b2922c7910f1e19cc33a8417042a0fd40f8884910f6202a921c41f1ac948ee3c8878f0cb2196c64151f58cb2196c68648579162215a3fec78d0f1647d43fe875a96f700740e747fda3ea1e343c587fd24761d7419c8b7b1ce149063d4880096f7399430a860d0b3e18cc31c86410e220ec41dd826d03d20ea41458ed11cd20edc1dd81e904661bdc5bd821d1c652dee3c8878d0f162e145ec8bdb16f61b1434d8bcb089a2f0a91dd23b0c2a18343fe859f078a47d4317523f8c7e18ba91cc6250eba0ce491c523d878a008c23d83eca4731e3c3c6861b0c2a48e291dd1f50f1a1e2c3ae83390c4a185430687fd0b3e1e3c30d9239877a0ec43908723242a0b7c0c585230f221e341dd83b100b2008c23d86b304da023a91bc7111ced48d612791ed800247b40e7523384e607d23fed1f50f1a1e2c2cb875d06721ff2918ced5091e3a9a917c41b07e948b6011800ea457009408152298c4a1e443c7861f0c36191c21a867ca44f144c390522591821fe2911c78f0f1a145c39052218892487e0008857243722c43cd47fd8ffa39c2908c053017948168ef81f08ffb484431285750f221e3490286b30d6a093c23085750ff9485e39f8c468ffb485c3ce8845100e1ff430f860d1cba486c25a8e59091e0fe41fa84170c4a07a43c8878f0f1639dc328867d042a07cc39f921d8e6e33fa90dc6250f1e1e343238721242a144c70b91db1caa486600e81caa42f215c2248e5ca41f014c90752158f1e1e3416e8722a40b189472e92051cd948461e3862f1ce218cc9085201a4020f3a42dc87b10b54846908864123b5484e2328448a42318e41e38641076e0eec0f48233076209b41d4828b0f221e343c5861f0c2a18347368e690dee2f6c5ec8b7b170a1a6c13986c5178635e45e5848b0046014c25a920f805e003a402c799100a07ba906c48f2417112c904c3f9240f478c42a52058f1e1e34390851709f6144c6d38e5508ca006c901c44907a6480642991ff918220da8fec01b07a547ee1ea848a815f187c30d860d077a0edc019854109ea1054095812d097602bc00780f3028d47d634791f4a3f30bb40f951f78056003a8fac6270f1e1e3439182c505ba0b7c70b8da70032351c8f9c21b23e307348f7c00123db1fe44608792a3d7014c00751e988ca0f4a8f3c78f0f1a1c8a8f2c799100a07d28f1c8c31085382e7058eb30afe3afa8f0c54109f1346634c869b1a31477e4618804a3bb123c1fc51db9cd2087470b51d98c3e186c8ebc3fb0865) (ReplayFast.packedGroup 6 0x4a645df42d1837606fc4c742cf9c6a38dc1df42638d0e49aa12bcb0b2532264a104c2e702e6063c01c80c50022082402b80870112095c12f825b08c2004c00b80150022089c172810f0faa1e6442a82cf04c611242ba857f05a23fdc7f982d5878e144c27b42d1867217da167c057078a11ec00790e504061a8a131d0e91c463884915422786720b0a104c20905ce05cc0c780390126089c13182cf0292041401c803b018a005400882d105ca043c3ea87990fce21540ab832305822bac187835d21c6385470b82f5034e11041df42d1829200ec062801105860afc191927902ae1fa43d0885915d60d54009801508823fc470a8e1706660b441df4263844e08241738173031e00e40498263059f02642944263820a00e4062801300220b3c172810f0faa1e643f3885502ae0c8c160830f05aa0b6c57582631ffa0bd46d342cf829200ec062801300220b0c15f832324f20b6c16781570fd21e8442c87c115d7024423084488f830d5413181d115d60dfc6d34227802a089c5d5805921ed17de16f82c088830a9c1578aea844f08241738173031e05240498013002e110400480590bee089c321901905b64a3415f45f7820a004c00b801104de498c2fb4227820a00e400980170022498c0f38227251e0b0a220c149020a00f401c803b018a004c00b8011010e022413382630f821104172810f0faa1e643f3815706460b0418782db1b563ffc6d48b0c91f315b494a42099b6215fc10480990aea0b9c0b9818f0292024c00b801511f200346da90f30026005492f4db5812605240c7817305ce15d410480991b6215fc47c8105007203140098017002a00446da82e5021e1f543cc885525060044895809108c2111a895c643001a004c008807104ce098c1f683e90ad24a0417882f5252a369c800c2db01f5369e6d28da7077d36d60498149031e05cc1738575041202646d8857f11f2002413781050026005c00a801125064a0494e820a91f304140098017002a004447c928324ea497a47cc0c5002202242308087020a00e401d801311f20b94087912b0fa923e616182bf24f2074447c8db49b63082413782e702e604140098017002a00445d5800900b2498c87b85f78bee089c32190191cfa450416d927e844f079c0f1830f05aa0b6c8008db11b5e0bd411345f785860afc1aa82db059e40046d88daf0bee082a931c013002a4a4c943522b85e22c325d5c173018a005c00a801101122eac879847b21ed4056326820c975705cc0628011010e0224173818f0292041401e80390076024c0098017002a099c13187c1250611061e0847b001e110418782db200236c46d78b0d85ea0efa220c64308f60b040f2844103fa0c4407d922b1c7e498a3e0c2c3057e1f0493c82db03a20b3c23d8af3131e36a494b444188f6190c8008db11b5e07941998229077d0826948857f041200340a7857505ce05cc0c78149020a00e401d80930026005c00a801125360b9408787d70f3a1f0c050844109264a0c940925f0c862c340f181ff20292c360388b0d057607445d54b0d8582079493c81f716194a6e948857f041200342ba82e702e604140098017002a004494d929f85ba0afa113c227077d4a7615f82cf05b60b0c1aa92811b4a369c2fbc2270bed4a6e92f9282a53306fc94bc571028936d61678db503a213dc27c898f0ac24a560df8144a523082402c82e725224a3600a929321ee004c00b91530022190c94681e6a52744d472d90f71cba0bc417a826704c60efa948c20900b20024173818f0292041401c80930026005c00a801105860afc94390f7251f0d5416d82cf1b6240646d7813f0666190c0d383bf03c60aa44c9528785860afc1aa87c121d2388c7108ff506660b441df82a7055e082a104c2e702e6063c082803b018a004410480889b6b0d5c13182db059e36cc6da85f68f830b0c15f835704c60b6c1678db11b5e17de19983be841311842ba81490126004c00b801500224a0c1e0847b001e1f042fb857f25020824103820105862bac93cc1bb0702069a2fbd13521ee403410485f68f8315d40098017002a004493c8627250e15fc3e0849320291f0605084470f82230c42a528187823ff49409136a50f189c89a90f7201a0b6c15f81fd03c949e61e0857524f215fc1e0862f0c86497a941ce53226243cc80482db057e49fe91580fb05e2498a93cd0f71126454a93ac3c1078e4552939d1df10a949ae325862ea4d31a2c317526586a64a1a931c56d028945be45887c2a2b30c3c17d510984de1a8a449c6430c5d17de16d82be85d30f14348845e85cf00ec01c818f112605cc062809305ce09bc139809905d217dc294d27f08960c8c42a87990faa043c17282c28a4f14a429386048bef00e400980170aea15fc884800d00ae45bc2fb900922aa1f6628b84f68bef00ec01c8893007a004c00a801124be190c2fb83f5108e1e843ec8111021e149417284f922b20afa92fd0f925023fc22fbd01507da17dc8b08515201545be02b800d08c2004c00a844710aa1e643ea8111021e149417284f9057e43e48acc2db201d442601d8039112607a4062801101121a8c884512b8f32215422346a38d1e1a8a884c01722ba11840828013002a00441e0844710aa1e643ea81110a4a442480a85f7223b00dc007510987820f7c32184f321f140561e0862f0d0e)) (q (ReplayFast.packedGroup 6 0xf40a482091602069c008897d131e4a9c1d284ff0a06264407b89a106ce266c46f810501261364037800f161a4b0c4cf83ff257a07a410081fd03f2095c95683230722094c2f68811097a1ed435e881b04e94ab600980171332054c1c187e7135a1e643c187d50222175495692cd89b212dc25e847b089e10dc33786eaa5870e941b3899b0372026412b8385071a07e44cb89ad0472194c3378671134e26a435f830311552c3600a8017002606e406480c7007600e401e8149031e082458081a711be25f427f8011254e01bc007898f074a140c4c880f71342266c0828093073a0d0c4cc815306fa0e0c1bf87e7132e26b412b879901321f544cf811107fe1cfc2ea8b0d255b17844d285a309cd2c3626c84b708f60b8c886450381ee063c4cd88df020a024c0e882310476199c334808507da01b4007803503f2095c04c899f09a610d430484b7097a1a2431744ffa54e0e840c78039002a005c00981b90192031c01d803d0292082458081a712fa06f44ca84ff031616842de85c30b8a171c4d28503134113fe00a8017002606e406480c7007600e401e8149031e082458081a7133604149538995258e095c04c899f09a60ea41d2897d131e004427f8991161a4ab44d34b0d8cde08ec586870e8a0726744d592cd0f0a1da446588cd0f5a1ebc43888630a0615fc23644ff831e00e40d38015002e004c0dc80c9018e00ec01e814904122c0496189a11336041495392c704ae02644cf84d3075225f40de8189010a26742d592cd259e0c8c96889ad07221e0c172810f0faa1e643f381550b9e139c4d185630bce188a273c55109ce181427f92d590fe4b4e464886ea5a3134c1d48367071217b44cb8623252e15bc3c389a8a59f0d9c4cc815306fa0e0c3f38997135a1e6417f87830faa0e7c08888310aa21754442c7b1110a1812963c37f258e2662966c5ab254e0d9c0d38015002e004c0dc80c9018e00ec01c803d0292063c1048b01073a0d044cc815306fa0e0c3f38997135a1e643ea81110aa2175439f92cb8c0a21f43da88d30ee54b0e95383a9031e00e400a8017002606e406480c7007600f40a482091602069c4be81bd1336263c46f8105012600442e1856900da003c9618323258e095c04c899f09a64af431181fd259317b41c852c786ce0e141c68997135a4b163c19296a587005400b801303720324063803b007200f40a4818f04122c040d3899b0ad24a9c4c78105012626640a9837d07060dfc3f38997135a095c3cc80990faa267c08884d307fe4af439f843b086a08ac28a91170a5a449a953c18f0072005400b801303720324063803b007a05241048b01034e25f40de899b131e237c00892a706be4b0c0c585c30b8a171c95d899d135626441a88864a5870b7c95352c18b561a6440c52bd87fe00da40ac78d0f1e1e444d589a9134e16b41a885570d2e141412a88711172205295dc35f055e07440428e1d04764ade33483eca54f005400b801303720324063803b007200f40a4818f04122c040d3899b131e25f40088995254e4adc95e833f075a0d8c1b28991135621944ce92bf24563fcc11d83d725754afe1ea922b1fe54af60de818b077e17142e382af133a26ac4c8834d10c94ade0c78039002a005c00981b90192031c01d803d0292082458081a712fa061c95b52bb8ce21caa95cc54f0ac615bc2b489a31352268418385ad0a6121962d8869b103309542378819110e219295bc1b9018e00e40c78209002a005c00980c9007600f40a48b01034e2654953897d037a266c4c7810500220efc15782b7055226444d382570132267c956d2b7037a062495652b78f120d2400a85c90bda26b41bc86c104a61dd49578810a56b0bfc39f92b3873e4a24958c829255f235446952ad89a6188c955c56902014aa6226859ea54f004c00a87810f161e343c789ad135626a41a68307059a207c3d5882b073e0dbc1ba8153021e1f9c952c8c30fa94a863c0878b0f1a1e3c4d689ab13520de442cc34d060e4a1a0d3c015002e004c0dc80c9018e00ec01c803d0292063c1048b01020a024c0dd81a703520e1c1c5838f10b20d9c1d086070bde2cfc0c5929125261e0c94b8b4b254226c404c89bca547276c04c8a16a5430e94171925f04614a7639a873f14854a6e1e0928f00de0fb294bc34105fe4a1a949c9ed013228ea948c9d7013227f2947c3c1001e4474946c239006a10ea88ec22b078210b488e4b4b93aa02644f94b3f930202644c44b01820a024c0df813f252a153c304861b0ada15c42b9856703522bcc5a28b43169229843c380ed16320c1c94185310b5616b459f8b4b06ca0efc1b3808516020d24943c2cd073e207c464882a8a631e1c282886f0f5621fc45a86050a621d0a941c2af16020d2416688210f5a20541295281802203ea93fc5570b5e141443788710f561eb445a87ef0e8e0e640bf4e1d9c3a38641df52758c6a0faa931c64f0c5d498634086b8a4bf0ccc17a82c2a45719040f34db1869636c28a0c26d090e3fca895c1bf252a186c1df5019859a1fbc7fec8b9104136d6347862e9b630da4163d261058d0d6e1ad87289b4718c43174bab86ba0abc1df4b0d8c7a079a575c1bb034d21661d3809303520e041c586090bde4a543e0ca0f013227623d0caf1063a2662294c7f3073e1ec441844419b42368c1df42e79392) (q (ReplayFast.packedGroup 6 0x4c00b801500224a4495192930f821e0c2e38b4b150e181c304860b0bd6068c0c587a1253a03dc544d0c1213e076494d4a8780720504104838b002a004c0dc80c707021f041c39291071e4a4c3c185c7169600f49518325075206ec08280c5012600440d48159150e158c2b7929d11ea06040428245202d2a1e9499291018a1e844128a7f09b21cd447ac1811ff607440454825830a188a192c20907020d9c0a081a7007200ec0dc8013104a25fc19289b6904b08241c7838b07020d9c0a081bb034e041401e8039018e06e4049801311ea209454485ef150e06a2544c38f07160e1c1c083a506ce2a22412c987141a0c961a281790fd61ed44128324950f0314008805514ee2a1a544c1b925224a8c94987c1167e1e0c1a281790fda1eac415839f060629fc33882dd047529fe51b809913d123d6104838f07160e1c1c08141007a00e406381b90126004c00a88f50eee17bc53f47778eee289253fc105037606a402a8a7e950f134c25b8089259a11ec3338436950b10ac25b4a7f8022134c062816f14f229dc25b4a79889a022253bc3c307fe003a53ac4b7097a1a243754a7389a610ec1fe8213047123d60dc92910f822cfc5a588f185fe36c2104c1410376041401e8039007603240dc80c50126004c00b801115d606bc304860b0c1a17942f585ef0be208240ac815b05820d7c1df88f11372272c4e189c1137a1e0c2738099137e26c407b82a7055a271404586bf07aa407421a864b24f523c61af83bf020a0aa495182c305f607f411688d7801e0f0c21d4209820a024c0dd81af0be217ac2f285c90282069c01c803b019206e400980170412235c4bf89cb138627043c185a909ce05ec4df87ed0f5621fc30285530e2e271a46bc011020a0824062809315d606ec0d7860d10332eac408c055010d08260a081a7007200ec0648013002208222c1c7830f0e2942293c7b3111108260828093037606bc2f885eb0bca17240dc8209136625fc4e589c313820d2c0bc87830b52094e3f587ed0f6a1eac43c887f0a4e160a104c093037606bc2f2860d15d6031410482528eef1e0c3bb47a18ce21d2a3bbc9f913e2171c506425380aa05ba104c1bb02ca021c1578357077d05060dd81a7020a00f401d80c7019206e40498013002e0054008820905fa0e8c1d98319063a0c4c1908aeb035e1724304860b0bca17ac2f785f102822044129815b01de1ddc3d085c717422e7c2738b9c8f432ebc5d884e717591dde5c98b8f09ce2e42129c03b1022069c01e80c70372024c009801504a620640b78777171629f41a587a102f12066004806105120a3c326821090231e0c3c38bde8eef069c01d80c7019206e40498013002a004412987770f4205e45408a7714f22a143f3c55304e91e8600980150fda1fbc3d587ad105620841cf82cd172e0dd45c4477787261e844788a87150229dc53c8a85001e1cd42a9834914e608f4144828f006a1af421d87770ca6235c3a287d58f5a22da3d0c34b17262e545c885a90aa614a60bd84ff8c0a1fb4464887e84a706e412984ff069640640bc44ff94fe026453a425396fa02645c642098376041409f92950a9e18242b685710ae6159c0d481af06ce0e041c3838b071e094c0ae80ed09fe14a410487830f0e3332104c7a10b460824628929718c11e86629929718c514a665d8c4f18be1e1c94b44ff99221e1c6458c8d191e139e2d1820884a70d9c1298ba9177a2e6453e83450f0e0c0c1ccc52902f1094e08183a506ce0e6447a8aa315862af45608aab0e6e1e0c18184e703a22a241a1839f04a620ac464881289cf08ec93a910c87330e941b3839902f21fb43d5882b05c608c411d86490426002c01a92752206443470d8533073e33041818c6087330e641a28c8b191a32442d7853085d716842de85c3134a2684104c5cb09cd069e0dc80c9018e00ec01c803d031e08240d38093020a05241d18aeb05d6263c18f89a9002a004c18b89950622265c3c385c702a61f9c3cc87d50222154c17e84ff04e917561ea808a8b8f0da494b44ff83720324063803b007200f40c78209034e024c082814907462bac175898f063e26a418b8995133625f417e8013002e00441a4834113221e840a980850fce26743cc806d0faa04442a984ff134216ac29844ff91be0ecc1d180930ad2003c1ce89930132267c26983ff257a08bc21d439d847a07e414442eb876a0bf40828013002e005418c831d06260c8452a8af315de2bb457e8571028203bc57b855704ea0d241a08ae902a602143f38af50f3216ac3ea8531022109d63c382cd103e1eac41588b5073e0bac3a141a78412063c0a4803d007200ec06380c90372004c00b801500222c040d3897d11be263c4cd81bd254e0e841d283a909fe09d40c585c30b8a171c4d0899d1356140c0e8899106a20e72281cff304760e4631983ec84eb13fc95383a9074a063c01c8015002e004c0dc80c9018e00ec01e814904122c040d3897d1336263c00880f71342140c4c88275133a0e441cec5ab2582269c26f866f0e1e1a4c40c439184ea004400a8017007200f400981b90192031c01d8149031e082458081a712fa263c95383a509fe140c07b89a1133a16ac4c8839d06860d444cc815313560e0c3f389ad0f321f5408885d509ce1d544d24275831e00e400a8017002606e406480c70076) (ReplayFast.packedGroup 6 0x205e4c9898113aa27a43b9c19b0a530d2c3c3839884cf026404b899284bb031413341dd83460c7418b9280834705040d38105007a00e401d80c90372004c0d181dd13722bcc53e9295033a153c2b68573176e2ef42d787870a5107760d18141034e041401c803b018e06e406280930026005c00a80112532263c04a8097136226f412e81dc8a3f0dfc1df41dd8022005400b8013020a4a644c789bd0a3e134c470805501121dcc4d981dd074e0ea41bf838502da26d42f085b9021a188c2b189c083bb0044408835d054e004c00a8a8724ee077414786e516151dce4bf8013002a1dcc1bf8385136e23c44da47738022204415380550ee605a228fc1051b323f8c6cd8fe70c8607940f182a706ba0efc1c2839d936a04344e085630663179c1fd854a84bb041494c898f020a4a641ce825d00aa0cc407e439d89a60e9c1d48385136a04344e085630bce0fec311843b086a12dc31a851f24790976082929912fe03ec1ce89b7068a05e43f887af102e041494c897f01f60e744db834509a603f4198805910be0a9c12e485f935e024412a83d50b7e1a4c245439d86aa03f416d8deb1bda42441df83d5054e0242198c56909a629dc04482cb87aa10d20d1c141007a00e406280930346217c165899b012a276c474801105520154408800f02d20dfc1ce42cb90be0504165805506612cfe2f0862285c30b8453f4af5855e2cfa165caf50596217c0628013002a00445a082af10212d0659f881095830f0426985e115820c94311844d0ad20fb259fc1d106ba2a1a57ac2cb10be068c00b801500222bd2586c5df0c452c2e36f862e8e1f1e4426f870e93af0f0415489d7001e2bf60fc823095eb031457a80fc95ef19a43174af580aa204404482af03a20d741ea8e1c95db178426983a9074e16e42268623097612dc2188285047126264c489f3141e23c44fe4aeb92fa265c4cc88f113292ba63c8870e8ee7004c00a801106ae2a1c93b8da685c3026404b8256859700440d1885f0282069c01c80c700260b2c1708055018a024c0b5816907061dcc2698a770bc229e425b47738ee61e0c94942cb8022068c42f8141034e041401c80c50126004c00b80150596015415480fb02d2021c1ab8a8713ae36ac6d483be859701541654ac18b6e16e41f642cb859605aa543cd9f1b3a0efa165c093018a02241658a8589b229dc2f08821889a12da165c1b9167e2d2c1a581790fde1eb441082ca8eef0e341bf83850eed0976290825c94ff267c04a89de8ee70d9c0dc8b3f16961dcc1a581790ade1fb453f87ab060e235e415839e84bb37dc8488df504b9217e0d3801311ae217c00a82dd1fc5235e0d1801110be069c00b801511ad275e1e0911d001e07e411c48d781fa1484171909090bf068c0d380c50026005400880fb04cd206637b86ca8f8304344fe477387520d9c0dc8b3f16960d2c0bc87ed0f5620ac1cf83070f4229fa192c4d3150a188a163c997012a275a133cfe324ee3f9212ec267077d068e0a081a7020a00f40498017002a00440df813f252a182430c856d0ae2159c0d182c7064a0974198c33102d10c9610482e186fe01540b442c7874a059416d81028347041494a856d0c3606fc09f8141034e00f40628017002a00440d188190205068e94a85710ada186c0df813f018a024c16381030346082212ec009001a018c12e42c7a52a159c2b8856d0c36186430481bf027e040c5d580870012003402c825d896e12ec32584128413082404c8097161508265a08095182d059684883c102c9068e5d582a9010e003494a85710ada06fc09f912b05c2059611d927521210576118823b0c92084a0acc3c107d505060d38105007a00e401d80c7019206e40498013002e005400881bb0282057417e83a315d606bc2e485e50bd617bc2f8816502b605640d189b91396270c4e089b70f060dbc1048315061e271c4d9873304a70d043b9822fa5620e7a104c9cb0f06270427389bf06de26d439f85c70ee626cc469831b01ee1ed44e3901f10fa154c1ea86050b4a26ea0d1c60b076e0ecc1d181b901260c5c188831f0eee160c0d1822f0412003a117c60b0c120f041e18434841307e401b829105121014345824b0dd219bc387825d0469068e0dc8b4b2522171c3e04165820a024c0dd83a3035e17c42f585e50b9206e40b2897f1396270c4e087830b52094c0bd4165820a024c0dd83a3035e17c42f785e50c16182457583b305fa06e406283170622068c10488e90eee0594043839d001d082602a83b3074605bc043839d047a0a2411788d6834706e49498b3f16964a441a58375058d05760a081bb020a00f401c803b01260044104838707160c940ae89b911c226c404c89bd0bde134c0d4815914ee003c25e9015006d05761928209071e0e2c1c3838107520e941b381410376041401e8039018e03240dc80930026005c00a8011034617bc0d4815902ba2a1c51289db13f21ddc50e87830b9e061442f86230a9e2b04510873506061dcc46987b511661d0a560c56b0aca28642738a1a90bf173c3c184d509a2287c50a86c10b4a1dd446987b510be229423786fd0d32194c4e78aa383a208ea543c4d314ee12dc25e83c50d12003c22e92bd04021bac337870f08f210da0d1c32504120e3c1c5838707020ea41d283a1028206ec0d38105007a00e406381b90126)))) (q (q (ReplayFast.packedGroup 6 0x6e4062809311be057c18f899704ae182430885630ade15a44d189a913421e1c39b84e7134a0bfc175c31d218201644eb425791be0c7c4cb82eb133e0cc44d1825713521cdc3ce8997134626a439b878709a6094c4d284e704aa2682175c8df063e265c15482eb0f021e2c3c6878f0f2226b44d589a9134e17641ba83030e6a1afc94488d30f6a20a4452839f0dfa0d443298aa313210bae46f831f132e0aa41af81bd077e0d9c1c689ad0bb2147c3d089a90e6a09544d0855705d614a44d285bd161914a63c185a32595147e1af81bd05520efc1c689ad0f060d9c46f831f132e268c39f87a11352154c12a89a109ce26941758a8905ff05844eb8181203d0bae2ec878309b2137c4ce89a70b561afc3029289255e21f212ac35f037a170c07b818b203e01541ea88f482bf237c0dc80c501260b840af86090c22158c2b78569134626a44d0878709ce269412a81fd83fa058422a831c84ab26a44d188df132e1cdc12a8161150a23d212ac31d00b2113404581d1213d057e26988df0662268c0af825513521e1c13a89a109ce269412983a9102a4aec4c8427586be06f42e180f7031601540feca77001e07f401b425589a61e3c38b82530e2a26844d289ab0f0a139a0afc3311346265c12b89a90e6e1e744cb83311346095c4d487370f0e134c1af81bd04a6269427389a10b8603dc0af818b15ea015404583d5203d094e0de877282bf134c0de85c301ee188c0af92c8845f004400a801700260324063803b007200f40a081a303ba069c0dc8093045e066c0ce809704aa0aa4129854f0c36158c2b7856905d6172413a85a1058109d615481bd0a52280452182ff0f0e171c13a8a11067e147a294c2a9037a043450389ff0f0e0c1c29484e7077e14c450185ab15da27ea2e4c8eb14620c7c3e042eb91ca1722129c2a9020a1d1417582570662094c1c287d783ee0bea129c1bd04a6280452187870b8e28441ac837f077e1e2c52387350f39094e0868a070a52094c3c58a0b0e661e766e081811c1d094e0de83bf071a0dfc50589f70e66094a3b9c5bd167d14a61838787067e4a1a175c2a9037a23ac18f89fd05fe1dcc1758a370f0e171c5078359077e1e342948a388ee70e341bf8a3b258a283a3a2c10511ca27cc19885c993ea04344f7831f870a0c7a12ac095020a06e404982e113aa09542a785630ade15a44f189e913c21e1c18384e70a6227942d589dd069301bc542425589a602540ce819b020a06e412b89e90f0e0c1c19889e3021a0b1c1a482550f1a27ac294c34d250d09560de82550c450d262de85c313ca139c4f042558aa60c1c3c385ed13da1ccc12989d90b420abc15b89cd13ce0d241cf8829105620b43da87ab0f5a234c40988b7251209541edc6f70e89094e183878704a5095e3c787a0845f004400a801700260324063803b007200f40a081a303ba069c0dc809311be265412b826f05524b1c18f8997045e0bac4d4422f834606f40a08039018e06e400980150f0e0c1c2e3822f133202841ac87c3077e1e743c687d7135604441a687e6863f0aa40fb8289052208e4322868b15ed08be1838787037a171c4cc8359077e1e2c3c68791135a26ac4d383750e6a0d3435f822f25150bae0de878f0ce20efc11d864106c6079a12bc995037a04140dc809305c2095c18f82eb0a9e18442b1856f0ad24ae44d189a9134226ac3c3830709ce0d9429889a5031616ac0b08a8513390bae4ca92a109a6237c0de83db13460bac3d089a90f0e14a2175c8df07b6268c4ca89970b9226a43c387370b8e2664175815f86b2134c0de818b02be29dc21d8435223a3fea2e4c4d30ce210ec1ff83fd14e6084c1cec2af245608da18fd2ab037a2654950831f13521e1c26988df07b6268c1ce85298a520bac3114529860e1e1c2e485ed135a1ccc1bc85290b42094c4cc45a1837a0d641be83be8a530de41838787055e0adc4c889a706921b0495943db89a606f42f383fb0c4610ec21a85c30b8a4ada1cec995037a4a8418f89a90f0e0c1c26981051346154c1ce89a10a62139c2d08b3f13490e764d4899713461cdc1b8878709a626540de85c30c4617242f689ad073a0abc15b8991134e0d2436092b4873b060484f90c1251e0f6c03681e6863f134c2b78671087a148408041dd837a04140dc813f252a4a6407680ef0a9e182430885730ace077404a831f05520b041ac837f22550c7e0dc82091832306c4808c0b18420c1c3c3853109ce16ac60e8c15089a060418ec4f50b3d077608292950ace15cc0de813f01de03b494c8173168a2d0c5808b191692060c18387872506139c8958b4706ce058c5968341250d068e0a081a7007a00e401d80c70372004c0d182fd03ba0c744dc8af314fa0c64190819b171614a45de431d85fa0c5c18e831f13e2266c4c38773144107760d182fd0282069c08280390076031c0dc801303ba08a44c7897f012a066c04b89b1137a0eac1cc834b13660c3c1ce43ab89a60edc1d987830f0e1e244e589c7138a1b9c12ec66b0e1908a618c8313057d07760d182fd0282069c01c80c70026005c00a8011062e0c4418e831f03ba097440b831d06220c5c1db83b5037203140498055102202241149277047a3fcc0b68aeb07ae025c560898884530ecc1d583a3051208a48a0481783720b1c40b809506e225f44ca85291351) (ReplayFast.packedGroup 6 0x1eb445486ff099e01f44ab44558aae16b43a3850125a622d20ecc01d03b20f4a1edc2c50e45076641f9241039d071e3c8878d0d021acc23086b5049e0cfc3c589030f1e0eec1db83b10752085439087230c5e488c27d8513058a07441b3864903b2071c22081c9075749740f941d983b2384a0e3c019038e1fe43ff87950f4a200c41e83d303e638ea1b3ce291d0e36e400c8367038d0e763ff837590f620f21b3c8010f520f4a1b2c6670c5d0cfe340878b0f1e321c3c88c8512061e3430f861b0ca6195c32a8ba718d218e435a86b30e420cfc1ea843286bf1bec04986bd051d0d263d987e4867f1e3c3c683bb076e18bc391864f03a208ca198c5b506a605f2192c6270f1e1e3418fc2e30e450c7663b85db16550bfe1ea872085fb1bc431586ee85d70cdc16142e78c360ef41db814685c30cec16142cb8c824852163c7910f1a19fc359425d84ba3af213ac00110d222843cf425d8e223b4212bc78d0f161a1c3ae4255867605a2129c64b02c108be30f861b004610f2114c12f03fb000402881dd0f25077e40181dd91821eda0ecc78d0f161d6c2cd80b0834f203492683f683470eec1d48035005e0a220cec54102c1061602d800e83070abc0e8823082cb1e1c2a985cb0c0905861e1841482bf1364165414189fe05fa09fc39d04710326306878b14e9031e1d4860d035900de01e8039007603240dc80930026005c0088141034600dc17e83b70452031c4c789b9012a025c4d889bd075604fc4df81830a9e158c2b789c1138e139c4e185310b560d244dd413f89a623841db81bd020a170c2b486230bce270408689b503ba0ecc1d1800f00ae0bc414440c786220c5c15f4037834605040d38105007a00e401d80c7019206e406280930026005c00a8011006e04fc4c789b9012a066c0ce8097136226f40af81610f021e343c782e7138e059417f89be82cb1e444e280f71b3e36ac32183d503c626ec13486951b7505861af88e1037a04140b28185137e060c30486110ac6270408684e7136a270c1c283bf054e07640b0800f03bb080c95e41d9863a1154226808a830b0d7c26981bd0b8615a407b86230316179c02a89c1021a26d41c283bf054e022c1ea843d1fe618dc0f1415f820a26cc0af87810f1a1e3c1738859138d057e4d989b909a623840de816502be26fc0c1854f0c1218442b1856f1382271c2738307138614c42d685ab139226ec22684b709760c9424583fd0dbe1ab43174183937e134c47082530306270c27389c082bf26e42b4815e82cb1e1c0b289c68307134c0de85e707f6188c21d84350b8a0e420b2c4d30f061e244e589c50dce0ab412e415f9372134c0de81050b86188c2f389c1021a26d41c2815f077e0a9c0ef816503024afc02a808a82cb3f8c290909082bf26e419f836306ca077c4d782e710ca26ec1ea92bf0306424209fc1bd020a06e4049813f252a4a6407680ef0a9e182430c861b0ae6159c5798b8b176e2ef45dc8095012e1e1c183810d09ce2dfc5da853117322eec2d685ab070a2efc5d98365089a0efc25d827d05f500de0d181bd0282069c082803d007200ec06380c9037203140498013002e005400881dd02be23a44cd80950336067404b89db142e0aa40fe835f045e0efc0c2838d070a153c51289f9021a286c2b085651432288439a8529143a05940b0800f081207e401b41658ac20aa40b281d907d64302117c7810f1a1e3c5118a21045e03dc17f8a18845f1e4450f878d14460ea46cd8dab15ea01544e7808b0d2e121c6dd418586be0aa447481bd077e0e341bf8385144a28344fc810d1436179c0c28a210e6a08bc50c85570a52287412984d509a2287c50a83e704aa273c0e8850303024242117c35f037a170c07b86230316134402a808b03a23fcc38f83e8830b28340de88e90e2e286411781850c4613542688a1f142a09544e781d10302140a12ac343258108be0b281d907d60b8c7f341fd855206f44f8877703fa0efc3c0878d0f1e288c42c8a2083fb0d64160415f8022005400b80130192031c01d8039007a05040d181dd037a069c08281b9018a024c117835f02be066c0ce809704aa153c30486110c36158c2b7856903fa0aa42e483bf071a0e141b3827511da2804523929d0a5228fc576825684eb0e341c2858305520414086831f11ce282c5038aed0e66095e175816111e907f604a81050372024c17088e313c627a44f0810d0f0e0b1c27381fd13c9095604b819d033604140dc80c50126095c12a87810f1a1e3c13a8375066228dc51c8a2f05ff155c17f437587520aa408287d70f1e1e2c1ba8a01148e4a743ce43758f1e1e2c30f8105021a282c5038733151206046e0436793fe043451e4275875203dc6cd8dab15ea01542ea425585520d7c0de8105077e0e341c287a10b0609d41988a3b13fa28dc39a830304aa28bc2ab8529146616f42ef862309b2137c5138a350b56181443e887f11021ed43d587ad11a6218445b928907b611ba13ac35f037a0aa41df838d06fe0e143d085830b92134c1298275063e28045218a47147a28fc2ab929d0a510c7e08689ff09ce280a13ac35f037a170c07b818b00aa05c212bc19d012a04140dc809305c2238c19889e3021a0b1c13a89e10aa2095c3c0878d13d60bfe2d6860525aa141212bc4d304a6279427387850f0e27ac38a89e882bf)) (q (ReplayFast.packedGroup 6 0x71c3198723060e2f8c14f869706a21bfc45388a90f561eb446388b70eda1d1c2da830d1552282c07b8146860f071c319878f0f1a1e4405486730e46192433e83b70305071e18e84fb0f161e44642878f190e02a463486550ab6071c3c68c891d8a1a5c34a8be318de0cfc03e808512ae2aa42d0830b061a0c1c5d38a0b1896074407a8366867f1e2c3c88c850f1a32240e3878f190e02a463486551d8a1a54637869717c60c742ad861b077a0edc290807d010a255c554851f0b410c763c580a912060c74011863f07d50c763c58c7b07b2071c3c5878d19121e4464280a918d20c74637878f190e19541dd83b71d8a1a5c5f1807d010a255c55485c906160c1c5d38aa318950c7634a83cb1d1102a63c7878d0c3e186c05481ed0baa10f20f6c78f0f1a18fc39040a98c3e186c054843b0ca60cfc1e4878b0f2232140f68c6f098e1e3464486950b621e04237886110c61eac3d788a7119a1bfc1cd876c81530cfc1ee83c9038e1e2c3c88c850f1a32240f68c6f0d2a34c426385b10f1e321c3c083bb076e0ea421685031d8a195c5d3823b0472193c109874508de1ab443087ab0f8e21fc45386050152255c04582a5019e096c1af40a98f16187c1de83bb01b602b4054831c867f0cfc30d861f086a1d14377433f867e186c30f84350a061e2c3c88c850f1a32240f68c6f0d2a071c30a83bd076e36ec0a38523141604bc6f087738a8204aa3a2c5030f161e44642878d191207b46378695038e187c1de83bb00aa014c0638e0701b636345958957031e025c6f08c7707f604b2377c61b0c3e10d437785038f161e44642878d191207b46378695038e18341de83bb076e0ec41d4802f0066100c0d7912b1bc232045958109141507b63c8878f0c3e186c0f6850307aa10f4395d2290b0718cc33a45038f161e44642878f190e07b45d3865706160cfc0e3878d1912240c3c0861f0c3618541de83b718f6155c2d68747116a1eac43785030d2e2f8c03e8957008a282c0a3929501ba14141e4848b086a01640418033001d140e3c5878f190e1e4464281ed174e195c0e38ec507b318cc37841ed838e1e2c481878f0f1a187c30d83bd07760edc28181ed0ca610f421d823b04720f541eb83d9006a31ec39582e31b76051c50580e30b0507b628181c71d8a19a40f686f18f1e1e3439041ed838e140c76286690cce0854230833f082e1e2c481861f0c3618541de83b709f60f540af8e890916005c1e68059106e20e43ca879910061ee40f686ef1b76051c2918a0b025e18bc6f0844f03391bbe3c589030aa3007c00741ed867e105c0e3878b005e00d41ff804f1b1a392463b809903d9140e0e3878b0f2232143c68c890c3e186c30a86970a062f8c03e89570aa2122c21e843500b2020c042865315521684356c78b0f1e321c48185531902100c00745a18f1a1e2c64483530b6a1e4464284cf054a06e43c78c870f020ef42d045c98f1a1e2c64483530b6a1e4464284cf054a06e43c78c870f020ef42ab85a18e8e22d445b87ab0f5a1fb43e4888102fa033c3028149032e024c0638b2a8aa31e2c3c88c850f1a322434b8be30a061e3c64387810c360ef41db83c907aa31ec2ab85ad0b42194c3a388b50f5621bc28280dd028e282c07185508b431e343c58c8907aa1e3c1eb8791190a1a5c5f183bb076e168411d433f838e1e2c3c78c870f2232143c68c890c3e186c1dd83b7067e194c32b8ba71aba10f411d86970d2a190c5f18c6f03a20f5439545a183a21caa2c1caa90a6301bc007433f8f161e3c6438791190a1e3464485c90d2e1a545f18c6f0a061ab42c1807d010a255c55481b9054a16d41a9833f0f8e1eac3f6817d02fe14c42af85a11415140e3c58791190a1e34644869518de1a5c5f1878f190e240c30d83bd076e0c2c1868307174e282c6258183028e4a5407880310a051ab63c7878d1ab217563198720867f01f44ab81b9067d17260e38d5c8b8f0fdc2e1c3d10b5747fc42045a1838e1e2c3c88c850f1a3224481861f0c360ef41db8147252a10d46ae80f300661a5c34a800f17c601c46374583838e1e2c3c88c850f1a32241ea8c6f0d2a3572298c1490f161e3c6438791190a1e3464487810c2a0ef41d880dd03162aa43a38529116e1a5c34a87ad17c631bc3e4807d12ae0a9419fc4cf01a5071e31c86810f161e3c64387910f1a186c30a86b3038e0cfc2ab855b0abe31ec6348a0b07aa148c07a8722867f14c406e86930f161e346448781067e2aa40da85b506a61db446787b10fe605fa19fc5310f221e3434086b30d6a0cfc349878b0f1e321c64287810b061d1c45b87ad115201f44ab82a5099e1bfa2c1c30d060e282c0768c4a8a631e443c686810d661ad43c585310aa302145544531867e1a4c3c5878f190e1e3464487810c360ef41db85290a3f0c3428f452986a616d43a3876d09ff22d4273c8c9118d071e3c8878d0d021acc35a833f0d261e2c3c78c87190a1e040e38ba706160a8c27f84e70e8d13fe27f80dd0f161e3c643861b077a0edc2af851f828e282a281c071001d13fe3c5878f190e071c5d3830b067e1e0427f87470f021e343c58c890f1e321c19f84e5038e2e9c185845518f61e4434086b31206187c30d85530ab6320463483d50c5e100421a44ff8f161e4464282a30f1a1a0435986b5067e1a4c3c084e7916e) (q (ReplayFast.packedGroup 6 0x18e435982c70d0618ac208801f23d612ea192c61f0c3610f43c7878b1d8a3a246ae842101de333209fc0a30f16187c30d83bb076e0dc409f87e50ff210f4076880d064a00d411c85a10d2a3b147448d5d1c92087c2108bc0864b04fc40680ed0ff20dc43f280a307760edc192874510270b8c11d480d8c721f1a192c00b06e21fe409f80ed0fca028c1dd83b70baa1d1411d823904020c9493847a59d22119475b47458c3e186c21e878b0b421d1434a87a51d8a03be32b8bc081db1e3c3c680ef01da1c92400c0491ab11fe61ec813e8fcb1e343c5861f0c360ef41dd83b70fca00bc01980db252a25ec52983d90fcf1e343c5878f1a4a1e44691861f0c3610f46678655008e35623f2c78d0f161e3c69287911a46187c30d843507b21e9466747d78f1e1e343c58d250e6e345a3e3c78f0f1a1c8c07b87208f671a64604413f827e0dc43c7878d0f661f0617187b78c821c8a3d9c009000602241f5c78d0f161e3c69287911a46187c30d83bd07760fac06d8be1005e02940538657086a312417e8d01067e1b0c764413f86e2000c05182df027e03ea11fc7910f1608fa09fc7a900061e3c3c6861f077a0eec1db83b1075244ac019802b0236046406d80a90f2a186c30f84350f1e1e2c1db813f0f6633345ef897900920c723d9c61b0c3e10d43c8878b06061ecc18e87a517b601244ba47b38f221e2c3c08cc917822b0c66286950cae154c29447a987760edc1d883a9006244aa3d2c655063a3a1c3cec41d1d391d163c8878f0c36187c21a833f0f1633345288bdf00960c722d0c7910f1e0cfc3c58d21149a2f6c664865b0547012c6ac423f8d2a1a6c60140a38f221e3c3c6878b19ce33b448685a10596028c11f87450d2e2fcc1af863305460dc4007879d245219d23cec3eb01120f66319878f0f1a0f6407b87228a071e443c7861f0c360eec1db8231086a192433943718a4207b2151c79d0146194c165878f0f1633ac3c88ce70f02187c30683bb076e1e941738a2d036e157c3a388b70f5a1f2445482a307d625ac15284cf019e1bf404986bd046200d40fc84bd0a050a8e3d280a30c660b2c2d0878b0f22339c3c68ced0e8a1a5c5f9835f07620eec136878f076e0ea433a862b0c92191439182a305f60aec015829104990a8e1d882cb0f1e028c3c687910f16339c5e382a319d6194c3ce878105ce28b42af8747116e1eb441681b70b420eec67687450d2e2fcc1368615077a02a4161823d066e30a40c5837115960d4c1cf47a5859616843c5879119ce1e3467687450d2e2fcc1af823f121a003a3cec2cb0b421e2c3c88ce70f1a33b43a2869717e60d7c11f890d0f3a003a1f5c61f077a0eec1db83eb04610b261a682c90f431d1c40f88c911691e763c7878b19d6186c1db830d060628b4054811925291e661ce83ce8f2b18cc391476d87a60e761ce81cc8e8b1e5411f82cb0b421e2c4868615077a0ec43a2876d05ee003c1af805500a61aec0c580c7024a03b415f476d8f2a08fc3c5890d23d61db23cac745006200b43b647458b4235741658e2d0f160eec1db87448edb028c32987910f16339c30f83bb077a036c4b582a50f02133c37f88a90f5a22dc3c78ceb076e0ec41d4912b145a157c18687468e8b08c4724821b178d08fe11f80a30ca616843c7878b19d61e34676879119ce1e0430d83bd076e007c6ae8d27028e1a5c5168bf30abe0c3403a874712d622fc15284cf01a60e663d987ce847f028c329878f0f1633ac3c68ced0f22339c3c0861b077a0edc00f8147145a157c186823f12d601d40398bf315961a5c294423f8f1e1e2c67583bd076e186c00f8147145a0c342af81b701460eec1658399178e08c432486530f1a33b43c88ce7054a133c0238cb10cd21d145f9807f15960d4c1d885a107760b2c13680a30ca61e2c486878f19d61e043a3862f116e08fc12087ad18523264416836b073d1d163c086970dfe22a4395c7ad116e1d1a1ccc78f042a028c3c880230e55028e3c7878b19d61e4467387450eda2f1c32b80a3045e01d46588d59009225aa051c0a30f1e1e2c675879119ce1db45e386571b720b2c71485a10e8a0d7c486800f05ce28b41cc8ddd025e35621ccc0310731028e165878f0f1633ac3c88ce70eda2f1c32b8e290b421d141af890d003e003c05181490f2a0e66722821b1ab1028e16585a10e8a0d7c3c5890d07620eec00f800f01ba1e3c675879119ce1db45e386571a5e0a8c185826d0f1a33b43c0860d077a0ea47018181066e2b2c0448c9902d20d4c1cc8369014602a408f81ae8f2b1e3c3c58ceb0f22339c3b68bc70cae380c30683bd075200c40168ddd0356362c0c78b528eef01146ac476d85960eec1db823a8e8b0b2c2d0878b0f1e33ac3c68ced0f22339c1dd83b717e61a5c762865704762f1a0f2c64103c91bbe01580da8d77187c1de83bb0122023c02980da8d6f187c30d83bb076e4a32356c035047119f631b87910f1e192411586748cf70f3c1ce81ca8bab1e3c3c686390e4517263f688c90fbd16863c687910a3f18e434086b28a0730a404c8cd487d700b406d43678d76189c35b435f87760ec402b826c867f19f4312867a863b353c6a5841b1ab10c1e3a38427117622b442641c787760edc11c40a9863a1e2c3c88c850f1e321c0548c690caa156c265878d19121e0430d83bd076e) (ReplayFast.packedGroup 6 0x12dc064847b03f20a24045825b04610e46164878b0f2225d43c78d21019629342af81b70f1a348c3c08cfb069a310c17e8099053236446c080cf092a123c3e58d850f5e11ec44180a30b6218121a6c7910f160eec1d481f905120a4434586e88607002400187910f161e3c30683bd07760edc1d48033005e00d40d7823904622dcc3238637060619cc6888a77021233ec04b8d6c85931e2c3c889750012000c0658a4d036e2f6c02282a10b420b243d687c901a60334262809319f629dc07642c9854201143c5878f0f223484186855f036e187c30d87e1101e04ec08282c90876194c11281e910c50b2600480030f221e2c30683bd075229dc0178cfb1a6a06bc04b8b7282831e2c3c88975027e032c52681410592132426284cd014633ec664834d17b6011469c434d8006002453b878d0f1e186c35b815f0cd21c820a0c13f0f161e440658a4d053a300c0a08d3885931e2c3c88975027e1e3c69080cb149a0c342af83bb076e11540228bdb05920b2c1184141876e0eec3c58791008a2f6c16482310386011c66486b70ca61e3c690830d0abe1e040a0818318b21e8416642c98f221e2c30683bd075200b401881f91ad206bc621809516e505063c6878b0f22348c30a83bd076e0ec41a9834d068e2b8c62c8ca70316060c0ad802d03f22dcc6b48095188504fe3c5878f0f2234840658a4d061a157c3c68d23121e0edc06e813f07360d4c1a6835115c6316460180f7010a01e4051897509921154023804519922f6c35b818303a20e4433480350a0504fe06e878b0f1e1e4469080cb149a0c342af878d1a461e041de813f0bf616d42d88ae301460604042807b180625d414e8141018e2dcc16487470ca61154023804519921adc5ed4455836e04f406983d98fc222e43e442c9836e22dc45e87ad0f621f2441687e3019e0e7c0cd8138828300bc01683d910c904fe3c5878f0f2234840658a4d061a157c3c08141027e00bc01688650ca61d1c06e878b0f1e1e4469080cb149a0c342af81b70f1a348c3c0861b0c1a0ef41d488b5117a1eac3d887ed0fc61e7409c8ae3030206ac5b981091a22151427284550592342407b8c5890cb187c30d83bb076e08e421d85a090c71e443c5861b0c1a0edc1d4854b05f6344408580a8907b187c30a80f1244618e441bc63f091504fe3c587910c1a05041d483bd035e2dcc06e878f1a42032c526830d0abe06dc3c68d230f0204fc41e8d11021235b409c87df0fc21eac3d68837105a2b8c0c0808500f6370c6018975032a0a741cf483d8f161e4430683a9077a06bc5b980cb149a186c181854a8aa71ec443943038f221e2c30f83bd077610242018cfb01b633244ba8047012e34d20a0c0dd0f161e3c3c88d2101962934186855f036e1e3469187810c3e186c30683bd07760edc0828031005600cc09c80db0fbe1f844ba87ab0f5a1fb4430882d11021e745718181018e2dcc07686050ba2176c2eb8d1b19f6344425b84bd089a048c21f80a3015211b41b983c9073e10d414c8cc90b42310c18e82310dca18dc33940ed8f161e4430f83bb077a036c4ba861b0c1a131426684c919f6332405184b708f610d2065c78d0f161e44691878f1a421e0430f83bd0776213441e82e7022e046408d802b01da03745b980a91a22036c57181b306060dcc2a985d70e6e25d42da835324ca05040658d64907b216442681050f221e2c48783bd07760edc1d883a9001e015c0298055107a031c5718b7310be02a405882f7059d217e1b9878b0f1e1e4469083030f1a348c1a985b50f0202c43b482ef118a235441148598c360ef41db801f028d03b607682e6909b0eec1db83b1075244aa41ec615077a0ec402a806f01e2062a41bc7ed0f3920ae45e881f910e1f8a40bc41b1d2214ac74146ff85361bfa3fcc05f0ff1200632c880090271e443c5864d050e1baa3fcc02d001d047608e92948f3b0d4c0bf431d8f3a0c7473d841f1d0d03be3c8878b01de19543fc40ef8f221e2c0778cc8901b0eec1db8aa28eef195c3bb47e58c721ad23e3c7af0f95045e30d83b7022e4a523e0c7f7033d1ece46a87f68bab009c1f64391804e0e421b8c13d0b9205fa078c37101e1147e02a80c6864b203411f431f8c660b1a079c069001d03c605187910f1a03c418f85d50f3a147c30d861f086a03cc18f878f0f1a0eec1db87c106491e7618e84210f391d1674f8ebd0a563b422eac0f1063e186c30f843501461e443c7878b07760edc6a58e7b1d0e107c6648ccd01e6195c7448bc11026175218fc61b0c3e10d43c8878f0f1a18cc19f831f0a0503ce3c8878d0f16333c34a8cc881e303c407983c30e8908fe3c8878d0f1608fc3d98d228e8b18cc09f878f0f1a1c8c39087c705c603e4007835f0d750b1e3c7878d05be1c8a079c2df0ba903c61e1813f01ba028c3c7878d0f161e0430f861b087a0b1c3a280ed0fca0c9407982e301e203d440a86951a4a333c5738d0b0caa06d41e5927e81e71e3c3c6878b0e4a03cc0f288150d2a1a644068c08902b1e443c6878b1a4608fc406c35f001d0c9630f861b087a1e443c7878b064a3b146908cc90ff3196c5ed47e587760edc3c7878d0f811d163c7878d07760edc3a287c18f8208ea3a2c61f0c3610f43c7878d0f16168419286951a4a333c52982a397c2195415142c787861e443c6861f0c1a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2c3c78d250c3618343d4811716f205e4680844d1a3a16a42e8814d02f61fac3fa88d5106a21e4444858102ca139468b8409023615120bcc067099e0a940dc878d0f160eec1d48179012e176c0a580cf19521f1446a886709321af43618c49047a0a2a171c30d0abe0b8c38f845504da011402386910fce2f841b28cce863f1e2c3c680f100fa25ec038801f0f5e0c7a3d6c7910f1e187c30684bb096e19141ff867282f306e404b85db019e1f143e588d5115a1fdc3f8819f072605e218fc31f0f591ebe3c7878d0c3e185413482e30916148439247ad8f1a1e2c48887ab801e0514033878d0f16187c30d83bb076e08ec21d8be11002333a0a2c78d0f161e3c6928067077a186c1dd83b7006a00cc119814517c21ddc52947a18c82499a3cac0550aa11dce2a081268e5718fc3c7878d0e420f84007451f8c7e147a264c78d0f161f5c2648d168bf713ec39045a1836e0c342af813910561d1a2c1c8870fe510561e1861f0c3610542078647087914a63c8878f0c8e19d2264c10b1bd111be348862e85df0bbc5708abb02a229c2177c2ef167a0534652439b87864782177c14f02962dba16dc64b0dd1056e3c7878d0c3e186c30a83dd087a148c07c879481ef13c42a340ed86a616d43b484ff0e85032e15d8724816713c4291406d80ca003a033c78d0f161e44691878f1a42032c52681b70abe0c340338c5900da0e6c30a83bd076202cc07b818a81671e2c3c882ef0166243c07640f78f161e4417780b3121e1252076c00f00de03c2036c7910f16032c526815b16e60424688810500ce316417780b3121e186c30a860d077a0ec42a3800f00a6015402c806d15c620f40c5406d82e6038407d8d9b031e35a2033c2ef0f161e440ad8b7301661e3c69080cb149a0c342af878d1a46243c30d86150c1a0ef41d880ed00ce0b2c007805300aa11bc0c58ae30b6a0d4c1b880e31a1201b40828109020e34440548547018f13c415d875e80db1e2c3c883b100ce18541de82ef0166243c063800f00aa062c571815b16e6217c05482f70576370c0a58ca680cf03b417780b30f161e3c3c88d2101962934186855f036e1e34691890f01ba0b6c07b800f00a611bc09e87df0fc21eac3d687ed0f921e74571806d00ce01bc601897501460a7426480d288df1e443c5861f077a0eec1db823b01b62f6c022897481db031c324867d0ca61e2c3c787911a42032c526830d0abe1e343c082df0c661d1c3908673116a1eac4308529085a0f543c6878b0f22348c05185b107920bbc059890f0c3e18541de83bb0762003c92d805700aa036c076818b012211bc349826c8a53031c33e865305de02cc3c5878f0f2234840658a4d061a157c3c68d23121e1e0430f8615077a0ec4007805500b2062c57185290d26205424580a286e306dc1b840f78f1a1e2c3c88d230b6a16b457180f71a11147e3c7878d244d125602a800e872322e43f043318c3e0ef41dd80ad01b50bbe3c5878f0f2234840658a4d00420c342af878107760edc1c8823b0ca61d1c45b87ad105a22cc3da88230c66479c0ad8b73018e07a428f80a9020e0dcc177415b81661e443c5890f047e003c00f823f01661e2c3c8890f001e125416580b30f161e3c3c88d2101962934186855f0f1a1e0430d86150c1a0ef41dd83b70752008c1c8823b0ca618cc3a387210a0622d445b85230f561eb43f6882d0a3e0b0c0ad87730355056e3c58791019629340db878d1a4605240ad833115c5147e063878b0f1e1e4469080cb149a0c340db878d1a461e0415d81f7194e310c1a3836b073e0a6414b897500ea300a1c8c02301961e443c7861f0c360e4224ac2cb047e02cc06587910f16243c3c7878d07760edc3918633001e08bc11d85a087372b8c2da80e10f3a172409c4303905a0e7a11fc3bd00a6147a063c0b30f221e2c487839b001e1e443c6878b077a0eec1d4805700a601541818289018e310c5b9809512ea01ac03480a306ce08fc736439b8f22032c3c7861f0c360eec1db8021004608c41c8c5a1045e10d432385828607014c02a80b11ae90b2631a8672828318dc317413f9bae378430f86151b9e122c23280a281671e2c3c8890f001202cc066802f005602940538cfb05fa04fc6e98de51b96123c6eb8691049201f422d413f8f161e4405980cb149a0334017802d0056218a066c61f077a0eec06d40c98f221e2c30f80c905f902ce164878b0f2225d40658a4d0c3e0eec1db83030166332402384cd019a04fc0a08239063a07e410080c9072105063c8878f0f160eec1db86450ce6189c31b8afd0dd504fe69a8d4f0f221e2c30f860d097a358424b8cfa819b00ac01688631a7902ce16481410f161e444ba813f0f1e34840658a4d061a157c0db87810c2a0ef41db83b10d6e194c1cd8093005a033467d84c50bf6310c0598b730bb612541cb829d1806060c62c80e10e8e2b8c459818b0f6a05243e044958f161e440658a4d036e12522fdc78b0f22032c52681b70532125624a80ce819b0e6c04982c90d6e194c3c58791019629344ba81410f1e3484186855f036e1e0405a80b716e6310c1bb8299092a033c06685f5025e06843fb87b511661d1a24ac78b0f1e1e44690830d0abe1e0439587c887371e2c3c880cb149a25d416483030c36187c21a86b70cce0024001860d07760edc1d480ed0722) (ReplayFast.packedGroup 6 0xa3c249846d1cb210cc20d8c17196e1b04659446d87760ea41db83b10c9e11b2264c20912b5130e1dd83b707620ea424cc64908db0b3c02a80b08873063c050800124361f0a21bc7910f160eec1d482fd0dd219341444427836a038c184813c882b1c6431743eb8bc61dfa1b2cc0f242e30ea1afc4e30572036a192c4370c3210e218fc4d110410c7626c85b90c450c1e3c486fc85cf0d4c3b542e38c760fa2164c5630bce134c31142a38c9e192c148429b805602e2117c1b90b6605fa0f6c3c70fb1069e0d381f282f30a0412641658f221e3c323842d0591056e00f814580ae003a09fc47b01e30164044407f8abe133c15281b90caa011c06984270f9e20d4428407d915e01e644387cc80e71e343c5878f1a4a019c3c0807d00e6194c03c82e714a606dc186855f0e8e22dc45c87c9115203c4066897b054a133c37e80d30d7a011c0228ccf17c2199c09f8d01069a01fa09fc61f0c1a0ffc25e40f18f1a1e2c3c78d2500fa01e41738a53061a01cc32987810abe1d1c45b88b911521f240db8067012603744bd80a5014e3124680829b09861b0c37e40dd854a133c067407f8d86312203cc0730ca601e403e878d0f161e3c6928781077a187c30d861507760edc0a38a5301ba01fc08285a101e210d4294813f004208c417b872102561504291413f8f161e345298911077a186c30a83b1092a062c57380e31a16148c2a0800f047e049a078c78d0f161e3c69283bd076e01f430d814714a6157c18680730ca61e043a381b701ba22dc45c8881116a232443083c90a3e04fc07883d519da019c263878d0f1624443c083bd0c2a18341d8849503162b9c2d9860508da10fc2cf8d1d0af615f46ff40f18f1a1e2c48880dd027e1e040398653077a0edc03e861b028e294c3c78d2500fe04142d080791a160fb40718ae700de1caa03fc0dd0c3e186c078807f086a04fe1ee81ec80ff03c406e878d0f161e3c69283bd076e01f430d814714a60c3403986530f02157c3a388b7117220b444081b700f2019c1dd85290042479c118872102b604fc2648c89057607dc6548c4905360dac1cf834506862b9c03f8c08827f019c3c6878b0f020fec2788d011a3a130c2e686050b521694573808119d903c606e878d0f161e3c69283bd076e01f430d814714a60c3403986530f02157c3a388b7117222040db80791222019c30a83b101e210b409f83fb1a02130c390852309e2347400785cd00aa18140c585a915cd04fe03980f10c8e0374216878b0f1a01e4488861f0c1a1054317800f00b2014c34384ba81e303743c6878b0f1e34941de83b700fa186c0a38a53061a01cc32987810abe1d1c45b88b9115201e448880670f22187c30683a9086a147c2a292150e420f5467684c70992322417d86490cea07dc62486ff0d260c9206ec78f076e01cc03c879107760cfc3398649242a08c2039c07d0f1a1e2c3c78d251222019c1de861b0c2a0edc1d880dd03160154078814714a604fc66786551ab2011c4bd8073001d04fe3c6878b077a01f407883b10c2a03740c58055122203ce117800e81e31e2c3c6807d05ce294c3c78d2500ce0ef430f861b077603c466786b708762f84017877701b625ea06ec78b0f1a01f406e82e714a6000c00483bd0c3e186c1dd80f301e2333c21d813f005e036c04440f18f161e3403e82e714a603cc1e4878f1a4a0c340338781077a187c1dd865501e236e4023812f12f61bbc6ee40f38f1a1e2c1de861f0c360eec21e87e7199e25ec18e802f01b503763c5878d01ba316c03e878f1a4a244403383bd0c3e186c1dd83b701e6051c21e8a53199e1f9c32a897b1ab2036c025805317c208ec0eb800e81e71e2c3c6807d01e6333c033878d0f161e3c692865512220ef430f861b07760edc0a38d5914a6011c4bd925b01b503ce3c5878d01ba316c03e878f1a4a244403383bd0c360edc0a38a53004604fc35d880d17c21ddc079897a827f01e408dc78f0f1a0bfa078c4cb0caa156c18340dd80f21e3c3c683da80f301f43c6878b0c7e190431c863301ba1c7c62d80f118120d7c03c8ae70f1a1e2c3c78d2500ce187c30d82e714a6038408d8db880f304fc3c6878b122201e43d5897a81e31e2c3c680dd0e3e316c32086330c7e1e343c5878f1a4a187c30d83bb076e08ec21e8be101de051206ec6410c6604fc06e80f0828b0714714413f8f1a1e2c3c78d2500ce0eec1db822f10b2333c529823b0545037631986410c7e1e343c580dd028a0fac4bd40dd8f1a1e2c319863f0c3e186c06e40f18f1a1e3c319863f0f16349448880670c3e186c00780f10866333c32a80571cd103c6078878d0f16244403e83b70f1e1c9427a86390c7e189c1de861b0a82016411f8143027e2de452981070eba0aec64440f18c6618fc03e878d0f161e3c69280670c3e186c30a85231a1603c408dc655087a333a078cdb91d0e13f475d407d8f1a1e2c488861f0c2a03c403e82c70c7e18e4245801f022f0164007407d80fa1e343c583bd0c3e0eec1db80030f42045c01a802f0462036c4bd81450c6614a208bc78d0f16187c30d82c70c7e18cc06ec433063a333a03ec0f10f1a1e2c488801f00e2003c078831f090211ec033878b0f1a01f44bd84cf054a0214573801f01ba1e3c692891107760ec408b8a5301fa0b8c07d4117887e019c26781b90f1a)) (q (ReplayFast.packedGroup 6 0x149c419482990520e7a41ac39f106a20ca25fc64b096612e60178160852712fc30584b8851b0a341d282929153125c21c48a789f621a2281c67d00d61e443c785030ce922960e384cb06c9206e46a881a913f478c3fd489d9d6e14ac755485f858a1c920bcc05d02f12056347885e838f071c3c7878b10291f8e01887e291071a14130824a90f3481c225479f8f3e0002439c281005a084a0e4c21d039121be20d85c38b860fd2434c01d07a1219617282be88df0f14237486380d618ba430c3bb076e08c2416c3c5104318cc317476d803a1db2377c71f057d095e29983f88403095c07741d79642025c4a9416783a21c8a035c16700d618b41dd83b71042192410081ff001e0afc0eb823a838f1e3c3c581c7243a02a20e3c7330e7e31d20b3c8210c9e183430f81670126193425e8649105a1bbc0e387df10871eac7344821905a20823fbcea30dee3a7a377c64f0c921bba3f3cb27012e25523ebcb49012e258a3d5c7910f561f5c32d865719651f5e3c8878f19ee196465a425784ae1c623e7c21f03e5071e0e3862b080b1e343c585970eb50ef600e83d284af1cfc3da41c7877a095c3278647038d0ef60b382570c9e192c416883d01260ea41dd82910c8e01ac31683bd1d9a1ec420280f28f471e443c78b811862195c61743bd8f9e1e8c0b382570c9e192c416883d077a024c1d483bb05221e3c3c587d70fce1cbc62347e78f221e3c39986bf187d1f5e3c7878b186a1ccc61847cf82ce095c327864b105a20f404983a907760a4432383fd0f6239a23d1c16704ae193c325882d107a0ef4292809307520eec148864700d618b476a8e4d1d920d943d882e5080a07d440587a3001d0ef612b864f0776191c1db823902ce095c327864b105a20f404983a907760a4432383bd08021ec43fb8ecc877b059c049864f07520eec32582910c8e18ac3c6878b0f9e1f5c7224257905a1fb40b382570c9a1834049861b0a860eec1d4882d051e0ef410081ff0fcd0ef6306861f02ce024c32684bd077a1924421861b08761c621dec64d0c921e443c7878b19e233d467983bd1daa3b2439a865718e207fc5e448439d3a125c7644815902a33d23d8c78f0f611eae3c8878f0f551fb64318e768f5f1e443c787ae8fbf21844218ea284af18ac3c6878b04ae39443ebc7ed0eb91ec63eb87df170e19545bf42578c3618342a1816701260eec1d4825705121ec441e886310c9219e3c8878d185e1a5c61948658f1e1e2c61e872d187520f671b82731ce11ec612b861b0c1a150c32287b1038e20f4431ce650a56396241ece690e331e3c38c883c90c3124c24b8e9490bf1e343c584c290a3254c04a8b2084af01ac31582570f530ce412542578776059c04983a910a20a4411e82568e331e3c3d491f50e31214603586a29087124475941678c561e343c584c302cd20f63d48cc10cae2ee2416c78b0c561e34261482b95b2052c64e48239162227a3f9d1df10711f6634a80a28faf1e443c787d88f43000492a880a8eef3b542998de48b0333fc61886c119ed0ef63c8878b0eee30aa0b3cd791cee059c3888e6482cf059c3c5862b0f1a20843278e591cee193473886491cd21d6c2cb85811cba1bbc1de848f040a07ec3f987a082cf208473b864f1cb2193473886491cd200b43c5862b0f1a1d6c3ae806b0c3618342ce81670b3616047328543018614ac10287d690431e2c315878d0eba0eec1db83b107521fb4167480d8f1e1e2c0338d150caa33123ebc02d00d61e3c06181fb0fae203435f881598e21cd4679480d8f221e3c686873518f91ea63c887a88fcf18b403587e68fef1c4475d47e385ee04b21dec62d005a01ac00783bd0c1a0eec1db83a9018606ac17b87e3057d1fd629687c28fe71cec3da47ed867602c237ec7910f1e1e3437e47a997a247d465f40ef8f1e1e2c03380ef0f52196466647e7801e0afc1dd83b70fc7082c0eb815c8fc3148c39047cf8f221e3c3e747df8cae196461047d9987e2e1432d8c1e8faf1e3c3c580671a2a195c5eb47cf98762e0c32b8c388f9b14cc3e147cb8a4a1f0a3e2c7390d991f0e1fc87c18002210c46187968f6b1e443c787b52476319432b8c668f4721ec3d1801100011ed63c8878f17462e9432a8b988f63192c32286ee8f5f31f45cf865718fd1eae5e58bcd0caa2ed23d4c78f0f1603bc5ef43658f1e1e2c1b247a18f1e1e2c0778cfe8eef33d43608cf086cb0d943bb87350e6630323bbc78b0f1e0d94054873718791dae461889c8e57493c0fa47198caa2f4a37fc51f1d211bf668f8bd90cb6331a377c61f0c3610ea361c02103c51aee316862500460fa235bc2cb04d916ce75f87111da9168635f894f012e2c522c0c61f0c1a193432784b48af7106c1e7406b80ae01aa294c6f7091e33da265c6c50d86019a261c3390eb91266236893b01362532236c09701322c4a21bcce119be1a5c5f7423f81461e443c68cd10d7e2fb434b8cd280d711b430f860d07760edc1d883a900b2014c72e8d79086e39c425d828f0926130c736806b0dee1264734406b847e1e443c68c2f16b233e404a897100d601a4668869b17e9130e31586250f221e3424386b2886f18ac30f860d086d11b6315861f0c1a0164029846d086f10dc32584b688db014c6bc80591cba130c7348e550f221e2c30f861b0c1a0eec1d48e710976) (q (ReplayFast.packedGroup 6 0x150c5bc841700d61e443c7861f078218bc34384b50a5220346798d0d0d7e16ca294caa90e8a14a474c87111d4d14a63c8878f0a5216ca5c7c03508251b0e12d86c2971b0bdc39d8c8297072e0c1e18b7d171348dc7324b8780d60f0c29a4b8380d60f0c6da8b8316f22aa43c8878f0f1a187c30a83bb0762397428f82cb09163954136846517e233a434b8ce2818f1e3c3c6878b0e42031c3914b858ca61ab43d54b839552097428f8e890842357212ecaa904b92df60358db491eb23d44184b798caa019c3968b7924863a9a5bcc3c30caa019c3968b7380d636d473b46ad80d60eec1db86ad08212dbe0e8826c96b308740f84b5385ee0492171c48705c519ee00e867a96a3351c70b80170cf52d2e246872a969349444484af79b960bdc9244aa98f161e34340875b0eba2aa430a860d167a1a041e38af696870b945a0c2c5057d2cfe3ae875b167b0cec2cf4b258cfe18ba171c02305c52c86342862e913b227474a4b1587760ea4017803505212c3610e81f2961709cc0f84b018d0a098402b82488f47124c3d14afd8d022bd257bc06b15eb18e43174ac989ce20c22c0cac90f221e3c3c5858095db1afc6204ae780c22b9a502ca0502122c92575c3bb076e05723fec3bb076e0ec41d487fd059d2b9e19b824c90f70f2400e8090907b1e840f947df902a1f7c41e887a95c700b445b4acb8d02230a564c4cb0f221e3c3c58c3f0d7e311a561c01d083619ea55dc68300b2120422d47b18f62132c3d54aa98c720f143418862951316ac1fa4a858c7a18ba53fc3150e9529de313862b0862104c2b2867294eb2d440a58ac894e700d41094a71851a0a3c01a82a90421294e2b48561081929366bd8d7d0c45290e2cd84f694771f041fa4a39882e19da470c26f11c128de2478446946b37746ed83be94671da4517c4e711ad28b623283d3089213ec2ba84f6944f13ec27a4a258c8a18ba510c4fb09e5287e2cd84f882ab1e7c3f48154942b0d7415383be9423192c2084a0f8e3a1d82501c4db15d127fe29583f693f7135420849f7884223aa4fac8570891239e00d894f11cd27ce01091ea93df1d4c39449ed8a4a104a4f5c4470d321b2a4f4c0171e29279e312841093cb191c20849e1806a00bc7d249db8a82067420984d313b5277600b879a93b7104c27c8431137527663cd899d10ae22c2048c091002e004c7f940919e32006c777408d8122001404649d784de10e24eac4f709ea14dc4dd49cf894225d24e6c7610eba0e241f549cb894210bc20849c9885e10c44dd84f909ee14f42878622938f18d421683e8938b253c1e945118a2213da4e1c51509ea13dc1f38537085226ea458c417116126fe2ba89bd8a4a13e24ddc5870b22188a4d9c0191ffd26c631f83e8935f489447149a98a2613d24cec94f079d265e009879e91170cec44549958d0e230a4c8c6f70cbd2626324827d130308b4107482582d606f4412497b806a25524bcd201088d25d6214841092e3191c216841091c7086c471496b89a20fa24aac64712a9063600a9256818712340c680c292af15d42254955885a104a4a9c3c10c6a18ba4a7d1ff0001253620f83f6922312449048446921f04bc009811324b21e7a486c0130f4d240619482c0865b0cb4480490389ba036a480c335077d23d6273876891e30e1c0d748ed8026495a475c465002e0f3a474c2c50e4d22c6458841091cf119427e91fc91cb088c471c01503952386172821291bf0a1c10748d584de1bd437648d385ee0b0a464c2f705c1231e02a80230782003a461c3c1247d230634383c30c9649c245cc64300520fb2458c48d088d228619d82c0912f00a40f3488d8f2e478c1fb488b80aa06040b7449587861252443c2c50581125601984948d8b12441fc40af878e02ba2d0c6c50b4103b63c280ec84cf099c53f487b80d649123f6c8150fd9109e2ac842685cf1e14173434d80d60d323cec1b50f39213e18b8baa8e8f1e1c3a3417d836a05f20bdc1b502f505fe0da817e8eeb1e0c3ba47438f0e1d0a069c1b901a5033e0dc80ce827b06dc09e4139836e04e209dc1b702751da63c287688ecf1e143b346fb8f121bea413c887109d1e9e41387a68fbb209c3ee47bf904e1efa3edc87b0fb51f4e43d87d28f7b21ec3de4871917221c23f4c8a10fd11f4645087d0911322c444b4881918622323dcc8c30f7121fe460888a8c0b2224302487d91021812418c87f0c0920be43e8604873f20c41cf4793905e0e7a000c79300011e9e3d380008f2f1e5c00048c58f2201ac3c586e8916f0f0492d419f8366067a068c1b901a106860d981a0863f178418f43eb8f160faa09fc023027d0b8e1e082e281bb06e406e45d5878217520cec0330339032603580c882bf15a40af4183862e060a45ac02124ed22ce1e09274915b132c8ed40db8382036a0c5c1bd03150fa61e083e888b70f1422d41af837606ba0d5c1bb03551c363c8870c8e171e4438543e787820f9a1f6c3c107d913d61e384f489e70f1c27943e587820f92209c3c30825103e1e1840e88230f0c20844f7878e13da27cc3c709f1115e1e2845688bf0f1422f4147837e051a0a1c1bf028511661e2845888bb0f1422e477f8f161dfa3a5c78f0e9506a60dd81a8835b06ec0d6488380ae220a1afc1c106bd0ba603282e89067205472c480f9172203a293c39f0c0a) (ReplayFast.packedGroup 6 0x15d43c8806b015a1bac13786e9091a101430a860d07760edc1d883a90162167c40a8df3059e204c0d68d7924962bda11fc14d160507163c8878d086d03ce314800e815b18cc05683bb076e190411d40cb8f1e1e34674869717e102b65cb80cb015a2e4c37b81c508ca18cc31f8e86815b2e4c221807301962e5c37b80f3047e1e3c3c680ad0616334c67483fb19ba1ccc3198ecc86171014554861f0c2a0f5c24540ad888601cc5c980cb0d8203cc20287910f1e1e3430f860d067e0c2c67e8bdd188a332c25d80ad100225da185c443080a2aa43c6861f0c2a0c2c41b8cae86172e4c5cb80cb0dee110c03986c10df203cc11f83ef080a156c2118827117a18fc2028aa90f1a187c30a848b178a0c2c3a3442395521e3430f86150c1a108c21283c90916334c6138bc5097602b402489688197187c202878d0f22110c0798cf90f1e347c0398b971552185431f8633091633943d287331a1e032c8ec84650dfa3a1a221cb97172618cc22186f7102a39a2221c6330f161e34313875b0aea019c0e2861f080a1854554863f091603cc5cb86410f221e3c1dd83b108861a6c3d2872d173a3002221c0670f221e3c6718bc30886214c8ff872d1d9a3a44719865b09fd07162028eb701972e4c5cb84050c663abc37b80670c4e1e443c7878d0f161d6c3ae87110e761ce43968eab1906032c68640f38c7e2e4c2028aa90f221e3430f8615091603cc05181c50d7e3392079c6330c3e18545c984690926123411f8b970c52186c3068465149a3a1c01787b100a603ca0e2cb93172e187c20286151552122c3ec80670c8218cc23484930996123411f806b0f221e3c5e18ce3184a2c5420884170d3e07143968e32838b187c20286151552122c3c8878f19c6019c30d860d043a071427f8a4d1c760a0472a44ff803a0f3a0e2c30b10762224350872d06a2071462a871f19ae16b42ab876909fe1d0a34fc61f080a1854554848b0f221e3c67180670e5a3b32235c7d510f911a65c984cb091a08fc5cb8641080a01ac3c8878d1a5a388c406807315da1afc2ec8b1517b2104420b88431cfe1e443c6861f080a1854554848b19ca11a4235801d0f1e347c1858ba109f61c7c1e88c5710760714444869e97431e343c787911a3e01cc3c08d070aae221445e872d0e85210e20286351d5e088c6a9480d8c7e20323d8c06b08222c543d8480d972e2e4c2028aa90c3e1854245880d0fb31afc3ec480d80ce101430f86151552122c5cb87910f1e210c34d880d19c5210e3208aa907760ec44218b9d902a09b2421c0670f221e3c600880d880a1cb475b423f880a2e4c11f88151cba123c419423f8c820ec41dd8aa9102a09b4202861f0c1a12d45cb8b930f221e3430a823f17ee33e437b8699101a334a11fc64107620eec554881504da101430f860d096a2e5c5c98615173a1a6c11f848b07ae18d44214b9d8c820ec41dd8aa9102a09b4202861f0c1a12d45cb8b930f2218545fa86f70d2a08fc406c80d0915032e27880ca9733007420b83d0972f2aa440a8e6c972b00d41084b9395523b3c2028eb30f221e3c3c6861f0c2a0eec1d8863f0c823a34245846501463b543968ce919c6205434b826d17e12e46230808c971b478c1fa4aed80e61e443c68aed18652e26033869500e51016202881517112e0e10d81a696f32aa430a83bb0762007c01080cd031609b40464b3f80b21172485c065049522b6032824c880b189c202489d80b211ec22d48678d321a5c64b4817887a104a3fbc26d010d1fb630f86151552122c230844710a649b43fb86f70d4218fc3f647f78c3e1854554848b0fee203631a8e688fef187c30a8aa90916118403587910f1e39a40b286731066105c3bb46f187aa0f5c37847ed8c3e183425d8167170a2aa43c7878d0c2a1fb417f848a8fdb0eec1d4828f0c3e183425d8867049e39c411f869b11591dde248825da4a6111a0b3c1670eee147c12e47779552059c294878f0f1a3a243bb92230e4236ec27d801b07a220fc92082cb0f1e1e3439182c5155238b40e682231ab91dde3c7878d0c36185439082c70a45059e2d988150a52194c55487910f1e1e3430f861b0c2a0eec1d887770f56122c72a843308ca32ac6568be90cae09b40b38bb28f57205428f8b888eef194c3c7878d0c3e186c30687770866147c39083d50a861fb43d586970d3233723d5c7910f1a1fb4687869b19b11dde2d988150a521ddc1e0851f1cca1c445b947779552187c30a848b1caa11943a2c7910f1a32ac34b8cae8b67205472e45298fee187c5c1860d00d614a41e3862f0d0e12d45bc85b30a4a13e43ac859b058602c43a28ea31c9a0bdc3bb4745902a105c1dd83a90b020a2c0fb80ef0e8a1eaa3fbcb831d2a107c6a945b39706187c306806b0a520f1c3178687096a2de43c8878f0c361fdc6868cf70a9648c44068ea3083e16ca406c78f0f22019c40a83bb075216045c6828a8fef2e0c0358529078e18bc3438aa90fee107c6b086f71ab916ce2478d608a532e0c5bc841715521e443c7878d0c3e186c3068543102e1a1c25a85291a1a344c4068cf30d7e3b3c75986950b6514a630f860d096a14a444e48178f1a1e2c30a860d167d1d1639c92308b6718345c1861b0a862de4554806b0f221e3c30f86150b66122c4858ce319b618bc40b86870fed16ce3068b830c36)))) (q (q (ReplayFast.packedGroup 6 0x1044064861f0c1a032a0a1c61f0c2a2aa405886f10915032e45b80c7097502c603380a315521e443c783bb0762338c06580ef04d9019e058802300fe04c403341338bba0dec29341318c3e1854554848b014603341e180ad00d60eec1d882c70596479c3178815015209b40c58133047e050c3ac82bb02ce04c4100873516e508063c8878d040108fe051872d0f490806636869718d502c60588072838f2974084898282cb2b145a6814b1925050e3c8878d028605944338c9482cb1e443c68a750d2e2d3c0a58ac682872f94545814b160504ce3968e0e826308fc54540f98e5a3b0a077c0cd0786068a058c0c7016103b652b8b05029e2bfa063c30b019902c603380b10e5a3b52058c0cd019201ac30f80530c1a12ec0b083bb0752015c1478055015a1e3c3c6878b01621c8439180c701da1d7c16582bb15d503b630a860d09e2167a063c3bb07520a3c30f860d097603242d980ad00d61e443c78675041e39146ba87fd0f4502be347833d049502a6056878f0f1a186c30a81c70fc101fe082860d075206ac0d7805b015a1e3c3c6861b0c2a01cc391872101f2008c0e3852280f70324554861f0c2a22dc2454067820a213403d80a90146071403380710c3e185455480a3038a122c0118073819a0f0c064800e80cf028c03380730d2e1e2c54883530b6a05f42c188cf0ed101ee30f86151552028c0e2848b0792019c0398697015a1e3c3c6878b010a01ec4e9894500fe0bfc5f540a98c3e185455480a3038a122c01180cd0786032429881490c3e185455480a3038a122c1e480730b661e2c30680af0dfe167c054857f15c22924186855f01d902be30f86151552028c0e2848b0e22147c054c0cd0c3e185455480a3038a122c0b28067015a3aec5c386f71d7d028e06680ad15521e2c30d86150c1a0edc1d883a91da21c445c38ebd038e488c07780b11c0e062c72480af1bc206ac0a1820101461cb439880a9018e0aec4158b6681472aa476887111d7a02b40668b87038e02c472480af1bc218341d481ab0c360edc91181430402381c6dd82cb0a3e18541d8818b00d60f0c6da83bb04da187c2458d3101461cec4878d5c81471e3c3c5878100ce01cc0518b77180e2b9452884c70b620d4c0c98191053e04cc098852684031e3c3c587390e5e2ddc0848a50815f033403582f7015d071e3c6878b0b360cec3af41c59712028a0b3c7910f1a059c5f78bff0d2a2ff20b3c24f0f221e3468c81c481df02b48f340cd819a02b419f40cd819a0b2c056879100d61e3c4308674819b02b43d58502819316cc0568aa900d61e443c783bb076e0ec41d4800900060804077881502ce20cc73682cf1cd200b433a867d019a35e40fc826d0922032473887ed011503be1008035005e35d430f83bb01b618341d48033035e02b403587910f1e0edc17d8e51038e102420186730d5a39142948b8501de1ed439a87d6838f080401a8e51076e0ea401982fb005e35d41d883bb059e16cc056806b0f221e3c1a6867506620ffc0e38493080a39321a6c201006a39441db83a900660bec0178d750b6602b43c8878b077608e43d681c7069a124c17e8e4c840316cc0568aa900d61e443c7878b0c3e185410086750ce61094019802f02ca0ffc20180cd069a122c17e83651b2a3b4476a87a504e6124c6114365876e0ea40f482fb0f221e2c17e860d035e071c1b288a51bca3644176842310a11096056879100d61e3c1008673082e19d410a8815106610940158dcb1cee11a629982ed034d109641988150f1e1e4403580ad040219d40f4861f0c1a12dc1a68d7901921f7a100c0ad04020cfe40a81671cd108060f485b30c3e186c30683bb076e0ea4019802f252a06bc06d823904020ffc20182fb067e10946b68d351b2a087c176844395de2e7c08489b4884b0edc1d481e905f610943d78437043e35941768d3c886f2be45e48097128110961db83a903d20bec30d9295084a10dc39e8de8886f0bb4086810b1aca087c4c744258f221e3c2118c731736195c63a442381521e3c24987e70e6639dc76a84058d16231219fc3b7075207a417d860d035e1e3c1dd83b11b1628d476681c705da02a40eb87330fcd08061dd83b703d208e430f802f01b600cc00585b3015a01ac30d860d07520bec10085250812151c19f8529170a03bc3da862f080a39dc6ca868b09263b52202c60d075206bc3c782ed0e6a1f5c6b6433f815a0eec1db83b1075228d46ac8ecd05da243c9118db884030eec1db81e9047200bc30683a9006606bc00580ad00d6187c20684bb040249a47344201876e0ea40f482fb015a14a438c82010f6a37a46b2810d043e2bca198ce4504023942185c0ad170d068e0568b7c81e7328c0a58ade815b1e2c3c686270eba02b420280f31cb902b640a80ac81e70cf418540b78196338a056c6410c7e395430f84050c2a2aa4245833f1cda189c3c8878b00d602b437586e90c3602dc42c83311a8e03cc21186971452259c02380450e8a068c5e144238f16189c0358791015a1ba437583310c3e101430a8aa909161e3430d8a2b12d2011c0228745178a068e334843c81e7351c1d883bb155209b44a189d1008e01145a840b78616015407986270f221e2c03580ad0dd61ba4202861f0c1a068c05b84b6867f2aa473684650c7e3952185c78b0f1a189c3ae83230eb6) (ReplayFast.packedGroup 6 0x6f44c3816b143a05346fa47e7803e00840118003037606fc3f38d49025e01146e68127024a0b9426585251a9204bc6e6861d076a06f430b83b91c7208c40d38a7d1cf2038c2a08523176d1f9e0088005000600843f381c1037a1e9c000899d107e489423083d1011a039412781ce8fcf0ed40e081bb037a0ee40df8d41025e01146e281250fce298453e823103ee02e43f68a948fcf06fc0dd8d41025e37140928045076a07041dc80e10fce2e2c58c823103ee02e460587ed812a35c23f3c1bf037604941da81bd0772132c15d823102d22ea4579814b1bd51f868ff922507a203940e6406981c6038403440b38c3a185c05947df85ca4a7a3eec7b90f2d1f66210841b1a99030618b830f042102fe05f800901811f5e71f82ed1ba91efe3188a248f6b12443e1454d892e48ba1ecc2a5099e0c1a09dc30d0abe04ec1ec80d08a9315343048548834302541bb81a08f630c4415481f704711ebe1868742824304841619279070206b429f87ae82430e1c09081ad0f5f179427c46bb88f61aea3d6c62b0f57084c10882bf05860dfc154831705b202aa3d2c5690ac2104a3d1c6070c2612ea3cac3890bd21dfa3c8c375111d1e3e02f84a908b51e3634386ec8e1f1c3c4fd8ae88f17193c01a83ff02c2158c21e4781805a193446f47458c9219da39fc689095a116a17cc03105f2084a38cc4e101b51bfe32482108dfb015c12d824a8be30e3c2f881ac8403096c10046c38ed62252100c2490496080436146e98d220e141be88ac8db31ba437982ad15d11b3e348869705d210440b085c98bbe1722361c02104b61b0c36786d903cd1be613782488db30d5436c46f18d16092236cc2a901551b3e12d80210d860c5c0f346b78ac2152a1ffc03507fd1ab626f870c8d4f00b4326828704251a7e2df80ac8d3700d40b0469780ca116a34ac4d1097519f63df883e8cb710741e746238c9e29ca30fc12f00a1186e20186608c2b19c411d460d8bc2179c27c455b80ba0a04016868b0c9a156c0bc46038c9220822f5c59709f10d5e126835704910ec61d881128b93158c06445b38926112a2d8c64f006a16c2195c32b049516c610785570499160623b842b0159156e107855784920df40d7c3110a5104861c381210bd606ba298c691121514a615783570155147e32486788a0700b421b44cb837606fc5a944c7837606f419b8168892b07040dd843688cf0094231c1bd037e400221bc28101710f7610d81f1135e200a101c1c112da06ec49c809b1296108c08381d7025e041430e83b50c420e9c17d81f70406081421b81610096257c21a871107b9109601380fc87bb06f40df8dbf1d4a009c24880fd1d6a3a9429684230c3a07040dd81bd0c4206fc21b8d63008a04bc025895f127236fc21a818f07ba383407d8063057605a2211c1c1037606fc5188921012e268a202c4d50db20ab438644039092223a1ffc64f08210efe31586250d721ad426d870c877717ac0d443b7822a0fe41d8c7dd10950ea62b0839d8bce02b21b2c59708b90d8e8ef91e307ee1cdc0f9434d86c6062a19fc5650e9503de2b080f6867b1a1c198c64510410cb62fc86010c060dbc519405b818202f42f58121070e016c0d5431d8ae60c840a3430b843e19845a481f285ff158c2b8812a85971a9c367870a85932ba438586650d0e2082163c5c902710a7e2cb84f68403015c124837f0495071632287010dd9068e2dc85bf09ed067604780890562036a0b3c6811b45019e0338a148287019c4e1413780ce2722098c06713b5046e033882481f3019c4ea40ef80ce26ea066c06706590326033831c818f019c16440b780ce2b02058c067109d02b603386228157019c1df40a9929e0f42051c73f0d99019e033868d078a02b4431407f8a4a0fca03dc461091a116a039c4510c5d01ae00e8069873a0f42033c5b3014603341e181a300fe019c2328e5480cf03341e1806700f601cc0d183b107762aa4010826d003e01fc05181c500d6185430683a900d202a4098818b16f206ac04680ab033901fe28f807280f72aa430f86150046122a039c067015a1e3c3c6861b0c2a008c00f87e080d31e443c780b680cf03341e180c9001e014c06680ad170e019c0348495019901a61dd80ef15520ec435b8615019a01ac033861f0c1a12ec0ce859f07760ea4077828f014601a40e285b302ce37cc705857f01f21602034c0c700f6033430f86151552122c06480ad00d6183425d811b0821019e03380ef1b95019e05180cd07862aa43c8878f0f1a0eec1d88067016204dc68f81a30d323014136802100e6019c09b878f0f1a01fc5ba80cd0786068c1dd80a301621e4468f8699180a02b45c383a900a601a4100828f12ee364404a8c44826f033408280670162028c0568b870b661194064861b076e4a5414f81371a96358445b8200826f06dc06683c30f1e019c3c880b101461a540d183bb07622aa434d8c0104da00842d9846708c62e240648781025e04dc0a18b710bba0dec44288d90eea003c0298200828703341e181050162028c2d98465019218341d481ab02861e546d5429f8f221e3c3c68a4b0d2a293a11fc37b0ee9080635e8067019a0f0c056806b0c3e18341dd83a9097616046da828e828718341d488b7035d02c616580b08197496408740b18c3e185455480b109160334064806b0286)) (q (ReplayFast.packedGroup 6 0x10f424586690cce0b1e346862e82ff16bc0bf41fb91be0ed40e081bb036206f41dc81bf14d224bc1b6894115be07ec38a8713153e03fc5698341060a03942ac8d2b058e2a0c3368adb054a0c0c1c88ffd027a0b3402381c30c2a2afa163c04505420b1c09e41fb837a250456f81bb14d20db40e0892f11ee237c31083b915ba0c342af867515d22b6c15284cf12961d342ed834306822a3c54f871b0c5e07ec54180451037195c3a388bb0f8e034a0fdc3b5075e0ee40e8826d0466015c0fd824c8bb706f40e0892f054a157c1868787036220d441488bf0f66206c3a387af0caa195c55f895d037a06ec534861d0c42176c2eb8acf15aa25861fd843a92bb183c1d3877f0d7a06f454181c1125e0a940dd8a6911ee0ed43988aa712a22a6c0d0809504ee04140f482fa92a30ed41dc86e303ee49c4119494b837a0ee431088df15ba0c342af867515d22b6c3b1868f0d0e25167378e670dee39aa33ac1bd15ba1e1c1d781bb14d20db40e0892f11ee06c431083b90ca60cf431987470e1622fc56d82a5106a0d0c1a08a8f153e250c3b1862b0d1e2dbc33a49438c1e0e9c34b49418eca1d7c3b2860f074e1dfc34387608e8706c43a14939838206ec49982a5166d24a60dd81bd1672053455b491d837606f40df8985029a26623a1c885117a1d0a485c14b0b6a2db246fc1bb037a06fc4d2814b131919b631083b90cda2ba23c9c0d10f8e1e4a46cc60f0c42017403284ba918b07040de83af077209b402b80230111229623d8023113a11743c780b707d1222642583f490cf006c07383d28fef0ee41d781bd03821fda1c6c38d0dc61dfa2dec5bd03150d362de834c90c70c9c1604817909e205a07ac31901ea21862b6814690b30a041074697867a1dfa28ec6910d2d146628c851d0159214612985c91421213e20984d302c1213622e84d108bd210e340876f0ec120de210822311ca197c44087fa8da71b4c26a870c8cb7005c32d4833892648e2415c6270e420c6c394482785820c3c16141e588f611620d7c37d03ce06bc0f24825885605621d4c4d1034613e41d484f690271a2422f480d8c8e10b431a8676900307040de83af0c42185c1dc848b011a09b43fec1c1037a008404447f185ba07923f7c59d1be91fae30b86210c1e1874526843d1a66108403447e7838206ec1dc83a7017e02ec016828a8f3b06ec0df8c7d16c6041c5204773837606fc6408b67020e291a2ffc125025200cc2a145f38e22364a28fc02b017510de295852d1bcd0f766aa841f1d710e560e081bb005e12a405d43938c6619da110cd491c320f7471c419f843619ea0cdcdf9083a34fa0bec41d00d105ee0dd81bf0ee5057672b841d1a8904d671f8d5111c63882059c1c1037606f405c80bf000629e2054c61d0c1e188430b8a4d09fa361a034c1c1037606f40df8011000a000c0118021003e02a4494891d126a04d407180e112ba254438b871d0e3e258c4b2830d0abe0d4c2da815d016605ac4b0814d02fa37d469f8deb0fde01a43ea82230e8d05760e081bb126a06fc48e81bd12520ed41d783b9074e049c4af81091b8a34ec6e68069042a088c10d8a350a3e371a09ac1c1015206fc48e81bd1252007c01080230006001400883b5075e0ee41d38d371a5636a4543815d033602cc09a895d0b5e15640cf81c1037e24740de8929036205ec412830904420d2c09c82c787220c0a0cfc393072a0b1c0bf419b838206ec49a81bd125205ac4b0814d1b3104d600183b5003e0ebc1d383b900422a1c69b8011000a02a40118da9033e086c2208221038206ec49a81bf123a04d40ae8d2b037a24a40d880b312ba16bc412834b02fe160c1cf819b1ace10dc6d2415d838206ec49a81bf123a049c4af81091b2d02a600f815d1a6e02a402283af076a00841dc83a7150e008c6d4801102f5067e1d783b507720e9c543817b838206f4000899d244a118440a81ca8153007c011815d002206f40df8987015216bc0ae817b037e06ec4cd81bd130e05340a58a0d143a1d5451187e70f3905ee0df81bd130e007c0ae8023002202a42d7817a815302a46d4417b82ba06fc0de898702f61fc43e387ef10e21fac3d987fd09ca007c6cc81bb1336001400885010be617fc400819f072e033a400c1bb037a05ac2cc8daf0aea06fc4cd809724711ff600281bd0376007c0ae8d9902d205ac0df89870046187430b8523143216bc0bd87e78b06233c3aa8a230dff0d4c3b4415d80461f9c0df81bb133606f44c3801f0042000c00280110ffa05740b48a0d02961bfa0aec011000a000c010801f0ffa06fc0dd899b037a261c003815d02d628740a686ff9bd61bfc412415d8ffa06fc0de8987101a057437fc0e7015105761da83b9037e27c415d88011b8a34ec37f82310476057432486330c5e090c6e446ff876a0ebc1dc83a7037e26e4111821b146a1bfc6e34801837e27e40dd899b021a286c00081dd244a204c10a8825100238441768e30900320041084825800248940e081bd133a073c2308815849e0232409c051039a3502400c61d0c1e193c2a547fd9a9238643fe8801101a373400081dd00a2085410d82231c723a14324821105ca243c29284131cf214cc747480d837e06f44c381bb024e04940598a1901ce0aec4f84801837e06ec4cd81bd130e05a4506814b1be91ff60df81bb1336) (q (ReplayFast.packedGroup 6 0x13da0bfc60f074e1dfc0a6c0d1037623ec19e413d8c420ee436a870a81cb05dc0dd80d111f603b40de814d027a03942e7829c82ef06ec06888fb037a18841dc87890f062cdc177894315d104f60dd80d1037a23ec076891d0c3a0ed42aa855d16662cb414c82ef0e9604f449c81bb166e23ec14c814d038224cc307862107720e9c329867115e2011418480d30f9201e440788af044a0c1c0f486bd0d821afc5848b2f05160fec25a86910ec504f631083b9027905360dd81c1126618841dc84cf099a2cdc596813d8cd62ba2072c0ed037606f40688a5f0b520704499891d036218841dc888510621814467928525a60e641a480e5166e2ba4336866b15e22cb415082cc81cb03b40dd81bd01a2297c2d481c11266247415281bb038224cc0de8a5f0dfe2cec389871516622c5c182834b059a08ba068c0ed123a07040dd81b1037a06fc0a685d1124e03441778783027a2ad426781770ec61a340bf89290e261c545588a9d01fe168c2ac80e5106236bc969857f0a0105fe30b80d10ec61a34313862b038206f4076814d124e04f455a84cf03760bbc3c185d1123a1884186855f032a065c32a8aab032606f4076814d027a2ad40dd80d105de1cb40bf419783623ab43a3857908d506563a081c1037a249c55a84cf0362188430b86530ce61d1c45e8885032716942d18aad23f62ac20bbc0d10ebd05d63438762827b06f4076814d11e603ce31083b902e903460de80ed029a23cc31083b901a205d455a40d181e606f4076814d11e6187430783b5074e04f40c880d103ee24a2068c6bd038206f40a689271526025426782a50f12174448e81b10abe05dc442882f0c0a207445787b3073209dc18381a101a2195c08381f300721e820bbc1bd11e618740e081bb0c42169c2d1857715722ac419e874d02ee192c37080bf1b12361c32a851308662aaa0c8c60f074e1dfa09ec0ed0c1e0e9c09e877e82ff03b448e855f061a07040de814d124e133c3c485d10e8504f60e081bd029a249c47985d1123a1af436e86e30dce2abc04b8177027a0a64494413d8abe04f20bbc1bd11e6169c2d18ab9082a2ac209ec1c1037a249c26782a50f1218740d88621110a20bc457926f060e126c329865507de10ec55540f3838206f4076814d124e23cc48e81bb072e0dec0ca819106ee0dcc1778a93154204f414c8ab51252133c09d804502fe29ea076c0ed120a18841dc80f3193e05d6385833d15d104e62ee823e81e706fc0768a13032632842af830d03f624140de8ab3038225640dd8b35076a06c41d783b9054a133c0cc80f302ee04e41a5834f02ea31345f384550e3601145d881d1030608ec13686491b6905de48281bf142607044ac81bb166a06f41bd819503220ddc1b982ef0276304c62e8943008a1ec45d84139832e133c1528527073e05dc03c881f01ba063c09c4197854a065a0ccc2a5061a0d4c16581978332065c1cf807901b90b2e1a985b5099e0a942af830d0a4e18140ca839901b9064e0fd80ed120a06fc50981bd038225640dd8b350606064c1848305176231343368299193e0bbc26785dd037e284c0de8ab303762cd40d887170e2a326c07985af0ab223d20fdc0ed120a06ec59a81bd0c420ee43c487830f0a327c17780f30e9a1c2c57486d11041064e0768343060607ec0df8a13037a2acc0e0895903762cd40d8839f11ae207c27381931762011421382cb1935064e0768343060607ec0e089590cda064c2678c9e868724140dd8b35037a0dec14e4303837a03b455981bb166a0d2c1a98c4d0e2a03ca0c9c1bf142606f455981bb166a06c41cf88d7103e139c1658c9b0b5e15640718527032604e2165c71301e616d43b441fb8382256415082a5176219b464f40ed838206ec0d888df03f6052c1a2893b01da18042fc85590aba157c5b08b4716d60b2c1818369106a0a841528afb06862da21b4c1bb060a1c5c58d430383762344389836c859706ec47f81bd06de0a7614c82ee81db06ec0fd814b038224ec47f834511be06f40768afb008a0a84184829d05de0b2c5b484cf0532206c5b542cb838206ec49d81b10c420ee438586d5027a2d5c05f8b13098a11b41b58d290f250a7646f8309038206ec0a5893b054201141a281b10c420ee43c1836f106a0e7c46d807901a617d4267877516d21af438540ed837607ec0a588df01da0c341828b6b163606ec0a588ff05321c543af42998c3a183c1da83a703ef1a5c3a540ed83f6052c0dd88ff037a03b41b5836906de2c4c59182ef02ff07dc14c817f0dba1d820bfc3b9074e05fa14cc60f074e1d344a189510efd05fe14581658d1e1d8209ec62107721b5c38540ed83f6052c0e081bb127606f431083b9027a0a7414c82a501da2c4c5b482cb0e161b5c3b1413d83f6052c0dd813d1636237c0e0893b036205fc1a2830307220e7c03c82cd0b0620d443a88d10bb61c745b085af045d04f60d881fb029605fc1a283030722237c0708165027908be071813d045e141401c899c8bb707ec1a2814b0376242c1b6c76916d90d0e31083b90cde2ba2166c047099a034a0bfc1bb0f121e1c5b4866d16d505960dd81fb0296070449d88ff11be18841dc8047168e05943c482c916d105960fd81bb0296237c0e0893b008e2d1c07088ff068a18740d881bd0c42185c1cf8583045e05940bf8b6107aa) (ReplayFast.packedGroup 6 0xfda234c37d08d11156312845488d30dfc311435986b2062a22ac5370f4a13d21cec45f109a0e72219c37f0425109e2f281a881f706fc0de80fa87b314dc218823e841b0b9410641a180ae06821d4c60d096d0e7e135826501550e66141820e872f129c22f885108b50e5617b82be87230ce4441438d8b6e16fc22e437b88360fda1bbc01f02010dce42083f686df0ce4160436d849e1be21b5c597059a0ea422f436987a616ac1fc43658b6e02b21b1c57f24410d2e19b82c086931fcc1e84347843a106c035425f883a086c03541a184be06821a2c47f01590d0e2e4845e8683159c206432d81f623e408141338f0604ca098c6470261046e02a811a86570164452430d80461faa183c64b0f190c1600e87e0835f19040d7430388521602152c5b10c45050e013814281e71344079407d854a01f2059c05901650bbe0168858846f18fc013852102b108d611b83b30469079602c81e4838b19fc0e242e78ab61a9a07bc5df01ed0b3634683648597017424a42c980ba140a150c64b13950a762da82e6832318f40c8417b806605ea14cc05f072909de327869a847f193c5c7422f80c2131a057c061015d089634888ac83f7118422d41f7802e10841e841b18786498a0d0c68f0655066620d84fe81e7134c4d840cf892e09cc395407d899e033c03e80f2832f1934018827d0425065629983f683270a9c1444191804209a40f1417f9f7a3f442478fc282ef18ac312847107d2134c22d41758c1e0e9c322877e82db19fc57a416584de091a0a8c1bb037e000c093414f8c8a254a01cc843007105360e081bb16ae25bc04a8c2c827b19fc38086450dd504ee33f87be81ff0ee41d382890c9a0a3a079c2a50df503b634180590902117203cc6210c2e0f141e0848a807306ec0de816d007201e46f840dd9bea1874310819b01a310d4034407980f203740de81c1102901e60dd81bd02da00e40e08079116a37aa03cc165038603740dd81bd02da00e470280d11bf601e40e081bf0eca1a9434787631132226c1ba924101da37d400e91e9079e48640e784fb058a03fc69f8d990092219c49540ed8d1e183c46288c3071a091a06ec1bb037a05b401c8e0501a201e40e086210c2e122c02b83c10046021c127863f0d1e1d8c6da8165049a1dc43718765128609bc70486a51c02225437b876b0d9103460dd81bd02da00e417480650d2211740688e051c121184298824f0d2222b4137848d078a183c31080dd1bde0a0425e864f0c5e18cc70086f710321b0c35040dd8772118434888ad0a6201941d381e905220e5412d80dc81cb1c4470640dd849e07040de8deb027e37d469f819b033d0346348806508ba1184298824f115a0ba41e281bb037a05b401c86e5094e0a0c6fc8def0c5e190431f86331bd637d4700821d158501e66fd8e05038206f42308465011a22d44628df4807301e40ba80790d7a03cc0de80ed01a205440e081bb029e248c0728a6b099e1e2447781b101ba00e409d83d9115e22142d385a314de29943a68414827703b40688151029e01e40de81bb01ca29ac3298039037a06ec30e83b50e961a1c53686550cae298452a81bd037623bc30e83b50c420ee40c94039837a07040dd8923099e0a940df897d0c3a0ed4322864b0c9a1b8c370874b14b202fc5318a6d0132364c6bf8d891ae6195432b836308d21e5c01c813a80f3183c1d3877f00f218ac3b140dd837a06ec47781bf12fa157c14c8a6c80f303cc0de80ed01a205440e081bb029e248c0728a6b099e0a943c488ef037e25f40d8807914de169c1a38769119e22142ac855f14ca29b438b829914b60bbc182832c80f303cc0de80ed01a205440e081bb029e248c0728a6b099e1e2447781bf12fa06c403c87150e3a1c6c5368a651b6a0c342af85a310fa1f543a38653128901e607981bd01da03440a881c10376053c49180e514d60a943c481bf12fa06c41dc83a714b60d04182819105de1d8c1b7868f073e20d403c88db0eea1b0452c828f01260372079c0ed037a06ec30783a70b9e0bbc3bf81bd01da03440a781510376173453185cf05de23bc37080f3068e0d045378a5b0e3614d2079c0d101da05440a781bb037a173c17785cd14c61b9c52c836b0d7a06fc4be88ef0b96299c14c8a6d061a070449180e514d6133c152861d0362188445586530caa258453040e581a206ec0768151029e06f447780f281a307040dd86210772034447d893301ca133c2668b3705922cb2072c1bb01a203b448e81bd14be0394494855f02ee16a40d8813d05de173c44288bd0e5a1eba09ec60f074e1dfc0bb80ed123a0394494855f037606f40688a5f0b5206c40bf8885117a0c3431083b9027a2ba43298746827b06ec068813d165e1af40bb80ed123a0394494855f037a297c2d481b102fe18141cc882f24de221445781c1126623ec30e83b50c420ee459b8939029a0c1c1668657165a2bc411d843d0876190c1f7864b0936026458486dd0c5d04f635e817701da247407289290abe06ec0de80d114be16a40d8817f0c0a0e6444288af038224cc47d861d076a18841dc813d0db61b8459b8939029a0c1c1668657165a2bc40c9c23b112610f20bfc0ed01ca24a40dd80d111f6172c2be85cd16662cbc09e8b3702fe064436d86e1032606ec1fd84a7165a195475641938c3a183c2a18761082a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfae3bf83eb0bd213e24dcc56323ad17060e881d50e510e1e2b085c1015906a61c3812b035106ae0d581ad005604aa4d8c6250c561aca0d7c2dd035d26be72f87111ce5268e29284f481fb145c07e48638a1e13da08cc119001d0476189811c8b5300742d4418980b212540568345031111b6187846c8f5718b400587aa88ff0c3c33a847f0d4513163b7868110861d742f185b70b3d0be63138057098a218a142c28505f1077e3e7821f03be1e422b3c6470c5d04762b3811c9333243c4cb82e50fa20afc4c6c2c501d5261e3478762930b0bd417b81aa930700c40924961871a25820f0c2dd03c125de07a81288de70bc401886f3057d078632081e092df0b0c8ac82c08de70bcc18c812485fb1bcc17e864515d117be05c85ef017925a6271870c92cf00c417b820a860b0cdc0308244835f06bc16040518036077410d830500a1259627a80030c7e17224b1c08909ae029c0ce40eb825e004c07549618ac20e724aec41f14752566247807c8b9317240ac4951861e0c5439145c987da172427b469f82b20fa42b0869e929f11ec1f4494ba2b609cc89849458c620b1a4a1c64710410db610d88e306da07c205ac0b502e1250632391808f5310745c146158c961852098c0330261080602b8200858f0f14163461f8026187a1b5c68d06d50c36329830c8ee30f1c6da45058c9a141233ac68f0f5115c6031877085cf018c33a42cb85ce00b416544cb8062132a1a0c5710681032621880c8830306040b4406d878a01b249cc3c3241d24ce02c8396925f0a0c326820e8e1f0adc387492b8d0218e40d84819806a0b2c02e8818925309bc41749278c12167a491c76f0eb524763f981f6912b087444a4253894e094a2abc02d0596155a485c3c50c9224163468820920747bc471455780ba155a1a1c05f095200bc1a147f9878a1fe225cc4a9097123fe3b7926091f71c4483148f9858a47b2100c68f040123de35986d10eb522be8f191df07ea22bc0f847718d1a1dc233ac68d0ce906ce16281b291eb106c10e81a68d8f123436348f38a5e219a477c2e510cd18f63ff880b0c7923a63b786b291bf48143cb48db911e198245fc57f089522f63b788430eba0efc1d283ea9177138421e48b18e0219da457c21514711e4600d8790915b005c79047d589f61f5230ac6150e02206a3d0c7a12465207e3b7881f108522963b787289137183c30e8547102d22660978112912b0eac0e5489394fe1c9a444c77f0eb521f610e883c90eb47943fd463d843a18f23f0c83f10ba1f82433c18f10a321443cf434388220d0c0b04157831e055c3cf48598e8223a2428d25902292136346845e8b47006c2d148318e2244821a1c29909520d0c3c7467d8036108410f81f70cfa187a417c68f049920a634788208fc311943f0481f8eb620761c1877e8403080412d8494903712cc143830690330a04152480f8e521c843f5c31b067d129634684a4872f1a241cb47e191620f3a3eac2c50e511f2638890768f7f15fc23292028f6713f40fb87b1921a20fa3d7c21d0f0d028613980a08f2709cc40c4489802e10844ce4485890a12223c8c4210c3d1b9e31c86e68f1b18e43198fce8f1318e48b247658c721d923c3c7a1161512c625884a301591b5e36b81f48eeb18e48bb47718b3a11723b2c63323691d36388909e8beb1e442fa45d18e361d72267d1ff09fe49b491285d0894b12942c9858b099d1d1e38890168c2b12fc25982870d4e1e0430a805a82af1fa40ab44a588be129422e47438c6646b2396c21f03e11cae2bf92128e2b124490547138836157a32ac63f0ca91bfe24884388d9318e436446058c82181237dc6410c66426236dc6410db51be631c86f88dd718e4375455588361552364c6410d911be631990848dd718cc8a646e78c6645f2371c6390c66472a370c6390c6640a236ec6330c72470a2a6c7a71096153236dc63322351b5e92e81ce8dab18cc86546c98c6644a234bc18f0d2d1b0e3208639224517be2f781aa8d7f18cc31c90da8d4b18fc320903a8d4311844e2469b85662ba234cd0b30c6242d234bc53302291a0e00e801b1fdd19d62ce845e8bbb10742ee467380363fea338c019203d19b63d386698836212c41f83f500f60662333c48d0f85196624b87c28cab18cc31c91a28c7b072c1b68b588c2b0ad42ed46058c664102300c711210d17e627e89c48beb08744c845578c4e1894140887305de155c0bc45dd9512196a2edc20f04260c4411d440387ea100c4c845d18d42196490c45cf8e223d222e6c223083e156442085548b9710741fa45c58afe48e22d8c7a7083a22222d4c41b1475169e38891908b4b13f400e82230b4704bc21081f70cfa01422c1c01500323bd22c0c019083e088c30f457d8e22445a2bcc94f03ed0e2e1c581aa8aef11944fa883a84eb15fc13a84ee8abf1f042aa455d9f6e156e3888fb88ab3106c91291ff10fe48640cc86990cbd155629683f68a4f0bc410945058506084a1fcc52b07f1140e043808b0b8a062a244c4890159133e02c8345015a127422d44c788ca2762262c32706ba092a252c4a50689023e0438903011d126e20d888c80d71084111806a892b06f40e08086836708540e64133836604ca23fc38500cd06260c4808e88eb10744ce43598c32152a0b1c16306b111b61be80aa868b11d41a2446b883a) (ReplayFast.packedGroup 6 0x4a417281f300963512133c417147508260dd81bf04ce07040de80210112118410487768b43183c310814d096a1f9c07f81c1037a0084044846107720e9c145860f0c4212d41da81c1075e06fc72d8e6f059e395c6bb890304e61ddc4ef89490413011c6a2414d829a03fc10481d51cde12661e18262841303fc01087f0829b0824029814c85c739d43888e60829b05346bb4209829a08241dc83a70d7a0a2c0e081bb017235da104c02f1aed067e07f8a850c5e190c400414d8412183c31086bd012612ec1dc83a7051605ec0cf82c1047a053419d8e5b1cc215fc6f8423d8c1e185c59e419f81fe07440cf4209874e03fc1da82fb253d081e1da83af07720e9c24c419f8c1e188435e809309760ee41d3828b076a0ebc72d8d45059e124c139820681ff183c1da81c1037606f41d7862107720e9c0df826d047a05741e0863b00460b8c044800900a61a0431780ff033e08c4104842d0802192c1fe81270e1a1dfc6bb8e6f093218741da874b0b42081c6178b811862195c6ab45a1876a0e9c17d81c10376124c2d08eb50fae3042104c63b0d020f04317861d0c4210ec3328208893309cc1674207838206fc4ef8949008a2e020cfc61d0c4206c4103415d9ca608f41dc83af04da093c0e081bd0d620574044800d00a61a04317819f01fe1a4c30e860f076a070431083b9047610f424c867b096e026c6b88d331b0636246bf8837044624fc4ac8bb4893318841dc864b0e1a08263b789b0829b07040dd84990299067e1dc83af047a07040de815d0112014c006826d0d021ac431780ff1ca604ec46e86490aea1dbc35986f50c8e18743078621096e10d44438209033e240c22588550ed61b2c1398d769207123c2498d7e910f3a4c6c1860f0c4212dc30e83b9074e10d46a8841d01360cf4147415d800e0ee41d7888704da394c0ae88fd8c8e059a0aec61d0c4210d40ae806891bb0ee41d7826d0276183c340881e910f394c3ecc61d0c4210f428f80688d630ee41d7863904d9147e73384211a890e4e1d783b9090209b211ec09d075e0ee413684871ca5081e324843a83f307040dd851e813b1f64358844d00e21a4403283c504b6093c2308083001e07e401a802f0066027447e8065078a003c01a8017040e47bc471822f1bdd081e1178dea813b0ee41da82310aea081c00b823d1ae237140ab818f064626743cd824d22de09bc04e804700920b4211ec017038206ec0df899d0002489447192191ae6371c024804b031e2452103c5751a8234cc69d801d02ae0c8c1c941f984c2093c0e081bb03f20b24059823d040e350400e8393910e47b2103c017072623720fcc20703f123f61178d3e840f093c103801707270e4c00b8902872711d470f4207849e350400e88f906dd07e603283c5001e15d434881f91a8234cc6a68d43003a00c469d822f1a7e23f40ab8d5f0646125c4eb824c83f308bc0fc8def1bf235bc0cd88fd0cb6382441c8497171907e600b862100ca0f1400785750772237401888fd0e1607e4112832308ea35fc0ab8dd083f3005c31083c90c3a10d40fc8207133a0e4c33d48a99c3e35c471788a91b8923f614182fc91bb005c23a8e3c85fb1a4431083b9044a1d5c17e47d980e20f243eac6210c2e098424546b180e21abe19c80388d571c4471246a98446087c70845f38c1e18843238645097910262f98d86813707040dd809a833f38f46a1819f1ae501f62a584f480e301f403883c904d2200434680790106118435486ab08be13e400782dd08120afc09185608d570f24134859710011aa623184c9076a0ebc1dc83a71cc217e46d3467b8fb2355c20e8e9a8993005c00d8d36833f125c20e819e8413188430784bd0792187421a81c103763a846af8d8f083a026e104819f128e026c49a419f838206ec264407d80fa11841d783b904da120435486af0d56272203ec3c9049e11843108617087e122c349826904c21aa435786b10d5601c40cf807d1c290f4e30781c10376188401680b901760a1c25a407d836207040dd83d30c5a002c33d807d050e02e203ec6bd0c420f2430e8435087e183c0e081bb096e057447e88dd1212241c04b807c8cf710fc307862107720e9c25a87e7051e083c10a815d0cf517ee2ba832300710f4e00e861d076a18bc324874b0bf627120cfc6170c420f2421f807109161aac35886af0d520984134824f08c20e9c4ed89f50326067c2468e15049e00742238853244a47fc0e787d507a5067e376864b033d27d630b8621079210fc038848b04c209a41278461038206ec4fa80bb005e067e0cf8e1493eb188430b83c9087e122c134826100e2276c259848d08c227d46a08e1f083a09724fac48d08c200744f8d21f088d276e21f860f038206ec31083b9074e0a2c4ed80b9017e00bc25a49db876a0ee470a82310c1e188421f84bb07720e9c14583b5075e39bc6a282cf1aee124c139821b1701067e1da83af07720e9c6a282cf02ba067a4e4c24f1c4227240d88d510792187431084351d26107433d821504461d1475649c99aa238841da83b9046238fc0cf84170842107475689c91d2527563a9872293a7179c2a341ff83fe0afa4e8c5210c7e1c9a4e5c2dd0c821c9a4e4c6470ced158627c84f70ac2179c2a5433f8e960cfc2b584f493870844154821293771a044e64307806a09f410782b7060d)) (q (ReplayFast.packedGroup 6 0x87c17180690c42033c01d8123121a0f7c21a809b075201b400887a687bf01a42118dbd066236da01dc14500761e9a198c68b029d05160e28d55078e051426581bb037e34cc3c58d42828b06ec0df81450a4a054427c812709ea002419885171a6d0cc61f784cb1a86024c03481c1037a0ee41d388b50112125404e8d41063e057c1278d490032225404d83df1aae0e4c1484145899601a41fb884b24a2051400481e11a850516034888d0022051217ecd49084634da171c069037606fc015805d0d960b9409241c5837e06ec30e83ef0c1e13942a18127005617fc17284cb00d20b8c198852b11ba393c28f87971476477c2468491092e1f3c0fa8eb51da60f8c13782e9038a0bf228fc1c1037a005445a8e30866306fc0dd861d07de183c2728543024e00242ff82e5099601a41fb884b24a21a8c388826f03ea393a171c1bf037618741f7860f09ca150c09380090bfe0b9426580691a86358c4ff884b059f49440f0d10903e901fe246807e8283124c45f40698282396c0348005059e00e40dd81bf0012049415d80fb03c20b8c70a80191b490b8e0348053037606fc00481270a4a0b8c0bd8e570f6a35da034c141017e125428f8141059e001c30e860f0c42008c40084350d0201a440f83310299147e0a081bb037a0b3c0b584cb03c202fc30e860f037e0f0c0bd8033001e17fc1728837113600440e081bd011a118428f8ec106c6383228fc7111aaa38941f0c21b107907862658141017e0ed41dc82dd07c208e40f043e1828202fc31b802103cd0e4e322853485370ed41dc803104710506167860f076a18841dc83c50536132c1f08009000600cc346845f097a050411c87f107250fee1fd86a91c850e4e1f0800900060b3c346845d072612521f1ce9b1d9614ac75c4141828204ec3fb43e180b20f820a0c5f302810f8616781bb037e049c1e2861d0c1e003c346845d08be0f8c253854307c213da1fdc21b043e389a1f0c3e10c420cf44dc814d00d10f8e16781bb0d1a117422f83c5001e06fc093829b0c1e188425e83fb080e18bc1f1882100d2147c729429b838206ec1dc83a70056017c14d80bb095a132c14542cf859e165c171490788ce108c6b887a91af5240e23384231ae2097c6bd48dd9b2614ac6bf42cf8c1e06ec0de8617059e23062cf88b380aa095244dce410e22393a41bcea90e223ad2167c2cf1cb50f760018494859f05ec05f84cb0aea0ed40e081bb075e18841dc83a7037e395c1678837075235dc2488887088a0f7442a852523c6477c09483f505ca07cc6a280490096247a443c1c1037a2e4241bc3a7076a0ebc26583b9059e05ec72b87df837606fc3c5c02b024a0b94093852500a61b2e01581c103760a6c36580ba8eb3006c3d346f5803a0732372c461240505f630e862107de05f2038c1c1037a1254038808882fb10d40be4097838206ec49f809715e5067e0cf8e3e8dbf07040df895b142e01145da4437899236a2212c0bf0119108e0de81bf0a2a10921eec4910d8a481c22243d38c92254a115cd871aaa39041f7861d0c1e0ed40e081bb037a18841dc8eb907ba10ec11c821f127e2bcc04b8bb5027e12da104c01523e5080e247825c83ab37d42bf8e7c83a710b445941d18eb2208207fc525111902fe05f81d101fe074c0e880bf00a60f4a0e9c02d078627ca0e8c0ff017e187430786210996080c1e180350c9e07442a38277097614d432186371135074610181d1017e00d432783b9074e083c14788c101fd074605f82030c9e00d41e180ff0c1e18840e981d50456003c0e8820909ee12ec289878a847b243c6a84203817e132c07f8467047a080c69d8d6b1baa365c6e88dd90922004c21b87c2840703fc23380bf099608f430e860f0a96188425b8423040619ee6b187111aa9080e2d084670cf636bc6b38db30922080a33dc5a10fbe243a2d0c52d0a663b02211cd4d1afe3a946d68e97025e14bc211423d8c3a02fc265860f0a9603fc27c80210b41081e3078621096e07040dd83b9074e0a3c1038b5512da025461541d1878e02fc07f81d1047916861e380bf01fe19043f882dd047b0b040ff87590c5d05360a6867b1cf1080e10180370f8508260068534807f281c5008733141500ee0e081bf007e00ec48c419f892235ca05fc0ff033e119c05f800d000a0ed41dc87f1067a08e20a6c67b1d0a107c6a440df876a0ee411c40bf833e053400480bf01be082471a40df81be02fa103c2071d26240c75042078922125c75840df87720e9c145860f0c4212d40dd81bd037e396c7378e571b9236942488207152e277c58780df02121f0a104c1bb037e049409382e50a4a39bc0678e56817f07040dd860f0c4212d41dc83a7051602fc6bb419f829a187430781c1037606fc2d08209033e00ac14d81f90dbe1b9409386f50a85067e0a68e57047a002c00185a101fe0ed41dc8687033e191411c87f0847b082472d85a101fe07040dd81bd017202ec37286df047a05ac233819f07820f1c6e48df11b4a394c730801b0a5a13f413a423d8c1e185c11e86f50b3d08f60dd81bd02d208f437ac3c7033d1b2e1378b4a8d63042c08689928ccb26a42cf4209829a183c31084b7074e064c07f83b5038206ec0de83af077206fc72d82cf1cae35dc2488209126e247c010808908c21ddc48884470a4a042442a8dc923be) (q (ReplayFast.packedGroup 6 0x12520e4c1c10376014c1ee80ba82eb00ec0218d6b02ea3744248844710ba0dbc16e82df1b8a365c0e2c0190f4d05d60ba819f8aea1aba0bac3c3008600ec6b581751bbe0ed41d783b9074e112442a88530ed607143478db50362067c323864b1b8e28d43c98de2838b00ec6ef843f076a07040de83af0c42185c1dc83a70c66190431f8a351b8a37342458815099d067e01d8491092637443258de282eb00ec31c80431ad605d42238491092637446f183c30c9636d20bac03b028a37140ba8dcd003a487a0bac76f0d0a230c0cf81c502ea130a0e2c3b904c20efa0cfc6850076230c0a28dc5008635ac21f861d0c1e0ed41d7862107720e9c198864d0c9628d46f3874b05f6371c1198dd1096e0874248891117361cdc5e6419b807637220c1c631164104960dd81bd02490576130815c82f7022404e849482bf00ec6e6817d1a7501c60e081bd004222d40384151804606f40e0813f0c86079c0a5c8b5017d04962cc806302d5048e503810918fd00f602183b9074e1a8c1518095007a1a3c30e8621118610f207fc68f1285033e01d8df51af6055c6e6403d808600ec30e860f0c4200f411f83ff06721a8c01c82830976165c2a3409780760ed41d783b9074e34ec51a84211b99025634780798786250a034d2570c79010e0e081bb059200f61da83a700760bec113403b807a01a4117833900720b0c172804300f20254351803b04de21d204ac05700d101e63078617078a0f1c2cf403b899601a419c82c10cea060c12786a3058a00f401d83b9074e003c0158291067a355c0e487f11a81010e01e803b00d20ce416182e505820b1400880050cea1a8c12781db04de1b5c6a0404185be03ea01ec03b0996350a01dc03d099601a411780951bde025c01e80950996010c44d803b099605ec2118040808700ec1dc84cb076a05441188123007a02547088da1008603848f840438076048c2658069045e37bc0dd81bf00f1010671e841d1c7100f601d84cb00d20ed40e083b9037e00540208013007a010c48b80cf08ce08c204ac09501fe00ec2658069045e183c0e0862107720e9c0df817b1bf2066c20f87df1bea38046b783311c1212f4148849704e6277c023894881ff0254034822f01fd048e0e081bd037e2494023897e812b025404b81bb037e00cc0914097807601a40e081bb037a06fc04b4095807601a40e081bb037a06fc04a80978092012c489891502960ce448d4095899601a41da81c1037a0ee404a88b50461025604a8069038206ec0de8125012d05460348145838206f445a4125807601a40e081bb037a06fc023898f116a387c46f87df0fd9025601d821b0772132c1da81c3046201a40e081bb037a02540238097924a24c40a583391279025603481bb037a06fc4bf8079931e052c19c89b6807701a40e081bd0076025404b846700ae007c07d8089092a0b14127826100f2056c0198e1f002a47b2091c145024903fe0728dfc812f025401d84cb00d207040de88b500ae03fc71e8e1f043600540cf83c701a2003c0158d7f0246025a068c61d0c42008c0684123878e01a40e081bd116a387c02b800f092a048c12788f9057d025e049809500d207040de88b50076387c2658e3d04360ee41da823100ae054427c84f501120c7c0af80970dbd067e2658e3d0c3a183c0dd81bf0bfe0516172883c81ff01a402b81c1037a22d404a84cb078600cc0078011004603fc7278dbf1d1e051471840ff80d2015c0df81bb00660f0c007802300220494172817b038206f445a809509960ed41d783b9074e03fc22083e1019d03fe07f8e3907c2386207fc6ab01fe13f4720814580a2000207fc7b107a1025601d8d4d02f619ea01dc0690c3a183c0e081bb037a06fc01d82e50bfe03fc04a8145116a35020a2c019003a0bf207fc1bb037e00ec17281290a4a0fdc425861d0c1e17fc3d38069002a004c00b80cf08ce108c70c40cf838206f445a8d9c812b06ec0df803b05ca03fc094403b8996051401d80951b42119c708801501fe00ec26581c51c8202546d0809b8a2e13d204ac1c5099600ec720814500d206ec0df8013012a1e9c446884b107e14941fa812709ea12340cf800909f61a4422d8461079a26a471c4095828a004c03481bb037e00ac02e81f9024e01b624687ca807705140e28069037606fc01d852502a2049c004802b00da361c27a84fb012a026c6b3409581f60b14481406d837e06ec01d8525024e00ac0048145038a132c1f7861d0c420ee41d3806d10960fd424b8095019e078414881fb04560a6c21d83df043e025a0fdc33100d107863518068819f06fc0dd8525024e0024034809b8026495c40581e0812b051426581c500761494036884b07ea1244246883f037e06ec093802b001204a40a883ef00d2187431083b9074e10d404d826f052207d434591df019e02540098796812b36cc5138094819f12342658069076a0ee423380fb04620aec04b824b0436388470c809d08b5025621b8da91b5e07ec1e6406d837e06ec0938009059e01a201dc145038a0fbc30e862107ee069c425821f043649440fa803b00da033c4868095086a0f7c71284671b6502560e081bb12be02545a2406d85c601b46c3403b828a0fdc42582e307de18743078543007601b6483890d1acd00ee30e83ef0c1e150c1fb884b24a207d41378145034e) (ReplayFast.packedGroup 6 0xed402286270ea2144c390874b0046074a022c037118618741da8037008a1d2c01d83a70c4a193c4b78755244d01163238952808301140088040808b01140238d41003234da023c045076a0ebc1dc83a7002a004c5434045806e0b740a84037808a00dc03181bb037a095201bc04500fa0f140388037013a118430e860f0c42033c26489c509f6011c6cc8d3f09fa12246fe8e010c6613dc3238072808f00dc022862100e2016430e809d0c1e033c264807d053211844ce84170f2e4a943cd916f138a1254001809701a212240548db71ace191c0c7841101be1234023809e8153105c04b812f01be063c05440df882e025c0e081bb037e044448a85250092104c11f82d10c8e037a054c4fb008a0a6403880a91b1213dc323844d082103460388461008a187401b809d0c1e188406784c900fa0a644e284fb0f2e4a9404b8d371a6613f40c780d11aaa038c4d1811080fb01140388037013a118401d861d0c1e188402c80cf092a1324070817d138a34dc27d84fd00fa3552070c037099201c4230803b0c3a183c6d689c509f613f403e8e9681bb04bc4cb87d101d1033e00f818880db11841b14045808a13ec310861700e2122c3408037013a076c30e83b50c721dbc0f0872105361ad2022c0e7006e13243508070806f00dc2ba8045019e01b40ea8e8101ba07b46d440cf81c20112036c61d0c1e06ec310811a808b011424680710c42185c0368e7d091605340ed81c91af61a0424984911d1639e432581e080db011424680370aea1a3402c845e808b1e9c425806d1cfa016401b8575037606f4067804502d637d2067c0970532079c73c404580da39f43cb92a50f3645bc0009225006e15d404b81c1037a35ec21c818f04de027c067824f1ca622d41748e190396352410a809711ca238c0228e851c72043c2f9820c819f01c402c8097037606fc24a801f1b523524097899f089e0924729406d80e211844f84037819e35ec0388037029a07242468e7d01e2118407d4037819e35ec02980f1006e3a0414c8e7901fa1a3422f806d09f103f601b85971d01033e07880371d02024c07e8125019d03f6078807108c2488473e40f181ba36a400880371d0206f40df80fc819f033c19185970071020e28b82df0e5100de038861d0c1e06ec310803701e2020c0a68153026a046c6fa4153812e07040de8811092a37d402981fa829b1f5405f4135812e03c4041818f1af6014c01b8e7d00e211840e081bb0022000c05d848d01f7487c22240f18c2e00dc272860f037606f4460408389ca020c073c01f008100de01b8d48810706f40dd8a69037e269430e86171b52148c0718b60806f039c041861d0c1e06ec310811b1af600e41918097038206ec6fa80cf031e00dc49d40e78106139404b803b0c3a183c0e08621037e0a6473c85450a5a25cc51f8d49086a011c65e4083810600446a48015002638642318da881c300440e081bd01c222d470c8019008236a2070c059002201c424087f708c636a406ec0131a9102ce588810713c5020e0e081bd010622d4729408380e2113402c81c10376020c6bd80b301760724137802d049e0882041c7ef012e01c470c84e501a2063c0ab83231ca614c4127808323da0b1407d861d0376185c0df8da90a46038407389a080e3025c0e081bd00e2037434685711bea03c46bd8059167e022422d85750022123409a8e5281e301c406e8097038206f402f8299046608ac1668e79091a3a0429687c30022022206ec071038206f406e82691af503760fc80bf067200e42ba809700e203c46fa81f9017e39f406e8057002200f409a84911cf103c60dd81bd1165034604b879f0fd2054a038c0710022034406ec1c1037a02340448057017d03460388011038206f4078407181ba1a340e081bd075e0ee4046805902f601c422d819b04da03443ec809305460372068c3b900b201c40e081bd011a0ebc136868d08b605ec59f83a7059202cc14c8233051603440a6864912890b261868d89054718c42f982c68337010c02c817b078a183c310803d01a2053419e84bc826b055c21c8323125103760e081bd026a066c04680bf00ae05ec01e80dc833708bc0cd4153831e054c2fd81548537198c3a54135826a066a0cfc63911fd05161e39270826b010c347814500ae05ec0038135033e0c343018d88833f025c0cf8156826b0ce409a41458646066c14d81358072000491287a7107e217430786170292167c0e081bd028a0234130824f054628b409a42a39ab638ac4718e468537066c0e081bd116a066c1918043007607040de82c1058a023402b824f007a20bc137828323da22a2148c64902cd09a602184248467017c39f422b80be14743f341fb831e35ea0f3c2571d1d05d633f926a82ab063c0aa409783ce025a0aec2dd112d025e01d81751baa025c23081c1037a37342328ddf011a09a40ae41e782ea025c23081c1037a079c0fd822b116a2312115c17503ce09840fdc887012d07e60e081bd0119079e04b8461033707040de842482eb025c230803b038206f402c87fd011a371469d824f031a1ffc47288e31bb6242c6e3415f85061bc204bc03b02ea37540e081bd027e01646e680711b8a00740cd817b02be37444ce80970c66191c237417b838206f40bd4175807605d46e441e18c42185c31788c30c72122a0edc00d000e)))) (q (q (ReplayFast.packedGroup 6 0x4020d0c3bb09f102be247846504b9029620d89fe811f096c02b868f04020924314800f00ae02bc0d08503014a0aac04780db0c26062a1c3c87b06ff00440144373878e0e4a1b5c36b1e86004c80d436b8036005c77c43659f761c447df434589f20cc627a816182c2213c2f085b70f4a01f207bc05901ed03f61aa80fc86571784268807c86430f0c2b3431f80b203c2189c7112309038634680e107aa164c22e430d84f6082a181c3a1075a0a2217ec33900cf0b04161830f044a14c4374806683e30aec4e6404f809e07c2174c64f17290b8e23c906885a311ac2d5865a859f0eac0e642cd80ca03c2164c6270a22046a152c525144e0f42151c4650eed0a6621082230f310a3e424837507ea01ec1e741238b32048c27c42758a8209d2023c04709f1048e313859900c6048a04cc421044615641b9404f8132013a13ac4f90066011a134c62705761742131c4f50b0a027212ac4f90247048c27b42418582209c033423d80c20b84083834a84730aac38c40cb81961e7a0d7c68d035d08be08f88f084570ccc3b183890585088622b84590c4e00141f642138c960f0c31740cf86fa033a014c029253d08462ec84c1110908360da85b515920a72103c74900f906b62f281ac83f7189c39041f9864215cc94a41eb8b7e136403e41e7a2c6459437b916683c718fc1f241e18426270c06082c303b70d541bf807283af192401882f70c66034409b862e83ab193429341d38a0e01f2087c513021d072e322863111610726278872883833fbc10f8ff8837f087477841bd894201f20ddc01d0032457428a9016835306a40d641af8b1611720cdc01d23d1062615786b481a70124069417d8c221d2a09ac0270a2a04d20bdc64f04ee213c2f0807c82d70034131415d8bc216dc28380f900fa025c4b54037824e04b42b6803682a7144c09a4151878e059a0a6c7111f69052e880871121f1050e3468342826b04d427a413f85860afc234835500e500a601481ae826f00a43d5413580521722098c0290d3d04960148386824700a44b0411b80520e72087c02912c9041e014847e81fb00a423640c98052032207dc029090903e601484b081ef00a425240f180520daa077c029068903a6014893281cf00a41cb40e580520e7a070c0290a31037e014832a81a300a43d640cf805214a2066c0290605031e01486ce817f00a415240678052019a05bc029028502ce0148136816300a409840ad805203e2055c02901dd02a601480cc813b00a40634097805202da043c029016101f601480ac80e700a40554071883621e41fa4047805218940b085e1109e13d422a8364808b11c4022800508b50116214847108b60fa400489e680870acc35640378626051a014c037037a070409f802900aa008c043822f017d0106323927c807f18fc24c403d8c762c92014c047005100ee2488446805300ec01b8513007613ec0148041012e00f47528e971bf23a4c2978274807b025c2d080410f2e478c41b803d0d8a361c0218e60807b010413a80e4807700dc31f861d0076183c014854b007a13cc01f80451d4a1c4474b4045812e01042d0879723c6011473a8097006e07040dd83f704ae105c2468159000a000c05d4045812e1684204804100521e5c8f1861d0076183c2a5803707820ed40e081bb074e081c29a864d0f861b1417d81d70fae3ad201fc6af007b187401d860f0052152c30b84f50b3d00e634788c2805300dc02083c1012e183c30b803d0c8600a4233803f00e218bc02280390aea01cc45c846108a2167c24c84f50a4a24e403e9221047901f60208dbd1ace20cc6d74073806e00f40228039076a0e9c01d864300e20b0c17d83c10c5e183c30b80f704ee114c3324045806e0f0401e864300e218bc022815c80e300dc01e864300520ed40e0864f0772191c11c81e3037a052c023c037037a070409f40458c56090416380be807f0b9494f803d806e00ec30e860f076a0ee41d380450a8e00f417d823100e2011c0398096807b00fc307803b0c3a01142a380370772193c01a827712f6176c14188d9007901c6307803b0c3a151c01b83b507720e9c17d823100fa011e02386350c8e10b44aa86790006074c38b82be808f0fec6ab8d41043a350a01fc60f007618740228547006e0ed41dc83a7008e0bec118803f0d0e12fc0a7828900e201f41fd8d4480fb025c0dd81bf088501c61dc83b50462025c038807d00e701cc086810b05a101f60f583fb1a8501ce04b81bb037e27040838af8807f0ed41d3803b05f600dc30783b90efe0a2c054880d00e600fc04e807d0d8201c201fc61d076a1d2c1d3860f0efe025c01f8773181a31fc5cf86c10cae3b1a01fc61d076a1d2c1d3860f0efe06ec01f8b0716562c9c36087331da500fe30e83b50e96025c0df8109024600fc4da86571d9501ce04b81bb037e01cc502879c815300dc1e0862107721c2c47e870c80e3025c0dd81bf00e202ca03ec09700fa392a04ec097037606fc3b9810d021626b203ec2ed1da501ce04b81bb037e1e74086810b134d01c604b81bb037e1ac2023c60f007618740228547006e185c1dc83a70c9e00d44bd85db008e00e42cf829904a60a3a023c60f007618740228547006e193c01a83b912f60ed411d82110576230c01b83b50c1e00ec30e854712f61d2c31389d4808b00dc16a80370c3a) (ReplayFast.packedGroup 6 0xa5627d8006850b192c1e1816c84971c8c394856b14fd08c61af82b909c606ac385422b802a086c1674213854e0aac281417b8b6e1e940bd4211844600540e6420d898a001a0b4c169057d038602c80e083d7129c0f54207802e11d2047c021011d076e0048962838f1a34109417b806a05ea0e0c64d060d06fe016861481f70c5c07d41b9805a0c320dbc64b139d06d616f89d0819f0c4406741ab8966110a0c8c5b90655062e326828482fb005c2bc4169805613d4090897682c700c417b812a809b006c097804c827308ac44441338aca01f2094c3ad0315043626a84ba81a70ae44b440a9892228ea025c0ab09f1001e3b783d50c721c8418d800706ba012c05482b300e60ccc34086390ede1d743bd80d30cc618ba069c70d0c321d2a054c04b07aa1dbc34080d3027607c405482c2821717a440e40a9800e1dbc31c872107aa0c6c05440fb855e2a8a069c3d50c721dbc390831b000e02a43b786810c721acc00383d50e421fac18d80d30e9618243088761090213d42cf82e107120392069c6390ede1c841ea831b0d02001c054875c810b06fc21181c080970f54003835d0c721dbc390831b078a0f1c025808501a6099418d807307060eec3a58611124d034e34087610eba178c0be859e81530ccc07240858ede0f5431c87210636001c1ae8085056601cc19980850ede1c0434089cd058502163b78007010a17040c840858c721dbc39083d50636001c3a486810d6618b40428677010e0abc11880fb07f61df43ae408587820f0c26c843480970f54003835d0c721dbc390831b0d02012c35980a901ca00341c1838f010a05a2054c6810ede1d7419a80e480971a043b782b3015201cc3b0875d0ef61df42c6804b0c321c143a5404b840e1c32003c6390ede1a0435a83d5000e0aec3b0875d0bc60e243bf870308a5001e0258007001a1a0431c876f0d6a0f5416c82df05c20b0c19984530572140a025c6810c721dbc35a87210096198c0b3404b87aa1dbc31c872106361d2c3b78609033e034c1dd85b90d021d7402584e5067612042cf41099fb23f7c7ee82991dd903f677e901f20560a647fd40d3833e1a0431c876f0d6a136c39083d501a616e42f1807d0e92092c31740d3833e1a0431c876f0d6a136c18d884307060d5403987070e06207c30483b2809718e4340862f0d0218e43b786b50e42198c025876104961d72025c46707aa18e43b787210d021ad4331804b0a4a067c23485b90eae058c27a82bb06760ce4199831d021214940d586390ede1c841ea831b0d2603f43a5854f0ade034a084c5b90bc24aa207ec4f5035604a482d40e3a0ee41ec2488f8881a7038c086810b133e266c4be80d31355038e0e380e30bae042420489f913fa28243c184c10419038e58f8b1d1652034e2e984c10f0a0832025c6810c721dbc35a872107aa0c6c025829b15f9012e0cf86810c721dbc35a84db0e420f543a4804b075a0d54386875d0da218ba025c3d50c721dbc39086810d6a119c234862f0c721dbc39085650ade15cc3a4854f033e16e434086b509b60f5418d869304961d740b1804b00e61b4c07e81db0e1a0e0435e80d31a0634145fc8c37197228f45688cef18f22d7c1a982970b6a038a069c3370272034c56b8ad9157a262c5468a99159a2a945338351052e038e26083010265034e0da80e31436291c5228a310f061d9c10888ce80970a5415b82ad057206e419b80d319862fec5228bd515ae0c24025834f01c60dc2069c7850ece232c46688d110e21f1c28080d313162a345408a99036e0d44184883506f22b62069c0e3143624844e084cd01a506e668181b91a0a2fe45e78c37147a2b443c2835106120de4517829c88d30c6c34083bb10860e0c1aa80730e0e1c0c3a58609103d119e16f83d4866f16bc2d68ad6827314044368553255e233c3b38b650272345a125c6810c721dbc35a87570da222f2120c227020f041c1b7406180c20cdc57382410495118e2bf883288a70b4c16c807288a3166c52188a106760b8438e8a0f0ebe0e2434383ea835717940d5444f85be145c1bb444d8d1a165c22b444780be00bc07344458d0626cc8724443805e2842220c83f248220e48ef843d83e610ee5a186f481bb004c06e43b18a6604bc20f83b1032910de01a864f041d010e3b7863f07d2067c02186b287171dbc3f240bb81760e2c05e4433800a109631f81528847086c11190028813282c08689ac837306e40da892c87f7002c316837d08650ece3bc874b07661c320dfcefb037e3bba1fbc21b043a3cda1f9c03105ee07821f1c5e907750dee2bd85ab06f50f8604e83e887bf128c0178429081d0f76238807c81c31a3444e894f247a134c07043d58c7222921e6c21d059d0efe2b5871714fe0afa1ddc681124507860f082be808b127402243b9a53e29fc4e543b58c6a04d21a6c05f01e1094e2a08033006e13d2045c53d0a1a01f2044c089069a022a0f5c68904a6192c004840d03d6116a0e4c75503910ebe20d82a506f50eae2168f2e8753104c4e984108263136c09843a7883a005c1f9844b0a4a15d451083d0873f4964088439d8ac613d21cbd23d08f601641bfc62708b501363ee804c865b00ac45b41bd895e06f212dc2df057d061e0c3832c8403080416f83868403005c00e838706fe00447908711057e3c7428b809b023a)) (q (ReplayFast.packedGroup 6 0x5ee42e83788213193c27a817b09f103a6323884f0862104a073c52d0e290336337870e81970b0c1aa82be81931cb446a8454811f163c14b408588fa11cc03e4013894e1a2422382e7068203a40048035006603c422d8085011e032c0668abb204e3d8400980c8819b0b8c83f40cb811e0214074800901e200cc065828520fd032e0478085094e03a400480f101962aec7b040cb81d20d041c3808f010a129c00480f105ce111c01a8285019343547e491d1204e452c0c782ed025e032a047c4a701d20024344845b08c20d0406481c7050a021415684a70d1203a4004845b109a162c2c9803301e211a403e80c9011e192c2ba844703d60d04073882507ae10342928711032503261a080850e220a14816408f868203a40198085011e0a147f0408f894e0d040748009010a1a2422d84610c96071c4ca8033050a41aa042c64b094e03a4004884d0b2600cc078868908b6118401a8341010a023c292840d082e032406681090e220dac0fe899d20d1077e17681de83fb26747a19143233604bc0fe410982120dac4ce91a0821304241098f49070e2672109c013025e26748d2914703fb087c0fe41099e0e421c3d9906e811f129c34480e90012116c426803301e20214325857505ce111c1a0808f0212064c783890d10d613bc17e84fd063641520c9c46105ce064c23d8f49038f0e1c2fc41938326071c27e89951f71064e1848193038f13bc486886a832713f44ca90c082133d9486c8fcd0612420a047c4a70d1203a4004845b08c203c40198341078a023c08483870e223c044ce8421067a41f2084c08f094e03a4004803301e21a24388889d20d1023e042864b094e03a400480f105ce111c18d808f0e2242f47db83091e85023e074800901e200d41a084a705ce111c1c38711011e0424176890e811f3c9c176808e8213278418490a6811f3b8c4338f10810b03a400480f10682192c042831b08ce406a042c693094e03a4004884d0b16164c01980f10d12116c234807d08c207ac01a83410c960f140478193081a159419e808481fb0bb4433408583860e1c1e486d9010a1d3c39282c5039a042407e87fb0ffe477c1ba91f9079e3bc421090028327070c1c384610c96105c064856f079e1b64042883f0e9e490442f86f4811f129c0748009109a1a2422d8693006603c42c98469006a0d0417380e70c96111c0e380c9011e08e41af86ec811f1b643bd82890dda11b404781930606140a0e3c0e7094e0b9c1a080e900121a2422d803301e221342c984690d26084c118828908da18dc0e3428994061a6c1d685028427129c0748009109a03c4344803506820b9c073864b088e1bb416d877b0eae11b437e830304260a22236cffb0e223fda234c64b0c3213642a3840c88cf1c4480f434185be0d0222ac21f0cbd110e10d86f483d7192c2538a53001200cc078884d0b26151c0f543418c96039c1a084a714a603da073c0050006039a1a0c4a702020d0407b4431886201f221ec2f701a110ee30f812f082e27b4089443588360a3a1bbc521036a0b7c0fc837686b718cc01a80d113120bc417a807308a60d6c160442386660b0c160838904d10e368cf87112351098e313860d096a0e3413184f6871b0e342b4807c87ab219c4df815682f700d40bd43af907220fc8ef9241043a0e9621d8b0c83a7163c2c281d309e90846108889f12990e7e111841f0c3625321b6c06504a90d3e27481f6862b14f4287807c85f313dc31982c10eaa0c52155c21d003a0f54220884b075d05be10e82ed059d037622983508103001419d85710b3a02040b740c58a4a15d438a40bf84b2091a03fc07f0dba03143c680bf0eca12443648655003a48e42ba80c50f1a02fc3b2807f0dba12443648655003a1f0c29284ed09f21b8a05fc6270c4a0db437586e700ae02fc13f827905f20d3c06040c586da1bac2ab86e6809b118400e91ed0556037412783cb02e60134062808c86db0e943648655056b086c0adc01d018f00043cb922523be0ecc0e6407f8dce0e7c41f86c90caa007431483a506da1bac03f86e3018e1d9420e820707a2118427e851d0dc212343fa86f90062056a063c6e70aae1e343148035056a056c370407f8dce155c3c6839f107e212c3648655003a01fc3b28035056a115406386e080ff107410383d108c213ec28e807f09e90db61d286c90dce019432a801d0c4e0cfe0008797244a477c1b642b5806a0e7c41f86c90caa007421186e309fa0f4420b82b5067e08fc17286f90a4a243a211c12304ea011c35f86f90813149418443d5a4a2490421e43b3968607ca1d2c6330c723d9a1cfc6c90caa00743d3438f80620cfe17b82b4862b0afc3928315067d0e0e00e83818f361e9c42b8379907e28b215ac62503c106061d282b480ab01540c04117878a045a1b8c0fb057d04fe3138339048e021c16040c1806a270c09f80c1057d0d4e24b825686a3240415f834f85e201ca179c2f3057d0cde3888fa0866b1c44878432b871a15a418ec4ab00f90c6e34688c2861b10ac29b84128613063c097839f132d03ae3ff87d301d50ad615a85ee860f0e8c11d4301a0aa0b94433852f22b90b2600c87ae85731c448ae42af8e224302156c711234d0aae4cb87d101d50a7638891a48537087c585429992963e9a063c0470a7a189403280c70592127414bc58500f9) (q (ReplayFast.packedGroup 6 0x14d484e412f878e2bf208cc1190257089c8554119804a046409583c7044e42c2095c12b044e42c485a812f058621040e891ff09ee058e27d819a825f0cf411390ad216242dc16191dd03a226f2095c151218a0afc162800709f6097c7884119a12e424c0a8909b08ca0f1c161833d03a2427427c85250325034606887110227089c85c40d181a2044c84f90a92182437410e801d057e0b148f841138226424485190bd057e0cc4162903305da08ac786411381a2044c08c811d844e428208cc01d044e2d040814113844e423a081d0b3216205bc198903081a30f0c410868f01a2040638890b881a30f0c410868f21720f0c410868f01a23c2c84790a1057e03d6162822a81a30f0c410868f2162428405882ed20610326018843c80df497c06e4027804e0f0431f81b504b60b7c2908101020617540fc806f02310096012871121a1014619c820c808b190416e929f05821d5412540258042014486890952192009427a809b135214247f490bb0032432401284f509f603248618f0f083a171c299903502c601141ca4051a12a42948688f0f043601440f9880b06ea009406490c3219213d427d83ed013310744344051804a432417282ed206a05a427a82bf01ea04aa012cf0f21a2026420580510192430c0688029023a0bdc0128113206a3fa41d890ca8133026485d812f2196425429280c921864324289863f1e1e0e7e1cf8859042102662929095025e432c78780c90132430a097c0d11e1e0474089c0c92186014432490c907e640d42058525078e18cc410844f1fd204bc0899259108e11ac85d851302670b542ef87510b0e152c39086190265026620d801d073e026410885c70e82433416284fb0c721c9a205c2e501a34a7c8648051081642ec161810f0c7e144c06883d3084d102e2059094885313ec2e3440b803a0afc16285250192430c20590cb04223c3a213c4f70eaa203a205c2c300a2149406490c30c923c3c20e90c9078e032486185c709f610160e884f680a3014485242ad88d6227c221415980ba0902028c051212a0086010802880a3014485d839d2191014606490c30a4a3c3c235841d0f522104172805104b63fa2064d0c9019242ec4d481590c9e032485d8429077243220acd0c9019242ec21490a5135214dc29e854107721894325840b0802101c86790d1206a0bb42898433055a05641f2807d002213743d080bb1f190ee629e85370c7e144c156823900f90326064840508524324327803503c20f1c320927105ba05861258753058103262028429219242941dc80c90c4a058210fc91d0f9d058627a84f905ba0efc16087550e45032686584f509f20cc427d81610b6e40d40178f0f1f1a108410f85a303ee10c47f4883904e642bc28591df1102433c34581bd01910ee62148405219214dc2a090a5206a432c01483b9004a13ec787867d1fd1101684a801d08524324202864f214a109c81a854109ea05ac857443183ee1fcc3964427a1a2432c0b782c506de42ba202d0c90852432c1989035080a042401a842703c110168648331206a10a486590a50862101427a4431866240d400e90d102de0b1415f8427884e3c3a208c36b0821109e1728525086204743dd844f24b2109a218c2230f2204742278fe8866315040198331073510a621490c8880b3c3c28b840488530f1c32386530daa36d4857442791323fa2202cfe9214a432420287d10852109c476880a88530b9427a82bf09f62632213c21b03e51016852821b101247e486843ed8a2642ea14bc421052d0f863a6909687bb161c43143d788360a8a1d0c6fb064b3c2484f8711064a425c849839d212210841d0908f02d70dbc19c822704821a3c38e871f02d627321d0c00709ee0a7c84d8575212a15dc475439d878e0e82192c711212e0f1c20f8325108247fc1ce9091074310cc087922c873b07dc10083cf09f6001c14f909b08ca4252192c41f07de1c4484b8653129a0654292873d0e5e40bc27a89a906160efc192908d05ee319a1c3c84b24a2210443f821f0f9e1cc4330437f83e6202c3de87db08750d260f9841b06910de6039822d05f505fe0bf8379238a12448db4379892e124c8d641338bbe04ca1b5c53701f106a67bd9057092241620d0c4270341049e0d4812686bf19340b64319a01e006487c42a7a1f240e41cd90f484db0a9c14583a104d9011618c8146800b10a424e8045000a0d7a0f2cf5f043a3c7208dc6b902360d9a044c0230111048e02c8088823718c4202409d8c7e144c4d4809d07c9023e02c850d0246145408d808f0112138426b837f07d1046e283850d09f2046c0f2809d06bf189c1f441238b32048c27c83e103c9098e1f383ed09a6098a18ec49f06390016001800508b618ac2084355a26e09cc7d643418ad20e7216dcf5d025e409214bc6f7052d08c60179210811f141c04742218a6e14f411882db0682189c11042db8a6e1274045808f09ed088629e853704620d04315822108520b6c4ba42218a7a14dc118808b011e08821a0c045011e115a181c023022d0b8e217805f011e01f40d1845885b7000c1f442ad8c7e203c2dd82d4852f1cb4144cb4908a908e6214815907ca000c268897481c318fc01180e0846311dc1ee42138c8e05420fec5df0bce115a0f5c07d015614fc27c41c790ba20fc22484eb23d1064e51b920723b9) (ReplayFast.packedGroup 6 0x4582116c143045a08de17e8fac845b09cc1168b5910160bf40c68f34845b3d7c108c01504361e1a09cc5eb0a7a165c14f868d078a105409c41a78d1a0f1441081a700260c7c17e9178834f069c18f868d22c20194034801d0636462a0d3c1a7063e46ca0d3c013239a0b348bf4107843a107c1088b43034d009603582370192009408382d30e22427c11690e10c9a42a2116c711045a006486e82bd843a1e5c8f891df058a2194586422d8e2243747f6821d004e096c86082e5003a23d42748348820f08b438890e10c96431a012c06b046e009408382d30e220ca484f427f840a09fc22982bc8653123c1ad871121ba3fb401385a921810b262478328820f08dc064839f0e22041c863864f2151041e86e909f07b23fb485c8227020e01741648f9287b317dc19c90b8873f01ac169c161216108b686b864b21890746243804280d705840354071914e001a035c06b045a08dc064807107b218948558513135214941cf8f0a80e308b40358237019201c4012407d815601f41f1804a80e342cc0e890a10c9a497c85b83eb091e066403884652169074620d83ef043a0b4c0e8406ba15a032432790a100d60e7485543d9873a42fa035c025019208dc116864b0c4a01aa159c62b0c4a1dbc00384fb077e1c8c16281f10eda0b0c2308333033e26c4159845280d73c2c859806b216e42d41d8c4210bea27da035c76f000e13ec1df83db00d501c61dd857500e108b6116823782c208da12fc1ed04be026a1ccc71d05750c96219824085f30ce44dd8226846f009406486450c8e0c941f0823705f2438486390d9091e0d6c0db8fec86b7123c00c8329a47213b43e142f985f20c961ce8236862b144c15d4237846e42e417cc711216108de01280c9211e42ac00e82370c8a070485b42d787ba191431580070ede13ec28481eb0c161c1409c825d936215d437242378c8e42b2068c5330f690326064803901a106de31f8521046e175420b846104b904ce28a84f504be21da080c63f0269034608080c901a200940db82d707e604cc84b90d9206e265446190d70762123c7f580190f9904ce1f9863f1186144c09989a885af42b40dbc0d101920b5c858408b836e022c05642d781ba092a0e3c465038d0b2e016827b1301083e38890c6819b00d40d5881b019a1e02064c0c902c3058411340c9820203220ccc1991076215c51b41c1891e03663e189bf2471032606880250192036485e909721a643640e090c50836083c86a8465033220e48f183f3032a40da107c01d041e0fcc81b420f883614cc14a85c6838342c40b080c0830f0b5c0c340d981a203640b4c7710482497c101806f00120fac13c839881b304bc064802501a203640b490ab00de0fcc01290ad2166083c01681c0841f106c00e820f07ae3e2a107c0a91f21070613d820f00a606020b4d0912132424c84d841b02d1036611680d9215506f60de81c085430b7c28b82f881b3007401a84c72169016e29e853700fa00d41b5827b01b2016a116c3252131064e20d819481af035c05d41678b8610747894137891e1f3203ac075064e0912095c035054201e41ec8109062a0d6a064c22d01a2009406490bd218a04ac86a81370922123c7c790d7059642c209bc4650bba3c42095c167041a0fec340813706520bc409540c98c661dc485c86330ee242ac319877106e642dc01281510c660f1c410877101a2032485690b5206211940c94399827e0e62116c3c30c6636d485880d101bb0f64319925f021202cc1ee853d07fe01f426a8745045a03721fac07d085e07e20c9c53303250fb620d83b987ea170c42284fb10ae255c27b43b18c7e148416f89ef0bed03d617280f4875f123c20143a1804624e21bec4e911190d1e00f893885a7001c22088a684070dbc1348226801b0034113403d878200f2068c0d105a60f0431f820285a71c4416980d1118618fc1a3851309ee13d43a8880e85a7034416986350782080a169c0d10e220b4c31a8347878236d485842d38472009431a83c10a6a1dc428990ad216e0aee27b84f504bf15d4292920c847318d428982390159092e1dc89a88457119401d4163849e091a08ec24f16f5040e16283cc81a3040c06881612155040e068810302c242e2081c711023a03441728103213e42a486e801d21720f34162836e82070474068822b0206058602b81068207009412590a102c2097c0e8801d216642c408182c505f20ebc0b1425f803a0b9443e90da82c3074400e83c30c5e040c162816084971dbc57e863904960f1c15d820c8457425c1d08771211d0476068811d055e0094388909f0456437c232801d0f4e071a101cdb52171047608e90bd078e20a4855411d81a204740128203045618cc12f90b1001b36d4006810684bf18cc1b98771216a42b485b8465146e064c429852523fe058c27a422b8c621a040a8876f041a0df44a88329025704ac0394203a12e0f1c3198db5211d0476012811d0786059c3198db5216a0e0c85841f9805e104420941b5858a110a08ed0970162044c8474119802224e2089c7710672108c4b740d18226034408e8711023105be34082d308a604ae38380e5071504660958025023205bc0da822703a342d485990ad08ca08742208198836b2bf400383c709f643148698b41068d05be84b90992126106c097909b02d311941e382030742))))) (q (q (q (ReplayFast.packedGroup 6 0x584021406d82c245841e180db04223cd2021c2bd22e900fe01f8161029900fe021806d00e20584040816302ee1e9c42e814124ae202c0c2803f22fd05de04081630f4e21740a09257101606140bb872b22ad05de8ea817580fe12620b1d16d0f5e45c401f81e480e30584195406d810201c41e1817500da03fc0b1406d804601b44e341638f4e21740a081770e56058a0bbc7a710ba05041e1833d230505d61e1808101fe056e388917280e31e9c42e8071078218d40b8814102c218d41e081ee80e301c43d3885d02c24594395915080e305848af404381021a0403881770786056c01184870c7605d4021415b810201c40bb8081040e0e440ad4185843a06120adc7a710ba0504142815b016a45fa103c39103cb45b405a915282ef0e44195407181e218c43d3885d00e20f040bb817080e31e9c42e800123fe495c3ff81e502820e44340915122ce01c438082152432093c1c54071a2a2459c0e5841700e107be1c9916683cb18c40b8862d001a457a0c2c37503e505de0a086810652254a0b8c393235e1e84172808882c70f0c4a1833d0d1e456a0adc285071903de0b191ec81e30f0c47e40ef8e223f12076c2e5044d02d610e815a8113089c8af4081863e03b404480b503ca020484b40ed811202d40bb811f212d0226077808101de0d3404480b501d903be02c80f1011202d408f80ed85fa42c206fc081023d02d605a8081023e02d606f874d01c2037c05a82af00b200741cf8170816b037c15780b501de037c34680f7041d02d606f80b5003a0aba05ac0df016a081c02c82fd073e3c2a05ac0b504ce004c0f780ed05fa42da076c20704e61a341e282fd1e1642d414b828e816b1a4c07690ad1f1642ac0098295216e09cc785843121661a6432382c681031674173805f078a020419d80b5030903d645080f505c105c63888f12823f018c2ce82e70d1a047c19d81710bda1d8a0b8c2e1067623c40b8428f928642ca133c2fd2159047e031859d078a0204170833b001e047c0b8420785fa42aa0f7c2fd1f1506be20e828e833b1c448234177811205dc0d780890d1a1c440f7910c82ef05dc044868d05fa067400b8f16833b01640ce8f1683cb037c04481ae82ef05dc04482fd1f2905de0bb80890d1a0794103826703df07bc18d426781120bf48794207802e0bf478b41e58112495c40582fd21ea43ec00990ff05363c5a0bbc08902ee06be17e90f882ef0224319868d064215f206fc2fd0112029e3889100812f114c381838a8113025c1a682fd012e029c06f80890247005479a408981de1a340a4812322aa008c23d889d0112146c246826707cd048e09180590d1a0e7c3368f5e8247048c0d7801f0d1a45540bb8952835f048c3468149011245520cec5b1091a116c2308206824701641e78f3481df0164346812308b6117c2c980ee82470164255831d01de06ba06dc33d22f1025e17e80db014e025c18f801f0d1a0f648aa4097814e025c06f801d063e016434683cf03ca3d7c21a87ff10160e92079c019002a3be206dc31f01be029c04b819d00b21a340a49155004611ec44e80f3167e06bc06d8122833b0164346831f079e01647af8ef90eb219a204bc0a70d1a025c0ce831f22a9067605380df033a01641e7c01d073d067618f8f34814f0bf41e7408980b211ec44e8b3f116e029c04441298032402206dc19d0252036a1fdc01d0b050f3e34683cf003e0f6406f8059057200741cf826087d31a3400f83d887c700741f0c0150b9d0f6e00e80151e5d0f3e07083ce87b305dc46143cf81be0f3c38883d906b63d221ecc0190f4e20fc27e80991e790f3e3888059203e00741cf8efc87670a54809439f8d1a086c20e828f0ffe202c1d9844282070b940814375968647c21adc0150436495c405834983e60d0e17282bf05ff0b1410442d38e22461a027c01d0436172c20e804e85331e8479d42318e223bf2116c53301f9069e3d0917e82371c448c040f78686191c00e811a81bf0bf4169868d01be007400a80f7068608b479740f785a603dc06f8011003a006400a801306aa3bcc23d842b0a360f9a08dc4a90f1e0164118821d04360a6206fc2d30026037c0a1811b034e0c6c1ad41a782360fdc0ad411b8692037e02c82d301ee069c34681490c4a191c06f811b0f1e12a41fb82b9046311840178609127201dc11880bb04de14ec207841705fe0f3c17288051071046e346862501be191c009811a86b7456c7d387af22ad0d56797915b04223e9a14cc7111ed509863888f3c82370fdc08d81e924ae202c5ac815b0531046e79b8faf042245fa076c68d01da120455d8883160209843aa811a86930f144824097804611ec44e8b3f0c6a025c1f4432b857a458a194c6450e2246ea169c1a705fa0a320bbc17703dd0a363889168845b008c0bb41ef8c4a1aec011847b113a025c59f417780b2189435d923d113a05dc19541a7834e0c7c11680590c4a1a3406f81ef046b007400a8f4283df189432382fd05a61a3406f80f70c9607bc22d83fd22f207a417e868d0f1e0a3410e80df06aa08d45bf87af1f6e108477141efa2f21204230821d0c120524194802f095224e403b8231017609bc29d840f082e0bfc17281ef1016200c1ba887f09fe26448ce43298f5e3eb2169c64722e908b618f82d2834f0f143468821034e0c7c11682d385fa) (ReplayFast.packedGroup 6 0x15602a8595045d00ee01d8081007e009417082e511420b14228823d079a45d4040803f004a08f445082c505c20b941e6811a825b210c08583ba807704b401d8081007e009411e80f51db500ee040803f004a0b8417288a1058a114419d823d0ca605744d7813d02921af4343814f02c645dc731915508ca0a8c167803b0832086410b885510a6477c91291ff24da07d45bd91e904e2094446b88ab09ce1a742d6876882c717dc1898711202e239c8ae414985c20b9445082c5047a052209ec081007e009419d82e1027a22820aec081007e009417088a108a20cec11e813d02ba058c343807922c1058e01f8081004a2284170833b027a0574343814f010200fc012833b047a058c2fb80792016239c8a84163847a194c0ba916482bb0204012823d05c20b9445082c508a205260a4917902ba45da0a4c2e105ca08f40a4415d892609cc919880b1006201c42d9225104627ac0e741498e221e848c3413d8d0205bc3b783890eb904b6040803f004a1144040803f004a08f48b58081007e009411e815a824f0b943d04111891e22fa01fc35b007d026620e80150f4e223441f8525144e0262020c48f077100fe01f80c50081014628381ea808300fc02080510022007400c84251ee9014602080510221036600c82bc80a30144020803f01b2049c00c8ed6824f07041e3833d1dd103b616b815081b302040208f770032058c7d54051808200fc04080d9018a03b402881490066005410d82bd24ae3e1440591f91fa500ce019839b0a82164427a8127006e21841d181ac80a303b40588647042605ac00a81e902263eac7b9890d00a205ec7d840ed827a3ea206cc041007e036400e80191dbe3b740768ed681b3010401f808101b23b7a088c2bd1dc9036677082bd1dca05ac1098edd07023b9a062c1ed01360a842fb82df039101460f486470162044c7d34041810200fc020801d002a014408880d903da031404d4101878e097c19e8f4681b304047a04051808200fc088801500a2058428a80d91e61014600e801500a1044601f8041003a006400a8011078e160c7798057021e003a077cef71e963d04076c51501b302dc24180ac809f3dbc1c08f48808300fc04080410f2e477c027821b0691013e06c81631e65010601f8041010203b4027814902420af409e832b025a082416282bf02ca0b02076c081007e0104027811102ba07a415e8f4f0c960cc40898f36809f0ed4076804f027a03bc10980b1027a082416282bf05820b9419183d520aa0e0482f413d85fe0dba076c3b5009e0f1c0f480ed0426191c0588113067a0d541c08f3881db0f1c0778f3f044e0e041728f510f4204ec7a9404f809e03b40588209058a0afc160836f05ca0c8c1ea905881db495c3ff915f231206d41b7404f83d23d2c32380b102263cca020c04f007e0364020803f027a052409082bd04361e5c8ef80ed04a6082416282bf05820dbc0b2c2e506460f5482e40ed83e603b48b1413d8f2e477c020803f0292048415e8f4f04a63c0c7b591f91e063dac07e8525027a0fda0aec2bd1ed104463d0878705ca089c1fb404f8102010492b87ff009e086c0e682c5057a0dbc8b6404f857a3d5a020c041007e0364020803f078e0cf43cb91df0f721e9c425808102ca057402781111eb905960408165064a45c20b2c08104220c94799415d9e8208448cb41118f2e477c3dc87a71146212c0278f5b092e09cc3e287c2808300fc040804102ba04440b2816b8c8e08e20b2c03f078e059419e816b012a0d520b5c3810c66191c10987712309059601f83c7067a084c04a816b02ca0e0482a416b8f2e477c17691f904360a620b2cf0504224222088c111007d057601f80b10223044431a8373007e0c948b382111e610446040803f008205840774041878e059432380b102e205ac83d818f0f3e496408884f509f20d14004800302ee18d40ae804082ef09048a9416b82d603f43cb852523be0d148fc80090436090479941718162191c0b88177031e1e9c3cf883f24b2044427a84f9068a13ec2ba800310d20ef40aa841708c205cc0ed840c8223149416d811082ef02c483d417182d61e5c8ef91f904360584799416b83d2044c82c41658ca61d0c0b84163844e0b941b782c506721a3c3cb91ed23be093c0b281f481b3124406c413d82d613d2096c275248e126417281a681ff48cc93985b281df1e9c07f80ef22c903fe0bd915081df1e9c45183c70c6207bc13984930d9a1e8439d916880e312440db403f82c200fc038812281b7005400c80271df102a61e186871285028e13482c080e3058401f8069802a0982028c1611e5d00fe028803f02c23eb201fc051008600fc040805100e201a204bc687029d01c63d3879710ba228c8ef80710f6a12448bd809701461a1c0a7917704564552051c6310152105c3da852523be12440a4822d012e1914380813b039622bc005821504de07cc09e905b05ca17c40964097a2f209cc05187a080d305848b54051807e020403480510e220af47e9405181de1e9c42e8711029201447ea81c7117e3ee424783c10c6a0e4c7eb405180a23ed2034c081007e495c405806900e31a3c19c822705820b9416281f504de03da036c681012d01a63d3885d02b6124445f403f807e01b47dd80711f8e3eb4347805700d101c61e180ff1f5901b601f806d0087)) (q (ReplayFast.packedGroup 6 0x3c203fc3c30c960314198868700fe2bf493883810002401482890ef1e5607740b1407f8786192c29a838100fd05be28b809b0a6e0a8412d82df1125058e1118790816f02dc43b819112e9057630484ba8293150413a8a1f026a00ca06ec0dd0291054e01a810903c21494477414982d6191c0588213022644ec1c09130812f008c04b413984f209fa098c31106f1023e011808e824f0aa40c040eb8c0e03aa092c0130271048e32780c08237497c1a840038006076a066c64f019904661e3835e821f0f1c29a410d878e003a083c69106d9040e340838a81070a84041400588e20012015c1c3005502d605a834501db14dc07641018c9e092a07ac0f5000604344b840f5885a18d409889c680c30bac030838515cd03c61c0913a81df412c79289991ffd03ae2dd812509ed03667be8f75121e3b7205ac58910c5027601a897b12e214f43d18695013902564ca8f96808700ac021408b824e089a025c453057d010e0b090f8807f20c488c402b805600fc0218011003a006400a80c5084a3bd2021c2bd011500fe0828095007e007400c80151df20ddc7a1403f807e0254021402b809600ac01f803b016a03bc06c80eb055603147ee40ef82b24172075c10f116d02d6025802b00760cb404580d90556031480f8ef5020e107c39e872f0615022e01d8159007e01461ad8f368097025401d815920b6025401d804b06b60cb47a1404b816a025401f835b1ebd00ae015804b007e00ec22880eb00a200bc0ac9061035612fc25983410a7a022c02988bb01750146075803f0076150427a80510662192c0ac917f016a456a075c03f01d641d477f8015057903ae01d8159078e00fc8b1805323ee004415e40518736161c2a083df00a100ae025802b01d600fc01d80ef018a03640ac821d0d7a3f6c1988ef3065a40241d882b3202503be0ac80c501b2402a025c02b012a00ec025803b012a05640778319057903be1a3803a809705648b0402b81d6025401f803b02b245d482e9163005615041cd857501de006427a84fb000248e48ff848d081e105c1a0886900960f7c8ab40efa2c60d1c80840eb81d6020407882bd003a006400a80ee81e3025401d80812356046415e40eb810200fc01d815922d9025e34081d0812b00ec0ac8097002a006404a80270461025e15e803f0235025604a809707c60af204bc0eb01e200fc0408097004a2284162852d22ae0ab479b4097812e455a075c0f1007e00ec040810101ea009445082c522c6455c1a3901107ee3cdc27e80eb0de90406008801d1272463207ac7a70e2221748ab872b22c645f41e1894115f903c601f80810202465204ac03b02b2025407882bd002a006409180271dd903c601f803b065a180204bc01d012d0256078809501ea040c1f082bc8207020400e8097020503d601f8149007e0a74040803f012e009407a8f3682070094450810305c1025604a808102c60af204ac03f01020252078c0f102a6004449c803a82a7054c078803b0022007449c85a681e303c401d83a102a71f24091c32d007503c609182bd01e1048e38880b5007e0ad47b54101807e020415a8f5681e300fc14e40958e22471a01fc03f047a0252076c6470a7a0fd204ac03f08a2025401f80f51e69025601f80f504c100fe01d8159012a004401f812301da18d40a940ed810200ec01f80950246005400e816f0b0604047a040958076056404a839d01d9025601d8159012a0d6c7974095807605640ae80f1078e02540e08381013205c679d813b1e710576040817081e300ec0ac80ed807e0d6c79a4095807603b404a80b38c8e0f7405981f8812b03b404a80ed02ba00fc8aa803b007e03c4323802f02ef1e9c3f0917681db057401d817702b2454406280ed1e62402c8b2890d02f503b60768f3120ae45a410d818d033d05de01f803b1e9a05dc347805d067d05de01f916082171d6c085876082bb00ec0ac803f010200ec799916b22be086c058802f0c8e41648b982ed06fe0d1c0ae416f802224e479f41658a5614b48374163802a00747a040978afe05dc1b183cb06f900fe01d803f0032005404b8159004e0f6a04bc1591de500fe0408025007605940b1818502b200fc0b7809702b2009c8a8403f82b215fc0b7803f051905be0f4816e833f202c8fc418582b205c61ad8f3282df096c2fb863300f20ccc3a9895105f5058e0b2816f0102009401d815902e2058c04bc7110f4e2174088809682c7020401d802502e205642bf828d005e058c0c28417085a0eac82a821b045106164f2848d247105c60ac857f02e21e9c0bb81c709fa0eca0b8c1590e8e13f43df82b502b23cc40788f3882cb0204012803b02e205940c2819e812f457404b9186833f056401382b8830b05642bf8185007f1e9c0bb835b038e13ec01f41858bee0b7c319828d078603c44a187530e521c4427d87bf230905c601d816302de00ec040802502e20564015871102eb22dc8ae417182b215fc27e87bf240611840bb817502e105de3d3923910d620fc27783f110d105d6078831282e313948b2819f041a09ac132833308a60bcc039416f807602040b2c15902b5058e0ac874682bb0564806414f8a5a1ed209ec1c11f65015614a9176807f001c79c403b810200fc012803b06760b8411e8015003204f44638ef300aa222a0a4c015003a3d1209ec23d07b5) (q (ReplayFast.packedGroup 6 0x6fc066402f88ca00744ec400380060564019854109f202c40228003005e00cc2a084bf143e13e4084809b0b0e13d428480f903d6103c27084d9006e069413a83310c56137c474921104da0a2c04683ad0b7900ce019816b08a200ec3128033000600bc219851307ba26a4056836b0a7a100405d84dd07c900ee1258033816e016c001804d0786035c323809d005e01741a280ed0c2603ac29e803b006601d40278f5d2292448483d902504360dfc17280cb05862084287882b065e090c039808381aa17ba027c0d7000600bc32383450a7a013401980750786060c01d805b00ba04340088525010602d40748003005e0d1429280010702013c4ec81dd225e40b410d861f0796266205ac4c7229d020e88691471e920d0c05c405b81ae191c001802f068a03b430980eb010501360108003005e035c323834501da184c075809d0076013402d8f5d224218cc28782ff0e51016e01d91010076035c05a804d22ba04a4001802f0c8e0d14076861301d6068c1e188210c66218c28781fb0e5215d416287a7247247b40bd8209091a093c7b789e50cd60d9a026c003005e00ec06b8647013a0d1429280b501b204a402d900721e245247969053121e27641728b410099016e001802f00b6035a06cd14701720b940f040d780060564001802f078627cc01d9063007605bc8ae81290002077480b91012302058c79e40b981fa41ba05bc003078600bc4f9403b800600bc1e189f30006056401d40338c8e00ca03ac647000600bc02e810d0502048c177898501720bd403a8130816718ac030403b800602cc0b7803b005602ac7f88f1721f6077c81c40ab805643ca01dc0ab007502d61a3800280b7191c1a280ed0c2603ac0f082f500b618cc28782d90e5102ae059800280b7191c01781e105e204c4039827b086d00ee001802f0076016c871403b800600bc01d904900b7193c02d8108807702ac228801d016a042427a84fb007502d60018053005e0f0c2a885250a7a02d43d3883f016e13ec05684a301ad02de4cc81f7202102d6001802f1e46193c02dc1e107ba016c03740ab800600bc89890551e5e193c08481e10a4a0b94487816f20110276001802f01b2191c25484b913ca14f4171407f825a13e201dd1391e4605f48984033800600bc05a40038042000a002c0350c9e055413b400380660014019816b0006027403f803a813b00cc0028003015602740f4803302920574228806b018a26a47fa84091e3502ae015809d8066000c002809d21d2001432783f31e3640f4084852508a202dc03583091fe90276019809d000b001411081d309f102760018191006601fc095809c80ff0404019c033010200cc055807f00260a7c2f58169024a13ec20390e50d42113203fc01100fe045a077c59900c60952055c03300260a7c2f5802b02d2049427d85250a82101c2268461018a11144e280ee8067000c01980ab1f3644143258331207a054c198811321ed054e228806b0c96054a055c003006602ac015864b0662044c89a403388a200cc228800300d6060488f8f9b224240f40cf90e9220a0bb43d080171e35067e882864f02a708040a9418180d606040018191805606160b09134830306040018f81006a193c0f082e5021214940628f77121e3b820c0c0030c9e0424292803503c20b943ca8181003a219c0b990588303454c0b9c2030ee105a62cb868d0786193c2f5829f082a042a0aed03d0056413201dcfa300763e6a07fc86711c210e2014c9c305d20c1c5384003800600442128003002203140148090815302a407f4155909e057440b4145a216005c78f40b78c9e00d41868515016e02b2094c129003a19ca094c671221903fe09490f281fb3d24487901e81230fec048401b80363e5c00c8f748037007400d8f708153007400d8ff081433cbc00a90f2812b025476c801d1db9025600a80171f2d022e456910c80ff00d44f490e48007008403f802b0006011e0b08f948007000c03f802b08a2048404a808b208a0284023408b812a1144090807f005613941f7808b20720a9c923857505ca03fa050c02b208a1504198924709ea17f417284fb043e3c7a04ac07f087e1144035818f0f3645bc04a80030056058487f409589260282023c1492215000e03f802b0c96000c3d382851f3e05ec04a40038c960cc4087807f005602a400186a5005607a432583310226495c405910121f60bb43e78f16800707a43258331022600ac81c843f08a201ac0f4864b0662044c01580030a4a03f488040038c96043c21f8a1f09f213d4023806b0aea13ec3d38155138a20fc0b9846107a2105c001840c823b0b1408e40e9a0de0e0484540dd88ca25e206cc6110c1214dc074407f81ba01fc32780350212078429b8a7f01b2051416e82c10ea61eda06cc07f125601fc32780dd049605bc198816901b2417c82a817b0eb23f6a06cc07f0c9e114421f802501ba092c0b7803503c20b9408485250662054c06c83811ef2243c773411b85e20bd408d807306c207c2055c1090a6e01bc1ee81bc80ff058403f80dd0f4e217489889a90a26092c16a84010aea112423081e280670314019407f830218ac312807f01ba06143b7800705f213ec1df85090e460b1416e81f105860ccc1f58453077602ac38489b10206118412781d921c506160b080f083030f0c1988afd0226) (ReplayFast.packedGroup 6 0x25a02ecfad00ba018482d405d87e619248b58f3522f245dc02e9174806300a401c8031003101868bc809322f500c67d6868d07a6018482d803106050186030853322f5018632c888d1ec6107c8e6402980520bf419c823d041900a601c801905fa00a47e58fc1091e0ce44698f830f9a3f32014c3390d1e0f4c469802920fe4204780907d20f2017620f8223075d00a6014853323a6473c0308f648073039c01c801901c21c448c382c922e5015e3da865922e100e600480570c9200e202bc01905fa0ce4469871107de01cc29687f50abe01740bf841f1dd500a632c87b5111a034c7ad40198052015c081801900d2009c810406980321c44013902280af015c01480150b9e3d0a02bc02901b600a40748068805300a402b836481930bdc09140578052157402b80e91f59015e074814c807700c417b8504805300a401d81108013090400480568077039c01a805722aa126492f806f04fa10dc09f82b880530404014803b019203d48aa82b901eb0f0c324882880770f4c34780ff0c920fcc07a4029820200a401d80c9a312463c8c5849322a2462411e85c5004900ee32783f30192467c83491930926455401a864f047a009401d80048193193c1f980c920da419c82a823d0089032632781130f4e21741c687110282457411e80c88227454c8cc823d044e14bc067c8ef004900a601483c10c7e044c8b080cf1b69044e31f8113051a033e315833902720dbc067824682270f046da828c8053193c56583f31186009c347802905ca044c8ba917922ee416c8bd900f1e6a1bdc4878223031a1cbc447865c822700a4172864f07e600d408988c70191044e47d88670a4a09dc0ad848d0b89044607381028213037c8b190b322ea193c06083f323020b94479905c8207169c8c5410181be0bf4080915122aa42ac32780c107e60c02080c2fd0636193c07fd1690e22458207ec3831f6103ee7d78fb301fa3ec2071c83f08360a9444640dd892248e427687b481a7107c8e240cf858a48d2049c5330cb10246248841d01b901ee20e884b107e172c03d84fe8107242c8c040779216417202ec7a710961b1402e407387de421c78380e312b9018624b895c80bb19648e4405780ae017202fcf17002e43ca02ec68b050624bc282815f019e093201dc52501fd00a601a864f0052188a017c649005d00de00c81c08067006400a8efc805f0f1c410401f81f64452008c64d021d003e007892b001e00dc008917700222b8c00f800f0c9e050c01b802d22d600bc8aa401f8022003c01980728023003c327803715c600441f98093017a0ae4388803b23023cf42d290628023003c01b80a6801f017400780910212003e00f800f0c9a0fcc03b916122ee416c8bd916b0a6626548aa846505a23cd2007c01f22f245848bb800f22d6123c571915508ca177479a400f803e0184571915501061fe4008805f0d1a007c8b0800f0ffe06bc79a408380be037c016925f00de09ec04140bd817a01ba048c0910f01007e14680d30f02024400f80d30c9a0fcc4ca806f017a1c448c2918120c645742e68f3c81a7042400f80d30e22461c8b9848f020604043fa90628207232400780250ffe216c088400f80de09ec01683f305ee0434316825b002a003a069c01f0d1a040c3889187230a460437b802d0d1a040c8c080df00be497c037827b0226152483181270bde14b40698f3d04462f42089c7f90022017c016810d1e7a1ffc0d78174821b0e540d9896682131a04081925f00de18e4003876f077e1c8c0f880870371040e0168649017a046c0f04101803a00545718f4881fb11940cc401f803e15f2048c68700de18e43b787030311007e066864d07e6067429680cd0c9a1a9c17a83f3050e00b40ea878101220b7c450801e8123033432686870f020a1c4ca806f056e024433386ec81cf19344ca407381f6449201ec64d0079007e029801f024e061c039407780ee1fe2030c0cd2221017602e8281005a018407380fd0c5619240bc824906ae0cbc2f782b100e60bc41b8820a81fb039c030805d050200b443982ef0a4e0bd40938073064e0b041ae8244818714cc3e680c310a102f632482ca80ef017c2568287046600b403b80bc81f7058435e80cd01f6000c87a4087862e08ec04382b7020503ee0b0814a81f3273438d82c081eb00d4327842d07a625544b883a90bce03d453b40ed921644b2075c57d222103a6347864f1185039e140805d072a0fcc0eb89670c5603ec124406185020184175834b060a18ac17a808705dd036629c8146819b0584026408f88ca1772026c08f029603348858145009a3c7a06bc84b10ba20fc1d340cd8296023c18f90f721e6031405480bb1e2d032e32481508177107402040b989ee1adc27c404d883a0132058c4f9016213da05bc10b016b1c741ca40b18a4a10a2056c31f2209023e04790fe813b15fc073408f81c2029c87c831521ed016624b83f880470164011403f807e443c04090e6807f027401f80ad011e446a056d0e9223644844d48f1b0a4a107c1c3894c813b020419a8081063e43aa04dc2890f9d023e882841b1e36005c026408d80221092011c47b0046023c131839680eb106c026405b883e2232027c001111a47fc1a7404d800222348ff82a4801f004400c800f00ae3bca022c463004900ee80b83471f6900de34788188067)))) (q (q (ReplayFast.packedGroup 6 0x9c1f982f70fc61bcc4c185390c5600a48a982bb016a13c40854029871e04d40a34027a0b2415409980371fb5008e0008023004e002c014801d24ae1ffc0179187038245ca017d25f07d600c2014c029230e45cc8ae8133006e405a014c68f044e0dbc19c89cd073a46a41cc91988047009c082800b0002000c01180ef00c6166434884f909ee15848c3852509f6116424b846108f6457400e83688047009c00580010052149427a84f909f615d4011801d005e026479e402f80ce0c8c0ab90e1092e059a014c0010016009c011801d005219648c34029820a000c08380670d2215d42c7832302ae438424b802f21ba106c1bd85c308c213ec28e84f506b212f2011c001004e000c014802322b900a61668000804f002c0008533004e10fc24886c5108e496400182930a6604141e3845124be068401283eb031e1a5c5ae8b5505ca1cd415f82c316b61fac38b86490809009e0058033003a00a400e8001020a009a014c5330052015a019c00b000200340018293020a114492f81a1004a0fac0c78033073a465a019c533092e2d7439d83b6801b0c7c000400b8002002c00180110012003401983830f1100ce001800901ce4542006c31f0012000c8af400b80760004001800b087e0a4c228812100d600cc022800c806700cc022804905ee1f8c37989830a72012a027c0b709ed012e06281468093000c82b4033808a497c1f5801d0006063c8b3849300662d72022d25f07d60074001822706721a3c0188173130e046c3ff9241040a15d442d817b048e16cc12c91b88077002c0008003087e1144090829300760114001905700324542022c003044e0bdc1ce9064807700ec001816122d100ee21f845100d6063c0b0925f07d6000c8b3849316ba000c8a8808d00671e7c92c87390e760452005c00b000200cc001831f20e20bdc0444033a4be007400183eb0066495c3ff915f0063089c1b7817306721a3c10280308067041400e80278006165c14f868d0bd602e427d86a103f9006617b838f0fc61bcc4c1813501b10036001916880170004001831f073a4622000c001001600347c182f7044e3eb2006c001001600340048fac801b002c000800d1f76009c7e08019003a3f2c09b8fcc801b000400580051f59002e019800b0002009c8e0917b001a009c00c801d067208f434780250dfe495c13787ff06de00c608e82468017002c018864d001a00040138019003a0fcc83c84910c9a0fcc780841d0122170c14a907e801700342998019003a1ed40138001006200342998019007646f4037833d0016262201dc01d093500c60188033801a00040138019003a00cc0b0849120b60fcc324917508360f5c02a85c2806741e417b822722d500c6000800d004e00c400c801d0f8100360b0802700020064006801d22c2193c01a892b02ed00368d5800522d500063888001001a00247da400d8e22000401d8fb4800b193c113833900121a3c00640018032007400080dd0e22009c8b9800900750006022871100320074002864d00121a1c8b483c3000247fc019816d230a27dc79e40458e22009c002800922e500ee00c801d0d1e089c19c82c102360b1413c80f6805308f40678226800b1c440138019003a00148b483c30c9e00d48b989d908ca2bf48c240058e220064013801d000a00a405991bb008a46c2014c68f044e0ce4006c0f90019001607a80190c9e009c1e48005078636d411383390f2a028a013c019004e00a401d8fcd00263eec326801d009e3f1c20d80490095013e3268689105901263e081948077009c014803b001245ea01dc019003a009c014803b0c9a00241f987a720b6212c299846b1e6900ee3448013003a45840328283007601640af822520e6431412783231e9a063c0ab818d13ba15d43ff916f1026117490c848d08c2027c024899c8053009c014823680970fcc7c140298052012c0138019003a0bf48bc905b07e619242a691748053009c025868d05fa4584014905a8097009c00c804b009e00748bd80650d221e9c03d8f64809f00742998093111a10747b1404b804e012c17e917a8097009c00c801d05fa1a3406f916122f21e9c858864f018206c4451807905ca1dd408488670dee149439c86c704ed00e617b818b032e012a019c8212301009e013801900661934004801d07e600e483187a71096029403b40398f4e1c444258555010500ce00980090519009e0138019003a00cc01c801d0e223e241f986491fa6106c0278eea80731c4448587131fa500ce17e801d007200cc8c390610a560fcc4468649083645fa019c2fd003a00cc1f986490e2215348c040338066418a01cc2fd05a614b400e8658804f009c17e814c804f006401382fd0e22418c064916880530e3c0d8402785fa037c00e800123fe1c448b490b90c9e030417288670a4a08fc2748b988033006401380291f6e00e48d0823500ba41a417b822722a9017606891928053009c2ad8029002a009c2e7405985061a2c57340298032009c01c80290c9a0fcc0b287110f6a4662014c05d0052016202ec33911a6059402cc7b50cb2465a01cc02700720bf48aa4039804e0bf415c40338f820162014c52b22b9009e00c8029002a009c0798ee3006601c47aa4033804e0fa407940278e22009c019403186a614cc36291be8053039c01c8019005200c41e0805d0522) (q (ReplayFast.packedGroup 5 0x5600a8223083e016c92b872f11b5009601080008033006489940238276038c89c401f80423fc200dc62b0c4a23da00cc021005643d2009c711227d003e247808e801b106c20e8f368017003c0004009808e0024000800b008643aa005c161014d00261ce80030012058487a40098002002404082cd21c500260b080cd078e43cc87b8491018a0cf405483ed21f5001687d813b21f90006000800b073a00060028001001a3e740018f99019a0c7c7cd8f97023203147cf801b07010016000800d0032441c002800922220f0c3258013223200d429a820113b21194361401980120004001801f0006006418f910e8033000c881820100060e0408c9112801300340008009220e033432683f308a24244056903b031e443429980cd0052043a004c001019a193400680190012033432683f300460c7c81e4023819a1934087860502320f5c8214019800200640118201019a1934087831f0f4e038c36d4023840212443d3884b01ae095c79040198002003489385330402223420e8f1c801b000419b84e5000a0004388910d001a006484f8039208e027489082010f4e212c2aa80ec8033000427280050e22006408f91208033443400688c9208e08040a7400da22e004c8908035221a1934045892b13b21194897400b81ce0012004c3f3207d001600080cd01d60004002814a80030004228800d00160064326800907e63dea00cc0010016003400c8121006e009401d8033005e009c7bd87e3004613c4003402f806200f4113802f05ee49040bd8f86804f1a0492f83eb004d00f67bd81d701f500967c080251f5500ee7be80251f4d00de2cb82fd00463dea018c0031f523dfc012c2f7044d0036000800d0032002c0198025078e00c40048fa71f6a3eac299849b01fa04ec7d74031a4be0fac018403380160252018c031027a3eaa018c68f06de089c19c8173058a081407b4027844e0ce40b9811b040a02fa012c00302c23ea200cc39d0001004600e80a0801700042288001003219341f9800b00060f1c004831f004a00440d49059004e149427a84f909f615d4018905f0896214c8ff80e703364152018c03d0276415482e801d10dd009e004864d07e61b1442288570232417c11580e720a9004618f80090022149429984f509f245cc2ba8491037648e2008c18f0022009c014c4910e2a0edc2ba82e50dde13da013c31f01ce00248a980991e65006600084510031008e1f9862b009e1f8a00cc0010242008c005800d004e006400e802922e2418424881d707da45fa00cc02702c2418400c915a804f009c00e802900621f8c29280568063070482c4029803a47bc017402782c2) (ReplayFast.packedGroup 4 0x2bf42cb8085003601fa00fc43f000a001c27d876f078e2bf4001865100fe1c1412e4009a4be0004065812f00de0354004808703fd0026017925f000201bc13d89670062014c2f74005804200241ce816100720014898839d000a05840554005801200e401d81610066001401590f6800b05841ce80c501520f1c01b801f0eb205ec0718004806f00cc155809902c20e7406280a90d7a0f1c79b81711de607140bd403382c2002401c90e301323c8a004c4510011008e01689f28013008401e8033000200241ce8161078e031405487a7005644c40118036807b00cc000803a806f0584078818480670f1c19e8053006e00cc01dc16100060062019c161073a031401b80a9006605840018185007e454c155916c806700dc1ce803b007a010c3d3879710961ee40228099006501168a28fff0b023c9201bc0310c9a1e041438127006d010e1ce816120aa1e9c1c080e3209e0464842403d873a010c01e903a80871e9c1c080e321da0464894403da1ca00c4353828705ca030c886403b873a05843cb91e30076440481c90fb032643ca01dc3f7018d00de01885da8023004402f4035804200ac06640339e5a064c7944031805a0002017c2e10d020cec450876f0eba0e240f888a105c20c3c072806c805309ec037402787ee0732009c013226d))) (q (ReplayFast.packedGroup 3 0xb9492082bf058a009a004c16100360034004839d02c2457400a8f2e801b0584004839d22ad00260b08011001244e4010805101990026008816122fe002400f80cd003a00340588597015e45b200fc161003e0c7c8b6401f82c20f1c0118faf001a0a8a00dc0210099004601080cd003a01d2004c021063e033400e8007003600248ea80bb1ecd002600480108037001c04c8f588023001c04c8f6c8013106c00e8040800f0e74010801100560024003816122610046003816121e5001e003816100060f1c87a80cd0276004403a90fa800f0024015801d000e0f74284807d0c16006c00f81848037001c284876f078e) (q (ReplayFast.packedGroup 2 0x58489d913d2262003c7914009806a000e01d80018006008405e800080070e74004800302c200640128009000605848b3916322a2001c8b281e7078e014c798801708420034899802d004643d41118991112201bc014845124be490406a810d0bdd00360b0800322c63cc421080170042115404d90f51122) (ReplayFast.packedGroup 1 0x1610002000c01080a680030004001802121f1000e00081c3001600ac000816100250006000831f0009000618f8001001206141ce8003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36350 : (runProg 6 (evenMask 217) (s36350,get4 s36350 0) p36350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h57 h68 h70 h73 h89 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s36350 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3496,Z7219,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z972,Z4996,Z972,Z972⟩,⟨Z1799,Z5503,Z1799,Z1799⟩,⟨(R u48 Z2466 48),Z6326,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R u70 Z291 70),Z3760,Z7379,(R u70 Z291 70)⟩,⟨Z1186,Z5082,Z1186,Z1186⟩,⟨(R u70 Z1960 70),Z5697,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u125 (R u113 Z2712 113) 125),Z6542,(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩⟩,⟨⟨(R Z509 u73 73),Z4384,(R (R Z7510 u21 21) u123 123),(R Z509 u73 73)⟩,⟨(R u32 Z1419 32),Z5212,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2159 u58 58),Z5837,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z2867,(R Z6772 u68 68),Z2867,Z2867⟩⟩,⟨⟨(R u70 Z702 70),Z4907,(R (R Z7676 u21 21) u123 123),(R u70 Z702 70)⟩,⟨(R u96 Z1601 96),Z5332,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2317,Z6136,Z2317,Z2317⟩,⟨Z3264,Z7060,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3566,Z7258,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1001,Z5018,Z1001,Z1001⟩,⟨Z1834,Z5548,Z1834,Z1834⟩,⟨(R u112 Z2485 112),Z6370,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3823,(R Z7411 u21 21),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1218 32),Z5127,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2009,Z5744,Z2009,Z2009⟩,⟨(R (R Z2757 u50 50) u53 53),Z6586,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z557,Z4745,(R Z7544 u123 123),Z557⟩,⟨(R u96 Z1458 96),Z5252,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u122 Z2182 122),Z5870,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u122 (R Z2993 u121 121) 122),(R (R Z6804 u68 68) u123 123),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z749,Z4930,(R Z7752 u123 123),Z749⟩,⟨(R u96 Z1643 96),Z5358,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2348,Z6182,Z2348,Z2348⟩,⟨Z3324,(R Z7093 u123 123),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z156,Z3642,Z7314,Z156⟩,⟨Z1077,Z5043,Z1077,Z1077⟩,⟨Z1873,Z5582,Z1873,Z1873⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6422,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z351,Z3866,(R Z7451 u123 123),Z351⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5154,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2035 48),Z5776,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2796,(R Z6646 u123 123),Z2796,Z2796⟩⟩,⟨⟨(R Z613 u68 68),Z4793,Z7589,(R Z613 u68 68)⟩,⟨(R u32 Z1520 32),Z5269,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2230,(R Z5974 u68 68),Z2230,Z2230⟩,⟨Z3052,(R Z6840 u68 68),Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4946,(R Z7801 u123 123),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5381,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2386 112),(R Z6228 u123 123),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3384,Z7145,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3672,(R Z7339 u21 21),(R u65 Z237 65)⟩,⟨(R u70 Z1131 70),Z5063,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1924,Z5666,Z1924,Z1924⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6466 u21 21),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z471,Z4060,(R Z7484 u123 123),Z471⟩,⟨Z1350,Z5186,Z1350,Z1350⟩,⟨(R u112 Z2074 112),Z5809,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2830,(R Z6740 u68 68),Z2830,Z2830⟩⟩,⟨⟨Z653,Z4863,(R Z7653 u21 21),Z653⟩,⟨(R u96 Z1558 96),Z5293,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2269 112),(R Z6016 u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u125 (R Z3156 u121 121) 125),(R Z6864 u68 68),(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨(R Z931 u81 81),Z4972,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1756,Z5417,Z1756,Z1756⟩,⟨(R u112 Z2429 112),Z6276,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3434,Z7183,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3503,(R Z7228 u21 21),(R u65 Z24 65)⟩,⟨Z982,Z5000,Z982,Z982⟩,⟨Z1809,Z5508,Z1809,Z1809⟩,⟨(R u112 Z2473 112),Z6334,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R u70 Z295 70),Z3764,Z7388,(R u70 Z295 70)⟩,⟨Z1195,Z5092,Z1195,Z1195⟩,⟨(R u70 Z1970 70),Z5707,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u113 Z2719 113),Z6552,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z519,Z4576,Z7526,Z519⟩,⟨(R u32 Z1430 32),Z5224,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u122 Z2165 122),Z5849,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨Z2882,(R Z6779 u68 68),Z2882,Z2882⟩⟩,⟨⟨(R u70 Z715 70),Z4913,Z7733,(R u70 Z715 70)⟩,⟨(R u96 Z1605 96),Z5340,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2328,Z6146,Z2328,Z2328⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7066 u123 123),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,Z7278,(R u65 Z71 65)⟩,⟨Z1017,Z5025,Z1017,Z1017⟩,⟨Z1845,Z5558,Z1845,Z1845⟩,⟨(R u113 Z2509 113),Z6380,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z334,Z3828,(R Z7421 u123 123),Z334⟩,⟨(R u96 Z1232 96),Z5137,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2016,Z5752,Z2016,Z2016⟩,⟨Z2770,Z6602,Z2770,Z2770⟩⟩,⟨⟨(R Z561 u73 73),Z4758,Z7552,(R Z561 u73 73)⟩,⟨(R u125 (R u89 Z1499 89) 125),Z5256,(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,⟨Z2202,Z5883,Z2202,Z2202⟩,⟨(R u122 (R Z2997 u121 121) 122),(R Z6812 u68 68),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z772,Z4934,(R Z7764 u123 123),Z772⟩,⟨(R u96 Z1647 96),Z5363,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2352 48),Z6194,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3328,(R Z7109 u21 21),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z160,Z3649,(R Z7320 u21 21),Z160⟩,⟨(R Z1091 u81 81),Z5050,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5586,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2605 113),Z6432,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z360,Z3875,Z7461,Z360⟩,⟨(R (R Z1330 u25 25) u58 58),Z5163,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R u48 Z2045 48),Z5785,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6660,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z618,Z4818,(R Z7610 u123 123),Z618⟩,⟨(R u32 Z1530 32),Z5274,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2239 u123 123),(R Z5990 u68 68),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u122 Z3092 122),(R (R Z6846 u68 68) u123 123),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4950,(R Z7813 u123 123),(R (R Z905 u17 17) u50 50)⟩,⟨Z1712,Z5391,Z1712,Z1712⟩,⟨Z2401,(R Z6246 u21 21),Z2401,Z2401⟩,⟨Z3394,Z7153,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3703,Z7355,(R u70 Z276 70)⟩,⟨(R u70 Z1140 70),Z5068,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1936,Z5671,Z1936,Z1936⟩,⟨Z2670,(R Z6472 u21 21),Z2670,Z2670⟩⟩,⟨⟨(R Z480 u9 9),Z4084,Z7493,(R Z480 u9 9)⟩,⟨Z1377,Z5193,Z1377,Z1377⟩,⟨(R u57 Z2086 57),Z5814,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2834,(R Z6744 u68 68),Z2834,Z2834⟩⟩,⟨⟨(R Z665 u73 73),Z4874,(R (R Z7658 u21 21) u123 123),(R Z665 u73 73)⟩,⟨(R u32 Z1573 32),Z5303,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2279 112),Z6104,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3181 u58 58) u61 61),(R Z6870 u68 68),(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨Z936,Z4976,Z936,Z936⟩,⟨Z1761,Z5464,Z1761,Z1761⟩,⟨(R u112 Z2433 112),(R Z6288 u123 123),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3446,Z7194,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3527,(R Z7232 u21 21),Z35⟩,⟨(R Z986 u81 81),Z5006,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1814,Z5531,Z1814,Z1814⟩,⟨(R u112 Z2477 112),Z6350,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u70 Z299 70),Z3800,Z7401,(R u70 Z299 70)⟩,⟨Z1199,Z5101,Z1199,Z1199⟩,⟨Z1990,Z5714,Z1990,Z1990⟩,⟨(R u113 Z2726 113),(R Z6564 u123 123),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4732,Z7532,(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5229,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2169,Z5859,Z2169,Z2169⟩,⟨(R u57 (R u49 Z2907 49) 57),(R Z6786 u68 68),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z736,Z4922,(R Z7739 u123 123),Z736⟩,⟨Z1624,Z5346,Z1624,Z1624⟩,⟨(R u125 Z2333 125),Z6156,(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7077,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,(R Z7295 u21 21),(R u65 Z128 65)⟩,⟨(R Z1036 u68 68),Z5030,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1852,Z5563,Z1852,Z1852⟩,⟨(R u113 Z2549 113),(R Z6394 u123 123),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z342,Z3854,(R Z7427 u21 21),Z342⟩,⟨(R u96 Z1241 96),Z5141,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2021,Z5760,Z2021,Z2021⟩,⟨Z2780,Z6614,Z2780,Z2780⟩⟩,⟨⟨Z568,Z4768,(R Z7568 u21 21),Z568⟩,⟨(R u89 Z1504 89),Z5261,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2208,Z5934,Z2208,Z2208⟩,⟨(R u57 Z3003 57),(R (R Z6820 u21 21) u68 68),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z777,Z4938,(R Z7774 u123 123),Z777⟩,⟨(R u96 Z1651 96),Z5368,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2362 48),Z6204,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3337,(R Z7113 u21 21),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3660,Z7327,(R Z165 u3 3)⟩,⟨Z1113,Z5055,Z1113,Z1113⟩,⟨Z1905,Z5611,Z1905,Z1905⟩,⟨(R Z2626 u123 123),(R Z6444 u123 123),(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨Z378,Z3879,(R Z7466 u123 123),Z378⟩,⟨(R u89 Z1336 89),Z5172,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u112 Z2058 112),Z5792,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2818,(R Z6684 u123 123),Z2818,Z2818⟩⟩,⟨⟨Z634,Z4828,(R Z7643 u21 21),Z634⟩,⟨(R u32 Z1534 32),Z5283,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2243 48),(R Z5998 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u125 Z3139 125),(R Z6851 u68 68),(R u125 Z3139 125),(R u125 Z3139 125)⟩⟩,⟨⟨Z920,Z4957,(R Z7825 u123 123),Z920⟩,⟨(R (R Z1736 u33 33) u50 50),Z5404,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z6258,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3417,Z7159,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3710,Z7362,(R u70 Z283 70)⟩,⟨Z1165,Z5072,Z1165,Z1165⟩,⟨Z1951,Z5681,Z1951,Z1951⟩,⟨Z2674,(R Z6480 u21 21),Z2674,Z2674⟩⟩,⟨⟨Z499,Z4128,(R Z7499 u123 123),Z499⟩,⟨(R u89 Z1388 89),Z5197,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2110,Z5824,Z2110,Z2110⟩,⟨Z2838,(R Z6751 u68 68),Z2838,Z2838⟩⟩,⟨⟨(R Z670 u73 73),Z4879,(R Z7663 u21 21),(R Z670 u73 73)⟩,⟨(R u32 Z1577 32),Z5307,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2286 112),Z6114,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3211,Z7039,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4981,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1770,Z5478,Z1770,Z1770⟩,⟨(R u112 Z2437 112),(R Z6302 u21 21),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3455,(R Z7203 u21 21),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3533,Z7249,(R u1 Z43 1)⟩,⟨Z991,Z5014,Z991,Z991⟩,⟨Z1819,Z5544,Z1819,Z1819⟩,⟨(R u112 Z2481 112),Z6362,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z310,Z3816,Z7405,Z310⟩,⟨(R u32 Z1209 32),Z5109,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2001,Z5724,Z2001,Z2001⟩,⟨Z2750,Z6576,Z2750,Z2750⟩⟩,⟨⟨Z546,Z4739,Z7539,Z546⟩,⟨(R u96 Z1451 96),Z5237,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u122 Z2176 122),Z5864,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u122 Z2989 122),(R Z6796 u68 68),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z740,Z4926,(R Z7746 u123 123),Z740⟩,⟨(R u32 Z1632 32),Z5353,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2339,Z6174,Z2339,Z2339⟩,⟨Z3320,Z7086,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z152,Z3633,(R Z7308 u21 21),Z152⟩,⟨(R Z1040 u68 68),Z5034,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R Z1868 u68 68),Z5573,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u122 (R u113 Z2553 113) 122),Z6410,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩⟩,⟨⟨Z347,Z3861,(R (R Z7432 u21 21) u123 123),Z347⟩,⟨(R u96 Z1247 96),Z5146,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2026,Z5768,Z2026,Z2026⟩,⟨Z2785,Z6630,Z2785,Z2785⟩⟩,⟨⟨Z588,Z4778,(R Z7572 u21 21),Z588⟩,⟨(R u125 (R u89 Z1510 89) 125),Z5265,(R u125 (R u89 Z1510 89) 125),(R u125 (R u89 Z1510 89) 125)⟩,⟨Z2219,(R Z5964 u68 68),Z2219,Z2219⟩,⟨(R u57 Z3011 57),(R (R Z6824 u21 21) u68 68),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4942,Z7787,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1655 96),Z5376,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2376 112),Z6212,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3352,(R Z7135 u123 123),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3666,(R Z7335 u21 21),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1125,Z5059,Z1125,Z1125⟩,⟨Z1919,Z5649,Z1919,Z1919⟩,⟨Z2647,(R Z6460 u21 21),Z2647,Z2647⟩⟩,⟨⟨Z389,Z3885,(R Z7472 u123 123),Z389⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5182,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R u112 Z2067 112),Z5803,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2823,(R Z6734 u68 68),Z2823,Z2823⟩⟩,⟨⟨Z646,Z4854,(R Z7647 u21 21),Z646⟩,⟨(R u96 Z1548 96),Z5288,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2255 48),(R Z6008 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u125 Z3151 125),(R Z6858 u68 68),(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨Z924,Z4968,Z924,Z924⟩,⟨Z1751,Z5413,Z1751,Z1751⟩,⟨(R u48 Z2409 48),Z6266,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3427,Z7174,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3733,Z7370,(R u70 Z287 70)⟩,⟨Z1175,Z5076,Z1175,Z1175⟩,⟨Z1956,Z5687,Z1956,Z1956⟩,⟨Z2678,Z6534,Z2678,Z2678⟩⟩,⟨⟨Z505,Z4192,(R Z7505 u21 21),Z505⟩,⟨Z1403,Z5202,Z1403,Z1403⟩,⟨(R (R Z2135 u73 73) u121 121),Z5833,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2843,(R Z6757 u68 68),Z2843,Z2843⟩⟩,⟨⟨(R Z692 u6 6),Z4902,(R Z7669 u21 21),(R Z692 u6 6)⟩,⟨(R u32 Z1581 32),Z5312,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2304,(R Z6124 u21 21),Z2304,Z2304⟩,⟨(R u125 Z3251 125),Z7048,(R u125 Z3251 125),(R u125 Z3251 125)⟩⟩,⟨⟨Z968,Z4992,Z968,Z968⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5488,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2461 48),Z6314,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3488,Z7209,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3498,Z7221,(R u65 Z19 65)⟩,⟨Z979,Z4997,Z979,Z979⟩,⟨Z1800,Z5505,Z1800,Z1800⟩,⟨(R u48 Z2467 48),Z6328,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u70 Z292 70),Z3761,(R Z7381 u123 123),(R u70 Z292 70)⟩,⟨Z1187,Z5083,Z1187,Z1187⟩,⟨(R u70 Z1963 70),Z5702,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R u113 Z2713 113),Z6544,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z510 u73 73),Z4512,Z7522,(R Z510 u73 73)⟩,⟨(R u32 Z1420 32),Z5213,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2161 u58 58),Z5841,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z2870,(R Z6773 u68 68),Z2870,Z2870⟩⟩,⟨⟨Z703,Z4909,(R Z7678 u21 21),Z703⟩,⟨(R u96 Z1602 96),Z5334,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2318 u61 61),Z6138,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7061,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3572,(R Z7263 u123 123),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1005,Z5019,Z1005,Z1005⟩,⟨Z1839,Z5551,Z1839,Z1839⟩,⟨(R u112 Z2487 112),Z6372,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z331,Z3825,Z7413,Z331⟩,⟨(R u32 Z1219 32),Z5128,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2010,Z5745,Z2010,Z2010⟩,⟨(R Z2758 u53 53),Z6588,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z558,Z4751,Z7547,Z558⟩,⟨Z1466,Z5253,Z1466,Z1466⟩,⟨Z2184,Z5871,Z2184,Z2184⟩,⟨(R u122 (R Z2994 u121 121) 122),(R (R Z6806 u21 21) u68 68),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z766,Z4931,Z7754,Z766⟩,⟨(R u96 Z1644 96),Z5359,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2349 48),Z6184,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3325,Z7099,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z157,Z3644,Z7315,Z157⟩,⟨Z1083,Z5044,Z1083,Z1083⟩,⟨(R (R Z1892 u33 33) u53 53),Z5583,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2558 113),Z6426,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z352,Z3868,Z7453,Z352⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5156,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2038 48),Z5777,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2797,(R Z6648 u123 123),Z2797,Z2797⟩⟩,⟨⟨Z614,Z4804,Z7590,Z614⟩,⟨(R u32 Z1521 32),Z5270,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2236 u123 123),(R Z5978 u68 68),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R Z3075 u58 58),(R Z6841 u68 68),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z883,Z4947,Z7803,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5386,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2387 112),Z6236,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3385,Z7146,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3675,(R (R Z7341 u21 21) u123 123),(R u65 Z238 65)⟩,⟨(R u70 Z1133 70),Z5065,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1927,Z5667,Z1927,Z1927⟩,⟨Z2659,(R Z6467 u21 21),Z2659,Z2659⟩⟩,⟨⟨Z472,Z4068,(R Z7489 u21 21),Z472⟩,⟨(R u122 Z1353 122),Z5189,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u112 Z2076 112),Z5811,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2831,(R Z6741 u68 68),Z2831,Z2831⟩⟩,⟨⟨Z654,Z4865,(R Z7654 u21 21),Z654⟩,⟨(R u96 Z1559 96),Z5299,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2273 112),(R (R Z6022 u68 68) u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u125 (R Z3157 u121 121) 125),(R Z6865 u68 68),(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨(R Z932 u81 81),Z4973,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1757,Z5453,Z1757,Z1757⟩,⟨(R u112 Z2430 112),Z6278,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3437,Z7188,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,(R Z7229 u21 21),(R u65 Z27 65)⟩,⟨(R Z983 u81 81),Z5001,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1811,Z5511,Z1811,Z1811⟩,⟨(R u112 Z2474 112),Z6336,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u70 Z296 70),Z3793,(R Z7390 u123 123),(R u70 Z296 70)⟩,⟨Z1196,Z5093,Z1196,Z1196⟩,⟨Z1971,Z5710,Z1971,Z1971⟩,⟨(R u113 Z2720 113),Z6554,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z522,Z4612,Z7527,Z522⟩,⟨(R u32 Z1431 32),Z5225,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2166,Z5852,Z2166,Z2166⟩,⟨Z2890,(R (R Z6781 u21 21) u68 68),Z2890,Z2890⟩⟩,⟨⟨Z720,Z4915,Z7734,Z720⟩,⟨(R u96 Z1606 96),Z5342,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u125 Z2329 125),Z6148,(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7070 u21 21),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,(R Z7281 u123 123),(R u65 Z125 65)⟩,⟨Z1019,Z5027,Z1019,Z1019⟩,⟨Z1846,Z5560,Z1846,Z1846⟩,⟨(R u113 Z2511 113),Z6382,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z335,Z3829,(R Z7424 u21 21),Z335⟩,⟨(R u96 Z1235 96),Z5138,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2018,Z5757,Z2018,Z2018⟩,⟨Z2776,Z6604,Z2776,Z2776⟩⟩,⟨⟨(R Z562 u73 73),Z4759,Z7553,(R Z562 u73 73)⟩,⟨(R u125 Z1501 125),Z5257,(R u125 Z1501 125),(R u125 Z1501 125)⟩,⟨Z2203,Z5887,Z2203,Z2203⟩,⟨(R u122 Z2998 122),(R Z6813 u68 68),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z773,Z4935,Z7769,Z773⟩,⟨(R u96 Z1648 96),Z5364,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2359 48),Z6196,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3331,(R Z7110 u21 21),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z161,Z3651,Z7322,Z161⟩,⟨(R Z1093 u81 81),Z5051,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5597,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2613 113),Z6434,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z372,Z3876,Z7462,Z372⟩,⟨(R (R Z1332 u25 25) u58 58),Z5164,(R (R Z1332 u25 25) u58 58),(R (R Z1332 u25 25) u58 58)⟩,⟨(R u48 Z2047 48),Z5786,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6666 u123 123),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z621,Z4820,Z7613,Z621⟩,⟨(R u32 Z1531 32),Z5275,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2240 u123 123),(R Z5992 u68 68),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R Z3103 u123 123),(R Z6848 u68 68),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4951,Z7818,(R (R Z906 u17 17) u50 50)⟩,⟨Z1723,Z5393,Z1723,Z1723⟩,⟨(R u48 Z2402 48),(R Z6248 u21 21),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3395,Z7154,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3706,Z7357,(R u70 Z277 70)⟩,⟨(R u70 Z1141 70),Z5069,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1941,Z5676,Z1941,Z1941⟩,⟨Z2671,(R Z6474 u21 21),Z2671,Z2671⟩⟩,⟨⟨(R Z483 u9 9),Z4092,Z7494,(R Z483 u9 9)⟩,⟨Z1379,Z5194,Z1379,Z1379⟩,⟨(R u57 Z2089 57),Z5815,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2835,(R (R Z6746 u68 68) u123 123),Z2835,Z2835⟩⟩,⟨⟨(R Z666 u73 73),Z4875,(R Z7660 u21 21),(R Z666 u73 73)⟩,⟨(R u32 Z1574 32),Z5304,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2280 112),Z6106,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3182 u61 61),(R (R Z6872 u68 68) u123 123),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z941,Z4977,Z941,Z941⟩,⟨Z1762,Z5472,Z1762,Z1762⟩,⟨(R u112 Z2434 112),Z6294,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3451,Z7195,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3528,(R Z7233 u21 21),(R u1 Z37 1)⟩,⟨(R Z988 u81 81),Z5007,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1815,Z5537,Z1815,Z1815⟩,⟨(R u112 Z2478 112),Z6352,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z300,Z3810,Z7402,Z300⟩,⟨Z1200,Z5104,Z1200,Z1200⟩,⟨Z1993,Z5720,Z1993,Z1993⟩,⟨Z2734,Z6570,Z2734,Z2734⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4733,Z7534,(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5230,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u122 Z2170 122),Z5860,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 Z2984 122),(R (R Z6791 u68 68) u123 123),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z737,Z4923,Z7741,Z737⟩,⟨(R u32 Z1627 32),Z5347,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u125 Z2335 125),(R Z6162 u123 123),(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3317,(R Z7080 u123 123),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,Z7297,(R u65 Z129 65)⟩,⟨Z1037,Z5031,Z1037,Z1037⟩,⟨Z1865,Z5564,Z1865,Z1865⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z6396 u123 123),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨Z343,Z3858,(R Z7428 u21 21),Z343⟩,⟨(R u96 Z1242 96),Z5143,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2022,Z5764,Z2022,Z2022⟩,⟨Z2781,Z6616,Z2781,Z2781⟩⟩,⟨⟨Z569,Z4773,(R Z7569 u21 21),Z569⟩,⟨(R u125 (R u89 Z1505 89) 125),Z5262,(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨Z2209,(R Z5958 u68 68),Z2209,Z2209⟩,⟨Z3005,(R (R Z6821 u21 21) u68 68),Z3005,Z3005⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4939,Z7776,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1652 96),Z5373,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2363 48),Z6206,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3339,(R Z7114 u21 21),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3661,(R Z7330 u123 123),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R Z1116 u6 6) u21 21),Z5056,(R (R Z1116 u6 6) u21 21),(R (R Z1116 u6 6) u21 21)⟩,⟨Z1911,Z5612,Z1911,Z1911⟩,⟨Z2628,(R Z6454 u21 21),Z2628,Z2628⟩⟩,⟨⟨(R Z379 u6 6),Z3880,Z7468,(R Z379 u6 6)⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5173,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨(R u112 Z2061 112),Z5794,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2819,(R Z6694 u123 123),Z2819,Z2819⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4843,(R Z7644 u21 21),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),Z5284,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2248 48),(R Z6000 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u125 Z3140 125),(R Z6852 u68 68),(R u125 Z3140 125),(R u125 Z3140 125)⟩⟩,⟨⟨Z921,Z4965,(R Z7828 u123 123),Z921⟩,⟨(R (R Z1737 u33 33) u50 50),Z5405,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2406 48),Z6260,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3418,(R Z7161 u123 123),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u70 Z284 70),Z3713,Z7363,(R u70 Z284 70)⟩,⟨Z1167,Z5073,Z1167,Z1167⟩,⟨Z1953,Z5683,Z1953,Z1953⟩,⟨Z2675,(R (R Z6485 u21 21) u123 123),Z2675,Z2675⟩⟩,⟨⟨Z500,Z4148,(R Z7502 u21 21),Z500⟩,⟨(R u89 Z1389 89),Z5198,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R Z2130 u121 121),Z5825,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2839,(R (R Z6752 u21 21) u68 68),Z2839,Z2839⟩⟩,⟨⟨Z671,Z4889,(R (R Z7665 u21 21) u123 123),Z671⟩,⟨(R u32 Z1578 32),Z5309,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2287 112),Z6118,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3234 u61 61),(R Z7041 u21 21),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4983,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5480,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2457 48),(R Z6304 u21 21),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3456,Z7205,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3536,Z7250,(R u1 Z44 1)⟩,⟨Z992,Z5015,Z992,Z992⟩,⟨Z1821,Z5545,Z1821,Z1821⟩,⟨(R u112 Z2482 112),Z6363,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z320,Z3817,Z7406,Z320⟩,⟨(R u32 Z1210 32),Z5110,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2002,Z5733,Z2002,Z2002⟩,⟨Z2754,Z6578,Z2754,Z2754⟩⟩,⟨⟨Z547,Z4740,Z7540,Z547⟩,⟨(R u96 Z1452 96),Z5242,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2177,Z5865,Z2177,Z2177⟩,⟨(R u122 Z2990 122),(R Z6798 u68 68),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z741,Z4927,Z7748,Z741⟩,⟨(R u32 Z1633 32),Z5355,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u125 Z2340 125),Z6176,(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨Z3321,Z7087,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z153,Z3635,Z7310,Z153⟩,⟨(R Z1041 u68 68),Z5035,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z1869 u68 68),Z5574,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2554 113),Z6412,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z348,Z3862,Z7445,Z348⟩,⟨(R u89 Z1281 89),Z5147,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2027,Z5771,Z2027,Z2027⟩,⟨Z2786,Z6632,Z2786,Z2786⟩⟩,⟨⟨Z590,Z4779,(R Z7573 u21 21),Z590⟩,⟨(R u125 (R u89 Z1511 89) 125),Z5266,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨Z2224,(R Z5966 u68 68),Z2224,Z2224⟩,⟨(R u57 Z3012 57),(R (R Z6825 u21 21) u68 68),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4943,(R Z7792 u123 123),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1656 96),Z5377,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2377 112),Z6216,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3355,Z7138,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3668,(R Z7336 u21 21),(R u65 Z231 65)⟩,⟨(R u70 Z1127 70),Z5060,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1920,Z5652,Z1920,Z1920⟩,⟨Z2648,(R Z6462 u21 21),Z2648,Z2648⟩⟩,⟨⟨(R Z404 u68 68),Z3886,Z7474,(R Z404 u68 68)⟩,⟨(R u89 Z1341 89),Z5183,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u112 Z2070 112),Z5804,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2827,(R (R Z6736 u21 21) u68 68),Z2827,Z2827⟩⟩,⟨⟨Z647,Z4860,(R Z7648 u21 21),Z647⟩,⟨(R u96 Z1549 96),Z5289,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2259 48),(R Z6010 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u125 (R Z3152 u121 121) 125),(R Z6859 u68 68),(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨Z926,Z4969,Z926,Z926⟩,⟨Z1752,Z5414,Z1752,Z1752⟩,⟨(R u48 Z2410 48),Z6270,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3428,(R Z7176 u21 21),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3756,(R Z7375 u123 123),(R u70 Z288 70)⟩,⟨Z1180,Z5077,Z1180,Z1180⟩,⟨(R u70 Z1957 70),Z5692,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2679,Z6536,Z2679,Z2679⟩⟩,⟨⟨(R Z506 u73 73),Z4212,(R Z7506 u21 21),(R Z506 u73 73)⟩,⟨(R Z1411 u123 123),Z5203,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2136,Z5834,Z2136,Z2136⟩,⟨Z2864,(R Z6758 u68 68),Z2864,Z2864⟩⟩,⟨⟨(R Z693 u6 6),Z4903,(R (R Z7671 u21 21) u123 123),(R Z693 u6 6)⟩,⟨(R u32 Z1582 32),Z5323,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2306,Z6130,Z2306,Z2306⟩,⟨(R u125 Z3252 125),(R Z7056 u21 21),(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨Z969,Z4993,Z969,Z969⟩,⟨Z1796,Z5497,Z1796,Z1796⟩,⟨(R u48 Z2462 48),Z6318,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3489,(R Z7213 u123 123),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3500,Z7222,(R u65 Z20 65)⟩,⟨Z980,Z4998,Z980,Z980⟩,⟨Z1801,Z5506,Z1801,Z1801⟩,⟨(R u48 Z2471 48),Z6330,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u70 Z293 70),Z3762,Z7383,(R u70 Z293 70)⟩,⟨Z1192,Z5085,Z1192,Z1192⟩,⟨(R u70 Z1966 70),Z5704,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R u113 Z2714 113),Z6546,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z512,Z4536,Z7523,Z512⟩,⟨(R u32 Z1425 32),Z5217,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2162 u58 58),Z5842,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z2878,(R Z6774 u68 68),Z2878,Z2878⟩⟩,⟨⟨(R u70 Z706 70),Z4910,(R (R Z7680 u21 21) u123 123),(R u70 Z706 70)⟩,⟨(R u96 Z1603 96),Z5336,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2326,Z6140,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7062,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R Z7270 u123 123),(R u65 Z69 65)⟩,⟨Z1014,Z5020,Z1014,Z1014⟩,⟨Z1843,Z5555,Z1843,Z1843⟩,⟨(R u113 Z2506 113),Z6374,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z332,Z3826,Z7415,Z332⟩,⟨(R u32 Z1221 32),Z5132,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2014,Z5746,Z2014,Z2014⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6594 u123 123),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z559 u73 73),Z4752,Z7548,(R Z559 u73 73)⟩,⟨(R (R Z1489 u25 25) u61 61),Z5254,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨Z2189,Z5872,Z2189,Z2189⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z6808 u68 68),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z767,Z4932,(R Z7757 u123 123),Z767⟩,⟨(R u96 Z1645 96),Z5360,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2350 48),(R Z6186 u21 21),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3326,Z7100,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z158,Z3645,Z7316,Z158⟩,⟨(R Z1089 u81 81),Z5045,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5584,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2602 113),Z6428,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z353,Z3873,Z7454,Z353⟩,⟨Z1307,Z5160,Z1307,Z1307⟩,⟨(R u48 Z2039 48),Z5778,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2807,Z6656,Z2807,Z2807⟩⟩,⟨⟨(R Z616 u68 68),Z4812,Z7591,(R Z616 u68 68)⟩,⟨(R u32 Z1522 32),Z5271,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2237,(R (R Z5982 u21 21) u68 68),Z2237,Z2237⟩,⟨Z3077,(R Z6842 u68 68),Z3077,Z3077⟩⟩,⟨⟨Z894,Z4948,Z7804,Z894⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5388,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2389 112),Z6238,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3392,(R Z7150 u123 123),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3677,Z7353,(R u65 Z239 65)⟩,⟨(R u70 Z1137 70),Z5066,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1930,Z5668,Z1930,Z1930⟩,⟨Z2660,(R Z6468 u21 21),Z2660,Z2660⟩⟩,⟨⟨Z475,Z4072,Z7491,Z475⟩,⟨Z1360,Z5191,Z1360,Z1360⟩,⟨Z2083,Z5812,Z2083,Z2083⟩,⟨Z2832,(R Z6742 u68 68),Z2832,Z2832⟩⟩,⟨⟨Z658,Z4866,(R Z7655 u21 21),Z658⟩,⟨(R u96 Z1561 96),Z5301,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2274 112),(R (R Z6024 u68 68) u123 123),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3158,(R (R Z6867 u68 68) u123 123),Z3158,Z3158⟩⟩,⟨⟨(R Z933 u81 81),Z4974,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1759,Z5455,Z1759,Z1759⟩,⟨(R u112 Z2431 112),Z6280,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3439,(R Z7190 u21 21),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3506,(R Z7230 u21 21),(R u65 Z30 65)⟩,⟨(R Z984 u81 81),Z5002,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1812,Z5526,Z1812,Z1812⟩,⟨(R u112 Z2475 112),(R Z6342 u123 123),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u70 Z297 70),Z3794,Z7398,(R u70 Z297 70)⟩,⟨Z1197,Z5096,Z1197,Z1197⟩,⟨Z1977,Z5711,Z1977,Z1977⟩,⟨(R u125 (R u113 Z2724 113) 125),Z6556,(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩⟩,⟨⟨Z531,Z4620,(R Z7529 u123 123),Z531⟩,⟨(R u32 Z1432 32),Z5226,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2167,Z5857,Z2167,Z2167⟩,⟨Z2891,(R Z6783 u68 68),Z2891,Z2891⟩⟩,⟨⟨Z724,Z4916,Z7735,Z724⟩,⟨(R u96 Z1607 96),Z5344,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u125 Z2331 125),Z6152,(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7074,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R Z7285 u123 123),(R u65 Z126 65)⟩,⟨Z1022,Z5028,Z1022,Z1022⟩,⟨Z1847,Z5561,Z1847,Z1847⟩,⟨(R u113 Z2513 113),Z6384,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z336,Z3830,(R Z7425 u21 21),Z336⟩,⟨(R u96 Z1236 96),Z5139,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2019,Z5758,Z2019,Z2019⟩,⟨Z2777,Z6606,Z2777,Z2777⟩⟩,⟨⟨(R Z564 u73 73),Z4761,(R Z7555 u123 123),(R Z564 u73 73)⟩,⟨(R u125 Z1502 125),Z5258,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨Z2204,Z5922,Z2204,Z2204⟩,⟨(R u57 Z3000 57),(R (R Z6816 u68 68) u123 123),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z774,Z4936,Z7770,Z774⟩,⟨(R u96 Z1649 96),Z5366,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2360 48),Z6198,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3333,(R Z7111 u21 21),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3656,Z7324,(R Z163 u3 3)⟩,⟨(R Z1094 u81 81),Z5053,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1899,Z5603,Z1899,Z1899⟩,⟨(R u113 Z2614 113),Z6436,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z374 u6 6),Z3877,Z7463,(R Z374 u6 6)⟩,⟨(R Z1333 u58 58),Z5166,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u48 Z2048 48),Z5787,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6668 u123 123),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z622,Z4821,Z7618,Z622⟩,⟨(R u32 Z1532 32),Z5280,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2241 u123 123),(R Z5994 u68 68),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u125 Z3133 125),(R Z6849 u68 68),(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4952,Z7819,(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1734 u33 33),Z5394,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2403 48),Z6254,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3397,(R Z7156 u123 123),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3707,Z7358,(R u70 Z281 70)⟩,⟨Z1143,Z5070,Z1143,Z1143⟩,⟨(R Z1946 u6 6),Z5678,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨Z2672,(R Z6476 u21 21),Z2672,Z2672⟩⟩,⟨⟨Z497,Z4100,Z7495,Z497⟩,⟨Z1380,Z5195,Z1380,Z1380⟩,⟨(R u57 Z2095 57),Z5816,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2836,(R Z6748 u68 68),Z2836,Z2836⟩⟩,⟨⟨(R Z667 u73 73),Z4877,(R Z7661 u21 21),(R Z667 u73 73)⟩,⟨(R u32 Z1575 32),Z5305,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2281 112),Z6108,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3184 u58 58),(R Z6874 u68 68),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4978,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1763,Z5473,Z1763,Z1763⟩,⟨(R u112 Z2435 112),Z6296,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3452,(R Z7200 u123 123),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3530,(R Z7234 u21 21),(R u1 Z38 1)⟩,⟨Z989,Z5012,Z989,Z989⟩,⟨Z1817,Z5542,Z1817,Z1817⟩,⟨(R u112 Z2479 112),(R Z6354 u21 21),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z308,Z3811,Z7403,Z308⟩,⟨Z1201,Z5105,Z1201,Z1201⟩,⟨Z1994,Z5721,Z1994,Z1994⟩,⟨Z2748,Z6572,Z2748,Z2748⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4734,Z7535,(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z5231,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2171,Z5861,Z2171,Z2171⟩,⟨(R u122 Z2985 122),(R Z6793 u68 68),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z738,Z4924,Z7742,Z738⟩,⟨(R u32 Z1628 32),Z5349,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u125 Z2337 125),(R Z6164 u123 123),(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨Z3318,(R Z7083 u21 21),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,Z7299,(R u65 Z130 65)⟩,⟨(R Z1038 u68 68),Z5032,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z1866 u68 68),Z5565,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u113 Z2551 113),(R Z6402 u21 21),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z344,Z3859,(R Z7429 u21 21),Z344⟩,⟨(R u96 Z1244 96),Z5144,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2024,Z5765,Z2024,Z2024⟩,⟨Z2782,(R Z6622 u123 123),Z2782,Z2782⟩⟩,⟨⟨Z573,Z4774,(R Z7570 u21 21),Z573⟩,⟨(R u125 Z1508 125),Z5263,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨Z2210,(R Z5960 u68 68),Z2210,Z2210⟩,⟨Z3006,(R (R Z6822 u21 21) u68 68),Z3006,Z3006⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4940,Z7782,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1653 96),Z5374,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2364 48),Z6208,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3341,(R (R Z7116 u21 21) u123 123),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3663,(R Z7333 u21 21),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1121 u6 6),Z5057,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1912,Z5621,Z1912,Z1912⟩,⟨Z2645,(R Z6456 u21 21),Z2645,Z2645⟩⟩,⟨⟨(R u70 Z382 70),Z3881,Z7469,(R u70 Z382 70)⟩,⟨(R u89 Z1338 89),Z5178,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2064 112),Z5795,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2821,(R Z6696 u123 123),Z2821,Z2821⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4846,(R Z7645 u21 21),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1546 96),Z5286,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2249 48),(R Z6002 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u125 Z3141 125),(R Z6856 u68 68),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z922,Z4966,Z7833,Z922⟩,⟨Z1749,Z5406,Z1749,Z1749⟩,⟨(R u48 Z2407 48),Z6262,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3424,(R Z7165 u123 123),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u70 Z285 70),Z3715,Z7364,(R u70 Z285 70)⟩,⟨(R Z1170 u21 21),Z5074,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u70 Z1954 70),Z5684,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2676,(R (R Z6486 u21 21) u123 123),Z2676,Z2676⟩⟩,⟨⟨Z501,Z4152,(R Z7503 u21 21),Z501⟩,⟨(R u89 Z1397 89),Z5199,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z5827,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2840,(R Z6754 u68 68),Z2840,Z2840⟩⟩,⟨⟨Z677,Z4900,(R Z7667 u21 21),Z677⟩,⟨(R u32 Z1579 32),Z5310,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2295,Z6120,Z2295,Z2295⟩,⟨(R Z3235 u61 61),Z7043,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4985,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5484,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2458 48),Z6310,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3458,Z7207,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3542,Z7253,(R u1 Z45 1)⟩,⟨Z993,Z5016,Z993,Z993⟩,⟨Z1822,Z5546,Z1822,Z1822⟩,⟨(R u112 Z2483 112),Z6364,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3820,Z7407,(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1215 32),Z5116,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2004,Z5742,Z2004,Z2004⟩,⟨(R (R Z2755 u50 50) u53 53),Z6580,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z548,Z4741,Z7541,Z548⟩,⟨(R u96 Z1456 96),Z5248,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u122 Z2179 122),Z5868,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 Z2991 122),(R Z6799 u68 68),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z742,Z4928,Z7749,Z742⟩,⟨(R u32 Z1635 32),Z5356,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u125 Z2341 125),Z6178,(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3322,Z7088,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z154,Z3639,Z7312,Z154⟩,⟨Z1070,Z5036,Z1070,Z1070⟩,⟨(R Z1870 u68 68),Z5576,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2555 113),Z6414,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z349,Z3863,Z7446,Z349⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5151,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2028,Z5774,Z2028,Z2028⟩,⟨Z2787,Z6636,Z2787,Z2787⟩⟩,⟨⟨Z591,Z4788,(R Z7574 u21 21),Z591⟩,⟨(R u125 Z1512 125),Z5267,(R u125 Z1512 125),(R u125 Z1512 125)⟩,⟨Z2226,(R Z5968 u68 68),Z2226,Z2226⟩,⟨(R u57 Z3015 57),(R (R (R Z6827 u21 21) u68 68) u123 123),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4944,Z7797,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1657 96),Z5379,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2378 112),Z6218,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3357,Z7139,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3670,(R Z7337 u21 21),(R u65 Z232 65)⟩,⟨Z1128,Z5061,Z1128,Z1128⟩,⟨Z1922,Z5658,Z1922,Z1922⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6464 u21 21),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z459,Z4012,(R Z7477 u123 123),Z459⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5184,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R u112 Z2071 112),Z5805,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2828,(R Z6738 u68 68),Z2828,Z2828⟩⟩,⟨⟨Z648,Z4861,(R (R Z7650 u21 21) u123 123),Z648⟩,⟨(R u96 Z1556 96),Z5291,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2260 48),(R Z6012 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u125 (R Z3153 u121 121) 125),(R (R Z6861 u68 68) u123 123),(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨Z927,Z4970,Z927,Z927⟩,⟨Z1753,Z5415,Z1753,Z1753⟩,⟨(R u48 Z2411 48),Z6272,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3430,Z7178,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3758,Z7377,(R u70 Z289 70)⟩,⟨Z1181,Z5078,Z1181,Z1181⟩,⟨Z1958,Z5694,Z1958,Z1958⟩,⟨Z2680,Z6538,Z2680,Z2680⟩⟩,⟨⟨(R Z507 u73 73),Z4216,(R Z7507 u21 21),(R Z507 u73 73)⟩,⟨Z1413,Z5205,Z1413,Z1413⟩,⟨Z2145,Z5835,Z2145,Z2145⟩,⟨Z2865,(R (R Z6762 u68 68) u123 123),Z2865,Z2865⟩⟩,⟨⟨(R Z695 u6 6),Z4904,(R Z7673 u21 21),(R Z695 u6 6)⟩,⟨(R u96 Z1599 96),Z5327,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2310,Z6132,Z2310,Z2310⟩,⟨(R u125 Z3253 125),Z7058,(R u125 Z3253 125),(R u125 Z3253 125)⟩⟩,⟨⟨Z970,Z4994,Z970,Z970⟩,⟨Z1797,Z5499,Z1797,Z1797⟩,⟨(R u48 Z2463 48),Z6322,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3491,(R Z7215 u21 21),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R Z7225 u123 123),(R u65 Z23 65)⟩,⟨Z981,Z4999,Z981,Z981⟩,⟨Z1808,Z5507,Z1808,Z1808⟩,⟨(R u112 Z2472 112),Z6332,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u70 Z294 70),Z3763,(R Z7386 u123 123),(R u70 Z294 70)⟩,⟨Z1193,Z5087,Z1193,Z1193⟩,⟨(R u70 Z1969 70),Z5706,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u125 (R u113 Z2718 113) 125),Z6548,(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩⟩,⟨⟨Z518,Z4560,Z7524,Z518⟩,⟨(R u32 Z1426 32),Z5223,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2164,Z5848,Z2164,Z2164⟩,⟨Z2879,(R (R Z6777 u68 68) u123 123),Z2879,Z2879⟩⟩,⟨⟨(R u70 Z714 70),Z4911,(R (R Z7683 u21 21) u123 123),(R u70 Z714 70)⟩,⟨(R u96 Z1604 96),Z5337,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u125 Z2327 125),Z6142,(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7063,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,Z7273,(R u65 Z70 65)⟩,⟨Z1016,Z5021,Z1016,Z1016⟩,⟨Z1844,Z5557,Z1844,Z1844⟩,⟨(R u113 Z2507 113),Z6378,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z333,Z3827,Z7416,Z333⟩,⟨(R u96 Z1229 96),Z5133,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2015,Z5749,Z2015,Z2015⟩,⟨Z2764,(R Z6596 u123 123),Z2764,Z2764⟩⟩,⟨⟨(R Z560 u73 73),Z4757,(R Z7550 u123 123),(R Z560 u73 73)⟩,⟨(R u89 Z1497 89),Z5255,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2193,(R Z5874 u68 68),Z2193,Z2193⟩,⟨(R u122 (R Z2996 u121 121) 122),(R Z6811 u68 68),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z771,Z4933,(R Z7761 u123 123),Z771⟩,⟨(R u96 Z1646 96),Z5362,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2351 48),(R Z6188 u21 21),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3327,(R Z7108 u21 21),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z159,Z3647,(R Z7318 u123 123),Z159⟩,⟨(R Z1090 u81 81),Z5046,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5585,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2604 113),Z6430,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z359,Z3874,(R Z7459 u123 123),Z359⟩,⟨(R Z1328 u25 25),Z5161,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u48 Z2044 48),Z5784,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6658,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R Z617 u68 68),Z4816,(R Z7595 u123 123),(R Z617 u68 68)⟩,⟨(R u32 Z1523 32),Z5272,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2238 u123 123),(R (R Z5984 u21 21) u68 68),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R Z3078 u58 58),(R Z6844 u68 68),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R Z904 u17 17),Z4949,(R Z7806 u123 123),(R Z904 u17 17)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5389,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2390 112),Z6242,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3393,Z7152,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3680,Z7354,(R u70 Z275 70)⟩,⟨(R u70 Z1138 70),Z5067,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1932,Z5669,Z1932,Z1932⟩,⟨Z2664,(R Z6470 u21 21),Z2664,Z2664⟩⟩,⟨⟨Z478,Z4076,Z7492,Z478⟩,⟨Z1368,Z5192,Z1368,Z1368⟩,⟨Z2084,Z5813,Z2084,Z2084⟩,⟨Z2833,(R Z6743 u68 68),Z2833,Z2833⟩⟩,⟨⟨Z660,Z4872,(R Z7656 u21 21),Z660⟩,⟨Z1572,Z5302,Z1572,Z1572⟩,⟨(R u112 Z2275 112),Z6102,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3179 u58 58) u61 61),(R Z6869 u68 68),(R (R Z3179 u58 58) u61 61),(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨(R Z934 u81 81),Z4975,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1760,Z5459,Z1760,Z1760⟩,⟨(R u112 Z2432 112),(R Z6286 u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3443,Z7192,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3510,(R Z7231 u21 21),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R Z985 u81 81),Z5004,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1813,Z5529,Z1813,Z1813⟩,⟨(R u112 Z2476 112),(R Z6344 u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u70 Z298 70),Z3799,(R Z7399 u21 21),(R u70 Z298 70)⟩,⟨Z1198,Z5097,Z1198,Z1198⟩,⟨Z1989,Z5712,Z1989,Z1989⟩,⟨(R u125 (R u113 Z2725 113) 125),(R Z6562 u123 123),(R u125 (R u113 Z2725 113) 125),(R u125 (R u113 Z2725 113) 125)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4720,Z7531,(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5227,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u122 Z2168 122),Z5858,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z2892,(R Z6785 u68 68),Z2892,Z2892⟩⟩,⟨⟨Z735,Z4921,Z7737,Z735⟩,⟨(R u96 Z1608 96),Z5345,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2332,Z6154,Z2332,Z2332⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7075,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,Z7293,(R u65 Z127 65)⟩,⟨Z1024,Z5029,Z1024,Z1024⟩,⟨Z1850,Z5562,Z1850,Z1850⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6386,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z341,Z3831,(R Z7426 u21 21),Z341⟩,⟨(R u96 Z1238 96),Z5140,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2020,Z5759,Z2020,Z2020⟩,⟨Z2779,Z6608,Z2779,Z2779⟩⟩,⟨⟨Z567,Z4763,(R Z7559 u123 123),Z567⟩,⟨(R u89 Z1503 89),Z5260,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2205,Z5930,Z2205,Z2205⟩,⟨(R u57 Z3002 57),(R (R Z6819 u21 21) u68 68),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z775,Z4937,Z7772,Z775⟩,⟨(R u96 Z1650 96),Z5367,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2361 48),Z6202,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3335,(R Z7112 u21 21),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3658,Z7326,(R Z164 u3 3)⟩,⟨Z1095,Z5054,Z1095,Z1095⟩,⟨Z1900,Z5610,Z1900,Z1900⟩,⟨(R u113 Z2617 113),(R Z6442 u123 123),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z377 u6 6),Z3878,Z7464,(R Z377 u6 6)⟩,⟨(R u89 Z1335 89),Z5167,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2050 48),Z5788,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2817,Z6676,Z2817,Z2817⟩⟩,⟨⟨Z628,Z4822,(R Z7625 u123 123),Z628⟩,⟨(R u32 Z1533 32),Z5281,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2242,(R Z5996 u68 68),Z2242,Z2242⟩,⟨(R u125 Z3134 125),(R Z6850 u68 68),(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4956,(R Z7821 u123 123),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5397,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2404 48),Z6256,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3399,Z7158,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3708,(R Z7360 u123 123),(R u70 Z282 70)⟩,⟨Z1148,Z5071,Z1148,Z1148⟩,⟨(R Z1950 u6 6),Z5679,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2673,(R Z6478 u21 21),Z2673,Z2673⟩⟩,⟨⟨Z498,Z4124,Z7496,Z498⟩,⟨(R Z1381 u25 25),Z5196,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5817,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2837,(R Z6750 u68 68),Z2837,Z2837⟩⟩,⟨⟨(R Z669 u73 73),Z4878,(R Z7662 u21 21),(R Z669 u73 73)⟩,⟨(R u32 Z1576 32),Z5306,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2285 112),Z6110,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u125 (R u122 Z3189 122) 125),(R (R Z6876 u68 68) u123 123),(R u125 (R u122 Z3189 122) 125),(R u125 (R u122 Z3189 122) 125)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4979,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1765,Z5476,Z1765,Z1765⟩,⟨(R u112 Z2436 112),Z6298,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3454,Z7202,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3531,(R (R Z7236 u21 21) u123 123),(R u1 Z39 1)⟩,⟨Z990,Z5013,Z990,Z990⟩,⟨Z1818,Z5543,Z1818,Z1818⟩,⟨(R u112 Z2480 112),(R Z6356 u21 21),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z309,Z3813,Z7404,Z309⟩,⟨(R u32 Z1203 32),Z5107,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1996,Z5723,Z1996,Z1996⟩,⟨Z2749,Z6574,Z2749,Z2749⟩⟩,⟨⟨Z543,Z4735,(R Z7537 u123 123),Z543⟩,⟨(R u96 Z1450 96),Z5236,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u122 Z2172 122),Z5862,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 Z2988 122),(R (R Z6794 u21 21) u68 68),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z739,Z4925,Z7744,Z739⟩,⟨(R u32 Z1629 32),Z5351,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u125 Z2338 125),Z6170,(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨Z3319,Z7085,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3632,Z7300,(R Z139 u68 68)⟩,⟨(R Z1039 u68 68),Z5033,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z1867 u68 68),Z5566,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2552 113),(R Z6404 u21 21),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z345,Z3860,(R Z7430 u21 21),Z345⟩,⟨(R u96 Z1245 96),Z5145,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2025,Z5767,Z2025,Z2025⟩,⟨Z2784,(R Z6624 u123 123),Z2784,Z2784⟩⟩,⟨⟨Z574,Z4776,(R Z7571 u21 21),Z574⟩,⟨(R u89 Z1509 89),Z5264,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2217,(R Z5962 u68 68),Z2217,Z2217⟩,⟨Z3009,(R (R Z6823 u21 21) u68 68),Z3009,Z3009⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4941,Z7783,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1654 96),Z5375,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2375 112),Z6210,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3351,Z7130,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3665,(R Z7334 u21 21),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u70 Z1124 70),Z5058,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1918,Z5648,Z1918,Z1918⟩,⟨Z2646,(R Z6458 u21 21),Z2646,Z2646⟩⟩,⟨⟨(R u70 Z383 70),Z3883,Z7470,(R u70 Z383 70)⟩,⟨(R u89 Z1339 89),Z5181,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u112 Z2065 112),Z5798,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2822,(R Z6731 u68 68),Z2822,Z2822⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4848,(R Z7646 u21 21),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1547 96),Z5287,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2254 48),(R Z6006 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u125 Z3147 125),(R Z6857 u68 68),(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z923,Z4967,Z923,Z923⟩,⟨Z1750,Z5407,Z1750,Z1750⟩,⟨(R u48 Z2408 48),Z6264,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3425,(R Z7168 u123 123),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u70 Z286 70),Z3716,(R Z7368 u123 123),(R u70 Z286 70)⟩,⟨Z1173,Z5075,Z1173,Z1173⟩,⟨Z1955,Z5686,Z1955,Z1955⟩,⟨Z2677,(R (R Z6488 u21 21) u123 123),Z2677,Z2677⟩⟩,⟨⟨Z504,Z4172,(R Z7504 u21 21),Z504⟩,⟨(R u89 Z1400 89),Z5201,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z5832,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2841,(R Z6756 u68 68),Z2841,Z2841⟩⟩,⟨⟨Z678,Z4901,(R Z7668 u21 21),Z678⟩,⟨(R u32 Z1580 32),Z5311,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2302,(R Z6122 u21 21),Z2302,Z2302⟩,⟨Z3236,Z7045,Z3236,Z3236⟩⟩,⟨⟨Z967,Z4991,Z967,Z967⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5486,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2459 48),Z6312,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3460,Z7208,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3564,(R Z7255 u123 123),(R u70 (R u65 Z66 65) 70)⟩,⟨Z999,Z5017,Z999,Z999⟩,⟨Z1828,Z5547,Z1828,Z1828⟩,⟨(R u112 Z2484 112),Z6366,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3821,(R Z7409 u123 123),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1216 32),Z5122,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2007,Z5743,Z2007,Z2007⟩,⟨(R (R Z2756 u50 50) u53 53),Z6584,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z555,Z4743,Z7542,Z555⟩,⟨(R u96 Z1457 96),Z5250,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2180,Z5869,Z2180,Z2180⟩,⟨(R u122 Z2992 122),(R Z6802 u68 68),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z748,Z4929,Z7750,Z748⟩,⟨(R u32 Z1642 32),Z5357,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2343,Z6180,Z2343,Z2343⟩,⟨Z3323,Z7090,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z155,Z3641,Z7313,Z155⟩,⟨Z1072,Z5042,Z1072,Z1072⟩,⟨Z1871,Z5581,Z1871,Z1871⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6418,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z350,Z3864,Z7447,Z350⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5152,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2029,Z5775,Z2029,Z2029⟩,⟨Z2795,Z6640,Z2795,Z2795⟩⟩,⟨⟨(R Z612 u68 68),Z4789,(R (R Z7576 u21 21) u123 123),(R Z612 u68 68)⟩,⟨Z1519,Z5268,Z1519,Z1519⟩,⟨Z2228,(R Z5970 u68 68),Z2228,Z2228⟩,⟨Z3018,(R Z6839 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4945,Z7799,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1658 96),Z5380,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2385 112),(R Z6226 u123 123),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3359,(R Z7143 u123 123),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3671,(R Z7338 u21 21),(R u65 Z233 65)⟩,⟨(R u70 Z1129 70),Z5062,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1923,Z5665,Z1923,Z1923⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6465 u21 21),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z470,Z4056,(R Z7481 u123 123),Z470⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5185,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨(R u112 Z2073 112),Z5807,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2829,(R Z6739 u68 68),Z2829,Z2829⟩⟩,⟨⟨Z652,Z4862,(R Z7652 u21 21),Z652⟩,⟨(R u96 Z1557 96),Z5292,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2261 48),(R Z6014 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u125 (R Z3154 u121 121) 125),(R Z6863 u68 68),(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨(R Z930 u81 81),Z4971,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1755,Z5416,Z1755,Z1755⟩,⟨(R u112 Z2428 112),Z6274,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3433,Z7182,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u70 Z290 70),Z3759,Z7378,(R u70 Z290 70)⟩,⟨Z1185,Z5080,Z1185,Z1185⟩,⟨(R u70 Z1959 70),Z5695,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u113 Z2708 113),Z6540,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z508 u73 73),Z4236,(R Z7508 u21 21),(R Z508 u73 73)⟩,⟨(R u32 Z1414 32),Z5211,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2158,Z5836,Z2158,Z2158⟩,⟨Z2866,(R Z6770 u68 68),Z2866,Z2866⟩⟩,⟨⟨(R Z697 u6 6),Z4905,(R Z7674 u21 21),(R Z697 u6 6)⟩,⟨(R u96 Z1600 96),Z5330,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2313,Z6134,Z2313,Z2313⟩,⟨(R Z3262 u123 123),Z7059,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z971,Z4995,Z971,Z971⟩,⟨Z1798,Z5501,Z1798,Z1798⟩,⟨(R u48 Z2465 48),Z6324,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3495,Z7217,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36350 ok36350)
