import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s23075 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 9372081016405773746266) (lf 1122313) (lf 1122313)) (node (lf 12416524441) (lf 909804095509020684) (lf 12416524441) (lf 12416524441)) (node (lf 6241869853) (lf 7453376408669798318116) (lf 6241869853) (lf 6241869853)) (lf 3178789)) (node (node (lf 82209907429036952849055752) (lf 17247158292) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 178126521434181) (lf 738668407033200654) (lf 178126521434181) (lf 178126521434181)) (node (lf 16174882985) (lf 909834881834975274) (lf 16174882985) (lf 16174882985)) (lf 3490135)) (node (node (lf 1351717) (lf 5503270945) (lf 1351717) (lf 1351717)) (node (lf 114912724033677) (lf 747687700647411732) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104664576213) (lf 1107994367903809606) (lf 139104664576213) (lf 139104664576213)) (lf 6641602569237720039448)) (node (node (lf 3288702993) (lf 74769609424904) (lf 3288702993) (lf 3288702993)) (node (lf 102762974726248130400518164) (lf 1125990074983677974) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 9445872513900345000124) (lf 8855419034664868462636))) (node (node (node (lf 900812294652559497) (lf 1157559253780561928) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8389107765) (lf 76969169731596) (lf 8389107765) (lf 8389107765)) (node (lf 6376087639) (lf 91262820892710) (lf 6376087639) (lf 6376087639)) (lf 3227955)) (node (node (lf 47830836387863) (lf 10804871190) (lf 47830836387863) (lf 47830836387863)) (node (lf 14362984647) (lf 909805195020812302) (lf 14362984647) (lf 14362984647)) (node (lf 62129722466349) (lf 1126010965704917034) (lf 62129722466349) (lf 62129722466349)) (lf 3457393)) (node (node (lf 12215238823) (lf 141303082745906) (lf 12215238823) (lf 12215238823)) (node (lf 14027448523) (lf 1107976775717404692) (lf 14027448523) (lf 14027448523)) (lf 140204444672243) (lf 7822230220953321111580)) (node (node (lf 1482805) (lf 8707610875103090622472) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 135247849406486) (lf 65426781003799) (lf 65426781003799)) (lf 1056893) (lf 9372026952319524274228))) (node (node (node (lf 42334217805837) (lf 882794047046451212) (lf 42334217805837) (lf 42334217805837)) (node (lf 8523341855) (lf 882782498282045452) (lf 8523341855) (lf 8523341855)) (node (lf 17114587351) (lf 1125991174495420454) (lf 17114587351) (lf 17114587351)) (lf 3522881)) (node (node (lf 118759605141657) (lf 90170758348836) (lf 118759605141657) (lf 118759605141657)) (node (lf 13490512009) (lf 9002893891570336563214) (lf 13490512009) (lf 13490512009)) (node (lf 17114734799) (lf 1107994367903711282) (lf 17114734799) (lf 17114734799)) (lf 3219847)) (node (node (lf 6789194545579406164104) (lf 141300532396102) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465225) (lf 135247849472020) (lf 5436465225) (lf 5436465225)) (lf 16712130777) (lf 9372026940224896368670)) (node (node (lf 1098981675520925860) (lf 7453367386077380771848) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973385289) (lf 111056177938454) (lf 5973385289) (lf 5973385289)) (lf 3178761) (lf 9371864826031473524794))) (node (node (node (lf 43433863553039) (lf 78068144414734) (lf 43433863553039) (lf 43433863553039)) (node (lf 1564833) (lf 78068681179150) (lf 1564833) (lf 1564833)) (node (lf 1810649) (lf 9002920926362240368678) (lf 1810649) (lf 1810649)) (lf 3293515)) (node (node (lf 14832345229) (lf 141298384912422) (lf 14832345229) (lf 14832345229)) (node (lf 128657491869899) (lf 1107963581578231822) (lf 128657491869899) (lf 128657491869899)) (node (lf 1974509) (lf 891820483862380612) (lf 1974509) (lf 1974509)) (lf 7895918111459421437968)) (node (node (lf 1062952877965025444) (lf 1157559260491448428) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16174948553) (lf 1107996566926999572) (lf 16174948553) (lf 16174948553)) (lf 9372081034555501134042) (lf 8855247897879028072492)) (node (node (lf 135252682399910) (lf 7305550241306580729868) (lf 135252682399910) (lf 135252682399910)) (node (lf 1794139) (lf 90163309264932) (lf 1794139) (lf 1794139)) (lf 3424537) (lf 9372062994310682837068)))) (node (node (node (node (lf 1188972293469110281) (lf 141303753916449) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 67624059232307) (lf 7305649320498383061004) (lf 67624059232307) (lf 67624059232307)) (node (lf 8389369933) (lf 9076689887159191650340) (lf 8389369933) (lf 8389369933)) (lf 3309861)) (node (node (lf 7674638256168252850316) (lf 17247322132) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 13691846853) (lf 738668409717555214) (lf 13691846853) (lf 13691846853)) (node (lf 16107765928) (lf 1107993268392067114) (lf 16107765928) (lf 16107765928)) (lf 3318163)) (node (node (lf 160532187676709) (lf 141303619682346) (lf 160532187676709) (lf 160532187676709)) (node (lf 130306960629901) (lf 909817289648668692) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135043461982863572) (lf 9224471024023693590598) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 7896026202248525037592)) (node (node (lf 7583703057) (lf 738665108498317320) (lf 7583703057) (lf 7583703057)) (node (lf 120960776315076) (lf 891803990382395414) (lf 120960776315076) (lf 120960776315076)) (lf 14093889002893577470046) (lf 9372080991117006307372))) (node (node (node (lf 352271) (lf 639588121557712908) (lf 352271) (lf 352271)) (node (lf 16980091067) (lf 76971317215244) (lf 16980091067) (lf 16980091067)) (node (lf 6376054863) (lf 91264968376358) (lf 6376054863) (lf 6376054863)) (lf 3391797)) (node (node (lf 1252047977422454807) (lf 108862456250390) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 44535120453641) (lf 1107963581577904142) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429788193594314162220) (lf 137447141425194) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3277173)) (node (node (lf 31338833158153) (lf 1157533969039278148) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893198023) (lf 108856349114388) (lf 13893198023) (lf 13893198023)) (lf 140204310421719) (lf 9371864809538799108124)) (node (node (lf 64324987412517) (lf 74770146476040) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215052822) (lf 111055640870934) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2105597) (lf 9371846809433940754486))) (node (node (node (lf 112711552966797) (lf 1157536164304470028) (lf 112711552966797) (lf 112711552966797)) (node (lf 17114325175) (lf 8707754992490189996044) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 8707745999584586399782) (lf 17114587295) (lf 17114587295)) (lf 3227973)) (node (node (lf 12550660253) (lf 1157536165915082788) (lf 12550660253) (lf 12550660253)) (node (lf 7969930299079227113608) (lf 891790797048430606) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15772278959) (lf 1098989367538040882) (lf 15772278959) (lf 15772278959)) (lf 3416479)) (node (node (lf 1417261) (lf 1126008769299300422) (lf 1417261) (lf 1417261)) (node (lf 7583965261) (lf 107757643005972) (lf 7583965261) (lf 7583965261)) (lf 2056315) (lf 9372026945722454507560)) (node (node (lf 30239992635415) (lf 9002902895471056437256) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973286937) (lf 1126010965704917014) (lf 5973286937) (lf 5973286937)) (lf 3440913) (lf 9372026955618059157562))) (node (node (node (lf 113811198713999) (lf 882794047180668942) (lf 113811198713999) (lf 113811198713999)) (node (lf 1548449) (lf 78070828662798) (lf 1548449) (lf 1548449)) (node (lf 1777873) (lf 1098969576328806438) (lf 1777873) (lf 1777873)) (lf 3359055)) (node (node (lf 10551960982613844549654) (lf 10804936746) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 59929625469003) (lf 9076897040647423164430) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846348531) (lf 9224263857341322543172) (lf 16846348531) (lf 16846348531)) (lf 7895981161854204739600)) (node (node (lf 8707709976289488437388) (lf 630578717441228808) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1522266157846528083) (lf 1108015258624950292) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 9372076526007534436538) (lf 9371765739143089799212)) (node (node (lf 3825639449) (lf 9076437672385918910476) (lf 3825639449) (lf 3825639449)) (node (lf 67626341195859) (lf 90165456748580) (lf 67626341195859) (lf 67626341195859)) (lf 3375389) (lf 9298140914424935563348)))) (node (node (node (node (lf 92919001391241) (lf 747672313591545864) (lf 92919001391241) (lf 92919001391241)) (node (lf 16845873339) (lf 7231871351402665394188) (lf 16845873339) (lf 16845873339)) (node (lf 14832853197) (lf 9224281854147646013476) (lf 14832853197) (lf 14832853197)) (lf 3424553)) (node (node (lf 46731190542357) (lf 10805198868) (lf 46731190542357) (lf 46731190542357)) (node (lf 47834058006599) (lf 9224110705267177717774) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846266603) (lf 1062958370958917674) (lf 16846266603) (lf 16846266603)) (lf 3473761)) (node (node (lf 12081004709) (lf 137447141097505) (lf 12081004709) (lf 12081004709)) (node (lf 8707854109071898083468) (lf 91262283989012) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023543) (lf 1107996566927065162) (lf 2023543) (lf 2023543)) (lf 7896134288639582126104)) (node (node (lf 11879686313) (lf 9002749773083725561864) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269854716100) (lf 1107976775717404694) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 14093889002893308837950) (lf 9297996781644673400884))) (node (node (node (lf 1946296333) (lf 88520081457164) (lf 1946296333) (lf 1946296333)) (node (lf 16980091053) (lf 1125976880844193804) (lf 16980091053) (lf 16980091053)) (node (lf 6375989279) (lf 1125991174495354918) (lf 6375989279) (lf 6375989279)) (lf 3506491)) (node (node (lf 13745439023113) (lf 17247649814) (lf 13745439023113) (lf 13745439023113)) (node (lf 114912455614661) (lf 909805195020877838) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507057627309) (lf 1126034055449444394) (lf 132507057627309) (lf 132507057627309)) (lf 3375481)) (node (node (lf 11342766245) (lf 1157554859760517188) (lf 11342766245) (lf 11342766245)) (node (lf 13893197967) (lf 134148203560980) (lf 13893197967) (lf 13893197967)) (lf 1144050661371822262) (lf 6641602572536254922782)) (node (node (lf 93091568025198314593222676) (lf 74772293959688) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122060287959238) (lf 891820483057057814) (lf 122060287959238) (lf 122060287959238)) (lf 3318163) (lf 9371900852629469298742))) (node (node (node (lf 918828892453732493) (lf 1098966829160628236) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 499761) (lf 909804096046317580) (lf 499761) (lf 499761)) (node (lf 1056861) (lf 7453376409769309945894) (lf 1056861) (lf 1056861)) (lf 3211591)) (node (node (lf 1532063) (lf 91262283989025) (lf 1532063) (lf 1532063)) (node (lf 6107537483) (lf 9224263827654508593166) (lf 6107537483) (lf 6107537483)) (node (lf 131957100495022) (lf 134148203888690) (lf 131957100495022) (lf 131957100495022)) (lf 3408255)) (node (node (lf 59926403964941) (lf 1157554860163170378) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583965201) (lf 108857154650132) (lf 7583965201) (lf 7583965201)) (lf 69827243499579) (lf 6715425585324827770924)) (node (node (lf 93696104730989123407757334) (lf 9002920909869565952008) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885015) (lf 7231871364596804927524) (lf 16711885015) (lf 16711885015)) (lf 3178773) (lf 9150539935839179931724))) (node (node (node (lf 113261375897743) (lf 1157533965415399438) (lf 113261375897743) (lf 113261375897743)) (node (lf 2105529) (lf 747675606019391502) (lf 2105529) (lf 2105529)) (node (lf 1712289) (lf 108856349179946) (lf 1712289) (lf 1712289)) (lf 3195219)) (node (node (lf 270367) (lf 107760797122602) (lf 270367) (lf 270367)) (node (lf 100344827939109294114897932) (lf 91262015422484) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528305913909) (lf 9224281871739832057924) (lf 66528305913909) (lf 66528305913909)) (lf 9297933711458680799248)) (node (node (lf 12819226791) (lf 639585917232857096) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 1126035154961088532) (lf 1744981) (lf 1744981)) (lf 114852675792889672658288700) (lf 8043681230626878980140)) (node (node (lf 8120639513) (lf 882782497342128140) (lf 8120639513) (lf 8120639513)) (node (lf 14832853195) (lf 891802890870865956) (lf 14832853195) (lf 14832853195)) (lf 3490077) (lf 9371927891819419615318)))) (node (node (node (node (lf 92369178460297) (lf 1157536164036034568) (lf 92369178460297) (lf 92369178460297)) (node (lf 4094124077) (lf 8707610877302113878028) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 9076861023945032040484) (lf 14832803997) (lf 14832803997)) (lf 3391789)) (node (node (lf 1243039678521868309) (lf 137449758998548) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 118211393167559) (lf 747675608972312590) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250187) (lf 111056177938474) (lf 16846250187) (lf 16846250187)) (lf 3244397)) (node (node (lf 100617059377319) (lf 108862456250418) (lf 100617059377319) (lf 100617059377319)) (node (lf 12322848423588720623686) (lf 909818389160312852) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 8121147479) (lf 9372026936926361485336)) (node (node (lf 32439284441139) (lf 747672308289945608) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106587159) (lf 108856349114390) (lf 48934106587159) (lf 48934106587159)) (lf 17114783935) (lf 8043744285419708792884))) (node (node (node (lf 5167751181) (lf 747686058225090572) (lf 5167751181) (lf 5167751181)) (node (lf 4228341791) (lf 76971317280780) (lf 4228341791) (lf 4228341791)) (node (lf 14967070927) (lf 91264968441894) (lf 14967070927) (lf 14967070927)) (lf 3408193)) (node (node (lf 84628054252200188107210760) (lf 141303619682326) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 14027399367) (lf 7305793436785970806798) (lf 14027399367) (lf 14027399367)) (node (lf 1135037413930401964) (lf 909835981346619442) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3473785)) (node (node (lf 11879653541) (lf 909835987185123398) (lf 11879653541) (lf 11879653541)) (node (lf 14966972559) (lf 108856349179924) (lf 14966972559) (lf 14966972559)) (lf 113643749955258445950812216) (lf 7600878300367170224158)) (node (node (lf 1098981675520925860) (lf 1125974681820938248) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1777753) (lf 1062958370958917654) (lf 1777753) (lf 1777753)) (lf 3482023) (lf 9372062982216054931510))) (node (node (node (lf 2080514063) (lf 141296773808142) (lf 2080514063) (lf 2080514063)) (node (lf 96718788214909369626001440) (lf 9224281840953506480140) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827033) (lf 9076689888258703278118) (lf 1827033) (lf 1827033)) (lf 3539273)) (node (node (lf 10478020867438799912972) (lf 1157532867514368038) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 129207314800843) (lf 9076707889463073259534) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200706640) (lf 1108019656671526962) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 3539327)) (node (node (lf 97318390243469) (lf 134151224066130) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448465) (lf 1126008766681628692) (lf 14027448465) (lf 14027448465)) (lf 140204713140459) (lf 7600869300864496861228)) (node (node (lf 1107989974287311014) (lf 6124958620587021942796) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564368537) (lf 8707610890496253411364) (lf 14564368537) (lf 14564368537)) (lf 3211543) (lf 9371927886321861476428))) (node (node (node (lf 26939175837705) (lf 1098966829294845966) (lf 26939175837705) (lf 26939175837705)) (node (lf 9445588753034933305504) (lf 909805195020648462) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 974919) (lf 134148203626538) (lf 974919) (lf 974919)) (lf 3342675)) (node (node (lf 1319071) (lf 141300532297770) (lf 1319071) (lf 1319071)) (node (lf 121509793849541) (lf 111055640641556) (lf 121509793849541) (lf 121509793849541)) (node (lf 1675405039931916340) (lf 9076707920249398837318) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 9372026932528314974224)) (node (node (lf 1450033) (lf 8707502788712033533960) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 891802890870751254) (lf 46734814781461) (lf 46734814781461)) (lf 139105067049149) (lf 9298077842039919706156)) (node (node (lf 16711622839) (lf 1125976880844013580) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 1125990074983792676) (lf 1810525) (lf 1810525)) (lf 3440927) (lf 9372081014206750490710))))) (node (node (node (node (node (lf 22541666230281) (lf 9372063014101892137072) (lf 22541666230281) (lf 22541666230281)) (node (lf 16711622825) (lf 6125057699778824273932) (lf 16711622825) (lf 16711622825)) (node (lf 6241820749) (lf 891802891676336164) (lf 6241820749) (lf 6241820749)) (lf 3195173)) (node (node (lf 79724190736521) (lf 90170758299668) (lf 79724190736521) (lf 79724190736521)) (node (lf 178126521466949) (lf 7231862345302922264590) (lf 178126521466949) (lf 178126521466949)) (node (lf 16711753897) (lf 107757643005994) (lf 16711753897) (lf 16711753897)) (lf 3359067)) (node (node (lf 1315079681447624741) (lf 10805198890) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 130306155323533) (lf 90162772344852) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104664576181) (lf 1126008766681727046) (lf 139104664576181) (lf 139104664576181)) (lf 7822194189957278826520)) (node (node (lf 7583703085) (lf 891787497707831304) (lf 7583703085) (lf 7583703085)) (node (lf 134704738771141) (lf 91262283989014) (lf 134704738771141) (lf 134704738771141)) (lf 9445872513899808129212) (lf 9298140892434703007788))) (node (node (node (lf 122893) (lf 1125988426656464904) (lf 122893) (lf 122893)) (node (lf 4094009373) (lf 882782497342308364) (lf 4094009373) (lf 4094009373)) (node (lf 6376087631) (lf 882796790993469478) (lf 6376087631) (lf 6376087631)) (lf 3277107)) (node (node (lf 47832447000599) (lf 17247322134) (lf 47832447000599) (lf 47832447000599)) (node (lf 1646665) (lf 78070828843022) (lf 1646665) (lf 1646665)) (node (lf 68726792233005) (lf 129749620506666) (lf 68726792233005) (lf 68726792233005)) (lf 3482023)) (node (node (lf 1384489) (lf 134151224066098) (lf 1384489) (lf 1384489)) (node (lf 114912858300559) (lf 1125991174495322132) (lf 114912858300559) (lf 114912858300559)) (lf 136905775538391) (lf 7896017197248293535772)) (node (node (lf 31339638579221) (lf 9002758780282980319240) (lf 31339638579221) (lf 31339638579221)) (node (lf 65427317907527) (lf 137447141097494) (lf 65427317907527) (lf 65427317907527)) (lf 1056889) (lf 9372080995515052818484))) (node (node (node (lf 95118293082253) (lf 882782501436162060) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819325111) (lf 9224254819355742208012) (lf 12819325111) (lf 12819325111)) (node (lf 14967038111) (lf 7305793449980110340134) (lf 14967038111) (lf 14967038111)) (lf 3547567)) (node (node (lf 972878685320454280) (lf 141298250367012) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 14027399365) (lf 9076680867865308987406) (lf 14027399365) (lf 14027399365)) (node (lf 17114734767) (lf 1126008766681628722) (lf 17114734767) (lf 17114734767)) (lf 3244411)) (node (node (lf 3959791659) (lf 1157554859894734918) (lf 3959791659) (lf 3959791659)) (node (lf 7583965263) (lf 137447141163028) (lf 7583965263) (lf 7583965263)) (lf 16712130745) (lf 9372080983420424912926)) (node (node (lf 1499191) (lf 9224254817156718952456) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 1062960569982205974) (lf 8120901717) (lf 8120901717)) (lf 3211529) (lf 8043744288718243676218))) (node (node (node (lf 5301854223) (lf 88520215838734) (lf 5301854223) (lf 5301854223)) (node (lf 2105535) (lf 882783596853755918) (lf 2105535) (lf 2105535)) (node (lf 1810641) (lf 9076707902657212792870) (lf 1810641) (lf 1810641)) (lf 3391821)) (node (node (lf 990895282853224588) (lf 1157554857747251238) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1679437) (lf 1125977980356149262) (lf 1679437) (lf 1679437)) (node (lf 1974449) (lf 8707755023276515573828) (lf 1974449) (lf 1974449)) (lf 6641602564839673528336)) (node (node (lf 1062946280693858444) (lf 1157560360003092588) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027399313) (lf 1126010965704917012) (lf 14027399313) (lf 14027399313)) (lf 9372081034555501134010) (lf 9150395803058917769260)) (node (node (lf 3825655861) (lf 7453124193896525578252) (lf 3825655861) (lf 3825655861)) (node (lf 51133398278219) (lf 882795691481841700) (lf 51133398278219) (lf 51133398278219)) (lf 3473689) (lf 9372081008709192351820)))) (node (node (node (node (lf 1188989885655154697) (lf 141304022384673) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 67624193450035) (lf 7453223273088327909388) (lf 67624193450035) (lf 67624193450035)) (node (lf 6241755165) (lf 9224263839749136498724) (lf 6241755165) (lf 6241755165)) (lf 3326245)) (node (node (lf 7674638256168252850312) (lf 141300532297748) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 14228717765) (lf 8707601871202370748430) (lf 14228717765) (lf 14228717765)) (node (lf 16644636840) (lf 1126007667169984554) (lf 16644636840) (lf 16644636840)) (lf 3375457)) (node (node (lf 99517413531813) (lf 135247849406497) (lf 99517413531813) (lf 99517413531813)) (node (lf 8707854109071898132676) (lf 90165456699412) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135043461982863540) (lf 9224480031222948347974) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 9371765728147973521432)) (node (node (lf 11879702701) (lf 738665109035188232) (lf 11879702701) (lf 11879702701)) (node (lf 134155184308437) (lf 909818389160312854) (lf 134155184308437) (lf 134155184308437)) (lf 14093889002893577470014) (lf 9372026949020989390894))) (node (node (node (lf 614415) (lf 88520081440780) (lf 614415) (lf 614415)) (node (lf 12685058221) (lf 1062926485121482764) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 1062940778772643878) (lf 8523604055) (lf 8523604055)) (lf 3424565)) (node (node (lf 1252047979033067543) (lf 141300532297750) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 48933166964745) (lf 1125977980355821582) (lf 48933166964745) (lf 48933166964745)) (node (lf 1639378441399271468) (lf 1108015258624950314) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3309941)) (node (node (lf 10920724719606218145800) (lf 909834887673495620) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 113813078204559) (lf 111055640805396) (lf 113813078204559) (lf 113813078204559)) (lf 135805995245751) (lf 9372026939125384740892)) (node (node (lf 64324987412501) (lf 882780298319052808) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415303) (lf 5503336470) (lf 135804250415303) (lf 135804250415303)) (lf 2105593) (lf 9298077847537477845046))) (node (node (node (lf 94568470151309) (lf 88520081948684) (lf 94568470151309) (lf 94568470151309)) (node (lf 12819226783) (lf 9002902897670079692812) (lf 12819226783) (lf 12819226783)) (node (lf 778333) (lf 9002893904764476096550) (lf 778333) (lf 778333)) (lf 3260741)) (node (node (lf 14698143901) (lf 90170758676516) (lf 14698143901) (lf 14698143901)) (node (lf 1663051) (lf 8707754993589701623822) (lf 1663051) (lf 1663051)) (node (lf 17114456239) (lf 1107996566926999602) (lf 17114456239) (lf 17114456239)) (lf 3473789)) (node (node (lf 59926672416811) (lf 1126008767151816774) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436448785) (lf 1062957271447273492) (lf 5436448785) (lf 5436448785)) (lf 69827377979483) (lf 9372080988917983051816)) (node (node (lf 65424633258023) (lf 9076689871766028861448) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901657) (lf 129749620506646) (lf 8120901657) (lf 8120901657)) (lf 3457297) (lf 9372080998813587701818))) (node (node (node (lf 113811198828687) (lf 1157532865903755278) (lf 113811198828687) (lf 113811198828687)) (node (lf 2105533) (lf 1098956382188765198) (lf 2105533) (lf 2105533)) (node (lf 2105561) (lf 1107976775717765158) (lf 2105561) (lf 2105561)) (lf 3457359)) (node (node (lf 10551960982613844549646) (lf 17247387690) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 59928820162629) (lf 9224470993237368012814) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007157) (lf 909834882371895364) (lf 2007157) (lf 2007157)) (lf 8043555114444149587984)) (node (node (lf 1433647) (lf 630578717978099720) (lf 1433647) (lf 1433647)) (node (lf 185823237144659) (lf 1126029657402867732) (lf 185823237144659) (lf 185823237144659)) (lf 2072701) (lf 7379535393577343860780)) (node (node (lf 8120639541) (lf 9224011624975863758860) (lf 8120639541) (lf 8120639541)) (node (lf 67626072694859) (lf 1062939679261016100) (lf 67626072694859) (lf 67626072694859)) (lf 3391773) (lf 9372026969911710318676)))) (node (node (node (node (lf 110511187435657) (lf 74769609531400) (lf 110511187435657) (lf 110511187435657)) (node (lf 16845889723) (lf 7305658327697637818380) (lf 16845889723) (lf 16845889723)) (node (lf 16980353243) (lf 1062939679261343780) (lf 16980353243) (lf 16980353243)) (lf 3162411)) (node (node (lf 46732801155093) (lf 8657715220) (lf 46732801155093) (lf 46732801155093)) (node (lf 5302198343) (lf 747675606287958030) (lf 5302198343) (lf 5302198343)) (node (lf 15906726091) (lf 1098987168514752554) (lf 15906726091) (lf 15906726091)) (lf 3490145)) (node (node (lf 1368103) (lf 141304022384682) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 91262820859924) (lf 1695823) (lf 1695823)) (node (lf 8523817079) (lf 1126010965704982602) (lf 8523817079) (lf 8523817079)) (lf 8855392002071987912728)) (node (node (lf 11879686289) (lf 9076536749378697986056) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 1125991174495322134) (lf 1761367) (lf 1761367)) (lf 17114816759) (lf 7822338320538517733428))) (node (node (node (lf 5167521805) (lf 141296639590412) (lf 5167521805) (lf 5167521805)) (node (lf 16980091037) (lf 882782497342373900) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 882796790993535014) (lf 8523603999) (lf 8523603999)) (lf 3522875)) (node (node (lf 31337759301653) (lf 129753177489430) (lf 31337759301653) (lf 31337759301653)) (node (lf 119310502125765) (lf 78070828908558) (lf 119310502125765) (lf 119310502125765)) (node (lf 1135039063399416012) (lf 891820483057057842) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3408249)) (node (node (lf 11879653543) (lf 1157559257807093828) (lf 11879653543) (lf 11879653543)) (node (lf 14966972615) (lf 135247849406484) (lf 14966972615) (lf 14966972615)) (lf 1117028513516011702) (lf 7600833264370896437278)) (node (node (lf 134702591025317) (lf 1062924286098227208) (lf 134702591025317) (lf 134702591025317)) (node (lf 135254830153943) (lf 909834881834975254) (lf 135254830153943) (lf 135254830153943)) (lf 3350935) (lf 9371909859828724056118))) (node (node (node (lf 112161730035853) (lf 88520215658510) (lf 112161730035853) (lf 112161730035853)) (node (lf 466993) (lf 8707773006888699510796) (lf 466993) (lf 466993)) (node (lf 729169) (lf 891803991187963942) (lf 729169) (lf 729169)) (lf 3424585)) (node (node (lf 1794207) (lf 91270269976614) (lf 1794207) (lf 1794207)) (node (lf 1486237360290627659) (lf 909805195557945358) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 139654084542638) (lf 135247849734194) (lf 139654084542638) (lf 139654084542638)) (lf 3441023)) (node (node (lf 59927477723173) (lf 1157560357721391178) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027448525) (lf 1062958370958917652) (lf 14027448525) (lf 14027448525)) (lf 1702429936701104186) (lf 6862999537914772619308)) (node (node (lf 135802102669479) (lf 9076707886164538376200) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384921) (lf 7305658340891777351716) (lf 14564384921) (lf 14564384921)) (lf 3293461) (lf 9150548943038434689100))) (node (node (node (lf 1187857) (lf 909815644944941070) (lf 1187857) (lf 1187857)) (node (lf 1450145) (lf 78068144324622) (lf 1450145) (lf 1450145)) (node (lf 9445732885817342951584) (lf 111055640870954) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3227987)) (node (node (lf 270365) (lf 141300398063658) (lf 270365) (lf 270365)) (node (lf 114912724082885) (lf 2818752532) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727329169461) (lf 909835981883523142) (lf 68727329169461) (lf 68727329169461)) (lf 7600878292670588829712)) (node (node (lf 11745419407) (lf 7231763262812585050120) (lf 11745419407) (lf 11745419407)) (node (lf 48933972369477) (lf 747687700647411734) (lf 48933972369477) (lf 48933972369477)) (lf 114852675792886373586534460) (lf 8855337969871575646252)) (node (node (lf 12416639157) (lf 891789696731086860) (lf 12416639157) (lf 12416639157)) (node (lf 14967070923) (lf 909817289648783396) (lf 14967070923) (lf 14967070923)) (lf 3522845) (lf 9150666042126304673878)))) (node (node (node (node (lf 109961364504713) (lf 141296371646472) (lf 109961364504713) (lf 109961364504713)) (node (lf 4094124061) (lf 9002758782482003574796) (lf 4094124061) (lf 4094124061)) (node (lf 16980353229) (lf 9224434976534976888868) (lf 16980353229) (lf 16980353229)) (lf 3506477)) (node (node (lf 1243039680132481045) (lf 141304022384660) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 117661570236615) (lf 78068681359374) (lf 117661570236615) (lf 117661570236615)) (node (lf 1941613) (lf 1062960569982205994) (lf 1941613) (lf 1941613)) (lf 3285391)) (node (node (lf 100067236446375) (lf 10805198898) (lf 100067236446375) (lf 100067236446375)) (node (lf 12322848423588720623630) (lf 91264968343572) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 66528440148023) (lf 9298275989428408090648)) (node (node (lf 168228903354419) (lf 7231871349203642138632) (lf 168228903354419) (lf 168228903354419)) (node (lf 52232641470487) (lf 111055640805398) (lf 52232641470487) (lf 52232641470487)) (lf 9445881521099733975230) (lf 9150548929844295155764))) (node (node (node (lf 24740957921293) (lf 76968632786956) (lf 24740957921293) (lf 24740957921293)) (node (lf 8523341883) (lf 1107962482066341900) (lf 8523341883) (lf 8523341883)) (node (lf 17114587355) (lf 1062940778772709414) (lf 17114587355) (lf 17114587355)) (lf 3440961)) (node (node (lf 84628054252200188107194376) (lf 141303753916438) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 114912455614601) (lf 7453367389375915655182) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135039063399170220) (lf 108857154650162) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3506553)) (node (node (lf 12416524453) (lf 909835985037639750) (lf 12416524453) (lf 12416524453)) (node (lf 8191291231262545068174) (lf 111055640870932) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13872528070710259286072) (lf 9150503881753393463326)) (node (node (lf 134153036562613) (lf 909801896485994504) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973401673) (lf 1098987168514752534) (lf 5973401673) (lf 5973401673)) (lf 3514795) (lf 9372080996614564446262))) (node (node (node (lf 5301739535) (lf 738678859104550926) (lf 5301739535) (lf 5301739535)) (node (lf 1564861) (lf 78066802130958) (lf 1564861) (lf 1564861)) (node (lf 1827025) (lf 9224263840848648126502) (lf 1827025) (lf 1827025)) (lf 3162443)) (node (node (lf 10478164998020239958036) (lf 909818394999078950) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 119860593524939) (lf 9224281842053018107918) (lf 119860593524939) (lf 119860593524939)) (node (lf 1657395039200706608) (lf 1126034055449444402) (lf 1657395039200706608) (lf 1657395039200706608)) (lf 7822104113566684741648)) (node (node (lf 103915460010125) (lf 135250735710290) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432137) (lf 111056177938452) (lf 14027432137) (lf 14027432137)) (lf 140204713140443) (lf 7822230229749414133804)) (node (node (lf 135252682408119) (lf 639588115719241740) (lf 135252682408119) (lf 135252682408119)) (node (lf 16711885001) (lf 9002758795676143108132) (lf 16711885001) (lf 16711885001)) (lf 3293463) (lf 9298239989218691383372))) (node (node (node (lf 44531361882121) (lf 1107974028549603342) (lf 44531361882121) (lf 44531361882121)) (node (lf 1613893) (lf 78070828679182) (lf 1613893) (lf 1613893)) (node (lf 974887) (lf 135247849472042) (lf 974887) (lf 974887)) (lf 3391829)) (node (node (lf 1319069) (lf 111055640805409) (lf 1319069) (lf 1319069)) (node (lf 130305886871749) (lf 134148203397140) (lf 130305886871749) (lf 130305886871749)) (node (lf 1675407238955171892) (lf 9224281872839343685702) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 9372080975723843518480)) (node (node (lf 3288719401) (lf 9002650693891923230728) (lf 3288719401) (lf 3288719401)) (node (lf 64327135158293) (lf 909817289648668694) (lf 64327135158293) (lf 64327135158293)) (lf 139104664395965) (lf 9371864818334892130348)) (node (node (lf 12416622761) (lf 747674506507763724) (lf 12416622761) (lf 12416622761)) (node (lf 6241869909) (lf 7305793448880598712356) (lf 6241869909) (lf 6241869909)) (lf 3473695) (lf 9298239996915272777818))))) (node (node (node (node (node (lf 40133852274697) (lf 9372081028500401651824) (lf 40133852274697) (lf 40133852274697)) (node (lf 16711622809) (lf 738667307521572876) (lf 16711622809) (lf 16711622809)) (node (lf 8389369941) (lf 8707755005684329529380) (lf 8389369941) (lf 8389369941)) (lf 3227941)) (node (node (lf 6493974569610265067656) (lf 141298384551956) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 117111747322053) (lf 7305649321597894688782) (lf 117111747322053) (lf 117111747322053)) (node (lf 16644964552) (lf 1062957271447273514) (lf 16644964552) (lf 16644964552)) (lf 3391835)) (node (node (lf 160531650773029) (lf 17247649834) (lf 160531650773029) (lf 160531650773029)) (node (lf 121509793800333) (lf 90163309215764) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104933028053) (lf 9224434995226674561094) (lf 139104933028053) (lf 139104933028053)) (lf 7822230218754297856024)) (node (node (lf 3288670225) (lf 891787497707847688) (lf 3288670225) (lf 3288670225)) (node (lf 134705007206597) (lf 91262820859926) (lf 134705007206597) (lf 134705007206597)) (lf 9445872510601273245884) (lf 9150666019036560490540))) (node (node (node (lf 352269) (lf 1157562552315494408) (lf 352269) (lf 352269)) (node (lf 8389107757) (lf 891789696731267084) (lf 8389107757) (lf 8389107757)) (node (lf 8523604059) (lf 891803990382428198) (lf 8523604059) (lf 8523604059)) (lf 3309875)) (node (node (lf 47832447049751) (lf 107762944606230) (lf 47832447049751) (lf 47832447049751)) (node (lf 44535120453701) (lf 1062927584633110542) (lf 44535120453701) (lf 44535120453701)) (node (lf 1639378441600868396) (lf 134148203888682) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3506545)) (node (node (lf 22542605918217) (lf 141303619682354) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448519) (lf 3355787284) (lf 14027448519) (lf 14027448519)) (lf 136905775538359) (lf 7896026204447548293148)) (node (node (lf 33538661834773) (lf 9076545756577952743432) (lf 33538661834773) (lf 33538661834773)) (node (lf 65427317907479) (lf 107756703334422) (lf 65427317907479) (lf 65427317907479)) (lf 1056881) (lf 8043618185729653817398))) (node (node (node (lf 112710479126669) (lf 891801246301208588) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819292335) (lf 7453376395475658784780) (lf 12819292335) (lf 12819292335)) (node (lf 17114587343) (lf 7453367402570055188518) (lf 17114587343) (lf 17114587343)) (lf 3178821)) (node (node (lf 972878685320454280) (lf 1157532867380150308) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 14564270277) (lf 9224254820455253835790) (lf 14564270277) (lf 14564270277)) (node (lf 17114685647) (lf 111056177938482) (lf 17114685647) (lf 17114685647)) (lf 3375485)) (node (node (lf 3959808043) (lf 1098987171535028294) (lf 3959808043) (lf 3959808043)) (node (lf 5436465169) (lf 891820483057057812) (lf 5436465169) (lf 5436465169)) (lf 16712114393) (lf 6641602578033813061672)) (node (node (lf 31339772796951) (lf 7453376393276635529224) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973385241) (lf 1098989367538040854) (lf 5973385241) (lf 5973385241)) (lf 3375377) (lf 9298122885732774887482))) (node (node (node (lf 96217938927759) (lf 88520215904270) (lf 96217938927759) (lf 96217938927759)) (node (lf 1548473) (lf 891790796242714638) (lf 1548473) (lf 1548473)) (node (lf 2105565) (lf 9224281855247157641254) (lf 2105565) (lf 2105565)) (lf 3457357)) (node (node (lf 1302559) (lf 1157559255793827878) (lf 1302559) (lf 1302559)) (node (lf 59928820162635) (lf 9003074035555431710734) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577896691) (lf 9002902928456405270596) (lf 16577896691) (lf 16577896691)) (lf 6862963493724590800912)) (node (node (lf 1062952877965025420) (lf 5239505895649074839560) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16174948497) (lf 134148203888660) (lf 16174948497) (lf 16174948497)) (lf 9372081034554964132026) (lf 9297969755648862617644)) (node (node (lf 3825655849) (lf 639588118403596300) (lf 3825655849) (lf 3825655849)) (node (lf 67626206978131) (lf 891802890870800420) (lf 67626206978131) (lf 67626206978131)) (lf 3490073) (lf 9372026966613175435342)))) (node (node (node (node (lf 1188989886728896521) (lf 1157502079175065608) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 67623924949035) (lf 747674506776330252) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389369885) (lf 909817290185850916) (lf 8389369885) (lf 8389369885)) (lf 3211559)) (node (node (lf 7674638256168252833928) (lf 111055640731668) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 14228750533) (lf 9002749776382260445198) (lf 14228750533) (lf 14228750533)) (node (lf 136355549610152) (lf 909835981346619434) (lf 136355549610152) (lf 136355549610152)) (lf 3408225)) (node (node (lf 11544101029) (lf 135250735710250) (lf 11544101029) (lf 11544101029)) (node (lf 8117504253868195217548) (lf 1107975676205760532) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1117027414004367540) (lf 1062960569982271562) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 9150503878454858579992)) (node (node (lf 11879702697) (lf 7305649318299359805448) (lf 11879702697) (lf 11879702697)) (node (lf 134154915848388) (lf 91264968343574) (lf 134154915848388) (lf 134154915848388)) (lf 115457138711704186634616894) (lf 9372080992216517935150))) (node (node (node (lf 614443) (lf 76974471151628) (lf 614443) (lf 614443)) (node (lf 16980091061) (lf 1098955282677317644) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 1098969576328478758) (lf 6376054815) (lf 6376054815)) (lf 3522871)) (node (node (lf 1252047979033116695) (lf 111061479538710) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12101460473106039095304) (lf 882783596854001678) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 139104396091627) (lf 1126029657402867754) (lf 139104396091627) (lf 139104396091627)) (lf 3342709)) (node (node (lf 101716168335525) (lf 1157536168062566468) (lf 101716168335525) (lf 101716168335525)) (node (lf 14966972619) (lf 5503270932) (lf 14966972619) (lf 14966972619)) (lf 140204310192311) (lf 9372080982320913285148)) (node (node (lf 64324987297813) (lf 891787497708011528) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068487) (lf 135247849472022) (lf 135804653068487) (lf 135804653068487)) (lf 2105585) (lf 9371864823832450269238))) (node (node (node (lf 112160656195725) (lf 141296640081932) (lf 112160656195725) (lf 112160656195725)) (node (lf 17114325167) (lf 9076689873965052117004) (lf 17114325167) (lf 17114325167)) (node (lf 1056863) (lf 9076680881059448520742) (lf 1056863) (lf 1056863)) (lf 3293509)) (node (node (lf 1532061) (lf 141298250694692) (lf 1532061) (lf 1532061)) (node (lf 50033081294923) (lf 9002902898769591320590) (lf 50033081294923) (lf 50033081294923)) (node (lf 139654084772046) (lf 1126010965704917042) (lf 139654084772046) (lf 139654084772046)) (lf 3359103)) (node (node (lf 24741897609229) (lf 1157562556476244038) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965257) (lf 1107993268392067092) (lf 7583965257) (lf 7583965257)) (lf 69827377979451) (lf 6641611587432091074604)) (node (node (lf 65424633258007) (lf 9224263824355973709832) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564384981) (lf 747687700915863588) (lf 14564384981) (lf 14564384981)) (lf 3490065) (lf 9372026963314640552008))) (node (node (node (lf 95668115996815) (lf 891790796242821134) (lf 95668115996815) (lf 95668115996815)) (node (lf 1515697) (lf 1107963581577723918) (lf 1515697) (lf 1515697)) (node (lf 1777825) (lf 1125991174495682598) (lf 1777825) (lf 1777825)) (lf 3539279)) (node (node (lf 12819095695) (lf 107756703268897) (lf 12819095695) (lf 12819095695)) (node (lf 59928551661581) (lf 9224480000436622770190) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727597867093) (lf 9002920942854914785348) (lf 68727597867093) (lf 68727597867093)) (lf 8855211853688846254096)) (node (node (lf 25841409253391) (lf 7453115184498247565320) (lf 25841409253391) (lf 25841409253391)) (node (lf 185823505580115) (lf 1108019656671526932) (lf 185823505580115) (lf 185823505580115)) (lf 68727732084845) (lf 8043618180232095678508)) (node (node (lf 3825541145) (lf 747674506507747340) (lf 3825541145) (lf 3825541145)) (node (lf 12765696389844770185298) (lf 1107975676205809700) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3440925) (lf 9372081013107238862932)))) (node (node (node (node (lf 110512261177481) (lf 88519813185544) (lf 110512261177481) (lf 110512261177481)) (node (lf 137451705696443) (lf 7453232280287582666764) (lf 137451705696443) (lf 137451705696443)) (node (lf 14832804045) (lf 1107975676206137380) (lf 14832804045) (lf 14832804045)) (lf 3244331)) (node (node (lf 46732801187861) (lf 141303082745876) (lf 46732801187861) (lf 46732801187861)) (node (lf 5839069255) (lf 7231871352502177021966) (lf 5839069255) (lf 5839069255)) (node (lf 2056427) (lf 1107994367903711274) (lf 2056427) (lf 2056427)) (lf 3514795)) (node (node (lf 3691323431) (lf 107762944606258) (lf 3691323431) (lf 3691323431)) (node (lf 44535523139655) (lf 882796790993436692) (lf 44535523139655) (lf 44535523139655)) (node (lf 69827109511255) (lf 9076861044835752968266) (lf 69827109511255) (lf 69827109511255)) (lf 8043744270026546003992)) (node (node (lf 11879653521) (lf 9224110701968642834440) (lf 11879653521) (lf 11879653521)) (node (lf 48934106587207) (lf 3355787286) (lf 48934106587207) (lf 48934106587207)) (lf 17114816703) (lf 9371864822732938641460))) (node (node (node (lf 3020136461) (lf 738678858970333196) (lf 3020136461) (lf 3020136461)) (node (lf 4228341815) (lf 891789696731332620) (lf 4228341815) (lf 4228341815)) (node (lf 105785658223678075989245982) (lf 891803990382493734) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3350935)) (node (node (lf 48929945346069) (lf 141303082745878) (lf 48929945346069) (lf 48929945346069)) (node (lf 13490512069) (lf 1098956382189010958) (lf 13490512069) (lf 13490512069)) (node (lf 1135039063399415980) (lf 909834881834975282) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3424633)) (node (node (lf 12416524455) (lf 1157560357318737988) (lf 12416524455) (lf 12416524455)) (node (lf 122609439662223) (lf 137447141097492) (lf 122609439662223) (lf 122609439662223)) (lf 1144050661371592886) (lf 8043555122140730982430)) (node (node (lf 134702859460773) (lf 1098953083654062088) (lf 134702859460773) (lf 134702859460773)) (node (lf 135254427492550) (lf 909835981346619414) (lf 135254427492550) (lf 135254427492550)) (lf 3416479) (lf 9298140897932261146678))) (node (node (node (lf 918828892453732493) (lf 141296773791758) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1056825) (lf 9002920912068589207564) (lf 1056825) (lf 1056825)) (node (lf 106390194915959185433296928) (lf 8707755006783841157158) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457353)) (node (node (lf 119859250970780) (lf 141298384584742) (lf 119859250970780) (lf 119859250970780)) (node (lf 120410416455883) (lf 8707773007988211138574) (lf 120410416455883) (lf 120410416455883)) (node (lf 139653681889454) (lf 137447141425202) (lf 139653681889454) (lf 139653681889454)) (lf 3473791)) (node (node (lf 59926403915789) (lf 1157562556744679498) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448521) (lf 1098987168514752532) (lf 14027448521) (lf 14027448521)) (lf 1702428837122097210) (lf 7379508371979579588652)) (node (node (lf 135802505322663) (lf 639588114242846732) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368585) (lf 7453232293481722200100) (lf 14564368585) (lf 14564368585)) (lf 3326229) (lf 8855419052257054507084))) (node (node (node (lf 9346855575561) (lf 88520216166414) (lf 9346855575561) (lf 9346855575561)) (node (lf 2105521) (lf 78068681195534) (lf 2105521) (lf 2105521)) (node (lf 1990891) (lf 5503336490) (lf 1990891) (lf 1990891)) (lf 3277139)) (node (node (lf 270361) (lf 108856349114401) (lf 270361) (lf 270361)) (node (lf 130306155323595) (lf 3355623444) (lf 130306155323595) (lf 130306155323595)) (node (lf 1675407239156768852) (lf 8707773038774536716358) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 9371765723749927010320)) (node (node (lf 12819226767) (lf 7453124191697502322696) (lf 12819226767) (lf 12819226767)) (node (lf 51132995625029) (lf 90162772344854) (lf 51132995625029) (lf 51132995625029)) (lf 139105067245757) (lf 9150485875051465343020)) (node (node (lf 12416639145) (lf 909804095509004300) (lf 12416639145) (lf 12416639145)) (node (lf 16846119115) (lf 90165456814116) (lf 16846119115) (lf 16846119115)) (lf 3359007) (lf 9372026971011221946454)))) (node (node (node (node (lf 109962438246537) (lf 1157554855733985288) (lf 109962438246537) (lf 109962438246537)) (node (lf 4094074925) (lf 9076545758776975998988) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 9076897052742051069988) (lf 14832738461) (lf 14832738461)) (lf 3162419)) (node (node (lf 1243039680132513813) (lf 141298384551958) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 13826064583) (lf 882783596853936142) (lf 13826064583) (lf 13826064583)) (node (lf 68727060930637) (lf 1098989367538040874) (lf 68727060930637) (lf 68727060930637)) (lf 3408241)) (node (node (lf 11678318759) (lf 17247649842) (lf 11678318759) (lf 11678318759)) (node (lf 12322848423588720590862) (lf 1062940778772611092) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 69826975031351) (lf 9372080980121890029592)) (node (node (lf 168229171789875) (lf 7305658325498614562824) (lf 168229171789875) (lf 168229171789875)) (node (lf 65426781003847) (lf 5503270934) (lf 65426781003847) (lf 65426781003847)) (lf 2105473) (lf 9298122882434240004148))) (node (node (node (lf 42333143965709) (lf 88520081621004) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228309023) (lf 7305793435686459179020) (lf 4228309023) (lf 4228309023)) (node (lf 14967070879) (lf 1098969576328544294) (lf 14967070879) (lf 14967070879)) (lf 3473729)) (node (node (lf 101165808427144) (lf 137449758998550) (lf 101165808427144) (lf 101165808427144)) (node (lf 14564270279) (lf 882783597793673230) (lf 14564270279) (lf 14564270279)) (node (lf 17114734827) (lf 1062958370958917682) (lf 17114734827) (lf 17114734827)) (lf 3539321)) (node (node (lf 11342749833) (lf 1157536168196784198) (lf 11342749833) (lf 11342749833)) (node (lf 1712209) (lf 5503336468) (lf 1712209) (lf 1712209)) (lf 13872528070710125068344) (lf 9371864810638310735902)) (node (node (lf 134152768102564) (lf 1098953083654127624) (lf 134152768102564) (lf 134152768102564)) (node (lf 8120901719) (lf 1107994367903711254) (lf 8120901719) (lf 8120901719)) (lf 3547567) (lf 8043699252721969889338))) (node (node (node (lf 25840603766799) (lf 1157515273717448718) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564857) (lf 738668406630416398) (lf 1564857) (lf 1564857)) (node (lf 2105567) (lf 909818389697478694) (lf 2105567) (lf 2105567)) (lf 3244363)) (node (node (lf 10478164998020239958028) (lf 1157536166049300518) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 128656686547147) (lf 1062927584633438222) (lf 128656686547147) (lf 128656686547147)) (node (lf 1657395039200477232) (lf 1126035154961088562) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 7895891089861657165840)) (node (node (lf 130303739076749) (lf 141303753916498) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174948557) (lf 1062960569982205972) (lf 16174948557) (lf 16174948557)) (lf 139105067229403) (lf 7896017206044386557996)) (node (node (lf 135252279746726) (lf 639588116256112652) (lf 135252279746726) (lf 135252279746726)) (node (lf 14564270233) (lf 9076545771971115532324) (lf 14564270233) (lf 14564270233)) (lf 3326231) (lf 9372026965513663807564))) (node (node (node (lf 82209907429036952849072140) (lf 1157560353694859278) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 46734412161093) (lf 1107963581577740302) (lf 46734412161093) (lf 46734412161093)) (node (lf 581671) (lf 137447141163050) (lf 581671) (lf 581671)) (lf 3424597)) (node (node (lf 1319065) (lf 111061479538730) (lf 1319065) (lf 1319065)) (node (lf 112713566560397) (lf 135247849242644) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104933028083) (lf 1062958370959016006) (lf 139104933028083) (lf 139104933028083)) (lf 6641539518842936737816)) (node (node (lf 7583703087) (lf 9224011622776840503304) (lf 7583703087) (lf 7583703087)) (node (lf 64327135043605) (lf 90165456699414) (lf 64327135043605) (lf 64327135043605)) (lf 9445872513900345131228) (lf 8043708252224643252268)) (node (node (lf 12416622745) (lf 882782497342144524) (lf 12416622745) (lf 12416622745)) (node (lf 6241869901) (lf 7453367401470543560740) (lf 6241869901) (lf 6241869901)) (lf 3490079) (lf 9372026973210245202010))))) (node (node (node (node (node (lf 40134926082057) (lf 9372081032898448162936) (lf 40134926082057) (lf 40134926082057)) (node (lf 1531963) (lf 7231862344203410636812) (lf 1531963) (lf 1531963)) (node (lf 6241820701) (lf 9002902910864219226148) (lf 6241820701) (lf 6241820701)) (lf 3260709)) (node (node (lf 7674566190327676371080) (lf 10804871188) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 116561924391109) (lf 7453223274187839537166) (lf 116561924391109) (lf 116561924391109)) (node (lf 16644964520) (lf 1098986069003108394) (lf 16644964520) (lf 16644964520)) (lf 3211615)) (node (node (lf 160532187643941) (lf 141303082745898) (lf 160532187643941) (lf 160532187643941)) (node (lf 130305886822541) (lf 891802890870751252) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104664330421) (lf 9076897071433748742214) (lf 139104664330421) (lf 139104664330421)) (lf 7896017195049270280216)) (node (node (lf 7583703081) (lf 6125057697579801018376) (lf 7583703081) (lf 7583703081)) (node (lf 1098999269854716100) (lf 882796790993436694) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 2089087) (lf 9372026947921477763116))) (node (node (node (lf 614413) (lf 725157614727577612) (lf 614413) (lf 614413)) (node (lf 8389107741) (lf 909804095509184524) (lf 8389107741) (lf 8389107741)) (node (lf 6376087583) (lf 909818389160345638) (lf 6376087583) (lf 6376087583)) (lf 3326259)) (node (node (lf 1252030385236410391) (lf 141300398063638) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 40136939708425) (lf 1098956382188945422) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639371844329504812) (lf 135247849734186) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3178869)) (node (node (lf 26940786647049) (lf 137449758998578) (lf 26940786647049) (lf 26940786647049)) (node (lf 122609439695047) (lf 107756703268884) (lf 122609439695047) (lf 122609439695047)) (lf 140204444672215) (lf 9371765730346996776988)) (node (node (lf 29140480991253) (lf 9224119709167897591816) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426780905495) (lf 108856349179926) (lf 65426780905495) (lf 65426780905495)) (lf 2105599) (lf 9297996782744185028662))) (node (node (node (lf 112711552868493) (lf 891789700690919436) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819292319) (lf 891789697536802828) (lf 12819292319) (lf 12819292319)) (node (lf 14966972575) (lf 882796791933206566) (lf 14966972575) (lf 14966972575)) (lf 3195205)) (node (node (lf 1302685) (lf 1157533966891794468) (lf 1302685) (lf 1302685)) (node (lf 13490495625) (lf 7453376396575170412558) (lf 13490495625) (lf 13490495625)) (node (lf 17114685615) (lf 1062960569982206002) (lf 17114685615) (lf 17114685615)) (lf 3391869)) (node (node (lf 1342104577880981547) (lf 1107994370789785670) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 5436448841) (lf 909834881834975252) (lf 5436448841) (lf 5436448841)) (lf 9445854497302812229816) (lf 9371765736944066543656)) (node (node (lf 34638307680279) (lf 8707754990291166740488) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120901705) (lf 1107996566926999574) (lf 8120901705) (lf 8120901705)) (lf 3408145) (lf 9371909862027747311674))) (node (node (node (lf 113810124972175) (lf 141296774037518) (lf 113810124972175) (lf 113810124972175)) (node (lf 1548465) (lf 909805195020632078) (lf 1548465) (lf 1548465)) (node (lf 1810593) (lf 1062940778772971558) (lf 1810593) (lf 1810593)) (lf 3490125)) (node (node (lf 34636696838159) (lf 1157562554328760358) (lf 34636696838159) (lf 34636696838159)) (node (lf 59928551710789) (lf 9076861011850404134926) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846332147) (lf 9076689904751377694788) (lf 16846332147) (lf 16846332147)) (lf 7379472327789397770256)) (node (node (lf 1062952877763625100) (lf 6124949611188743929864) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 50033618231379) (lf 135247849734164) (lf 50033618231379) (lf 50033618231379)) (lf 9298289549712696230074) (lf 9371756731943835041836)) (node (node (lf 8120639543) (lf 8707502790911056789516) (lf 8120639543) (lf 8120639543)) (node (lf 52232909905995) (lf 909817289648717860) (lf 52232909905995) (lf 52232909905995)) (lf 3522841) (lf 9372081009808703979598)))) (node (node (node (node (lf 1188989886728962057) (lf 141296371138568) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11585104751533025091626) (lf 747674507313201164) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14832853205) (lf 9076707901557701165092) (lf 14832853205) (lf 14832853205)) (lf 3326247)) (node (node (lf 29139004497941) (lf 111059332055060) (lf 29139004497941) (lf 29139004497941)) (node (lf 1630279) (lf 9076536752677232869390) (lf 1630279) (lf 1630279)) (node (lf 1941739) (lf 108857154650154) (lf 1941739) (lf 1941739)) (lf 3440993)) (node (node (lf 12080971941) (lf 141303753916458) (lf 12080971941) (lf 12080971941)) (node (lf 8707854109071898132620) (lf 1125990074983677972) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135043461982617780) (lf 1098989367538106442) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 9371864807339775852568)) (node (node (lf 11879702673) (lf 7453223270889304653832) (lf 11879702673) (lf 11879702673)) (node (lf 134155184283844) (lf 1098969576328445974) (lf 134155184283844) (lf 134155184283844)) (lf 14093889002893577273406) (lf 9371765743541136310324))) (node (node (node (lf 1155085) (lf 141296639574028) (lf 1155085) (lf 1155085)) (node (lf 12684992669) (lf 1107962482066276364) (lf 12684992669) (lf 12684992669)) (node (lf 8523604047) (lf 1107976775717437478) (lf 8523604047) (lf 8523604047)) (lf 3359035)) (node (node (lf 1253401) (lf 141300800765974) (lf 1253401) (lf 1253401)) (node (lf 12101460473106039078920) (lf 891790796242960398) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 139104396091597) (lf 1108019656671526954) (lf 139104396091597) (lf 139104396091597)) (lf 3252619)) (node (node (lf 92919941079177) (lf 141300398178372) (lf 92919941079177) (lf 92919941079177)) (node (lf 122609439694991) (lf 129749620178964) (lf 122609439694991) (lf 122609439694991)) (lf 1144050661371822294) (lf 6420241643651337650206)) (node (node (lf 93091568025198314593337380) (lf 909801896485928968) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568621101254) (lf 137447141163030) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3187075) (lf 7896161326730020814902))) (node (node (node (lf 112161729937549) (lf 1157554856002420748) (lf 112161729937549) (lf 112161729937549)) (node (lf 17114325151) (lf 9224263826554996965388) (lf 17114325151) (lf 17114325151)) (node (lf 761937) (lf 9224254833649393369126) (lf 761937) (lf 761937)) (lf 3342661)) (node (node (lf 1794205) (lf 1157554857613033508) (lf 1794205) (lf 1794205)) (node (lf 5302231115) (lf 9076689875064563744782) (lf 5302231115) (lf 5302231115)) (node (lf 139654084772014) (lf 129749620506674) (lf 139654084772014) (lf 139654084772014)) (lf 3383707)) (node (node (lf 59926403964965) (lf 111061479604298) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436416017) (lf 909835981346619412) (lf 5436416017) (lf 5436416017)) (lf 68727731871803) (lf 7600842279266732589100)) (node (node (lf 65424633159703) (lf 909801897023062024) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384969) (lf 747687701452734500) (lf 14564384969) (lf 14564384969)) (lf 3522833) (lf 9372081006510169096264))) (node (node (node (lf 113260302041231) (lf 891801246435426318) (lf 113260302041231) (lf 113260302041231)) (node (lf 1515681) (lf 738668406630432782) (lf 1515681) (lf 1515681)) (node (lf 2105553) (lf 107756703334442) (lf 2105553) (lf 2105553)) (lf 3162451)) (node (node (lf 999903581619609742) (lf 107762944606250) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 100344827939107644646129676) (lf 90162369576980) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727597867061) (lf 9076707919149887209540) (lf 68727597867061) (lf 68727597867061)) (lf 9150359758868735950864)) (node (node (lf 11879702695) (lf 639585916695986184) (lf 11879702695) (lf 11879702695)) (node (lf 185823505596499) (lf 1126034055449444372) (lf 185823505596499) (lf 185823505596499)) (lf 68727732084829) (lf 7896107278036934131756)) (node (node (lf 8120639529) (lf 76968632680460) (lf 8120639529) (lf 8120639529)) (node (lf 12765696389844770185290) (lf 1125990074983727140) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3473693) (lf 9298140915524447191126)))) (node (node (node (node (lf 110512261243017) (lf 74775448076296) (lf 110512261243017) (lf 110512261243017)) (node (lf 1548349) (lf 747674509460684812) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 9003074047650059616292) (lf 16980353237) (lf 16980353237)) (lf 3326251)) (node (node (lf 1243022086335823893) (lf 141303619682324) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1468220762757857351) (lf 7453232281387094294542) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1925323) (lf 1126008766681628714) (lf 1925323) (lf 1925323)) (lf 3539297)) (node (node (lf 1324087980348211239) (lf 141300398063666) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 52232104534087) (lf 891803990382395412) (lf 52232104534087) (lf 52232104534087)) (node (lf 69827109511223) (lf 9076897073632771997770) (lf 69827109511223) (lf 69827109511223)) (lf 9150666008041444212760)) (node (node (lf 16174686353) (lf 747672307753074696) (lf 16174686353) (lf 16174686353)) (node (lf 65426915254355) (lf 107756703268886) (lf 65426915254355) (lf 65426915254355)) (lf 17114783967) (lf 8855392017465150701620))) (node (node (node (lf 5167620109) (lf 1157515273583230988) (lf 5167620109) (lf 5167620109)) (node (lf 4228341807) (lf 909804095509250060) (lf 4228341807) (lf 4228341807)) (node (lf 14967070935) (lf 909818389160411174) (lf 14967070935) (lf 14967070935)) (lf 3375425)) (node (node (lf 84628054252200188107210772) (lf 134151224066070) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 110514274869385) (lf 1107963581577969678) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080994218401956012) (lf 107757643006002) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3449251)) (node (node (lf 11342766217) (lf 1157562556342026308) (lf 11342766217) (lf 11342766217)) (node (lf 13893165199) (lf 107756703334420) (lf 13893165199) (lf 13893165199)) (lf 2039929) (lf 7896017198347805163550)) (node (node (lf 103366442524836) (lf 1107960283043020808) (lf 103366442524836) (lf 103366442524836)) (node (lf 135254830145734) (lf 108857154650134) (lf 135254830145734) (lf 135254830145734)) (lf 3449251) (lf 9372026953419035902006))) (node (node (node (lf 1171471) (lf 88520215674894) (lf 1171471) (lf 1171471)) (node (lf 1056817) (lf 9076707888363561631756) (lf 1056817) (lf 1056817)) (node (lf 1827037) (lf 9002902911963730853926) (lf 1827037) (lf 1827037)) (lf 3490121)) (node (node (lf 1286173) (lf 141298384650278) (lf 1286173) (lf 1286173)) (node (lf 129207314784459) (lf 9002920913168100835342) (lf 129207314784459) (lf 129207314784459)) (node (lf 1974385) (lf 1126029657402867762) (lf 1974385) (lf 1974385)) (lf 3506559)) (node (node (lf 90673421238059478307602444) (lf 141303082745938) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16174948559) (lf 1107994367903711252) (lf 16174948559) (lf 16174948559)) (lf 140204713140467) (lf 7527082324569524437036)) (node (node (lf 104465954168998) (lf 6051171644292049518604) (lf 104465954168998) (lf 104465954168998)) (node (lf 16711885013) (lf 747687703600218148) (lf 16711885013) (lf 16711885013)) (lf 3162391) (lf 9298140910026889052236))) (node (node (node (lf 26939175854093) (lf 1157554856136638478) (lf 26939175854093) (lf 26939175854093)) (node (lf 2105505) (lf 891790796242731022) (lf 2105505) (lf 2105505)) (node (lf 1982698) (lf 129749620244522) (lf 1982698) (lf 1982698)) (lf 3293523)) (node (node (lf 270353) (lf 108862456250410) (lf 270353) (lf 270353)) (node (lf 114912724082829) (lf 108856348950548) (lf 114912724082829) (lf 114912724082829)) (node (lf 1675407239156768820) (lf 9002920943954426413126) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 9371864802941729341456)) (node (node (lf 855780697969049742) (lf 639585919380340744) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 64327135158341) (lf 882795691481792534) (lf 64327135158341) (lf 64327135158341)) (lf 139105067180221) (lf 8043699245025388494892)) (node (node (lf 12416639129) (lf 76971317035020) (lf 12416639129) (lf 12416639129)) (node (lf 1126021967399051466) (lf 1062939679261081636) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3408159) (lf 9298276023513268551766)))) (node (node (node (node (lf 109962438312073) (lf 1098966828892192776) (lf 109962438312073) (lf 109962438312073)) (node (lf 4094074909) (lf 9224119711366920847372) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 9224480012531250675748) (lf 1826911) (lf 1826911)) (lf 3195187)) (node (node (lf 30238650343447) (lf 2818842646) (lf 30238650343447) (lf 30238650343447)) (node (lf 14362935495) (lf 891790796242894862) (lf 14362935495) (lf 14362935495)) (node (lf 68727060930605) (lf 1107996566926999594) (lf 68727060930605) (lf 68727060930605)) (lf 3441009)) (node (node (lf 12215189671) (lf 129753177489458) (lf 12215189671) (lf 12215189671)) (node (lf 114912858300615) (lf 1098969576328445972) (lf 114912858300615) (lf 114912858300615)) (lf 7986667575) (lf 6641602571436743295004)) (node (node (lf 168229171806259) (lf 7453232278088559411208) (lf 168229171806259) (lf 168229171806259)) (node (lf 47834326425623) (lf 129749620178966) (lf 47834326425623) (lf 47834326425623)) (lf 1056895) (lf 9298140896832749518900))) (node (node (node (lf 42334217707533) (lf 88520081686540) (lf 42334217707533) (lf 42334217707533)) (node (lf 8523341879) (lf 7453367388276404027404) (lf 8523341879) (lf 8523341879)) (node (lf 14967038159) (lf 1107976775717503014) (lf 14967038159) (lf 14967038159)) (lf 3506497)) (node (node (lf 118757994471560) (lf 1157516374705487908) (lf 118757994471560) (lf 118757994471560)) (node (lf 119310502125705) (lf 8707745986390446866446) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175161551) (lf 1098987168514752562) (lf 16175161551) (lf 16175161551)) (lf 3187075)) (node (node (lf 12416524425) (lf 108862456348742) (lf 12416524425) (lf 12416524425)) (node (lf 5436465229) (lf 134148203626516) (lf 5436465229) (lf 5436465229)) (lf 16712130805) (lf 7896134291938117009438)) (node (node (lf 134153036538020) (lf 1107960283043086344) (lf 134153036538020) (lf 134153036538020)) (node (lf 5973401625) (lf 1126008766681628694) (lf 5973401625) (lf 5973401625)) (lf 3383707) (lf 9298077849736501100602))) (node (node (node (lf 43432789811215) (lf 747686058359308302) (lf 43432789811215) (lf 43432789811215)) (node (lf 1564849) (lf 78068144308238) (lf 1564849) (lf 1564849)) (node (lf 1826977) (lf 8707773021182350671910) (lf 1826977) (lf 1826977)) (lf 3260747)) (node (node (lf 85837127663781805736230924) (lf 91270270304294) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 128657491853515) (lf 1098956382189273102) (lf 128657491853515) (lf 128657491853515)) (node (lf 13577380161132188794928) (lf 7453376426261984362564) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 6715326490739862650896)) (node (node (lf 846773498580074636) (lf 141304022384722) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027432081) (lf 1098989367538040852) (lf 14027432081) (lf 14027432081)) (lf 139105067163867) (lf 8043591158634331406380)) (node (node (lf 1107989974287311014) (lf 7231763265011608305676) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711884953) (lf 9224119724561060380708) (lf 16711884953) (lf 16711884953)) (lf 3408153) (lf 9298276018015710412876))) (node (node (node (lf 82209907429036952849072136) (lf 1157562552718147598) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 178125984563269) (lf 6125057700878335901710) (lf 178125984563269) (lf 178125984563269)) (node (lf 16712081577) (lf 891820483057057834) (lf 16712081577) (lf 16712081577)) (lf 3424599)) (node (node (lf 1319057) (lf 141300800765994) (lf 1319057) (lf 1319057)) (node (lf 130305886871693) (lf 137447140933652) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905641320629) (lf 1098987168514850886) (lf 136905641320629) (lf 136905641320629)) (lf 7895918115857467949080)) (node (node (lf 3288703017) (lf 747672307484491784) (lf 3288703017) (lf 3288703017)) (node (lf 102762089264516544363790356) (lf 1107975676205760534) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9445872513900345131196) (lf 8855392013067104190508)) (node (node (lf 16711622837) (lf 891789696731103244) (lf 16711622837) (lf 16711622837)) (node (lf 8389369947) (lf 882795692421578788) (lf 8389369947) (lf 8389369947)) (lf 3522847) (lf 9298276025712291807322))))))
set_option maxRecDepth 524288 in
private def p23075 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x98c0d084ef0dea2584285892109ca121c4b1813103b2238a37ac26b1b0209d42d385ad0fba16a43f1849f02ca1dea0ecc1d903960942365c27f1b1a041234ec0cd0f81198e2f586c90bbd19562dc86a08b5f035c0a4849f0076015442744df8b5a16ac24380170909136e2d585a70a6110263518654880b194c35b869e84a30944129c5ad0b561212128c2530b4e16b43db85a90f7610143d6849d04a21ec4146893112ae0de444a42518b5e09ec2d385ad0f6e10143d683490b521eec24e84090b561ee42ce827104d6136c01782f10cc619942da85b90d3a1b2c26f82510306061c2b987690e8e13ac277878f0c8b042c0e044db8b4e10143d684db000211bc13b8275011a1ea437a45af88d611941c44405880a094c393896105c6364c15182530b4e16ac2d4846b08ba143c28481a109ca258c4ab8921033618742d7864504fe24c415a8943075e0e743d94d9388d611946cf47278b4e16ac3dc85a90f7611ac23284eb09da1ec4385c2850721101626d800104a6169c2d687b70b521eec237846b08ca127c6d687691b261bd42028311005e01243938d9b0f62368c6d3870a9b47136c00085a70b561ee4235827704e20f2c6d5470b8b52169c3dd8227081a03dc2d587b90b3a1c2a6cdc5a90b4e1eec113840d01ee16ac3dc859d09da0f0c385c53d1b5e1aca202c5a70b5a1edc2d487bb093e1da46d684db000216ac3dc859d08d6119413b827104d609ec14287b109da0f0c202853d0d6616d433d8381018a1c2c0488d9a8f53169c2d687b70b521eec24e8253109e00f46c2872689b7094c2d385ad0f6e16a43dd846f08ca136c24f849d0ed21eb46d68da51b460c44017804700921bd439380f70312103411387a90b8e36be2da85eb01b936b62d385ab0f7211ac13b827103e236b46d5c0c50e1536962d385ab0f721ec41e185a90f7613b42d687b709b612743d6849f0ed2094c2ce827504d614f435a85b70b9236946c988210dea062428787a902d2042c2434da58b4e16ac3dc87b1078616a43dd84ed0b3a14f435a85b70b9216b43db84db093a1eb424f876904a611bc2328da50f520b1c18847a9805e011c37a80f70f51136e12985a70b561ee42d687b70b521eec2ce881d1b4a136c34f85b70d6a36b46d587b109da0f0c29e4dab8b4e16ac3dc8253103a36b416085ad0f6e369426d869f0b6e18444a18dab07961c2c00b874708fa04aa6d6c1ef03e21d1c00b870a9b57094c40e82c70b4e16b43db8da509b61a7c2db86b50b561ee42ce846b08ca36a629e8da789d60e4226dc5a70b5a1edc2ce84da9b4b061c0c48747002a1bd26d1c2530b4e16b43db85a90f760a143d6849d058e20726d0c1890f530d440404253891e169c2d587b90b5a16a423584650966094c1e183c70f621ea46cfc285071136760c4835109bd3666110857284a716b42d4848f096612d42d3846504ee09ac6cc82531b371c9c02480e284a7126c2d385ab0f7216b43db85a90f761674235827704e2103411385731b2e1b1c12981ef03e216d43a3870b0d3a031426f8017069a1ea26ccc5a70b561ee42d487bb08d6119427584ed07161ec26cbc227081a14f42b986b31b2b1b243634d9388de09dc13a8047011936462d585ad090d363e30581089b1b1824326c6890c99362e2de85e69b1334e43594d87920e213c0a688ce9b0b119413b826b01c5159624a85649b0708346934d818b5a16a424784b29a7b16b42d38d3c8b831afc2e04d7f835a04226bec3eb06d935ee2d3844508e535e620084211ae506460c8810b028135de12c853b0d2618ea6b7c35b1add35ce33380de9ab311742d38d5887f7167c1fd855108aa35cc2c64d7588aa34ec6b9cd510d151b362df86cd1a7535c627384769adf0a141644d6b87aa0e2a6adc355087235ac6ad847305aa0f541464d6d850a10541864d6b881e10441464d6989d234fa6b3c2d50675359631c82589ac70e843844d5b86aa356c2394d6185aa0c3a6afc1cd0e11357627285309ab70acc19d4d598676125c2674d5789d214ba6aac20d033d354e1de86669a8f16f434b4d238232075a11fc23f1aa5176669185d88d2716dc35a466788aa17ac364868c81b3351c06c45bb8b761a4c22a461b8812128c0ab82f10c361a543334d5383c6147412c8d3b0c6e354636786cc9a9f1b042ec4837832208ac0858835906e20d413c4d4d81fa350423582788c57037c0d885ed0d6e18aa6a5c4e908ed02f607e80bc9a93124423b4d478be209642dd863e9a8b23ac474827891ab165426748d391a6235413c4d4386de34de69b85d8910f221c4448278818703f41ee80c29a8303f4061462f8d9e18ba69fc49508ed34f624a84cc8b23167c21785909a77167c2c84d398d9217aa252c5a10b4a1292361c6730cef1abc36146698d9e19a230bc36d0b6319dc27d85b10d5516ce2d986168c1f16cc3074d378d8219c232ec6af0cb9182e2d9860a9a5316b42d48d289a6b0bf41464d338b5a16a413a826b05fa12cc0b080529a63346c33745d18d7e1742697c19d1a4a0db2696c6890ced19d634d86749a570ad42424d2985f612ca693c36f033e349633b86890c49348e360861e9a43024c44b4d1f8c3a180635f86009a3b06a40ce46238d36188a330c6890cc1346e35f86448ca31b0432846158d5e1852306c6c10c1934661a6818709b9) (q (ReplayFast.packedGroup 6 0xffa26dc0430d8e16a42d385ad100a089c20685ab100616743f584ed078615cc26d867b0bd61034079877b05da0e0226dc5ad0b4e0886048822087ff060409e848c830316b42d3816d0b6a0ffc3f585eb0bbe06042d385ad04ee09c423580c50e32023c3d0846f04ea039c04686f90f9a123426d810b00761e1a2efc5a70b5a16a44028227081a143e07980da87ff169c2d6846f04ea09dc073808d0df21b1c33d85eb0b522014113840d01e616ac401859d08ca13b41e1857309360ffc3bd8381007a09ec18880ca87ff16b42d3846b04ee09c404883fe89b7169c2d6846f04ea09dc073808d0df211ac138880d000a0ffe06287188303169c2d6846f04ea09dc073808d0df205b42da85eb0b522014113840d01e606041428043007a03720c0c5a70b5a11bc13a827701ce023437c816d0b6a1b1c2d48805081a16ac401859d08ca121c419803b007a1e1c065810b06221e8424d85ca82db16a42d385ad100a089c07980e70b56200c2ce846f08d6119413b82750bbe1acc0b687a10f621c641e581f1017202dc0008091011a1fac37c8003000a1d243e683ff0202042c3c3803b1b52060413d828500860d2c30d43ff8b3a09c413581c109d614f20b6c5df0b4e16b42d5880302da08863d8871883d7167429e416d83d603cc1e5808f016d039e2d485a70b5a20142d58803005e1ec438c80f5079607c407387a10a1e136c28785a70b5a05b43a087b10e3203d406682210f921b1406782390b7e1ff42fa842701d108862d485a70b5a20142d5880301ce1e8427782210b3a03343e480cf0ffa0ffc2a785708a1f16a42d385ad0b56039c0b687410f621c6413882630142027c3fa825103b614ac285850e8c5b03d439e40e781ce09c413586f5036d17862d585a71ab9146e35b85e082db09c4131816d03b6169c2d685110b56200c3d8871903e20f2c07a802f0b5220142ce80c70e56143c206822709d603746c4853882db169c2d687b10e3216ac0b6853109ca143e2d485a70b5a20142d5880308d61194138826b03760e2c287416d82da094226dc72b081a023c3bd8663016d077e31d825882db169c2d585ad100611ac22e816d0a360ecc3fa416d8b4e16b43d8871908d6117445d83b30f65039e2d385ad0f621c64138826b02da039c0dd85ad0b4e11ac22e827104c6077c0eb825101461fd426d83b281cf16b42d585a90b4e1e8431685a90b4e16b440285ab100613bc073462d8a16077e2d685a708d61174138826309ca077c1d9862c8f67028c3fa478b84e209ac0dc450f8fd6143c3d0416d8f662274451816d10b2169c2d68337053a13342478497056a22bc45a846f08ca229c18582e7008505b62d685a704ea098c02b816d02ee1e2a3d9c89d08fa22aa35ec5ad0b4e11bc6ac84d28c5b1fd4051825083a31af40e885bd0c591ec613b827108d603023d6c0f3084e199e33380dc8bcb1a542f247a9891e12d23cac5ad0b4e05cc267478f891e13323bdc22701bd172e2778d9881cf2494472827104c622e40eb80e68b7316e42e547698d9e17d23a3c48f099d1cf605d866301bd1ca62d585a90b4e139429785310a160e4c0e181a10e1f0dac37bcd250335171e138826303ad16be2d685a90b4e16bc2e388048d3b0fac6c146399b1a0a02315c93505ce254a314c3b10a5d18662d585a90b4e201c28d87f88b8f12843c445b78b5a16a413a826b02be12ea2d7c5ad0b4e16ba246c5ad0b5612322d7c49d09461e1a0ecc5ad0b5611bc23582c90909010e0218d810b4e16b43ee85a90fc6076424f877b04d609d40b0450f89de3482112c1231b2107666c089210086233c2d381d90f2a069c44a41d984e209ac0db41b1858e0a220d7c2830333363408341578b5a16ac09b848681cf072412840cb84ea010c2d38d810b521f8c2d687dd04d605a43bd849f1b0d010e6c885ab0b5a010c24240c98b5616a423584650712143a021c1d9005e04042d385a90fc616b43ee80430002005437b80f703120d4404085c70b6a1864064879502161dec24f822502ad03262d38043002e1c3c00a86f70b561f842d487e309de0322021c5a70b561f842d487e304e209ac02184eb09de06ec3ca404383b200bc08085ab0b4e1f842d487e308d609dc13880cb0dee010c3948053081a089c085879503d6039c04785ae81cf03cc315404384ee07646c085a70b521f8c2d687dd08d609c4021877b093e207406288950e1e02c445a40cb83b201cc065810b009d032e2d3846b04ee09c43ca85af019316ac2d387e103d616a43f182210b5a1f740c480f70202167413882630796039c0478729036216d431486c7035e032412c863b0b6e1ad429c8511019a1f040cc81db04a103262d385a90fc6167431c873d0192032c3e087d904160ffc2b846398b4e08e434e41b18b56169c3f081eb0b521f8c11085ad0fba062407b859d0c72096406687c1018e08e439e40e78b56169c3f083cb03d616a43f182210b5a1f741a8818901ee076401781010b3a117413b8263036218a42da85c70bbe18e403e80b704b2015c07380ef0e791c9e237827704ea005404641d98b4e16ac2d6846504ee09ac071872903b2121a2d7c0c50e1d07662d381d90f2a36042d487e30b5a1f74237827704ea042c09e877b011a16bc37b46f58b5a16ac098848683b336042d585a70fc216a43f185ad04e2) (ReplayFast.packedGroup 6 0x1404082af0b9e12ee3218658891b169c2d4827704e211ac062871d019211bc23282c907221f3c3f680050122203a229c5a90b4e114c3e7846f04ea09dc022808b0df603242d485a704ee11ac232845d04e2031438e80cf000a0e2c1d8880110361fb41b387f888a70114235846f044a169c2d4827504ee022c37d845d04e2098c062880f0e3a000c3a580ef11021af43a1809f1a461eea112c0c90b52169c13b846b08ca09c413580c50e3a35ac0dd87ed01261e8a02ac0c90b52169c138826b0e5a024404787ed0f460a140e0810b00a901162d485a70b56201c129848d04a613bc16380450b4e16a422986a10d461ae42d588070b3a08943a58017027a1c741e584df0a79114e065859d09b90d2604884070c59011600080c90b52169c2d58807019609dc237846b08ca09d4229844f06a20d2437d87e3011200540098047008a00bc3a5871d0f121cb40f782230c5a024425d44ef819616a42d3818703121d2c00a86fa89db03242d485a708d6119413d837d0975137e06485a90b4e16ac403846b08ca09c413581c107221e8c27887ec89770e443f641eb8d4a060e34a85cc82d306241a8807c819313ac2d485a70b56201c2d6859d04ee119413580c904a6060c071872d03d61c740f883cb0a7a1ad435b85c90d3e05a4393848682d303cc00080cb0b52169c2ce827504d61bec00c818906a2367409e8169010107ae26f80c8830703242d485a70306137c38e4183805e032400084eb0b52169c2d588070196167407a81f1079614f435a86b70b92060c6d086fa830716ac06482530b5a005424341698076126c0b487888193094c2d485a70b56201c275827704e211ac062871d03e216741e5853d0d6a1adc34f84bb056a36440f582990fce032c1a180c90b52169c2ce827104d606dc0858789030613720f5c5a70b5209dc138846b018a1c742d581ea897716a42d3827704e211ac062871d08d611741d885ab0b4e07ae0f584e50a5d07ae2d485a704e2098c0f5448d83de07c43a580170e3907ae0ed81eb0f75073e2d685a9039e010a15bc2b7051107ae2d485a70c3207ac3fc43a58d2a17c2110c4e508ed07ae05188ba83030a14188416d8b7a17fa073c5ad0b4e1332065c5a70b5a039c0658d850e55032e07385a70b5a11bc13b827504e209ac131816d019602346a686f90e320604021803d101a02c441741cf897616bc42741818b4e16ac2d6880304ea098c13582710196353438c846f04ee039c04686f9044216a44028181039e13b427787eb0f4235b43e6848d000a203401d86450f0d073e23780e704421194187849b0b4e16ac2d6880304ea098c13582710196353438c81f1079616a4402859d1b2d060623780e704421194187849b0b4e16ac2d6880304ea098c135827102da032c6a6871903e20f2c13b808d0df216a44028227081a03cc2ce846b08ba13ac2b986c70b6a1a3435985390a220ecc3fa83a1074a213440d807b08a9032e110816d0b52169c2d68805044e103407385ab10061674237846b08ca117400081810fd61ec438c83cb03e214ac27581cf019635b4187849b0ae61b1c2da86b30a7214441d987f507420e9c14f8940839f03cc2d485a70b5a2014206822703d60374073827504d601043c3816501ce169c2d680f30b5220142068227000207ac06e80410f0e0b8c3d887190b56200c1e581f107fe023c3d0852b09d605b42ce827104c6126c2db857302161b1c2da86b30a7214440ed8251023e07340e788d68a5716a42d385ad100a103411380010f621c642d58803079607c429583fe83d716a42d385ad100a103411380010f621c642d58803079607c41ff81eb09d614ae138808f0f4209ac0dd41eb8bd616d435985a70b5a1ec438c85ab10060f2c0f881ea87ff03cc29541818b4e16ac2d688030b522014113840d08d609dc1388180844316a42d385ad100a089c20685ab100611ac13b827107fe000411087eb030306042dfc3c301e607c4048852b8176198c06d422187fe16b42d382210ffa05b42d685a708d6119422e827704e2098c06980c107121d0438c809f014209443fa81db076214ac23b82b705ae0a221ffc5ad0b4e08843fe816d01ce11bc13b827504e209ac131808d1a9a1be438c80d30e82027c05082510fea076c295847709260b6416b81650fca01bc02185af00be21da110c5ad0b4e088421087f508d6117421187e504c609dc213874101de0cac1d842218b52169c2d6880504421f242a783fe8443088426dc26b04c608521ffc2cb0b52169c2d68805044e10342d588030b3a09c413583ef0d0616fc362857109d613bc0dd87a084430f840b685a90b4e16b4235845d04ee09c413184990ac213a40ed83b304a21fd4051818181821c620b6c5a90b4e16b4402840d02da16d40c0859d0b56200c36383ff0936172c3d08227044215ca1ffc3ff01ce20ca1ffc3ff0b4e16b4073826b04ea06040b4878702a2055446143ff8b4e16b40c0816d0b6a1b1c2d48805044e10342d588030b3a172c2b987a1044313ac3c54181830236042d685a70b5220142d58803044e05b42da86c7081a16740c0849b0ae613b43f584eb07fe11ac232870a83030ffc0b685b50cf616a42d385ad100a103407385ab100611bc2328181062209ec14287eb09da0f0c1108380830305b42da846b08ca136c1c48181058e))) (q (ReplayFast.packedGroup 6 0x43a396caad054e25c2395c13d05821a6a393c393054106ce1d086ce827704ec0d9810e8e3b0dac38cc2a30e170e4c14f46fb82620472192c2e705050ae62b485610452161212fc1f90a8d078619282b9053907760e6819e827f078412e81dc826704fc2a3411b84be09b40b7813303b6046a37cc16f02660472367c37b06d51b260e686a28d8f0b1c14546c583e215ca360c2b105391afe15a829c8d6f1a4c36946b58bfa18c231bc6370b9d1abe15a829e8d530a2c14483cd082a11ca353c3d10a8d1a8e0d4819a8d43053c084469f8c8a163a34dc08300391a660e186978246047a0fac1f503b51a562e7840905591a460d5819a8d1f0d7c045468d8bbe1872345c30505191a26173827e8d0f0e741d08b788d0b0b9c1bc82828d070e4c18982a08d0334b4304467f82e6047233ec337053919ee0d386628cd70dec0d5870e8ccb0de432146638336196668f81088caf048c0b5811c8ca712546b846458b761b5a321c36b0c8334c414144f389e606722ecc19b0bb202aa246c3c9091918fe0798d7281b303cc06c463d81e635e21fdc23b07f516fe20087ac86930f141a444bb880e16fa201c3c50975024e07a8092818b100c062453b8b4614ea06ec0f301b9037e07980de8b1b167c2c6458f8b3e163a2c4c59f0b11162e2cf858a810303dc040407d81ee01f226cc5a509b102ee07a80ba817303d405c45718b4215c2319c6430c6517ce32185f28c771a5434046358d2a195a2fec6950bf9189e31a86268bbb18d42ee45d58c6a17522edc6890bb5174e34485d28c6f1a8c335461b8d46199230cc6b70cfd184635b867c8bff1adc32945f58d921a122f8c6cf0d0517ae34d86a88bcf1abc34c44358d8210d22e1c6c10b85177e35f86a688ab1a5c22a45cf8d2211522e6c68f08a9172e34684548b931a2c22a44358d0e10d212cc63f04b1171631e825881d303c407440eb81e203aa03fc0f700fd14ae24c852a8383110c0e04277887209da071c5a901c5042e07f810a807f03f401f416981ee05a205bc401016d16f62d28d9c8b6f0f546b7419183f60642046c0ff0119021e07f8086810b03fc042408b81fe022a044c0ff011103be07c80ee8b6b169468c40bf81fa02fa060c0fd018116be2498d288b0b16a42c245478b56151a2cdc5a70b35160e2d485828b0316a42c0457f8b5215fa2bec5a90af90bc607f82f0825704ac12c863b0d6e18422b9c25908aa351c320453d8c6e096229cc337054107660ab81d88a5716a42d383f509d21582081c1a90205137e232845d07ed094626f84dd0b52094426f854d0f6913b62d485a709da13743e3854b0f8913b62d485a709da1f0a283c507073a0e9c458450792ba0e7c45d44ef91c2072c48e44ed8fde15343f844df8b5209443d2854b0f4d13762a8854f007513262d480430f7e152c3de449f8fae1f5424f8776897703cc04881ed0175123605d82ad0976179a208c50108ed0bc61b28197011509de1a98d66844b0d6c2088472839f169426e41c181fa03ba085c3630111038e28384170b01036e07d80e2819b064c0b240c9879e10fc1aa8472818b09f41a382f0816f03cc10d80da81270efc05080b6808b06a40d68b38807f0f4c060403b807e00ec02b85a90b4e032c049800101061bec02280f703120d4403f872d0b8a033406380cf0d9e1f2c3a188010bea08e421380ea81270324138826b0b4e16a4235809308ca0e443f685ab100e12342d385a904ee09c423580c50e3a03244108897016222e201fc03f000216a42d38d8502161cb2022c093019216a42d3846b08ca09c413583910fda011404a84c88217024c06485a90b4e16ac403827708d61194138826b01820e440dd871d0fda1e8c203821f0b7d00fe2d485a704ee11bc13a826b011a1bec085803f0382059201fc5a70b521f8c3c4803f039d07066c0810b88de024c01d8465061a0c44249810b0656039a085c1d90127024c022c0c90b52169c2d5880704e209ac44b804509d9024e12982c704490116064846b08ca0e2a01dc03b008a094c16082b5019216a42d3827708d61194138826b0382031426f83910f461c7444b80930fd9015615a8252807701142d485a70b5616b413b846f04ea00ec37d808b0582121201dc04500760b0401d8073027a007201dc045019216a42d385ab100e11ac232827104d600ec01780550f9e042c44b82b5072213b63f6848d89e21322085c5a90b4e00bc02a82250f9d01562d385a904ee09c423580c50e3a03242d5880701960014277882109da203a01dc5a70b5209dc138846b018a1c7408080c908ca09ac071848d0e5a024404787ed0f460e4402a803b0f12042c6c8405584f616a42d385ab100e032c1388263101a13bc00187cf0e960a1441b81ce808b03242d485a704ee11bc235846504ea09c4135804501161bec02a80c501c61c74396848d011e13260dd87a2891b20bc407807510a901562d485a704ee1174131805501de1d0a229c2fd009901562d485a708a61cb4017846f04ea09dc022808b0df616ac40380cb08d6117413880c50e3a123413d84ef0f9e14ac001874b00aa2154445805d00be1e343f3847d0676132444286f51a6514ae02285a70b5211bc13a827701161bec229872d091a11ac06585ab100e00bc13880c50e3a09ec27787cf0b5a203c02a848689df0f2c1a8818901ee) (q (ReplayFast.packedGroup 6 0x217219dc03b05d211d42d685a7099e1f2437a88c285d300ec24b847685cb0a0c0ccc64d0d55064669686aa83071a041b6415783320a0202ac055129a034601d84970f8d0156489803b08fa239c24b8795005221fa027c2fd0361010e091810e807700ec0ab88a28077010c02a85ab0b52013c01d80d10fed0156027803b09da015402185ad0b5612743f980d1867634fa027c055008613b40c8818308d609c43e78d41104a013c058889a809f16b42d585a90e2e127438d403b80760e8424f804e80770e4c0c8803b0732257c22e895c807706441c980d109da015401d842b009e0ba4172859d0b761b5c2c440d19016117440440558306057c237846500aa034222ec5ab0b4e355a19dc46b08ba1f62068c33b1a7a16ac021846b04e2060c26482b71a821c34144833b05321f4c05080d10e75132602185ab04ea09ac027846b08ca09c4131802d11e624141c4888706f21f42250c3770c85010e021833b009e00b444484a10a26243a250c26304d609c413a8d45120a16ac2d384e90e5214c4297890903860e4c335449f805a24121c3c08300350cee02781910fd503462d485a701a603442b241cb81ba05a42dc85ee8087060c237846502be13b4021805580aa0c2a021c03b0085064602784ed06760b9c0c8846f08ca057c0c18055061615242d4845d04ea09ac0b081cb0ef20e1c0a783f709b623321c3c33b0396013c27682e708de11940af818300aa0c2c2a485a908ba0fdc26d8904867709d40c1819109da01542a4804f02be119422e826b04c623141fb892f122e08540b088f307d608340a7876c8397064413a8183009e13b4173846f08ca057c02a830b0086152c2a4845d04d605841fb849e832313b437a81cb03220e1c19d856d08f6239219dc46f08ca057c0c180550616013c17380430b5616a419d43878306015423d88d88323072c37a84ed08de11940af818300aa0c2c2d685ab090a0b042438549009e16a4235845d099224cc2b683f7070e24bc1f587d70ff61ffc3f484a109e21e0c0c8879e8993013c0c180550b5a16ac242848702460a8c237846502be0c2c27681cb05ce1324237846502be060c02a830b0b5a16ac24282c10a92013c2d4845d104215b41fb881b09b70fac3eb44c985ce1a2432385c3001e003401684c90ada2422264c5ad0b5616a43ed84c90fbd09460f883cb04a113260f883cb06a20624128c53b039e195435c41cb89da060c37a85c70bc211bc232815f00aa0c2c2a4804f0b5211741fb81cb07d6137c4ae804309de152c3d541cb83061bd42e385e108de11940af80550616013c26d84c904a20b9c31588d90396245a26dc54909b513b6027815f0fd9137e0af895705ce24ba1b4c68306d10cee28987de8307060c027847d0fa9060e027827504e209ac13187a9009e00b4237845d03060cec3ca849508ea244c47c84db09be11ac22e83b10196141c27641838306098c138826b04ea055c46941838b5a16ac24385a709a6039c08c84750a62055c3f188f882af00b4027c8ff0306013c0128848809f16f40ab88190dea23242d685ab090a0a8c243812302be254447f814f020a180c2e1800d00e609ac13a8161009d060e2de815710321bd446485ad0b56121415184870246057c4a888ff029e041430185c3001a18142f3846f08ca0b8c18784a7005e0d440c481cf0d4a060c014807c8b7b16ac2d3827104c623742de87cd08f6254c19b80e708ea075c29845bd84ea098c0bb85ad0b4e133c46e827504c605dc2d685a708ea1af426985ad0b56169c23d89530b7a14ba264c5a900861f5c2a684c8893f16b42d4849e8fdb00b448347eb805a244a3f3c6930b991f96311819a8fc711e44874629805221f2065c5ab0b4e11ac22e86288077032c24e803a8fc30bf416e47dd82c2012a3e7c2e3056e1f3a3ecc4e907651f3e4aa82e7126d199e07982230082199a2d7c0e904a705b422a41d9825e04320afc15f0546094a0afc5ad0b5209d413581d900aa123c25a84b3060e057c37a85af0f9e1f5601688f88f9f09d4138826b04c611f43d4c02d11a516be13a81d900aa09ac2d685a9091e12d4259830702be1bd42d787cc8e8f06b408341d98b5a16ac2d4846f08d6121c24281230e8e0764164813d091e360425a82e302921ea436588bf08fa231a3d4c1d9125211f446c47479b020b8c2d78747125a00b447947478b5616b424387470dea048c2d487cf02921ea23e7c5af0f9e1b2c01688c88f9f1b2c46147cd927a11f446e47298b5616a4272850906e2241439488ea8e8f1d1c2d685a704ea098c0bb848f066e13323e5c48f08ed1f262d685a704ea098c0bb8331099916be2d784930f8f16b42d3832909991f1625a8123029204122dec299090907ae2de81eb02d11f0e1b8828c8f830fac1b747bf86260b4a3dec47d11a51eee2488d708f73124c17f82dc8b5f16bc24985ad0b5616a4237846b04ea09ac24284b50966121c16482ff027a057a3dbc39f0cc91d1e2d685a70e8d1ed624982dc8f67005c1008d408f6321a443584728f5b0a8c24447a780e201bc0c7808c8f4b02bc00f47a382621bec08f810f03e609140ed47a185460a7a3c6cd951ac91e2e1d0836a8f13070c08f47878456062c13c477b909a212c13c4777892a05c446a474b86ee13ea3a4c377163d1d0e1ec80c08e830684087473d827a) (ReplayFast.packedGroup 6 0x126117804882b7093c0ad412f899e04ba0cbc365032d1176102845c8f670f743d947e9840203023f3c231082e160a3f1c4e1090d1f7e1aa828882df05bc09047dd878e14ea3edc4130b011f660ae810c831b05f40e74119831a091408c81768faf07c429d47d5891e08822d8c1a90b620daa3e9c4e109091f4615a82e88ad3164c2b447cf86621af23e6c33105c11b161e586c48f93124c17f82de8f8f03e407d80d48ed700143b5472986621ca23dec13d0219077e0f681de8f6f14fc24247b58a7e121a3d8c1f1079635da19dc26908ce0cea3bcc7790a8d1eae32a83b683bf000c0c281df01751ea62d181f107961f9c29d479f826e047c00f848b03ee11723cac27304d203ec07f87dc8f230a7415082a3072616aa3c3c0f501e20e7c054478387b235023bcc6530b35036e1dd842908a9012602480da8327064c046476d87060e14073473f85f60b7a39dc14f0db909760e083d304ba0302071c15d0b8e0c1c25b80e309710b6e17e82da8e1b193c33c83790d860b4414142b989320ae2361c37906d91af624b82e08aab0db436185548d6b08e410786b501d5059e0b384730d791bce15a848888e703fc07c806f00da0cdc0b984728dbf11c4233830b0dbd1af637081678de6059c16a80ff01f61af2379c33102cd1b7e07f80fb00991afe07d80fd0e02024438f416782ce03fc07d82d70e521af6026849c8c0720c401288a082cf059c379860305ba0b8c22f846d07661b7c35e82a10d7e073423c89188d7f11e445446bd88ce117c35e80ff01f6114c23684710d7e1c343d8885710a60e8433247398742349a379c26f04c2076a36fc72910f600a448646bf81fe03e435f86f300b21ce235fc0ff01f2016c03186de8c0703fc07c806f093b1afc301416784420b7417186bd01fe03ec1f0816708a6127438d829d05420a8c1c9836f0cde346c13f856588da117c23884670f6200a4477449d87c21af416e82e301fe03ec0b384530aca1ee407c806f09391596491856512291c9e2b68616893b03fc07d845304de09a41398261009606ec0b0810f0262127401488f71142221c3db88ee893b21bc3b6885e82cf03fc07c849d00de1cec0b386bf804a008c431449d8e361cec24e885110621afc15083930f051afe137826904e609840e181c910720a7435f811f05462104091813106ee1c9c41a449d88da117c2388467004621e442b849d0386072442f829d0d7e047c15187b1024604c41bb885b0e4f06a40ab449d804621e4393866b10a5059e3bc882710a220c4011846d08be03fc07c80fd073e0ec424e878302ce027c02d873e8f0719ac4154779908a008c437476d90f2215c429839f039219aa39dc83f00462192394c0ff01f201ba38dc0ff01f20cac03747178ada0df40d684fa8e230494365470d81fe03e407d870c8d7b1af407f80f901f61bfc43a8903004a1c34137826904e609843bd470d809a0b5403746ff8052240a370c6e10deb00b401588628dc323f401488728dbb19640ce46bd929e00b4481447388e609bc134827304c21ef447b4473805a11ca354c7690bd1077e28d81de848310cc12080ea8d070cc4037462b805a2302314c53f0915184e11b82588c07209c014883c8bc314c425e84848b130d642c441f383f607cc08f45c782ba04422dec2c1053916b624381ff09fe06ea0b3c6e1013e1b720b1c16304ce059a1dbc18906a2073a1dac3b708b20ed20adc44901dd05660ac815b019516ae1b58d310501134e19582dc89a30a8426884d3092a11aa2d4c4991a95169e24b859d86620b720ecc39f06d504be09786fb021e076401dc11f048a07cc01d41f9826207e408f4589831e01a4044456586ee13222a5c5650ad2139c2c245138a260b72296c13d133114ae21b80e7079e0f341454513851a0b7c14483d50872103c1aa80e6837b0a741508437037910762b684fa81b7107406d450782e60482278c10d0456043a007c0b1001d13be09b811c837b0f3c0de42b385f20acc07344ed848e137e22180ee89bb0df41404299853214ba26dc1310915133e07f80fd025e0062264c283093f34c41b6449d81fe03e407e87110dba017c37f4473927211f446d40e3845a12bc071828c88df12d425b822d08361602235c441049214b42cd446585f61ed20cbc197011911761ef80c08677160c24a8d710b090ba6183828884f31384268427580a601340c9808a84d7123c184826389c212da112c13503a6047a01dc03b0f0d06fe01d86a8837b00ec11240c9807603220afc03b1ab5039e01d8472819700ec13c4055837e09940de403b819600ec02a84990f8e34f419880e708f200a443840e78076015469e8331019614ac31440d1829e040a065c0cb01a223e2065c055051e11e448784e90195015601d85ad0b56015417484750f8e039c189815f09ba098c47c890504d60dbc33884850ca209c6151829684d7098c174890508ea00ec3e388f9073e228a131c03b05d211d40af8055041a039c198802910cd057e17484750076039c198815f04c6241c014887684c700ec17484750b5a169c26787c90f8e01542d4827504e209ac131845d11f21bd423c833b121e139448481b9042a35142b681a90f21117617484750b5a169c267816b0b56121c091845d029e051c3098601020911762d6803b05d211d42d384cf0f921bd407383310052)))) (q (q (ReplayFast.packedGroup 6 0x43c08886b50246052405381170956129c25280f5046e15c40be878c84831efc3078b3b039211ec5b0824105332d7c1bb8791066e094e0148a66848335a427282990a7e0a841c9829d05462cec3c8837106ea0dcc2868509034215ac0cd8b63111e223430f86250c4208346c18d4f0c9a19dc2a983e9015a09fc014824105d6094a307c7bf06f21e440218337028b00a4558404383920c243078627033e066c0a281a10086045a3dfcb2b0f7e31cc441c1c90612189c34847bf88f60de43c88c9d193e0a662728477097e13143db853f05310aee47f82bf057519864a686610596220a330c94d15de25342688b09160a0b9c0e4847b161a35a458783eb0cc208345814661833e349c31283930cc21efc150495189ca14fc297494d920a24f24a1c1ab0e0d25060158a6e927b13441bc8791066e245e48b802d00562a0248bc8e3150d134648284d1122d24de09e88518582249442844d1920a1344499cbc10bbb00b45ce44d189a224142ee48df892e237a482c497120917762ee8931005a24ca2eec5dd126b3314395c02d18e917760e4847b0fee00b401381f3145214e419b872b07260a744d882a301621a2405585dd0c9d1fde6888c991ad200a40128d1315a6294410685390e56067c1c989cf0c3e02c43fb49339852240c01d47e78a7e044428687e70a1524c64a7803b18b913462688c0d125f00b45f4492d8ff20b041c3492985821e7a492c45d0915248e23d8b6091e70cdc2de46fb80522a1a01dc6fb0262043c01d810c883b06ac20e411d82620472441c8830fd62c22268c8cb0fd507ce016802b1545062e19b817309a2141a08ec10f021a13c408f811d03e6062c0b282450dbe05621c3c8f3070d1fae24b87ea924306ac603491d866e29ca3efc3790fbd239e1b78d3104fd0c261bc871c86070c0c18442bb81061fa402682bb11cd24660168c5c922f2d6c489c02d1659243e0168ca29037182c313881a921b0df459649098162026a483c2e304fd24163f5832902ce0b8247fc3ad11fb0cd415048f984fe0a8c33e48f387a61fa246fc8df0fd523ae17188e491cf0384073485390a62062199c3ad06660a82472c3f505bd238e0148be691c3009451b48d586f223521b4c36905a5237601488db805631ca46cc3790f2a1aac38b48d78106013246ac3370f21233e1c98538919b00b459447078cca0a0c32785d50c4e1c1a413c827131906f638d81bc8e3b19e4327871c90a70de442948c98cf6231e49d86668f2b1934696863785061f5c1b643198c6e0c62269c3290fd60b7423384710f2a0c42195c2bd07560a7a15fc3ab057d06f6269832b037923161bd836c918700b45ca48bf805a31ba250c39f09411a6e51b89bb0d362ac245dc02d17c522e60168b96916b00b457c48b1805a2d6a457c6270212050c0ce48ab8d26133a454c47d1631229e09b867e9147066c0e48c28806f06b41be809d006e0a0a15cc2f9057122761bb81d89137174430e4897866229ba444c3791111225668f819c91170dec0ec480386ee200a444c3771661221e1bc8804910b0f541ec8386910300a463a487f80522fa243ec3f505c121ee0d381068f4b048c3d24879834e1fc243bc47d170d20660d388188d43069c350487380522c9a3a5c56d0e951b2e057809a89470ddc251401b8036006415181230d9521c60d5809a90df11e4561486b8d021d1a434c2a709b9219e153880b86ee202a432c2a706f2202e40582808fd3020c1c387e90039218e42d80188f6306b43d8485f86ee0de45aa485d86621ee242dc0bd01820f7400e4859879a0e2242bc45708c20ec2184c30901cd21560168a8690a71934696871d8e3a0a02347c04b0d1e014a428c2c1003d213e07d80ff009521363128d1c9093066438b484595a600b4551472787d61c9a302c1090956179c30248418c4e045241fcd2506d520f623e8ac8819f033c029483988fa2a12126c24d0a6120de0a7866283eb04840fa811c8fdf04dc08f47378fda1fba15fc2bf053d1c1e0cd80a3013515862c985608dfb1bf439b809f0e0d1bf605280a30df91c1605f8704906b092c077418f831e022a410c82114d6069c55a483388f22b62418caaf08f22ada3f2c1070c0f1f94303482f882615f2415c0d700a5209e05e80b10e0920963058627101d1e2619282e70c9e1e240d74821835206b4530481d826e1e9240dc1a9101d1e2631387888d1b1a3427d48198c121894407c789020d20360168a9a9017192c33a81d8894706a41b585b10cde180468d810909460a0a404cd370155200e3268d2d10051e2609187890335201e09b801e900b19e4327880386d60a541404801854e0a023ffc53709f10c86207841505bd0bde19082f705b91e8632787a08ffb2a1c3fdc02d15011fe6160829e8fef353c05547a18f420a021c7c64d1a5a0a0c168836c822b04540cd438d871e11841c647f5952600b454b47f38bd6181a3f8c20d0e751fbe534837d15bd132616e82e105c60f8426447ed86ee0de453547d787c21f5a3f5c32905ba06f60de82e08fbf0ca43c847d785c60b7a3d8c09d1afe035c0a480528d8b03d4362423f8b3e08fa3d4c0f50f61077e07b81de8ccf102c333448d81ea12321fdc42507f50ace07a87a881b70d0406d42b185620aca39fc3530fbd133e1e587d684f3124c39f424f891e09e2117c1f70181) (q (ReplayFast.packedGroup 6 0xcdc0158a708a1b0aec0438afd08f62bc2252c8a10f410aee45e8646837b2e840148a7c817f069c4124087920a06f425280870a1a02fc60681a7057631740e4819b0c3a180443d8123024a21444e742bb894a021c05f81171a1a183c68981bd0a1a303464c88190ba6069c4a7820d0dba00a4012814915a6294447f82bb139e02c404b80d706560c0c029451f89ca06ba286c087037a129428880bf0a1a31740e487f68a1b044c49840bf810e02fc24787cb0f2207ca05fc117121d021e25281bd010e02fc382850d06f2069c18487070baa182c171809d0212010428f4713834e066c31383088e0b02fc04384a510a6143236dcd2d0d8502fe0438d69094a0de40de80bf091e1f543e5802d0056009c3c8826b15021c3438385d50c160b8c4ed87b1154d0cce00080b10e0909ae0d381ab151907862478790817f045c05f802d0056009c4d98aa5125a28aa05fc0bf022e02c4016802b1856072440440bf822e214c0168bea810f06f425287bf1186021c05f87d5126e267c44189d0817f123c3e589370f2222ca043c8c30f7e12940de8087091e1f543e5833306561e440f086e101ce02fc1358c2711063272135c02903d700944f140bf82ba09aa043c1bd094a009c01583790162000408b827b091e1f543e5838d065613840f08791017e1c4c0f586db010e022c09c87d891871efc45ec4d10f9522ce016802b12dd134627084d0903f207c01d47bf894a06f432387be9147068445147bf822e1efc64d802b022e23545524809995a2a941f585390d860e4c40448a38336210644d809a8f7f045c016804318bd12963df84a511221faa3dfc4a5165a129445845358c4e1c72252c4a5120a14d23c8c3370a72138429484cc8a6b11dc2728299165622240158791066e297a14cc02d05310aee47f82bf06060aea252c48f092e045c2524483890614d22eec02915a912965ae802d165d06f625287bf173a17740148bc1037a29ea3dfc117091e2f2a307c4e91a9112966b4860f08ee139448287bf10820c2431384a5178a06ac0ce820d1735210657c8afb06ee1e44015833714b51efe5e4802d1745183e23a87cb022e22cc30787eb1785183e08b860e8cbf22f432f47a180762dd232fc03b170118c65e1860f805a2e7a303c02d1841142e0158a9a89a72e0c0e68c2e822f183c2698117126906be29f82410a16105c1c441538c0e21ea08bc1af02a6045c26986311932069c0a787f10cf6344c0e6865b9ad23442318c4d302a600ac17381af022e196c31881a70c16189c35088a28cb70b9c08b81af034e2094318c02d0c9e23e455144d382a606bc1ba84d3066e18c431dc8dd156118c6015880c89a706bc1bc8117034e134c38382e305da0b9c184851f834e17543058627013a04240cd80d7029207240298a1482a724cc0a988c31751054e08b81af034e0de414783090baa182c313809b0d4204240cd819d1736054c11a82e7123a196c1078665084218c428f83bf0c760ea2269c11710a606be0d78b3d035e134c59281af0cbd1c664828b3a8cbf00b40148b3b037a2982269c1af092e125459d891d168506be0d784d3120a2d6a269c1af12250dce0ea80ca835f06bc23d81af022e197c1b984d30742128c59844d386e62bc43d08afa86e71c6423b84e706e6197c08b8101093609ec2698b2a86e70dcc32fc02d0c1e1efc58c41af8cbe06bc420865f035e250e0168b32908324145b041af88ee13942748117128606bc4a683770352128c1c9829f05460a040ab88410c9d25364828b5e835f045c173891d16de0ddc0d4838f035e189408a494388ee13942748943123a241458c8b5f0f430ddc3d0494396de0ddc3d08b228c1f09ec24d81170202183a4a0c1a90fe1197e32f8b33127b00b424b8b60923b0fac32d465f8e32125c48e8b2b0cbe2476016891d0f2200a424b833714cd247608b814f005a11d41b88377092e2be45af81c90cc6068412047a1822e06a4251882507261e82473c1a11049223624b8c608e33223432f84971655197e32d83eb092a2cd232dc2e7111e0c4c169865b0cbe346c33a827f0e320dba447c29d05420a8c1c988e6911b00b444684971631223624b87bf8052299c3c6c3370cfe062c240829c8e370fd41d082df05c6199235ac029151d183e24b84d2822f241408b45ad8a7e14c226aca7100522e0a268c03b026209a42d6810e822f134408b84d5093609ec30786b5023a1bee0168b108d6b183c24d827b023a2c62330c3a1107e0772307c60f0cc20dd419b802d00562a4a344c3791285183e30786618936191e13d811c8c1f0dd419b8a970052309a306c49518c915c61ba83371281135649e84d5127a2c22286cbe706ea0cdc37d44d5805a2c0a1d9c4e50481045e0898177022d0dd61bc879082ef0ca424b87eb054211dc130827308be11b438d8177076614a426a40e181c209d208bc11709a20dd4253caf9005a2bca1bac375094b0de40158791005a24721bac3790f220cdc1b4ca7900522e6a120c53f0a19045e2688661048200b433084d10482045c23d836906e72cd41f5802b14be14e419b8393053a0dbc151866f1a361a221b4cd691665045e12082e706f21a14015802d0c8e1924327864b1a9e183432e85e70c4e19d41b483eb07c60f9c23d811718fa068e6b48c7a822f0de40e488830e0e067c0d081a50346) (ReplayFast.packedGroup 6 0x34b40ec8029005a0dc453383750df208941208507067608b41b945ad88ea18940cf81c30242131c2d646fb805a2c622cec02d16bd12860a581dd0df611e423b8b4109ca2cfc25082e300522984016859d16751bee0ee820d029611e423e84770e0a1f3437d84e50c93192459047cd88fa219c40186250052067c0ce81c303421f3408f8507026229723e6cb010e7a25fa382c4770296077410687c508fa11e41cf86fb09ca2c843828d2d06de00a401683e114da1f345b047058c4a067c0e185070e091f16401884c8df711f41cf8b1f0df634b41b78029005a0f8453587cd16bd1bee312819f0386141c0148a6a8c931e8c58641dd95e62c940a5830902960e7c0ee847504f611f4588848f092e2cbc595811d07d62c0c24f836f06e2222433c88e7048107765798b250df6052c0ee847d043a1e8c58141dd82962c9437d8b0304420774598864916211e8623c8b408df72bcc0a58309029611dc27281dd162208fc5984649825e219c40a803a895711e457e430988f22cca11fc89d103619e210ec4791641077623e814b8f42046c184811b0f422ce410681dd160e1ce437d8b5308ee13945aa83770ada15541f083eb07d22d3c35e82df06620b8c32182830c92193c2f386770c4e00a42558553033a067c436821d029608fa39ccb5708f61e8c58b46fb8236077458387a10f961f545aa83770df6134458b46fb82362ce41068af7005a07245a7819f0caf1e5431241dd82361e840ee8309805a125c5a741dd82362ce41068af706122d4c3f8814f03522d5437d8b170e722d5c0ee861d0c42180430a81050cae051a37dc47b04422d5a184c11b1672083457b86fb162e1ce45ab8299039a0e840ee830916aa1a74312861d07c22d3c326860105be1f2c27082e304fe0a8c242848909fa1f1237dc11b1672083457b802d039211ec5a7819f16ae1f5431286fb16a91e8608d8b28893f127c1924739823608845aa837710361c4c33c836d07d62d3a38ec94900751c661988ad08e270ddc40d86378c9e19e431b46fb86ee1e52364c8e900751afe24b82208c770cc40de45db91ee00ec5f2450b892e32321bac4e50a7e142219ac47b19810ca64a2803a8613073439c43038f9613842448485096e12cc0918537029215ac27e810509ea301a16ec02d16750af609e87d8854311ec23e8b5684d730f45e787b1141d07ce2478d6919ad033e3e482ff02ba033a08dc04304d6046c0c5cc7311d21faa0bbcd3706d5046e08b804304d6046c0bb84e103161c641ba8329028905de135804302ee07cc59d426b808600b45928375066e142a0f9c37506520cdc31d411b923e1fac6634097923e30ec01d8bf6810f138424440438086021c04b82dd012e11ec0438043005a0c2204bc043012e30a446f8918812f09ac08b8087008607cc0d388190ba6176c49486bf02361b246538ca3120626c40e680b10cf6025c055814901ae00d41c98a2905420a7c029868f066a0af418146c984d62064135864d034e010c0438117120a1b2424784e10df6073433d819b0292187425b860105c621ec13f81230f591bee0168d108d9300b468646bf80862e74021811717961bec0148a7a8ae31afc3ad430992b61fac68841f3808607cc5eb8043185200b40bb893083e7010c04381170f46304c46587eb0df607cc60642dd88f6329a135c043165a010c44887eb1161010e16e826b0086021c2b881c908f61c4c2b88bed022e30640e488830612307431387bb033e083460f45718ae2069c18481158c16189c08a887a8ae311ec5bf42dd84d611ec1358113010e2ccc0bb802d16c10a661d08377107e1b22135c043010e0b74135829889a707341d0870e84d709ac2b88bcd09a61c4a2b8c379022e15c40d383090d6b182c457457197ba2f640e683a10cd60dac5ed86790f76189c3d08bde84d7045c429826b17d6230437d87eb0a6b2a040158be684d7214c1bc8535039a0e84335836b0cf2189c01481dd0336083408b826b0ca6306c37d8a9084d7305c37d826a8a6b045c4298c190df61ad214cc2dd0086021c08b829916022c8458e8b11039a0e8429a8b1f0f762c8c34e8177163114d61bb85350d910a6616e811705322cbc37d89051656129e0158a5e8533021c48281170ae21c741d081cd08ee045c14c84e7094e1bec0168252894f129c5b5471d822e2da437d8705805229b237dc4e1031515c62478497092a2dac5b481cd0742129e34e8b5c85bb0b743ef82dd0086129c5c5870506e9129e4298b7b10a615c216ec4a7092e0ca435e82dd07c20b8c4474641805a2dd2286c37710361c720dec37905ba0b8417183e10379010e02180870f4605da15dc7a3134906f632086c2808706f404381170576072437d837908f6010c68a893713a6327c05880251012295a021c1bd05761bec1bc847b0392021c3fb80430a1a02c40138a2f1013228c2e347f7810e045c0168caa8df70aec04389230576021c23d8942857706f415d8087022e1bec6318c5f039a0e846138b1906f219ac1b58c610cf21eec3138c650f4308340ee4791816202aa37dc6fb06f20aec04381bd0f221e840e683a106d619e4313819b0342171c3dfc02d004e28323d0c02d185d1e4608b87908df70aec37d4791805a30aa286c937136d06f628682bb010e0dd43c88337037a11ec5c547918e0a11ec19b81bc8e0b))) (q (ReplayFast.packedGroup 6 0x47623e80b3894a2e0a057c47d017e2e0a04bc0390083046c5cc403982960de40208039012e07643378d1b015e00a4012802d10ca0a0423e82a3092e26ec61b81370d3502be01c804102960de424b80af013e31ca057c48f18ed025e01c804102960de408d848f197a027c24b8cb88073010423a814b06f209ec01c81d90ce619e430a862708fa025c057820d005200b4330819f033a070c0d081ab016604440a4814702d6048443282a5111a09040d7853f079a14ca059c49717aa141c54340af86f209ec05780b30936027c24b811d184d02ce13d8497091e047461540af86f202bc04f849717cd02be2478bea812f0de423e81d90ce2353c3c386790c4e19bc68d86010ba2069c05f887b10ca0a040ce81090136048c0bf82a30412082c05780b30256007c40840398082052c1bc811b0072025c0d28225013e0af424b82b2825b043c088812d02b10af624b8c00844b046c1128497005a0ace62889390075089608d848f1809069608d85db1849025e02080970295055e64680a7804e289204bc1c906f2025c106819f004a187c31286211a9e174c3268d2d0cee0a0c14086c306d60dcc1dd834707ca0fa40ab85cf08120ab4058809b0132029c0d285be82af03c407a80a6812f0de408d80970a16027e1f5849e812f123c64840398082052c1bc81a70e0e00e404b820d033a34bc312861d0c420fa42e9864d0c0219dc04d809d050204241b984a0812f0de40d3870705c6046c04b82eb05da309440c85d31a5a026c04e86c306d602d405180d707d219ec333814900a6211a04bc0970236324204bc11b09263094646881907d61b6a01cc14b06f2069c38382e3023607240cd867b0c4a05242e9864d1a5a026c04e82810d8600e405a80d7068e0fa402988470ccd01060a583790082027c0ab822503b2009423e866f0bbe346c1408865054611dc19982bd012e0cec15987a304d50cee2b684fb09ea068429b810f09b614b215ec4d113320af4507433393161e7c5e74225844a027c020829397c21b24610422588fa055e020814b023631c408d8029005a2abc31d8cb8813f01040a583790236089404f8157073e21940ec88870cca19bc2ea860b00520b8c23c8d1b050200dc15182b304d620c445389be82af027c0808379023630d40ab8cc1074219941b582e30cde180468d85df00520a0455782a30cfe0c0c0918cbd029e04120abc11b044232fc0d683790236055c01286090d5628d46bf84fb0e2e05242b58cbd005a12e417f8cb8844b01040a58379044a0a4c1cf886503b2199433782e30ba2180468d8281054600dc15982bb88f231ea135c479187d00de14082a3020213ac0d687b1006e026c4b5881d04d50ace15982210f3e26f2159c22118790a4e020811b18e10896020814b013f11f408d809f0669055e08d8795071e32e204fc10106f2046c13d8221197e0e3402a81ad013e0e640ab88d90ada32e41f5861682af32f40d684e10f2e055c1518225090a150419941578502055c32581230bd61ffc3f14225869a0ab420284d8813f0de408d866506d60b8c33785d10c02346c3d88037146901060a58379044a21940ec866f0cf2346c3138281054611e404f8041041a067423e81a1034e11dc14984e5054a0acc09782ba854b2f7439e89a485270a944d1873d17b501060a58225073e0de40ec84790cde346c14082a30c0217443328865067601041498435985e1e8c159c79f13250a4e1bc8865073e19940ec866f0ba2180468d828105460104288809f05260884152c2a5025e207a152c79f13210a4e1108c2c813f0de40ec866f1a360a0415286790c4e177c2e88671073e06ac16e84fb09f2067404d854f0a9a15bc159809f052610d2020c2e3034e21ec084809b013a048c0a48041015e035c029801f12d10cee23e822582960de408d833b041a168411286470cc230243d18c588c8f046c23d802d005233e42d6c63b159d08962d6864704f608841c6851106f2046c19481ab05ba070c11246478b5a083408d86470442315a323c379023606ac3448d2f05c60f841f582df18a116b6288820d06f2046c01681c905ba067c31284770c9a34b427282830d861f5c67b45a186f2046c0d38707033a34bc312861d07d60fa42e9864d0f2a180404d809d050224ec08484a1816a0d1c333433b8296046c19d85a10b5a12843d18be48b5b046c0d385ad0c4e066c0e68c948b5b0de408d86790c6e1b0c1b583eb074233e22d0c33b0236167623d8c948677052c19d859d067608842888379023609ec1c6832903560b740e18c25044b047c0988055044a04dc413432998ae0ca4603459d86f2046c0d387070942209440c86790c9e18dc2e986c306d60a0404e809b07d60fa41cc8347014623222a9c6670cf5128608d8c2486770724288811b05ba088464942dd86f206ac33586890d220e6c312861d0ba619342ef809d01360a0427c840b068e0aca0eec1c906f2046c0d3867b0e0e066c0a482e30c4a189c2e987950e1a027401c882b1489052e0ee814b05ba2bd4106847915fa0cec57d8221092e22d219dc47d15e22bd440187c50c4a2bbc0ce81310e810b760ee84a10676125c16e43738b3e16842a9433b8942052c23e833b03ba123c24b86fb005a191c584433b829611e40ee84a1127a052c0ee820d0f8a11f42508475091e125c2ce86fb0b5a) (q (ReplayFast.packedGroup 6 0x6e00d815d02c200dc37f887482c309ec39486de828309a413082d7093208543e3401b803609a4139816105fe101200dc01b01fe03e437a817300d9006e233847104f60b2c186830b09620574171862b029209bc134827304c2006c0a0802d11a60ff440a401b8292006a202c037129d006e07f80fd00350ff63d6871083a3074429d43ef882a0e2a1f2c5d11211097e1ed825e832b0654046439b879a105c07343998a66166a1c7c28907110b3616683fd0b9617d41f7431d85220c721b9c2cd07dd0dae20c838a86772184011883a86670dec0d588410d210ca6207843b01cd0c0e343839f18110bde6a180ac85d70bac6238c4b06f62c52175c2eb0e922c6a175c37d06f231a2173c4e1096e12cc11884170b010b8624a856085bb103c1e6843701cd0b460e186f6857b0a8c24542b386ee16aa152c7f309ed0a662cb853085270bf4144423f86ee2432112c331099107ce532802313e507761a1818c82d7125c17b414b85c2059c3f541438052299208ec47b1499046e542811580522f9205fc02500462a7a057c3770352047431b81431b1d028e19880a2812f0a8c4834041893235c201bc0970082046c5d380371ad202ba020c14b0082025c23e847915fa2e441bc8805017e1e8c5bf40418236025c0a5804116f21e8c5c4811b012e052c23d8bbc8083046c04b8af7034e0de40208bb5006e052c5de847b171202fc3c486790d5a2ee41b587bb0a3213e45dd40418236025c0208ba7006e12646a580af88f22eb2020c11502d61e8c0208037012e11f4112404183ba00dc24c81bd0082025c08d80ae8083025c08a8041022602ce08080b28083010401b809703e6089623c85a9172107ce23e8041812e010208ac0370932025c6a581f3022a11e45bf4115844a04520f9c11503ba0de401b8499012e046c0f98b78844b00dc24c81dd06f207ce05f8636822b04540ee8379006e126404b8b73034e18dc3058627021206740a18b82822b11f40ee8379006e126404b811b16f2069c08a863683bb046c04b8af7006e12646a584aa835f0e742d541a588f2327a0cfc47917d9051e23e8bcc816b15ac05a411d8cae347205ac1490971025e0a38097023a0de40ec866f0c02174405a839f006e11e423e866505c635a46658027005a194c51d82930f6233620a3c097023a0e7c01b866505c604ba08ec0b5012e052c3d040b58296025c1cf803708f211f405a837910ca221c33281d905c619bc68d8281054604740978147005a10d20a3cc0f0f46318a097c49911c9047630585d5034e02fc43d809b0f4a269205ac09708fa11e40a580370c922c84329823f16d9028e24c887c812f00dc08d8097167204bc65c8379029633041d0836b0cde346c3428cbd0922028c61a85df0c02199414082e305461e8c18140a38236025c0a58334812f028c0a5811d06f200dc08d827b016a051c3298097074207343358328828f0ed462c813f0ca60e840e6838d0f5d02d60a5811d006e046c0e4847b0ca60b7468340a38296047408d81a7014618940cd8819039a072462c40a386f2069c383812f0236174c3268d2d01360274140836b06da02d41a3839b014619ec16888c6823b046c0a5811d028e2c1a08ec11d006d052e6b48036825f04bc0a5816b8b5200da0a5c11b167200dc24c871b1981051e08d8738825f04bc0a3803709320fd416f82e3023611dc2d486890cca139c1d08d06828f00dc08d8b070b521ce2097c12f006e16a408ec653023904be01b849906f2069c4758706823b046c5ab829916a9025e4a3803b181100e623d8cf8806f00e401b811b177e025c23e865f1725025e08d8039006e2efc57f8379175e11f440280bf172500de01b8039012e2d0c1bc811b19860e7c23c864319ba07cc24b82e7199900de01c8097006e2fe401c8097124e046c661803b08fa310201bc0970072046c6618b4310ca0de41cf847908fa20140ec864319ba1754305866f05c6088468d803719b5025e04b803908fa04741bc886503b219bc6968d1b05020a8c0a3814b025e1e7c4ca412f825e208c01d414b97be269c09e8925003d051e1bc88050c4e182c23e8039034e2064084819d028630c208ec09708fa00e4591811d161e226401d411d8072025c23e8b2308f22dc411f8b6f04422cd424b802d16c5025e08d8039012e302c38e8c5b023a11dc24b8c97005a33ea08ec03902362d6423d81c91a160b742728d08812f046c01c8b5906f2252c0d38707192e025c23a811d18b620642e9864d1a5a026c04e82810d860dac05a80a3068e10842a9411d839219ec3e5814f1a09025e08d803916b20de40d3870703ba316c40c8d2d0f2a1b0c1688cfa807300e404b814b172a00b45d48497037a00a41988a74812f025c10681af0072052c443802d0b66189c0ce819f0342069c0e1811d16f604440a4814702d604840d2411d892e0472104c0f301ea02620d7c11d0072046c5cc8497035d0476104811d012e083401c814b110e189c0ce81ab034e11f4016822516f5082608e8097041a00e4104814a844b089411087a3048311e45c84225916e00ec5c74209910e06f4313847d033a00a40d081a7112e043c098833109a9047604b8039023604740d7c02d176904760a58039012e046c0de80af80520cc453b4097812e00e4057811c834b11f45c540af812e00e40a580af110d) (ReplayFast.packedGroup 6 0x8cc38f85f71a720374017816d014a02443ac85a301e6099c1e38455069e0d1c1a686e30eae1d84044841b095e0cc41874181846208b405280910eb208cc38f83f9081610043ab875f08720b541fb855f0aba11da052c231045208b43a9823904661c7c052840b0eae0d7c1ae83530dc61d843ac805f01d61eac2fd40a5867a08c4114822d04661c7c2d180f304ca02943b485c9077a0f2c08cc1810eb9029619e84630ea608e42d180f301d6029469c85cb078e0ef43aa875d01920d8c3ac805f0dc502963a9823901d6085c01180dc812308c4114822d0ea608e4119871f0b4603cc10b826702321d7405280910bd234e46a8876901d6015c02f86e3011600041a1875b078612ec2e587010682004c3aa4343846208a411687530472085400d875f08821d9c19fc5510b1d0296116823102321d74119871f080e02941e6875a812308b411881190eba08cc38f8265042e143c048803f807e023a048c22d046204643ae85a304ca085400d875f08821d9c04883cb030300fc3804091846208a411687530aa208e4119871f042e099c048858e823308c4114822d0ea608e4119871f0b4603cc132821704ce0ef420485f70ed205b469c83a901ba036c2e4802f0eaa0d141a1833f0dc61d843ab808d023212bc20d81808753099c132822d046208cc38f82290ea608e420485f90c320ef412d840708021d6c3af80a508b20f641ea87010eaa028414883a90a2214543b3855b0b350296118822d04661c7c200875f07f202940734409877a168c07980eb01d2015c02f80a10dc61c04045800100261d541a08291055a10242e784070e861d6a048c0f30da21b5c69c85fd0b7603740758345005e015c04840a5846208a41168753047210dc21d875d0ece14542c886d70bfa03a405280a10ea211761178700888b107c2228439087e1d9c3af875d0aa214542c640958a0a151a03bc2170bee34e406e802f02da1da4118822d012a0dc4047826504ce01dc06041ef846208b419e8347069a1d5c3b08119883612bc363831080ef11a41ef83dd07a602343b187550eba00442d1874501b607bc3ac853d0b1205ec3a6405d8ea608e40788265042e099c07480eb00ae030405e845d007e11a41dc83dd0ec61d743aa85a3014a1d4402e86e3002202243a2802f03de03742f683a50be61a4c12c80db0a7605ec3ac85150e9a132c3b3405d8b46015c3a9823901e2085c02e834f0e9a172c69c80dd00ee15cc0f781190e8912361a385cb1a720374017803d01230224371408f811e1c04048875a811f0254047870289131054142885881f70d7c07d420587be08142a344738a3a163218ec429063911c607a83cb0b750e8e29383d108821de21a8c351074511b61a98d6088cf13843c7446588ca09e40af847288bf125c0b3c2fd02cd114e0e681c913490e765c48b91073a2e320c3c5a5030e14f2216c3070519101631c810887fb00b45f9423f847e320c1bd8b2687372224643432996be069c664430d8c361712166c423067e0b3212ac08b04aa019c034872e84ab1ccc032874e83d305f430940b9877211a407a839303d2023c048875f0eb61d543b0842107ae169422a85cd0ec617cc6c586930bfe07c406e87dd005e0c3405c83a7055907a61dc8469065207a400082550f020e6c2d2808b011a00bc31f842d08521cd4033877c84ab00041dc846901ea108412a863d08aa00bc2f9808d016e1dac37242558b4a1e141eb877f06ce224a0f4c3b901ea0ff421081e908aa09541ff41e98be6362c05b80bb03d21d4a1fec3b90ebe07a41ff43a3831201fa194c3b901ea168c0f883290176179428d86bb0b9a10843b887dd07461232194c5a30a6e0e4c1dc846900020c34017863f0c7a10b4214873507361df4033808a861b03d4000808d061a0ca41cd840108420ff42d185cb1a72143c0478755000a1b8a1fec775000a1bba1cdc771000a1baa194c3290ee60d443734329800a0d34376430d8ede001437442e184ce09b40dd42dd805a009450a42b189d212542b4426f85860a22134c43f05120d4c0b0401b80360e6a130c01b0651085600d82dc825b006c096403b803600ea0fbc01b0ed9056600d8158837f006c295419380360ac20b3c01b0a25058600d81be8193006c064415f8036057a0a0c01b1af5039e00d80e68197006c06540ff8fde201c0fb874281f7011c0c940f9821a0a242588488803703ec00d80ff01f2114c20240f9893a03e407f806f0662101207ec6970011013617d8493096500d627084b48037006c170814102cd006e22f846d061a0ec410a849f04de03ec233826101fa00dc026893f11220e2400d81db07fa256c0e687250e1202443d7401b842a00dc00d884b08ce11b41c48891009a059c0b0826f01f609a411084a1037625642b8837d006a1c82186c21500860132170c46708e2059c186821502c2213a10ac0ff01f20b84341856482cf101410a849902ce0b7a250c1ab04422562026c04d1229127e301849f115a03fc07d84530036229224fc02d11411066151828a809b00dc48d401b81fe03ec427801b009908561348261042a10620a9c1a702a511ce17d8288886b070c1c9870e8833059c3e3440f856a0a2a202c4730dc10ff61cf83a712b50c2e3f1816485c324ac01688ee84e713a41704161803609bc134827304c200dc3bd80251205))))) (q (q (q (ReplayFast.packedGroup 6 0x174073801704521d4c11d80030eaa001c3b183c704ca096c033875d0856145469d86d30d2614ec0f3807880cf08c411684af04521d4c119871f04ca085c12d83d30e02023c033851700f3076c3a8407785e21b8a033c23b099e1ac43598d511a72164405b80df0eb21d7c017846c80cb004c02e80e7002e08c411680070ec6000c3aa82330e3e085c1718065086610bc21587310eb21d7400d83d30eb61c04047827d00ce1d4428b82871699019e27680670dc6001425d4065846208b40018755068e004c02e80e704521d4c11d80070ec60f1c02982330e3e03cc10b84550b9217cc6a88d3b0a2a1d7400d83d3011e143a02fc34701e615441668425091a1d6422a80570be605b416a80dd0e6200f403386e280bb08c4114822d0ea608ec0018755000e1d8c1e3801300a608cc38f80f30836104c3ab875f068e1544212869e802f08c411680030eaa001c3b183c7002608cc38f80f304521d4c288801701ce106c20b841300b9005e2c380070026000c11680170766139400d852e802f11842888231045208b43a9823b0b0e1d8c3e9857d0a92355c2c583d30da622ac38040078026014c118822d00061d5423f8745002e1d9c02f8477095a12fc24a875900ca001c2bd854501cd01962178231045208b43a9823b002614442a0853f0b22039c41786d108361d7c2fa87570aa20dca02fc231045a004c00b876708fe1d1402980030eaa08cc38f80f304521d4c27e80070a22150429180e70eba106c20b8413077601763ab875b0ebe0d1c1fd4007846208a41168753047608cc38f80f304ca085c3538547040a1d741dc83d70e02023c215875b000e07b40ef834901761b8c017851b032e07bc2e6401784b6005a029c22d0462096c2d2859f0b461d843b38763002f005c2a0859b0aae156423b401784b6039c2bc859b097a148423b4013845a08c4114875304661c7c22c841f08ae000c3aa80f3042e004c37180170e6208e402986d900ba017c22a83410eb2050421c8767067e1d7a02fc22d046208a4119859f0ece10ec06a405d88b2107c1188229045a1d4c13283c1078e0eec3ad87630eba025421b84410a221d7c3b385510b19014e10b82670be605b406e82d5005e015c044401781e610f4224844708861d7c3b387590eba15442cf823b01b618cc2f98015841e009406e4013845a08c4114875304661c7c20f80030eaa03cc132834f0026005438083c9002e1cc4224844708861d9c3ac875d0b3e0a4434a401788b2107c22b8239002e017c3ac8141087e1d9c3ae859f014216ba00bc0eb0bf61da42dc85c904ae01fa00ac233046208b438f82290ea6000c3aa826500260d3c20f80f3002e1cc402e80150bf601dc2dc876306a201fc3b0818508fe1d1200bc459083e10f42248443045e1d7c3b3875d0ea215442cf823b077619142394015869e116420f845701e6017c02e87590ed2050421f87670eba167c1dd85c88027116400080051a821c02001c217045a08c411482330e3e005c00986e30006005401880dc802b1d4c073841f0bd235443b485f1002a014c398823900be03a43ac80c9028210e43ae87670ebe15442c683a107d9014e20f843d08921d7c3b3823b067d00562f485f10ed235442f987530e3e107c07983430eba0b54398843d0892111c3af87670eb2167c11d85510b1a0d141f6839708a9000e116823100261b8c00b82330e3e085c12d845907720f6c1e783dd061e1d8c3ae870103e2005402b80030c5a02ec017803d0bc61d5c2dc83510ec212bc1628310802b143c2f6851b012603bc3984003845a08c41ee870107b61d8c0f885a3079e1d74119871f061e0ee407982290ea6085c02b800300f201ec28785ed074a34e428d82590b96024c11b84290e621d34035875880070f7438080030e8a0c3c06f85ef0b7205a42408760802708cc118822d0e3e03cc1148753042e099c0098701002a0ee41ed83cf061e1d8c3ae85a303e2014c000808d011600bc06f85ed074a146c049873100ca1d3411b81e904b21d840bd84810e89014e0f883fe802b08b411880130e02005c119871f0452085c13380e700a6042c0468057000200543a281ed050a030c04742858e3e0ffc28783bf0bd21d743b483428187099c029808d002e0e2414281b080a7005c116823100261c04119871f042e00bc0618001002a1d140f683490eb6367c02940c38026099c045801701ce015c017841f045a08c438082330e3e08a43a9821700a6030c3ad808f078a037c2f485ed0ed218441a1875d059209ec183838106fe13ac1b3857d0ebe156c21e87670e6208ec07542c991fa0b221a1c41f0ea6110c39882d5847203aa061c48911fa16da009c2650025005e1198231045a1c7c132821704ce118420d8579082e104c3ab80910bda17bc69c851b0b72005c16a80138026030a16ac71f0eb61c0416a805301190b56000801508061d1200bc71f0eae0b543af875b01e60144371803d0696005c38089f9105a0f142e583e913ed005e0618001002e02040c2874485ab023c6a087b30002004c3a286e3007a0d2c0c2808081230374287803d011e1b8c0098d4080ef0604118822d014a02443ac82290ea608e4119871f01e6085c2fb85fd1a721b5c06e850f088a0b543aa830f01ce106c20b87570eb600f403b86e2861f0f541ee808e85ab085c0c08231045a) (q (ReplayFast.packedGroup 6 0x8c4116800300261b8c1ac875906c61d54119871f000a1d6c203845b04ca085c12d842f0852108c3b3875d0ebe156c1d1846b0b361d8c3a8851103ce1f743598d390a1d004e0028003045a08c4119871f04521d4c132821704b6004c00d844d007e1d541ad835506c21d5c3ac8761007a10bc214842303121d9c3ae875f0ab60e8c23587630ea2079c11a80d8807f085c119822d0462000c00280130e3e1d6c203833d0a1e17bc32a803f0ec206240e7403f842e08cc118822d0e3e00143ad84070006004c28785ef0c3617b430882650036001c1ab835d0eb21d5c2178423007a09f43b3875f018a0e042ad849b09d620ba00dc71f000e1d6c203833d01e6006c039871f0eb6101c19e836106ba1d543ab805104fa00f431f82871085006e3b085a5002f11542f9850e8027099438f84690023030404740078eb6101c23483c10eaa0d6c1b183610eae1b8c3b080910f5617ba002c231045a000c002876106ba0d842348463071d0016118822d000e1d7c001800506a61d64211835b0eaa0d7c37182330e3e10042d2833d01e600443b183c70b761a941db4011800611a42318012800b08c411682330e3e001c3af840100060cf410b825b0eae00442108423084e1d743ac873106b20d543718755007a062406e81cb0bde015c2dc81c1010200143804011846208b43ab82330e3e001c3af84010b4a000c19e80f3042e005c3b180a50e620044371803d003603746a9875c802308b411882330e3e000c19e84690b4a001c3af80110ece100423180f306c60d643aa8759078e16ec35281dd0e9a131c208838a80371694079803d01ba072c69c80570b9609741e58700802f000c282846908c609bc1c84011846208b4003875f000611a423180110ec6004e282838a802310941188229045a1d4c2a8823b04661c7c20085a500060cf407982650b1e1b5c2dd8471077a0462003c00308d2118c00385750715001e001845b08c6001c00980110af9004e001845b08c60fdc00382d70821001e118822d000e1d8c001845b08c608cc38f826504b61d5c20580130a02005c1fb801b0ece00fc1e587430e0100fe1658233046208b438f875708161694001846908b60cf4079803f075e0a3c18f8759085e0c6201fc231045208b43a9823b04661c7c3ab840b0b4a000c19e80f30a22104416c8759085e35d200dc6bf0b35005e118822d0ec61694001846908b60cf41148753042e096c3ae80170ece0e642cd8221098a131c3ac874d085208dc0be86c508b9005e1de85a500060cf41198231045a1c7c079822900361d4a009c23109ae000c23180170af9001e26b800308c608c428280070afa004c00bc48f096d004e22d846300230bd41fb400784ca000c234803f0129000e116823104661c7c114875304ca000c225844f080e102c200875b0eae1d7c0038767047600443b183d70a0a025428880170ec234ec36a865509b2126c009403f8abe352a00bc4af002735a44174011846208a411680070ece08cc38f800308021d7c203875b042a112c1fc81810e6210f407383d507b21c040f887550eba14543a9823b0fba1b343584007846208b4119871f000610043af840b0eae101c3ad825b087609841ea83d707b21d543b18701000e1d8425784bd00cd001e0f8825b046208b4119871f08021d7c21d855b0b361444203875b089e1f7412886b902fa19543a684d9098e126c208882e800708c41168003000e1d8400980530022104c0738017077208c41168755069a08cc38f80f304b6126c2bb87d309b215041e886a50b361d742dd842b0ecd005e11682310006004c02980070022104c07383b90eaa1d841a682330e3e03cc114875304b6005c3b3823b090a15141e8857d0eba1524215869e803708ec21585151ae900460088231045a1d7c00d8231045a000c3aa80070ec20d34009805304661c7c114875304ca085c13380e70836105c3ab875b04fa0f0402f876709961d340c686a5074a18d405b82af011e00046a0401b846208a4116823300220c4c00180070026014c10b8267003600fc1ef8484807f1d6c1dc87530e3e1d7c3aa8761069a03cc380808f017202dc3ae85ef1a720f4432a85cb0ec60edc0c6842709761b8c0008254803708c411680030eaa001c3b0834d002608cc38f8229042e099c00d8060802308c411680030eaa001c3b0834d0026014c119871f04521d4c10b826704b61d6402e803f0ebe004420b801b01ce01863ae83d901721c0201fc413007e039a02ec25b0aee119c3e587d30a42166a01fc413002e133424a84850a8a15f200bc4130ab6166c3db857c80231d6c1e0834d01e6108c2dd84550d4a17cc2da83b7016e03743a286e3011e00bc0088194800f004c0298231045a000c3aa82330e3e03cc114875304ca096c0038763078e005c3b384bd098613043a687590682017403280610eba019c3af842308aa17cc01f80b680cf104c2ad859b044215f2030c341052210a42e685c90bfe19a4156831d0002015c030807680cb08c4116875b0eb21d54114875304b615dc257859b0eae0a1c23b827d0a521d7414d8291196633a41068c7e80bb08c411680170ece105c25e84c30982093c208857d0aae11da00bc231045a001c3b1801304521d4c11d805d01ce005c00d83d90eba1c0421585151a761adc2674017846208b403287570026) (ReplayFast.packedGroup 6 0x353c00480e5015a070c1898447002201ac09040118ce2194423e839f052e0a8c23c8d4f0012039405480b1006e00c4145828900fa0dc41718010801700dc338839f1a9e002407280a9001600c4048839f0ce2353c00480e5015a02a405888a9005a012e58881c9164900c6058808c801719c46a7839f0012039405480b1015a070c01b800b02f2141c531400b8ce2353c1cf800901ca02a405880ad0386002c23c811f02420036283800d14da056c06284828027034c16d400d8a0e0612005c057005200ac090824b01de036c5954009873e19c46a785c30ca2000400580fd0026002401882a3052e012c02c806300b602b434c800c80b305b452f802d0122299a025c04b00a627540128a5e80a700a401189ee809702543d3403181fa002c0098009030a002c009816c801319c41cf866f0ba2353c2e180b1015602a40e1818f05460a2c02583710132242408f8123001201cc02c803100de00ec0c4404b8ce2353c1cf80b10156070c054866f0c0217442e1800105160a4c1b880991212035c0d0816d023e04840b7868f0246052400480590209004e07e800b0ce219441cf866f0c0217446a785c300020a3c189873f052e11e415182ab05520a2c144807906e2004c0588099121202ac05480d70342087c0e1811f0242048c06f80530012016401880d10526012c0a48105820a044c2838171032a04b43fd40d18a0e09dc41485bf0e29004e39f818501a205cc009867e81a30a24171828b0e7e0c4c339865d05260ba4283867f0672070c09181f701a22ccc5958d6905a60fac59a40d18cf2189c3378601005a2cec5b08b5d16be35546b4803b01a230420c2c185005200b4012819314cd061652f802b00462cac14989ee81fb002c1cf803701fa06140e0887314c5070619881b9964e061e0168b46830b19c43288313052e19bc3008d4f0b86000405880ab0152070c08f812300120164283803b150621ec39640fd801619c41cf8d4f0b86061405880ab0152070c0c381b900b203f20dcc671073e19bc3008001006e00ec541818f153a00b40128abb13be1ee439686a1157d061e0e1806f00e603f20c2c03702f205b45314179806e21ca0b6c17300e1002e005847d0ce20e7c33785d11a9e00dc58a80b1015603ec6228c33006e073462686bf162a0bac4388c4a81f700dc06ec02d1845023623e8b14801719c4328839f0cde17442e1800b052e11e4151847d05160a241b882e3002201f40588099121202340d080dd18c630dc50a8d690356069c1748c6117aa03ae27287e681bb125c1498477143a139450781ab143502360d0802500620024091810f179a069c610407d96320a4c0dc40118ce61974013802b05a60f8c1f583e700222c846b48b22802319bc2e886711a9e02c404c8909015602a410f823d01d61aa406e400b873e19c46a785c3062605b4013802d059e00ac18a831708fa2c4405880ab015208f407585f70bf61da469c85b900220a8c007800b030a01f2008c0b10cde1744145828906e20264484820903c6087c00880dd08a214f4046806f152502360bc80b10cde174433985e70ce2170c000807306be03ec004808d00be05fc093818705d212a45ec416d88fa0c4c1cf816d1632125c3f081b993da0094588416d8ce2353c2e180b1015602a4218806302da0c6c1548345001505b611e866d02da03aa0cbcc4500762ff20caca8700762a5a0c9c29313a9063e05885c31a9e003c34c80aa829b11f42ce40f381e605340a789e6831b05340aa8aa48313275c0d389dc8307168c3d44181980200b45f2410383520a94081417d8756039a0b4c0bb06f60df465b404582d232fc0228bf0818715d4061417b805a2b1a0bbc39d02ee31641cf8c6a82ef0e841d38c5282d305a40d381a916a905a64908b0682a300b465c4141805231ca08ccabb006e2b4a085c68d033903fe0d4815501ef196468e40f583aa074c06540f393ae054454540f180f20a7a023c1831afd00860d886c7058e1ef439e813d008e00840fe874281d32e2c0168b8281bf080405e40db87e60b6a06cc13d058e03e2064c1930519023e15a808e818b092c26f40c38422158a060c23f0736329205dcb3d167e0ddc59b40b996162d940d48b3c816f116c23483b0814b0bcc07340a1863e1b0204ac35506c601ba049c56b0cea188c24a84e90b2609cc2b183e1040e13cc1b6408f853e09a414e406b80d620d2045c90101ea03dc078803711da022c47a808f113e02a42eb8d4f0b8219c423e847903b20dbc468890b06e201946b488131222002400583eb02460a8c47d867f050e0bf419d4091892e1f82047c08b11ea0e7c44f408b806e23b415a803711da0a2c44f870b06e203d407881770151014e1ac8052811317042eb4081805a2aea03fc479194d01ee1ed854680f310fc0b040778ff21b1c15b85bd079a105421f873f01cd01a617e85a680cf066c44d890880cb0b1c07f86c680c30c1c0d8405f822204340d081231212003c02ec3710831014e034818e80a3007c3a1828a807f0bec2d3403d84ce09b40dc401b980606a467f401787ea04bc2c982b8802706540364011881a089c06e40079a561bcc10186a70d5d0016162828a800708c4116823304ca1c7c0018469000a0044118822d0006004c37180050eb60d943b085a5042e0994119871f000e101c19e80f3002e))) (q (ReplayFast.packedGroup 6 0x17400740ad80ca26ea035c67f0246141c0e180db005a141c0e18d550c3e19446a786251a5a02b40358af8815b141c0e1839f015a0764072837102da0a2c189827081b700b40a98b62815708345a78bb510f2069c67a8025033a291431283070ba60a341b88909013a271406b88d6812b34940da406d85b6060416d82b70a0e070c0b9813507fa09f46aa861f1a9e02441cf80ad0d3a02ac0728b0901620a740364091805a2dea009c0db052634d41ea838503ee0244009809485b705cc3e7833101a601c216cc02514750b5e0168c9685ab11e451742b7856e2fba169c47919110b3e23c8cd2859b22ec5fe42c9935231e44338b9485832f940128a08857f1be407a42b9991e00b467942b7805a304215acb2b02a631ca157cb9502a62bca041c08310c501be106806e826b2f9c1f58b030a0e070c0b984ef13122dd41cf8134855b069c412888685570e7c17b427d805a09f2154c64116f50a961bd8870853f1a2c008c3750022160a137c30104dd0a76041898e85372f8c01b8be8852300a401289d6850f0dec20e428588f2305206dc32f01b500fe01f846481c30c1407041d5811e0752134c02d13dd075602181d5008609a213ac02d132d09a606e8269005a1e3412f8853094d09a63c681d284bf24bc016826918520b2c12f89b1173a05f40d38b2c84d300b4015878d154501de13a807718e609d403b88f3028901de03b827504d200dc3fc82c1004e00ac5198387155909a613a8285196e05bc3fc82c108f6334c13487ca850b01dc1428275006e24a4619428584ea24a461c4275926e01dc12f827500862ff213ac04304be09d4142828719de2d1c3fc82c107262ecc0e481530cd6048c3148cec850f11ec13a4285808633aa13ec025141509de0148aba84eb097c49480431889097e03b8043126e09dc13a827d050e0a1412f8027148627c44fe87f907d6069c0e483930dee0dba143c2bf05821fa40e94285857e0b040158027157a1fa4520427d84ea11ec479802b158509de0518275808624a406e4273904a1ab2136c027140509a629187d284cf1efc50a8025184d08f6016823c84bf281c0138bfc84bb09740d3825e84cb00b44704263965606ac64e42618046289a12fc1ab17b5097658081a9163d0966013802b005a276a0e9c02b005a2a72025c27b0095013617d804c81a3074c06841df83be2df212bc025143d095601289fa80bb01740ec422986e21b2a10fc205011e2d42102cb5100862d22051c47d014502ee44287e8814702ec04780a3005a087a05dc0bb014608a401682048453028c01b8d6903ab00b40ea4205991e047e0218c82817711f40518205017632dc65d811f02dd02ee23e80a3017608160478204817700dc45f80a3814602ec23d865a8177028c01b847b017635a467740bb811e11f4114404b8176012c1bc8cd084a311f4102424f88fa092e0128a44843f11ec10f4249804a28fa11ec027144508ee0138a288473009c51040f7835203da11bc11d197108ce23e8b4e846300ac64c422f88fa0cd2113c2e9060e089a115cd6913a508a66b48cf8844f0b0c13a421f9ad2325210bc02b19010856011802b144d083e23e8aae841311f4638411f8c1e047a102c02d18e1080e0148c8c83e311e466541ef86f20ddc5af40bf858a0a4a051c0a3017e07bc482883c83df02fc014890508fa323a0f3c0231451078e4828c8e817f11f405180bf025e0bf40f1803703cd078e05f812f05fa00dc0f141df806e2dda05fc0a308fa02fc48281df144902fe48280be83db24140f4c0251469079e48280291571078e4828c7e83bf00a44f041dd804628920edc3710d8d075623d8c8882bf0bf43f082df02be0a220e8cc71039f00a455741cb8c1618da0e0c2a305a60b8c14441b988f22d9a003c4e1000d0666192819909f506de14583830fd106d60d3819a8267021c09987d2812f021c04b80a881c7123c07141af87ca19ba0cac299018a17820c9c4e10f69063e0a480a8831b021c12f87e283130cac28f40ef854e03ba0bcc53f02f225420c2c011036e0eca0bec12503921f920bcc533049204ec0eb40ed81da01c2073c3db01cd05c623e8cb282df00dc08b8043199d05a60ae80a8809b124c026827902d212da048c323012105a611887da82cb06ac029415b96a62d642b68b5482ab0b84115816481130724033400f8f220224007414f875a05f2001c0030b09029617c80a4826b0dbc69b8790825b05540a78a28824332a42b68ca4823f11ec66940f381e6276c0c68a80819706d4065411d856a19f2085c28b07de0a22082c32107aa039a07ec0fd08fa047207eca1d08f2284a077c377035d02b61cf80ac81bf13e411a81e703a1034623a81350a8614cc14c848b018b0f3c1d840a9891e098a048c32f01cd0236001857e80fb00b40a240798e8e1a043674073920a310a037c1a7112a21ea035c5070cfe070c091815280c721ac462405b920a06e2005c1c9001501661bd806680af138c2434053841a15b4085401789d2005a025c4eb02d1011e24782e680630dec02340118a7e1394284822d0765003623b84fd0965002e0e68c4c801319c41cf8d4f0012039405680a901620044005800d00620094025403188fa27b2006c011001619c46a7839f0012039405480b1015a070c01b8479023e04840298507001a298a008c39f0ce2) (q (ReplayFast.packedGroup 6 0x52c64d8d691942038459540318006085200bc00300563272001c003010200c403f803d0226005c045808d15c608344a0802501ee2b7401989e4811b0ddc042897d041a3474313880481172b141068941004a03dc55f803313bd005e560882115be005c35a84930e6e18da01ec07f025e0b8c24c803d0352022c0578977054e1ad4327827e811716a4437407f82262a8c4b78aa700eb021454e4031805200c2019c149014100c603a80330006020403f80310226022c4d882a70352023465182ff0182063c202408d9952023432585eb0e2e2cb2046c9b110d22cb2045c377010a022c4dc8817100a06a430586270212041c68e86a302fe086410581e5025500c60018c830102000c019807500fe26ac01781a90596022c64588f1011a321417f87c907c20154060838d164e34bc30b87930062018c10c820b0ade0bbc09481270619023600180e1164d01fe03f81b90226079c042c2a7035205ec1bb886701de0acc327864b072a189c2f58d1d01be1a8a03ac029194a000c01b8c868067000c0408033005201d203fc023144501d624c85a900fe1c4c1694033810200a42a484790235005e5538ae50fe22baa001c033002e0204001804d00ea06a401280850fe202fc4f34085817e27aa03acae515d620843f8400389320fd4097827905f20bf4079803d035203dc0128003040e159c23c84e913d100f62d4847915d100ce014801780ea020400b804d154a020400b804d00ea2a9c0d48aab0ada02fc0b189db01e602343028765006600f404286f080eb020400b804d01fe328c04081c1002e013407f8ca50352048405f8163145204b403a808d0de21d9401e808481ff020400b804d01fe008c05f8a2a81ff03fc05f80810046005c51880e113dd03fe01180bf1459005e24c83f5025e09e417c82fd002e2a9c55289db01e606a407f8003040e159c23c84e91551005e1fa8279025e0bf4011801705a907060e081cb009a00a44bd8979128225f20e5c1c1025e0bf4014802512c907060e089b108ca26044da89b301c226e20e0c12f05fa25bc0dcc02312d106ce0af82d8809b1384026419f809620020c6c4790d7e2aa20bdc3771001046e65885a9195d0206040811b010205b6482891681b700ac47140a185fe02a2040c08103a2020405080db15a22a7c0bd8ac914ca21e40b6802515960f843e489e082db08340d38879004a34bc56589e106e20de40b640db8102036c015820281c3069c139828681b7036c0408173031a00dc070418d805231fa0c4c205006e2d12070c029191d02fe05f810b1a6a0b0c0708d6a82e7125c0af40e581ca33fa06dc02901020772055c9c9050e271a040c0810156036c482802d1561036e01480ab81022a6c055808182e6020412f890515a5020606d8173120a023c0408853005a299a0c3c02d03d505ce01480db81b6010c0478a9c81b7010c482808f042d02d60d08188814302d405081cf01b600b405040db816a028448281448187139c06140c9826e06343f740b5816a032405080db02f505b62168ab882970ba41838227058a0dac14640db816a028424c80c90296057c06d414b804a278209ac025148d041617d812e816b0284064890510aa023c329802d0169032601480a18142032463840f1956600dc55640c981422a6c055c90511b502860558be50536028429a40ab819202aa056cc7f006e323a055ca9f015a323c16580ab192a194c64981a9104a19e45cc81b316510326021808f153a085c0218041190e06a42d48c891906209433c823f0f162e5a050c4990142052c19380f1020a0322072c03719c9036e5648037157102d656b8abb0a1a2b4a056c02b191902ae2d48c8c80f300ac54f406d834a323202eccd100962cf40d68d7f016a13ea007c78d001d006e675825f196d003e02e800f003632ec6b482ce8037003c02e85070cfe194c0e1812300da006c601406d801e01b402e8d690cfe048c28381c302a606e2036c05d1ad20a12007c05d0cfe194c6b4812300da003c5f88cbf19822e9c59c83a100f1003e6b482bb0cfe048c28381c305b600b401b800f196901b602e80ad05b6194c6b485070386036c33f8123015601b206dcc0716f22c1c181866a815b017433f81230a0e070c0568d69033e054c18440ad80ba02b406d8d6902e607d4270877681b719fc0918507038635a424a865305b605cc01b81f504b61ddc2ca82130902054c0c3828b05120dc420a854b07c20db433c8627005a066c3518328815b01746b486530a0e070c16d82a9073e11e460e866b1619006e00d87e48157054c466406d9802054c5a7406b834e0de40e5810880bb017416d89350cfe048c28381c300ba01ac16d806d02a62cb2036c02d02a62d6a035c05d17d20b6c0168c0c80bb1e3416d803700ba01b4035806f98fe00b466f406b806e01ac6408c6f191600dc5938b97073e1f0433c85070c4e070c0da406b806e19fc091806b005a32d2035c02d19e201bc5a3405d80da141c33f81c3024601740358c7102a62ca2035c2db00ba01b40168cfb015632e202ec06d05b6017433f81230a0e070c056806b18f902b628381c30cfe048c15a83eb015a0e7c15587c101ca19c4339816d0ca2197418981c1052d02b633f81230a0e070c157406b82a62cd202ec06d05b619fc0918507038601ac016800f96762ea4056839f0012) (ReplayFast.packedGroup 6 0x1dc06c804319da2d1c67589c103560dec0448bb281b332d401b8cc4814f11f401c8cb919ee2d3c66f837d035635a467b8cfb0192014c67a408d8b8e1f640ae81fb037608b406484910069020601880d108fa00b411b808f00db11f401c8cf519ee2d3c6798d6903560dec0298cfa806300c4040847b08fa01b46468c9f0f960784046406d810200c423e847b014e009c51787cb03c201b2040c031005a11ec127802514ae00a43e581e113c500c6040847b006203646b48c9e81b300c423d8081004e35a4517403188f602042a4802d004a00c2040c08101b20304070812104c6328464e8c99144e326c640874b05da0b92090c23b004e28c4515809f14450366132802d01b2009451f89f514b2295452981ef02c903666758d0f1a2634345ad808383560df40294081810611f40478080815f00b45224083811e02ba00cc13d01060062062c0b7018a0582011c0290b59008664d82ed0046190c4678aa0803b008400e40cd86f606bc445401d81b2007200cc13d0f7a1cf42788019019a07f442d401d827a1ef416384f1019a007208dc037176d015e02b8119827a1ef439e84f102aa06ec0ff87e280af04f43de853f09e2015c185405983562e6464781c900b104566b48b60821b35a468b40ff9ad22f1a07ecd4b19cd03de11e8c80818711f40614019821a13c4066801881bf037c67040f58d7e0532079c18b18e103c624b822481df00dc67740e780522b6a064c15d0192171a070c23918e5032624780c881bf241467540db82b20432036c06d01190346183816881931384237403988fa00e2061c47b00522b3a05fc025149102e60148ac6815f11f40ab40a5804e3232050c02d0bb9023612c8261154101a603481e8811700945274051827a0b1c0284081805a092a03fc02501f901b6014818680d704040ea406597ae003e007800280bb000c02e8a7f02da20e202ec05d022a241406d405d800600a40a34041804e27fa001c00300821ff4020800300ba00dc544405d8082000c5418a81092e057c14840418006010401b887e8083000c020802917c5010602081730006036a020c0030052008c502400d865a0292001c06500ba03c4006806500060204020803715c62114551849714d221e423c8add15c208840454041800600340328081008200dc422404187ea00dc23c8ae10fde1be403580f4801b019402e800301022ab40208ac500da2a7424b8a6310f2009455f89df026e022c27087e305fe0032020c04100db074c55d4041953a0fd4531806d157e0104045406d834e1cec103847905622b0a035c21105610196036806b00ca01740018081011a00a4015807f034a04dc050808717363274151880a814304dc0c9408d8052085a045c08d0f9501ae0458003010201740148085055a01aa046c1370fde032429287e28117000c032805d0052008c51181370f721f240b580870fc60cb41f880e6810b00dc596406580ca01b602e8881005200dc637406580ba0194036807f805208c2036c029005600dc640406580060174040806500d711e424b806b0c9a00a46418b2d194e01b409b87ef194a11dc29282bd09b901ae3048625101e069c05c86bf16cd019624b805d010211e401480650e260ab40354065964e32140328c8901c2352c645406b966608845984065990e0884644405d80ca000a023cc9f0faa327201ecb610faa2d7a00bc307008e0a32001c003002e2034001801701e2000c00b8ab1092e057c4ee80251535005e0158003002e02140a040178102000c035803d00fe005c6628cc910ce2ea200bc0810006005c247808b0f920bfc1f0804b033e193c325860b0cea17ac1b6805c8117000c01b80231471005e01580030282005c042c0030102125c11084790119005e040800300d600f4042807f011633446678cd5002e2cf2046c02918f5022e01482c8810b020423c8029034501fe0148c6e80d700ac035800300fe1afc0a0407f8102000c0f884970102000c23c81b318f501ae015806a80eb0014052406b800605040018023005202fc510403d805226a2001c06b005a000c01e806b0ca601d4551808108f20a3c5558aa9044203440c28a5f06e2069c6be866f0ba224245394075805a25ba035c075007a000c040807f023201ac23c86bf15c101ae02084790116124c1108085004a27a417f80a914da0524035408b892e11e4045822115ce21e4536408b84422bb2042c221158501fe0018075007a020403f865315b620cc110848f15aa21e4533407f800600f40408479092e1afc0af802513d101d601e800301020634550403d805200ac0408003007a01d464c89af0046289c0d2807f19020ab4595407f89ca1f2c14f807f16560dc43378b9b034e0f9203fc4e50f960a7c1b881d9173501d60018081092e01d424b8221092e11e40118a2f02be00dc644407588f201b61108ca6807b0204001803d09ce0a3c03684950a7e164c06182bf0a6100f60208002802f212443440038102000c00b803d005a005c5518081002e2a9c089896f00ea005c0408003154e00f423c802713b62aa40a58d69154a2aac0708a5e807b044c4ba8ad715a6021455d8aa1004a278c23c8ad902962b544a08d6915b5005e0408003002e00a40158c9d1932044c6408085135d005e01480168063295c6b48a58802f00ac01880170006020464c8479193e)))) (q (q (ReplayFast.packedGroup 6 0x1f2c0458c6480a730dc0448b8a807301fc6228053184d005e133801700fe311200bc07b0072034462f8c6118ba2c641bd8c27186e0594306801680a70b7401cc07b186e01f43298c6500a6317c62e8039184e02145ea40538fa2314423c87d518c5005e23c8c63002e2f5404080d11ad2317c02981ab1631014e632805306f62c6200bc4eb010e311423b84e918ca005c045c94118bd0226040807b073e2c640458c63039a19ac0448c60811713942748c6118ca06ac44586790c4e06741068c268113139403e4087963230dc630837d035a021c327864b0baa182c31385eb08f2026c04e8107021206740cd84f9044605fc11a8182810f31841be828105460a0c17180890152021c3e9848f09c205240918537096615ac081408998c20df41408c5f052a128c62e408590f22c62040c037188900be017826680ff00dc62e407d88f2318a03dc08f18a101e61da8d5e80eb00b4614406d874201b2038c7f500ea01c454a407588be27640128a9280e300dc54c406d839a1762001c2db000501a661480371845019e0fe8201021d016636382c70fa60f5c099404d8262043c3e580f90fc607e427f807a80970cb41f986bc808f028c674403d971224140744027804e241403e8027120a0a3c016823701b100c602e811d17fd009e018847d004e011c1178497044232fc01e81ce808f11f465d403d86ee03c2018c029041e009c0b8847d00d1009e23e81508047024400cc019120a008c00c80f5004e030c011803100ce0064198817501d900c600c8905004e0064011811300fe03d2013c0190d7e008a010c2f303ee01d200cc0270042006401184eb08f600f2013c0210046009c2e3815d0f96123c28180348043008400c8047006205bc5a340318046012c03380190042011c207826f070a00c4491404b803200844fa80251655011e00c8021046500e629f84e500ce194c2cc80eb053e254429881a106e210d2010c019007200845a5816f0095008601c8019004200b408b8b26804f006401382688073023c010c01908fa233200cc47b0042008c01c801901a201e43ea80ee803311ec01c806d003203bc68840198046006401c802100da011c03b805901d601345cd81a1135e326464083790111013603384e50a7e013407585990342254429883930386091c0cd80290c3e353c03889750f220da2038c33700e1011e6638117196900c6272853f0b32053c29740218072008c23d8021006213ac012804680f31f54688402180da006401c8081010a0de40188025004100c600c803908f601e4040806d010a0de414780230062295c50080b5011102161248c80810329440128c9880f3006401c828f146e009407940398032008c01c808101a211ec042804300f1021623d8039004600b43ea8c7a8103008c01c847b004e00b43ea8a2e80f300b43ea8c888073008c329803880b3194c0114039803211ec02c806d007201e4021802300ce00b46458c8901d616645cb81a112a207241c9819b1a4a1f0203cc8bf06f200b4050403980721caa036c08f0031016601186530032023c016802701ee04841bc8a28807300b408f401980b2006401c404d848a093200cc02309ca0164026847d00ce14fc2cc85310a5e070c1c98bb5003235a467d4019809a008c09d8059197232346aa80290c3e2b1c6a780190f222712033c13b02b2036c088813901950166011865300b211f4016807880b311f402c802d0159016623e8251009a0b5c011811301a204ec00c802d191e26b45cc8059039202c409f83b5192a02f46b1405984de139429f80eb053e06841b881f71afa0b4414c40198f7a057400c404d88fa0134012847d014901360578a24809711f45a94031948a01dc4b640238046241401840238046012c23e8b288097008c018847d03c6012c22f803718fd012e011847d023226b463880591925008e01889050062008c06781130096183c03f404b804a012c23e80310046033c01b8a46809711f40188023019e01340128a3c804700c44828031009611f4033802305422d442d4885f02b62d64106855507c21f3c0a140238062125c025847d00ce11ec03685a900463402036c06d092e00a4040808319fe18ec5664081892e2b2c31d8cfc80db125c68181bd00521c62033c031120a11f40188067168a117c01289f280cf11f4025847b0062019c24b845f19c6339467080fd03560dec0298ce880cf00c4025811300ce16a403f406788fa019c0128a4a80cf11f405f806706f604d2033c1ab08fa014c045404b8062019c036804b02de11f465d849709920cc40e7406d88fa241422f8cb280cf00c423e81ec8063019c018806d190231cc23e8043191900c6036806700620214593403180620234033806d018211ec04080a1008611f40a68c931922323c0d58685013e06643258093192d028663d8c7718ea027c6b48c7c810332146378c87190632240d587271ad2322a036c06708fa01b40478c8c80db11f4033806d011e2ca2036c0670062034423e806d011e11f40a68c911926323c6b481ab06f61c9c64b406d811e31c2033c03108f60204036802d014e028408a80a1021a01dc0a281ab045603fc0e4802900ce2aec3f68ad28143094c0a2827701ce00a456b8ad30fda06ac06480530141029e23e80b880db00c4016808f01a211f40368cb8810300c4040802d014e) (q (ReplayFast.packedGroup 6 0x3c1cf800b003202340ec87c106de0dc400b83e1051a001400686bc8053000c0078023073e006c0058019011a004423c8c2f0d7e00f400b8b11038602543e040278006003c011839f0036002c00c808d007e005c3e080090f7e01844cb402380360234005808f0032309200dc019011a00b400b801f04ae0064046802d002e007c00d8011004a286443c89ec803f117c005401b80320234005803f00f5002e00c800f006e02340058c43120a03ec622400b801e00dc04680190022000c1cf801b0202007c6278069001600b46c1819707c200a4049400b8046006c147800f011a004401b80030386002c11084e50a7e065401d40238006003c1cf801b006e023400c8b150022014c17581ab0cd60334026800b00ae266a00fc00f006e023400c8b150022000c6b486530016007a00dc08d0032006c034401f8cd6014a00dc00f006e023400c8b1500222f4400d8879005a021c624801700522174038401b801e00dc0468019189e35a402c40198036006423e8011001e00dc02d8188803311f400c80110006072400d801f0046003c0da861d0bbe069c31280a3006e11ec33d8149004e011c673806f001e004401b84970d7e0394143837b09f6338c2b58034804f006c4828d2d001e00dc03b89c313821f0401583930a7225ca011c011034e05f4001401f801e00dc5fd89050599006e00c808f08fa006c02e8023131a0b1c36380bb0581006e008800f0006006c23e808f0392028c0da81a702a6189430e817d0246174c2ef847b003e272c4e68027138a00fc35f80aa804f00b44d640238032023c008800f0006006c23e81c901620ccc60386531816008c18186bf0301008e0088003039200643c88d4f0c3e35545f2401b811e006423e8b0700360dc43638003011e004400c898302fa068402283b30541006e007808f08fa006c01186251a5a0db46be83e1169e117c3e781f28047000c23e801b002207246aa8b288037028c5ac40138022069c0228653181500460088013004e023c1044013811a3084011800f000602346108011011e021400d8999001200b40148b13002e01c4445801300a5006e0468c2100220094507804f0036005a011c025141d006e04686068023003c01b8c6f004e023401c400f811a003c0088c3900322fd2008c08d0022006c007c011011a003c58d8c390062314a007c00f004e31d2007c00303920044019800f034e010c0cd86630fca18940a481230c9a025c01140338022087a018c043001d006e018801b0086300c00c8c528037023400d806b18a500c60468b1b00322c2a008c47d002202340254011802201940468b1b001e09ec61c81a718da01a443c8025041a00b46338a170dba00cc00b4011811a0064045808d00322c6c61c8031188e0a3c034806318ce010442b88591ad2319c63680830022014a031c08d003200b40128017019e285a020c019011a2c6c61c803100d2311c0208053010600b463685a9002d0106046803b89ca05e2018c03b185201fc044401b801e006423e8030801f006c65b8101001e30e423e808f1975006e080800f0036311c080800f011e314c020804b9ad2022a020c101001e31b4080800f0082005c01f8c6710f230a2020c101001e01d201ec08f09ca14fc14c80c50a65006e23e801a803f0b1c3638229003d008602580208037069c080801b0596037c01f89050047000c0e48c8f106e33f200dc01b011e0ae200dc01b19c1001e3c18d4107ba0a2a001c00700060064011803b170d008e01b80910007008c003800300e600f45d98043176900f60398023007a010c08d403d800e22e2011c007174a00dc5d540078082001c23e808f1731001e0038041022600f400c80230006028c0168bc910f22be2003c007000618c2020c003011a03a201ecb85004e2e52003c03d000e038c01d8019013100f6039800f007a0104011c00300462dd2020c073001e00f4047800700062ed45db8af7177e0fac0208985024a11ec0318bbd0faa2eea020c061008101ce001800f08fa03a2001c07d0006026c0598073092e059c01d82548137003c5b9400380fa01cc0808003092e059c04cc9fb004a2e0a03ec07308fa241422f89ff004a2e62039c073006e01f40ef8091803200ec5c6407d806e2eac0218bb70202003c23e8b8c80e701cc4828bb080e711f4039808d171901ce01b808d10ed01ae0478c4680b33134016801708f201ca026c04d00d6033c6248479189a16a46118059189d01ae06e801680b3059458a404d984601f46214039987200dc619400781460164307804d001e194c01c8007186900e604880a3009a003c3298039020a005c02c860f035201ac62c8c53162e0dec2698b888123028c02c860f009a003c5e98653000d00c60188c0280b311f4026800f00b2194c0294059809a003c307808b009a003c307826b012206a4026800f09d6183c120847900b20334590405980b22692048c04d001e183c5e780650ca6016401c825d1602261c0668b72809b013400c810501210136307804c81271f3c038409181a2099a046c03b001d022e23c8c6a8113009450b4087804a2842042c027186902066b48c5880a731a401c80528093035c02487c3013100e66168039185a01fe22f807a80fb241403dc02d002d014e01b8c4a8073009450d401798ba014c613803918c2005c5ea8c371a7e) (ReplayFast.packedGroup 4 0x26007800b003202340038017007e0014000805300360044001897f1342222c0c88286800f000c007839f000a023400c800100a6006c008802b0f8201c433785df000e00244bf828713410026006800b0032023416386c7003a02ec1364007801a002c00c808d000e0074030826c800f001400c808d04e9001600d800f0006001404680190016023c58b808d00320004029801b0016023c008800f000602c41bd82a50ba61744355866f050e35f462a803f002d0006005808f003202340088003003e0004004813b000e008458b80b1004604fc0bb807918b1008e00180b1001604ec047808d007600f41c980c510ae02dc0df84430386075c3c882430bae03542e085d10092017a010c00f0006007c002801a8013006c006800b011e0064046800f00062f4c002c0090009007e006800b0032023400f805d130e06c416381b714060084017401f80160064046813b00a2007c13a8016803f0064046800b0276014400f8967004a265a00dc00d001600640468bdf003600744d3401b801e000c00d808d0016023c00c8c5b073e00240ec86cf06e2014c14680230042005a011c08d003200b4618401b811a0064591400d8032023400d8c310006003c011839f0036002c00c808d0022009c0148053185600142b680090b62076c4cb40058006))) (q (ReplayFast.packedGroup 3 0x23c4ce8b17016200042a4800f002204fc0bb8c59076a073403687090026019c05e40058002194c00780030022002c36383710012076433c8627073e001416380010a920064046810b04ba01541dc83d707b20f34269870f033a1e6c37e81c5038e14ec06380d30d621acc39187990c5e34e4200821b00290026002800b0d8e0dc4000808f00320234008800f00062f4c00380530352134c04040078ca60002002c01d00150006005808f00320234006800500022f4c00e899c8003023400c800100a6006c006800b0022003c001839f000e005c01f800903620b1c363801d05f2042c5ec825d00aa15f41e6856d0f39) (q (ReplayFast.packedGroup 1 0x2c0478019011a00440078003000e014c0008177001200340d5866b019a114a006c0010012023400c821c800335a400040098006006404680050016) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23075 : (runProg 6 (evenMask 217) (s23075,get4 s23075 0) p23075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h66 h67 h73 h77 h85 h89 h114 h116 h119
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u74 := (R u77 (R u73 (R u65 Z437 65) 73) 77)
  have u75 := (R u77 (R u73 (R u65 Z443 65) 73) 77)
  have u105 := (R u77 (R u73 (R u65 Z450 65) 73) 77)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s23075 := ⟨⟨⟨⟨⟨⟨Z141,Z5868,Z141,Z141⟩,⟨(R u96 Z1456 96),(R Z6924 u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2352 48),Z7531,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3488⟩,⟨⟨Z379,(R (R Z6172 u74 74) u75 75),Z379,Z379⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7083 u85 85),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u116 Z2673 116),(R Z7644 u85 85),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3722⟩,⟨⟨Z883,(R (R Z6465 u85 85) u105 105),Z883,Z883⟩,⟨Z1963,(R Z7202 u74 74),Z1963,Z1963⟩,⟨Z2978,(R Z7780 u105 105),Z2978,Z2978⟩,Z4953⟩,⟨⟨(R u32 Z1215 32),(R (R Z6752 u74 74) u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2162,(R Z7319 u75 75),Z2162,Z2162⟩,Z3207,Z5499⟩⟩,⟨⟨⟨(R Z192 u67 67),Z6020,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1532 32),(R (R Z6971 u85 85) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2402 48),(R (R Z7567 u85 85) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3557⟩,⟨⟨Z519,(R (R Z6246 u75 75) u85 85),Z519,Z519⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7110 u85 85),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2750,(R Z7666 u85 85),Z2750,Z2750⟩,Z3829⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6516 u89 89),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u119 Z2006 119),(R Z7225 u74 74),(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3026,Z5120⟩,⟨⟨Z1307,Z6813,Z1307,Z1307⟩,⟨Z2205,(R (R Z7341 u75 75) u85 85),Z2205,Z2205⟩,(R u48 (R u32 Z3280 32) 48),Z5649⟩⟩,⟨⟨⟨Z267,Z6062,Z267,Z267⟩,⟨(R u32 Z1582 32),(R Z6994 u105 105),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2433 112),(R Z7587 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3619⟩,⟨⟨(R (R Z614 u74 74) u75 75),(R Z6354 u85 85),(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u116 Z1854 116),Z7134,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u119 Z2821 119),(R Z7703 u89 89),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3868⟩,⟨⟨Z1036,(R Z6576 u105 105),Z1036,Z1036⟩,⟨(R u48 Z2035 48),(R (R Z7246 u74 74) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u116 Z3086 116),Z5309⟩,⟨⟨(R Z1359 u74 74),Z6840,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2253 48),(R (R Z7370 u75 75) u105 105),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3351,Z5724⟩⟩,⟨⟨⟨Z310,(R Z6121 u85 85),Z310,Z310⟩,⟨(R u96 Z1646 96),(R (R Z7042 u74 74) u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2477 112),Z7609,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3668⟩,⟨⟨(R u77 Z706 77),(R Z6424 u105 105),(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7156 u105 105),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u119 (R u116 Z2867 116) 119),(R Z7734 u105 105),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩,Z4778⟩,⟨⟨(R Z1143 u85 85),Z6680,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u112 Z2073 112),(R Z7270 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3152,Z5439⟩,⟨⟨(R (R Z1412 u75 75) u89 89),Z6892,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2295,(R (R Z7501 u85 85) u89 89),Z2295,Z2295⟩,Z3434,Z5815⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5946,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1473,Z6950,Z1473,Z1473⟩,⟨(R u48 Z2362 48),Z7537,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3495⟩,⟨⟨Z403,(R (R Z6188 u74 74) u85 85),Z403,Z403⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z7088 u105 105),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7650 u85 85),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3756⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6484 u85 85),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1970,(R Z7207 u74 74),Z1970,Z1970⟩,⟨(R Z2993 u114 114),Z7795,(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4996⟩,⟨⟨(R u32 Z1221 32),(R Z6794 u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z7323 u75 75),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,(R Z3232 u55 55),Z5508⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z6031,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨(R u96 Z1549 96),(R (R Z6975 u85 85) u105 105),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2406 48),(R (R Z7571 u85 85) u105 105),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3564⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z6258 u75 75),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1825,(R Z7116 u85 85),Z1825,Z1825⟩,⟨(R Z2758 u53 53),(R (R Z7672 u85 85) u105 105),(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z3847⟩,⟨⟨Z1003,Z6536,Z1003,Z1003⟩,⟨(R u119 Z2015 119),(R (R Z7229 u74 74) u85 85),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3037,Z5164⟩,⟨⟨Z1316,(R (R Z6818 u85 85) u89 89),Z1316,Z1316⟩,⟨Z2214,(R (R Z7345 u75 75) u89 89),Z2214,Z2214⟩,(R u112 (R u96 Z3306 96) 112),Z5671⟩⟩,⟨⟨⟨Z293,Z6072,Z293,Z293⟩,⟨(R u96 Z1605 96),Z7004,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2437 112),Z7592,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3635⟩,⟨⟨(R u77 Z647 77),Z6372,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1866,(R Z7138 u105 105),Z1866,Z1866⟩,⟨(R u119 Z2829 119),(R Z7709 u89 89),(R u119 Z2829 119),(R u119 Z2829 119)⟩,Z3875⟩,⟨⟨Z1095,Z6598,Z1095,Z1095⟩,⟨(R u48 Z2044 48),(R (R Z7250 u74 74) u105 105),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3105,Z5414⟩,⟨⟨Z1374,Z6853,Z1374,Z1374⟩,⟨(R u48 Z2260 48),(R Z7376 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3394,Z5749⟩⟩,⟨⟨⟨Z336,Z6130,Z336,Z336⟩,⟨(R u96 Z1650 96),(R (R Z7046 u74 74) u105 105),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2481 112),(R Z7615 u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3680⟩,⟨⟨(R Z747 u13 13),(R (R Z6450 u85 85) u89 89),(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1932,Z7170,Z1932,Z1932⟩,⟨(R u113 Z2930 113),Z7740,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4807⟩,⟨⟨Z1147,(R Z6719 u85 85),Z1147,Z1147⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7285 u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3157,Z5453⟩,⟨⟨(R u32 Z1425 32),Z6899,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2307,(R (R Z7505 u85 85) u105 105),Z2307,Z2307⟩,Z3451,Z5845⟩⟩⟩,⟨⟨⟨⟨Z184,Z5979,Z184,Z184⟩,⟨(R u77 Z1502 77),Z6961,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2376 112),Z7545,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3510⟩,⟨⟨Z472,(R (R Z6206 u74 74) u105 105),Z472,Z472⟩,⟨Z1770,Z7094,Z1770,Z1770⟩,⟨(R u113 Z2712 113),(R Z7655 u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3761⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z6489 u85 85),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1976,(R (R Z7215 u74 74) u85 85),Z1976,Z1976⟩,⟨Z2999,(R Z7801 u105 105),Z2999,Z2999⟩,Z5030⟩,⟨⟨(R u96 Z1238 96),Z6803,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2188 u74 74),(R Z7330 u75 75),(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R Z3236 u55 55),Z5606⟩⟩,⟨⟨⟨(R u5 Z249 5),(R Z6038 u75 75),(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u96 Z1560 96),(R Z6981 u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2410 48),(R Z7577 u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3595⟩,⟨⟨Z567,(R (R Z6268 u75 75) u105 105),Z567,Z567⟩,⟨Z1845,(R Z7120 u89 89),Z1845,Z1845⟩,⟨Z2776,(R Z7686 u85 85),Z2776,Z2776⟩,Z3858⟩,⟨⟨(R u116 Z1019 116),Z6552,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u119 Z2019 119),(R (R Z7235 u74 74) u85 85),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R Z3047 u115 115),Z5209⟩,⟨⟨Z1333,(R (R Z6822 u85 85) u105 105),Z1333,Z1333⟩,⟨(R (R Z2237 u75 75) u105 105),(R Z7353 u75 75),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,Z3326,Z5692⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6090,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1633 32),(R Z7009 u105 105),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2463 48),Z7597,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3644⟩,⟨⟨(R u77 (R u73 Z656 73) 77),(R Z6401 u85 85),(R u77 (R u73 Z656 73) 77),(R u77 (R u73 Z656 73) 77)⟩,⟨(R u5 Z1880 5),Z7144,(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z7715 u89 89) u105 105),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z3882⟩,⟨⟨Z1105,Z6612,Z1105,Z1105⟩,⟨(R u48 Z2050 48),(R (R Z7258 u74 74) u105 105),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3121,Z5431⟩,⟨⟨Z1385,Z6860,Z1385,Z1385⟩,⟨(R u112 Z2274 112),Z7491,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3412,Z5799⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z6136,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1654 96),(R Z7055 u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2485 112),(R (R Z7634 u85 85) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3699⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6455 u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1950,(R (R Z7175 u74 74) u75 75),Z1950,Z1950⟩,⟨Z2962,Z7747,Z2962,Z2962⟩,Z4811⟩,⟨⟨(R u119 Z1192 119),(R Z6737 u89 89),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2136,(R Z7292 u74 74),Z2136,Z2136⟩,Z3181,Z5468⟩,⟨⟨(R u32 Z1432 32),(R Z6907 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u77 Z2330 77),(R Z7513 u89 89),(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3456,Z5856⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z6000,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1521 32),Z6966,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2387 112),Z7559,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3528⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R Z6230 u74 74),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1796,(R Z7100 u105 105),Z1796,Z1796⟩,⟨(R u113 Z2724 113),(R (R Z7660 u85 85) u105 105),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3813⟩,⟨⟨Z967,(R Z6498 u89 89),Z967,Z967⟩,⟨(R Z1998 u55 55),(R Z7219 u74 74),(R Z1998 u55 55),(R Z1998 u55 55)⟩,(R u51 Z3007 51),Z5053⟩,⟨⟨Z1255,(R Z6807 u89 89),Z1255,Z1255⟩,⟨Z2193,(R (R Z7334 u75 75) u85 85),Z2193,Z2193⟩,(R u119 Z3255 119),Z5638⟩⟩,⟨⟨⟨(R u5 Z257 5),Z6050,(R u5 Z257 5),(R u5 Z257 5)⟩,⟨(R u32 Z1575 32),(R (R Z6985 u89 89) u105 105),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2429 112),(R (R Z7581 u89 89) u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3615⟩,⟨⟨Z590,(R Z6284 u75 75),Z590,Z590⟩,⟨(R u116 Z1850 116),Z7128,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2785 u114 114),(R Z7697 u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3862⟩,⟨⟨(R u116 Z1028 116),Z6570,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u119 Z2023 119),(R (R Z7239 u74 74) u89 89),(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z3075,Z5250⟩,⟨⟨(R Z1355 u89 89),(R Z6828 u85 85),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2242,(R Z7365 u75 75),Z2242,Z2242⟩,Z3335,Z5706⟩⟩,⟨⟨⟨(R u5 Z302 5),(R Z6108 u75 75),(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R u32 Z1642 32),Z7015,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2473 112),Z7603,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3660⟩,⟨⟨(R Z692 u13 13),Z6412,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨Z1911,Z7150,Z1911,Z1911⟩,⟨(R (R Z2861 u52 52) u55 55),(R Z7730 u89 89),(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩,Z3886⟩,⟨⟨Z1133,(R Z6642 u105 105),Z1133,Z1133⟩,⟨(R u112 Z2065 112),(R Z7264 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3133,Z5435⟩,⟨⟨(R Z1408 u89 89),Z6888,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2281 112),Z7496,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3424,Z5810⟩⟩,⟨⟨⟨Z365,Z6158,Z365,Z365⟩,⟨(R u96 Z1658 96),(R Z7060 u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R Z7640 u85 85) u89 89),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3706⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6460 u85 85),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1955,(R (R Z7180 u74 74) u75 75),Z1955,Z1955⟩,⟨(R (R Z2970 u50 50) u57 57),Z7774,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4900⟩,⟨⟨Z1201,Z6743,Z1201,Z1201⟩,⟨Z2145,(R Z7311 u75 75),Z2145,Z2145⟩,Z3194,Z5479⟩,⟨⟨(R u96 Z1446 96),(R Z6916 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2348,(R Z7521 u89 89),Z2348,Z2348⟩,Z3463,Z5862⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5870,Z158,Z158⟩,⟨(R u96 Z1457 96),Z6946,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2359 48),(R Z7532 u105 105),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3489⟩,⟨⟨Z380,(R Z6178 u74 74),Z380,Z380⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7085,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u116 Z2674 116),(R (R Z7645 u85 85) u105 105),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3733⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6466 u85 85) u105 105),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1966,(R (R Z7203 u74 74) u85 85),Z1966,Z1966⟩,⟨Z2979,(R Z7781 u105 105),Z2979,Z2979⟩,Z4959⟩,⟨⟨(R u32 Z1216 32),(R Z6755 u74 74),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2176,(R (R Z7320 u75 75) u85 85),Z2176,Z2176⟩,Z3208,Z5501⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z6026,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u32 Z1533 32),(R Z6972 u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2403 48),(R Z7568 u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3559⟩,⟨⟨Z522,(R (R Z6248 u75 75) u85 85),Z522,Z522⟩,⟨Z1818,(R (R Z7111 u85 85) u105 105),Z1818,Z1818⟩,⟨Z2754,(R (R Z7668 u85 85) u105 105),Z2754,Z2754⟩,Z3830⟩,⟨⟨Z989,(R Z6522 u89 89),Z989,Z989⟩,⟨Z2007,(R Z7226 u74 74),Z2007,Z2007⟩,Z3028,Z5121⟩,⟨⟨Z1310,Z6815,Z1310,Z1310⟩,⟨Z2206,(R (R Z7342 u75 75) u85 85),Z2206,Z2206⟩,(R u48 (R u32 Z3283 32) 48),Z5652⟩⟩,⟨⟨⟨Z287,Z6063,Z287,Z287⟩,⟨(R u96 Z1599 96),Z7000,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2434 112),Z7588,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3620⟩,⟨⟨(R Z616 u75 75),(R Z6356 u85 85),(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u116 Z1856 116),Z7135,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u119 Z2822 119),(R Z7704 u89 89),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3869⟩,⟨⟨(R u5 Z1050 5),Z6584,(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨(R u48 Z2038 48),(R (R Z7247 u74 74) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u116 Z3087 116),Z5312⟩,⟨⟨Z1360,Z6847,Z1360,Z1360⟩,⟨(R u48 Z2254 48),(R Z7372 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3352,Z5738⟩⟩,⟨⟨⟨(R u5 Z315 5),(R Z6122 u85 85),(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R u96 Z1647 96),(R Z7043 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2478 112),Z7610,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3672⟩,⟨⟨(R Z723 u74 74),Z6432,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1924,(R Z7157 u105 105),Z1924,Z1924⟩,⟨(R u119 (R u116 Z2873 116) 119),Z7736,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩,Z4800⟩,⟨⟨(R Z1144 u85 85),Z6684,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u112 Z2074 112),(R Z7271 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3153,Z5440⟩,⟨⟨(R u32 Z1414 32),Z6893,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2300,(R Z7502 u85 85),Z2300,Z2300⟩,Z3436,Z5816⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5950,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1479,Z6951,Z1479,Z1479⟩,⟨(R u48 Z2363 48),Z7538,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3496⟩,⟨⟨Z404,(R Z6200 u74 74),Z404,Z404⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z7090,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7651 u85 85),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3758⟩,⟨⟨Z920,(R Z6485 u85 85),Z920,Z920⟩,⟨Z1971,(R (R Z7208 u74 74) u105 105),Z1971,Z1971⟩,⟨(R Z2994 u114 114),Z7796,(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z5001⟩,⟨⟨(R u96 Z1229 96),(R Z6795 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2185 u74 74) u105 105),(R Z7324 u75 75),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,(R Z3233 u55 55),Z5583⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),(R Z6034 u74 74),(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u96 Z1556 96),(R Z6977 u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2407 48),(R Z7573 u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3566⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z6260 u75 75),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1827,(R Z7117 u85 85),Z1827,Z1827⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7680 u85 85),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3848⟩,⟨⟨(R Z1014 u52 52),Z6538,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z2016,(R (R Z7230 u74 74) u85 85),Z2016,Z2016⟩,Z3041,Z5189⟩,⟨⟨Z1317,(R Z6819 u85 85),Z1317,Z1317⟩,⟨Z2223,(R (R (R Z7346 u75 75) u89 89) u105 105),Z2223,Z2223⟩,(R u112 (R u96 Z3309 96) 112),Z5678⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z6074 u105 105),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1606 96),Z7006,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2456 48),Z7594,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3637⟩,⟨⟨(R u77 Z648 77),(R Z6374 u105 105),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1871,Z7140,Z1871,Z1871⟩,⟨(R u119 Z2833 119),(R Z7710 u89 89),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3877⟩,⟨⟨Z1099,Z6599,Z1099,Z1099⟩,⟨(R u48 Z2045 48),(R Z7252 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3108,Z5417⟩,⟨⟨Z1375,Z6854,Z1375,Z1375⟩,⟨(R u48 Z2261 48),(R (R Z7378 u75 75) u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3395,Z5752⟩⟩,⟨⟨⟨Z346,Z6132,Z346,Z346⟩,⟨(R u96 Z1651 96),(R Z7050 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2482 112),(R Z7616 u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3684⟩,⟨⟨(R Z748 u13 13),(R (R Z6452 u85 85) u89 89),(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1936,Z7171,Z1936,Z1936⟩,⟨Z2946,(R Z7741 u105 105),Z2946,Z2946⟩,Z4808⟩,⟨⟨Z1148,(R Z6720 u89 89),Z1148,Z1148⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7286 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3158,Z5454⟩,⟨⟨(R u32 Z1426 32),Z6900,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2312,(R Z7507 u85 85),Z2312,Z2312⟩,Z3452,Z5849⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z5981 u85 85),Z185,Z185⟩,⟨(R u77 Z1508 77),Z6962,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2377 112),(R Z7547 u105 105),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3517⟩,⟨⟨Z475,(R (R Z6207 u74 74) u105 105),Z475,Z475⟩,⟨(R u51 Z1771 51),(R Z7095 u85 85),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u113 Z2713 113),(R Z7657 u85 85),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3762⟩,⟨⟨Z936,(R Z6492 u85 85),Z936,Z936⟩,⟨Z1977,(R (R Z7216 u74 74) u89 89),Z1977,Z1977⟩,⟨(R u51 Z3004 51),(R Z7802 u105 105),(R u51 Z3004 51),(R u51 Z3004 51)⟩,Z5038⟩,⟨⟨(R u96 Z1241 96),Z6804,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2189,(R Z7331 u75 75),Z2189,Z2189⟩,(R u119 Z3248 119),Z5618⟩⟩,⟨⟨⟨(R u5 Z251 5),(R Z6040 u75 75),(R u5 Z251 5),(R u5 Z251 5)⟩,⟨(R u96 Z1561 96),(R Z6982 u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2411 48),(R Z7578 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3596⟩,⟨⟨Z568,(R Z6274 u75 75),Z568,Z568⟩,⟨Z1846,(R (R Z7121 u89 89) u105 105),Z1846,Z1846⟩,⟨(R Z2781 u114 114),(R Z7688 u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3859⟩,⟨⟨(R u116 Z1022 116),Z6560,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u119 Z2020 119),(R (R Z7236 u74 74) u85 85),(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R Z3049 u115 115),Z5214⟩,⟨⟨Z1348,(R Z6824 u85 85),Z1348,Z1348⟩,⟨(R (R Z2238 u75 75) u105 105),(R Z7354 u75 75),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,Z3328,Z5697⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z6102 u74 74),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1636 32),Z7011,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2465 48),(R Z7598 u105 105),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3654⟩,⟨⟨(R u77 (R u73 Z657 73) 77),(R Z6402 u85 85),(R u77 (R u73 Z657 73) 77),(R u77 (R u73 Z657 73) 77)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7145 u105 105),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R Z7716 u89 89) u105 105),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z3883⟩,⟨⟨Z1113,Z6624,Z1113,Z1113⟩,⟨(R u112 Z2058 112),(R Z7260 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3127 u53 53) u57 57),Z5432⟩,⟨⟨Z1395,Z6861,Z1395,Z1395⟩,⟨(R u112 Z2275 112),Z7492,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3418,Z5804⟩⟩,⟨⟨⟨Z353,Z6138,Z353,Z353⟩,⟨(R u96 Z1655 96),(R (R Z7056 u75 75) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2487 112),(R (R Z7635 u85 85) u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3701⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6456 u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1951,(R (R (R Z7176 u74 74) u75 75) u85 85),Z1951,Z1951⟩,⟨Z2965,(R Z7769 u105 105),Z2965,Z2965⟩,Z4841⟩,⟨⟨(R u119 Z1193 119),Z6738,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2138,(R Z7307 u75 75),Z2138,Z2138⟩,Z3184,Z5469⟩,⟨⟨(R u96 Z1440 96),(R Z6908 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u77 Z2336 77),(R Z7514 u89 89),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3458,Z5857⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z6004 u105 105),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1522 32),Z6968,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2388 112),Z7560,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3533⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z6232 u74 74),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7107 u85 85) u89 89),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2734,(R Z7662 u85 85),Z2734,Z2734⟩,Z3823⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z6506 u89 89) u105 105),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z2001 u55 55),(R (R Z7220 u74 74) u105 105),(R Z2001 u55 55),(R Z2001 u55 55)⟩,Z3009,Z5054⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6808,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2202,(R (R Z7335 u75 75) u85 85),Z2202,Z2202⟩,Z3260,Z5640⟩⟩,⟨⟨⟨Z261,(R Z6053 u85 85),Z261,Z261⟩,⟨(R u32 Z1576 32),(R Z6990 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2430 112),(R Z7583 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3616⟩,⟨⟨Z591,(R Z6288 u75 75),Z591,Z591⟩,⟨Z1851,Z7129,Z1851,Z1851⟩,⟨(R Z2786 u114 114),(R (R Z7698 u89 89) u105 105),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3863⟩,⟨⟨(R u116 Z1030 116),Z6571,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2025,(R (R Z7240 u74 74) u89 89),Z2025,Z2025⟩,(R Z3077 u52 52),Z5282⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R Z6831 u89 89),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2247 48),(R Z7367 u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3337,Z5707⟩⟩,⟨⟨⟨(R u5 Z304 5),Z6114,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨(R u96 Z1643 96),(R (R Z7037 u74 74) u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2474 112),Z7604,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3661⟩,⟨⟨(R Z694 u13 13),Z6418,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R (R Z1919 u69 69) u97 97),Z7151,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2862 u52 52) u55 55),(R Z7731 u89 89),(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩,Z4744⟩,⟨⟨Z1138,(R Z6646 u105 105),Z1138,Z1138⟩,⟨(R u112 Z2067 112),(R (R Z7265 u74 74) u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3134,Z5436⟩,⟨⟨(R (R Z1409 u75 75) u89 89),(R Z6889 u85 85),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2285 112),Z7498,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3428,Z5812⟩⟩,⟨⟨⟨Z366,Z6162,Z366,Z366⟩,⟨Z1712,(R (R Z7061 u75 75) u105 105),Z1712,Z1712⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z7641 u85 85) u89 89),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3708⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6461 u85 85),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1956,(R (R Z7185 u74 74) u75 75),Z1956,Z1956⟩,⟨(R (R Z2971 u50 50) u57 57),Z7775,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4903⟩,⟨⟨(R u32 Z1206 32),Z6745,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2146,(R Z7312 u75 75),Z2146,Z2146⟩,Z3203,Z5480⟩,⟨⟨(R u96 Z1450 96),(R Z6919 u75 75),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2349 48),Z7522,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3464,Z5864⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5871,Z159,Z159⟩,⟨(R u96 Z1458 96),(R Z6947 u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2360 48),Z7534,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3491⟩,⟨⟨Z400,(R Z6184 u74 74),Z400,Z400⟩,⟨Z1749,Z7086,Z1749,Z1749⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7647 u85 85),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3735⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6468 u85 85) u105 105),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1968,(R (R Z7204 u74 74) u89 89),Z1968,Z1968⟩,⟨Z2984,Z7790,Z2984,Z2984⟩,Z4984⟩,⟨⟨(R u32 Z1218 32),(R Z6770 u75 75),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2179,(R (R Z7321 u75 75) u89 89),Z2179,Z2179⟩,Z3210,Z5503⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z6028,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨(R u32 Z1534 32),(R Z6973 u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2404 48),(R Z7569 u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3560⟩,⟨⟨Z531,(R Z6254 u75 75),Z531,Z531⟩,⟨Z1819,(R Z7113 u85 85),Z1819,Z1819⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7670 u85 85) u105 105),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3831⟩,⟨⟨Z992,(R Z6524 u89 89),Z992,Z992⟩,⟨(R u119 Z2009 119),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z3029,Z5132⟩,⟨⟨Z1313,Z6816,Z1313,Z1313⟩,⟨Z2208,(R (R Z7343 u75 75) u89 89),Z2208,Z2208⟩,(R u48 (R u32 Z3284 32) 48),Z5658⟩⟩,⟨⟨⟨Z288,Z6066,Z288,Z288⟩,⟨(R u96 Z1603 96),Z7001,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2435 112),Z7589,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3632⟩,⟨⟨(R Z617 u74 74),Z6364,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u116 Z1858 116),Z7136,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u119 Z2827 119),(R (R Z7705 u89 89) u105 105),(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z3873⟩,⟨⟨(R u5 Z1056 5),Z6590,(R u5 Z1056 5),(R u5 Z1056 5)⟩,⟨(R u48 Z2039 48),(R Z7248 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u116 Z3092 116),Z5314⟩,⟨⟨Z1363,Z6848,Z1363,Z1363⟩,⟨(R u48 Z2255 48),(R Z7374 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3392,Z5741⟩⟩,⟨⟨⟨Z334,(R Z6126 u89 89),Z334,Z334⟩,⟨(R u96 Z1648 96),(R Z7044 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2479 112),Z7611,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3675⟩,⟨⟨Z724,Z6440,Z724,Z724⟩,⟨Z1927,Z7164,Z1927,Z1927⟩,⟨(R u113 Z2921 113),Z7738,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4802⟩,⟨⟨(R Z1145 u85 85),Z6713,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u112 Z2076 112),(R (R Z7275 u74 74) u105 105),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3155,Z5441⟩,⟨⟨(R u32 Z1418 32),(R Z6894 u105 105),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2301,(R Z7503 u85 85),Z2301,Z2301⟩,Z3437,Z5834⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5956,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1484,(R Z6959 u85 85),Z1484,Z1484⟩,⟨(R u48 Z2364 48),(R Z7539 u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3500⟩,⟨⟨Z405,(R Z6201 u74 74),Z405,Z405⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z7092,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7652 u85 85),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3759⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6486 u85 85),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1972,(R Z7213 u74 74),Z1972,Z1972⟩,⟨(R Z2996 u114 114),(R Z7798 u105 105),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z5026⟩,⟨⟨(R u96 Z1232 96),Z6797,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2186 u74 74) u105 105),(R (R Z7325 u75 75) u105 105),(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,Z3234,Z5586⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),(R Z6035 u74 74),(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨(R u96 Z1558 96),(R Z6979 u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2408 48),(R Z7575 u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3579⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6262 u75 75),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1843 u52 52),(R Z7118 u89 89),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2762,(R Z7681 u85 85),Z2762,Z2762⟩,Z3849⟩,⟨⟨Z1017,Z6540,Z1017,Z1017⟩,⟨(R u119 Z2017 119),(R (R (R Z7231 u74 74) u85 85) u105 105),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z3044,Z5192⟩,⟨⟨Z1327,(R Z6820 u85 85),Z1327,Z1327⟩,⟨Z2232,(R (R Z7351 u75 75) u89 89),Z2232,Z2232⟩,(R u112 (R u96 Z3310 96) 112),Z5679⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z6076 u105 105),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1607 96),Z7007,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2459 48),Z7595,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3639⟩,⟨⟨(R u77 (R u73 Z650 73) 77),(R Z6376 u105 105),(R u77 (R u73 Z650 73) 77),(R u77 (R u73 Z650 73) 77)⟩,⟨Z1873,Z7142,Z1873,Z1873⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z7711 u89 89),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z3880⟩,⟨⟨Z1101,Z6600,Z1101,Z1101⟩,⟨(R u48 Z2047 48),(R Z7255 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3109,Z5418⟩,⟨⟨Z1376,Z6855,Z1376,Z1376⟩,⟨(R u112 Z2269 112),(R Z7489 u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3397,Z5785⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z6133,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1652 96),(R Z7051 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2483 112),(R Z7617 u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3688⟩,⟨⟨(R u77 Z764 77),(R Z6453 u85 85),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1943,Z7172,Z1943,Z1943⟩,⟨Z2958,Z7745,Z2958,Z2958⟩,Z4809⟩,⟨⟨Z1160,Z6723,Z1160,Z1160⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7290 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3163,Z5459⟩,⟨⟨(R u32 Z1430 32),(R Z6904 u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2318 u13 13),(R Z7510 u85 85),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3454,Z5852⟩⟩⟩,⟨⟨⟨⟨Z186,(R Z5982 u85 85),Z186,Z186⟩,⟨(R (R Z1514 u85 85) u89 89),Z6963,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2385 112),(R Z7550 u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3521⟩,⟨⟨Z478,(R Z6216 u74 74),Z478,Z478⟩,⟨(R u51 Z1773 51),Z7097,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7658 u85 85),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3763⟩,⟨⟨(R u51 Z945 51),(R Z6494 u89 89),(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1978,(R Z7217 u74 74),Z1978,Z1978⟩,⟨Z3005,Z7810,Z3005,Z3005⟩,Z5042⟩,⟨⟨(R u96 Z1244 96),Z6805,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2191,(R (R (R Z7332 u75 75) u85 85) u89 89),Z2191,Z2191⟩,(R u119 Z3252 119),Z5624⟩⟩,⟨⟨⟨(R u5 Z255 5),Z6046,(R u5 Z255 5),(R u5 Z255 5)⟩,⟨(R u32 Z1573 32),(R Z6983 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2427,(R Z7579 u89 89),Z2427,Z2427⟩,Z3613⟩,⟨⟨Z569,(R Z6276 u75 75),Z569,Z569⟩,⟨(R u116 Z1847 116),(R Z7125 u89 89),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2782 u114 114),(R Z7689 u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3860⟩,⟨⟨(R u116 Z1024 116),Z6564,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z2021,(R (R Z7237 u74 74) u85 85),Z2021,Z2021⟩,(R Z3050 u115 115),Z5217⟩,⟨⟨Z1351,(R Z6826 u85 85),Z1351,Z1351⟩,⟨(R (R Z2239 u75 75) u105 105),(R Z7362 u75 75),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,Z3331,Z5700⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z6104 u74 74),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1638 32),Z7013,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2471 48),Z7600,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3656⟩,⟨⟨(R u77 (R Z668 u69 69) 77),(R Z6404 u85 85),(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1899,Z7147,Z1899,Z1899⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R Z7717 u89 89) u105 105),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z3884⟩,⟨⟨Z1114,Z6628,Z1114,Z1114⟩,⟨(R u112 Z2061 112),(R Z7262 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z3130 u53 53) u57 57),Z5433⟩,⟨⟨Z1404,(R Z6884 u74 74),Z1404,Z1404⟩,⟨(R u112 Z2279 112),Z7493,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3420,Z5807⟩⟩,⟨⟨⟨Z354,(R Z6142 u105 105),Z354,Z354⟩,⟨(R u96 Z1656 96),(R (R Z7057 u75 75) u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2515 113),(R (R (R Z7636 u85 85) u89 89) u105 105),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3703⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6457 u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1953,(R (R (R Z7177 u74 74) u75 75) u89 89),Z1953,Z1953⟩,⟨(R (R Z2967 u50 50) u57 57),Z7771,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4848⟩,⟨⟨(R u119 Z1194 119),Z6740,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2141,(R (R Z7308 u75 75) u85 85),Z2141,Z2141⟩,Z3191,Z5470⟩,⟨⟨(R u96 Z1444 96),(R Z6909 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u77 Z2341 77),(R (R Z7515 u89 89) u105 105),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3460,Z5859⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z6012,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1530 32),Z6969,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2389 112),Z7564,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3553⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z6244 u75 75),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7108 u85 85),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2748,(R Z7664 u85 85),Z2748,Z2748⟩,Z3827⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z6508 u89 89) u105 105),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z2002 u55 55),(R Z7222 u74 74),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3018,Z5056⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6809,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2203,(R (R (R Z7336 u75 75) u85 85) u105 105),Z2203,Z2203⟩,Z3264,Z5641⟩⟩,⟨⟨⟨Z262,(R Z6054 u85 85),Z262,Z262⟩,⟨(R u32 Z1578 32),Z6992,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2431 112),(R Z7585 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3617⟩,⟨⟨(R (R Z612 u74 74) u75 75),(R Z6290 u75 75),(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u116 Z1852 116),(R Z7130 u105 105),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u119 Z2815 119),(R Z7700 u89 89),(R u119 Z2815 119),(R u119 Z2815 119)⟩,Z3864⟩,⟨⟨(R u116 Z1031 116),Z6572,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2030,(R (R (R Z7241 u74 74) u89 89) u105 105),Z2030,Z2030⟩,(R Z3078 u52 52),Z5284⟩,⟨⟨(R (R Z1357 u74 74) u89 89),(R Z6836 u89 89),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u48 Z2248 48),(R Z7368 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3339,Z5720⟩⟩,⟨⟨⟨Z308,Z6116,Z308,Z308⟩,⟨(R u96 Z1644 96),(R Z7039 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2475 112),(R Z7605 u105 105),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3665⟩,⟨⟨(R Z695 u13 13),Z6420,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7153 u105 105),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z7732 u89 89),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩,Z4745⟩,⟨⟨Z1140,(R Z6648 u105 105),Z1140,Z1140⟩,⟨(R u112 Z2070 112),(R Z7267 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3137,Z5437⟩,⟨⟨(R (R Z1410 u75 75) u89 89),(R Z6890 u89 89),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u112 Z2286 112),Z7499,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3430,Z5813⟩⟩,⟨⟨⟨Z377,Z6164,Z377,Z377⟩,⟨Z1723,(R Z7066 u75 75),Z1723,Z1723⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z7642 u85 85) u89 89),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3710⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6462 u85 85),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1957,(R (R Z7186 u74 74) u75 75),Z1957,Z1957⟩,⟨Z2973,(R Z7777 u105 105),Z2973,Z2973⟩,Z4924⟩,⟨⟨(R u32 Z1210 32),Z6747,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2156,(R (R Z7313 u75 75) u105 105),Z2156,Z2156⟩,Z3205,Z5483⟩,⟨⟨(R u96 Z1451 96),(R Z6922 u75 75),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2350 48),Z7523,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3465,Z5865⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z5872,Z161,Z161⟩,⟨Z1466,Z6949,Z1466,Z1466⟩,⟨(R u48 Z2361 48),Z7536,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3493⟩,⟨⟨Z401,(R (R Z6186 u74 74) u85 85),Z401,Z401⟩,⟨(R (R Z1759 u97 97) u114 114),Z7087,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z7649 u85 85),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3752⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6476 u85 85),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1969,(R Z7206 u74 74),Z1969,Z1969⟩,⟨Z2991,Z7794,Z2991,Z2991⟩,Z4985⟩,⟨⟨(R u32 Z1219 32),Z6793,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2183 u105 105),(R Z7322 u75 75),(R Z2183 u105 105),(R Z2183 u105 105)⟩,Z3211,Z5505⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z6030,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u32 Z1535 32),(R Z6974 u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2405 48),(R Z7570 u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3561⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z6256 u75 75),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1822,(R Z7115 u85 85),Z1822,Z1822⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7671 u85 85) u105 105),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3842⟩,⟨⟨Z1001,(R Z6530 u89 89),Z1001,Z1001⟩,⟨Z2014,(R (R Z7228 u74 74) u85 85),Z2014,Z2014⟩,Z3031,Z5137⟩,⟨⟨Z1315,Z6817,Z1315,Z1315⟩,⟨Z2209,(R (R Z7344 u75 75) u89 89),Z2209,Z2209⟩,(R u112 (R u96 Z3300 96) 112),Z5661⟩⟩,⟨⟨⟨Z289,Z6067,Z289,Z289⟩,⟨(R u96 Z1604 96),(R Z7002 u105 105),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2436 112),(R Z7590 u105 105),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3633⟩,⟨⟨(R u77 (R u73 Z645 73) 77),Z6368,(R u77 (R u73 Z645 73) 77),(R u77 (R u73 Z645 73) 77)⟩,⟨(R u116 Z1860 116),Z7137,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u119 Z2828 119),(R Z7707 u89 89),(R u119 Z2828 119),(R u119 Z2828 119)⟩,Z3874⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z6594,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u48 Z2041 48),(R Z7249 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3101,Z5362⟩,⟨⟨Z1372,Z6851,Z1372,Z1372⟩,⟨(R u48 Z2259 48),(R Z7375 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3393,Z5742⟩⟩,⟨⟨⟨Z335,(R Z6128 u89 89),Z335,Z335⟩,⟨(R u96 Z1649 96),(R Z7045 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2480 112),(R Z7613 u105 105),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3677⟩,⟨⟨Z741,Z6448,Z741,Z741⟩,⟨Z1930,Z7165,Z1930,Z1930⟩,⟨(R u113 Z2924 113),Z7739,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4803⟩,⟨⟨(R Z1146 u85 85),Z6718,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2084,(R (R Z7276 u74 74) u105 105),Z2084,Z2084⟩,Z3156,Z5442⟩,⟨⟨(R u32 Z1420 32),Z6896,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2306,(R Z7504 u85 85),Z2306,Z2306⟩,Z3439,Z5837⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z5964 u74 74),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1490 u13 13),(R Z6960 u89 89),(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u112 Z2375 112),Z7544,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3506⟩,⟨⟨Z471,(R Z6203 u74 74),Z471,Z471⟩,⟨Z1765,Z7093,Z1765,Z1765⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R Z7653 u85 85) u105 105),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3760⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z6488 u85 85),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1974,(R Z7214 u74 74),Z1974,Z1974⟩,⟨(R Z2998 u114 114),(R Z7800 u105 105),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z5028⟩,⟨⟨(R u96 Z1235 96),Z6798,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2187 u74 74) u105 105),(R Z7329 u75 75),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,(R Z3235 u55 55),Z5597⟩⟩,⟨⟨⟨Z247,(R Z6036 u74 74),Z247,Z247⟩,⟨(R u96 Z1559 96),(R Z6980 u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2409 48),(R Z7576 u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3589⟩,⟨⟨Z565,(R Z6264 u75 75),Z565,Z565⟩,⟨(R Z1844 u52 52),(R Z7119 u89 89),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2774,(R Z7685 u85 85),Z2774,Z2774⟩,Z3854⟩,⟨⟨Z1018,(R Z6544 u105 105),Z1018,Z1018⟩,⟨Z2018,(R (R Z7233 u74 74) u85 85),Z2018,Z2018⟩,(R Z3046 u115 115),Z5208⟩,⟨⟨Z1329,(R Z6821 u85 85),Z1329,Z1329⟩,⟨(R Z2236 u105 105),(R (R Z7352 u75 75) u89 89),(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3318,Z5687⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z6084,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1608 96),Z7008,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2462 48),Z7596,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3641⟩,⟨⟨(R u77 (R u73 Z651 73) 77),Z6384,(R u77 (R u73 Z651 73) 77),(R u77 (R u73 Z651 73) 77)⟩,⟨(R u5 Z1875 5),Z7143,(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R Z7713 u89 89) u105 105),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z3881⟩,⟨⟨Z1102,(R Z6602 u105 105),Z1102,Z1102⟩,⟨(R u48 Z2048 48),(R Z7257 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3115,Z5423⟩,⟨⟨Z1380,(R Z6856 u105 105),Z1380,Z1380⟩,⟨(R u112 Z2273 112),(R Z7490 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3399,Z5788⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z6134,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1653 96),(R Z7054 u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2484 112),(R (R Z7633 u85 85) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3697⟩,⟨⟨(R Z775 u75 75),(R Z6454 u85 85),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1949,(R (R Z7174 u74 74) u75 75),Z1949,Z1949⟩,⟨Z2959,Z7746,Z2959,Z2959⟩,Z4810⟩,⟨⟨(R u119 Z1181 119),(R Z6736 u85 85),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7291 u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3164,Z5467⟩,⟨⟨(R u32 Z1431 32),(R (R Z6905 u74 74) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2319 u13 13),(R Z7511 u85 85),(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3455,Z5855⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z5983 u85 85),Z187,Z187⟩,⟨Z1519,(R Z6964 u105 105),Z1519,Z1519⟩,⟨(R u112 Z2386 112),Z7558,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3525⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z6224 u74 74),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R (R Z1787 u3 3) u33 33),Z7099,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7659 u85 85),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3764⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z6496 u89 89),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1988,(R Z7218 u74 74),Z1988,Z1988⟩,⟨Z3006,Z7815,Z3006,Z3006⟩,Z5051⟩,⟨⟨(R u96 Z1247 96),(R Z6806 u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2192,(R (R Z7333 u75 75) u85 85),Z2192,Z2192⟩,(R u119 Z3254 119),Z5634⟩⟩,⟨⟨⟨(R u5 Z256 5),Z6048,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨(R u32 Z1574 32),(R Z6984 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2428 112),(R Z7580 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3614⟩,⟨⟨Z588,(R Z6282 u75 75),Z588,Z588⟩,⟨Z1848,(R Z7126 u89 89),Z1848,Z1848⟩,⟨(R Z2783 u114 114),(R (R Z7690 u89 89) u105 105),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3861⟩,⟨⟨(R u116 Z1025 116),Z6568,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u119 Z2022 119),(R (R Z7238 u74 74) u89 89),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3052,Z5241⟩,⟨⟨(R (R Z1354 u74 74) u89 89),(R Z6827 u85 85),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R Z2241 u75 75) u105 105),(R (R Z7363 u75 75) u105 105),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,Z3333,Z5704⟩⟩,⟨⟨⟨Z300,(R Z6106 u75 75),Z300,Z300⟩,⟨(R u32 Z1640 32),Z7014,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2472 112),Z7602,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3658⟩,⟨⟨Z671,(R Z6408 u89 89),Z671,Z671⟩,⟨Z1905,Z7149,Z1905,Z1905⟩,⟨Z2840,(R Z7726 u89 89),Z2840,Z2840⟩,Z3885⟩,⟨⟨Z1121,(R Z6636 u105 105),Z1121,Z1121⟩,⟨(R u112 Z2064 112),(R Z7263 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3132,Z5434⟩,⟨⟨(R (R Z1407 u75 75) u89 89),Z6887,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u112 Z2280 112),(R Z7494 u105 105),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3422,Z5809⟩⟩,⟨⟨⟨Z356,Z6152,Z356,Z356⟩,⟨(R u96 Z1657 96),(R Z7059 u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R Z7638 u85 85) u89 89),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,Z3704⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6458 u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1954,(R (R Z7179 u74 74) u75 75),Z1954,Z1954⟩,⟨(R (R Z2968 u50 50) u57 57),Z7773,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4875⟩,⟨⟨(R Z1195 u85 85),(R Z6741 u105 105),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2144,(R Z7310 u75 75),Z2144,Z2144⟩,Z3193,Z5476⟩,⟨⟨(R u96 Z1445 96),(R (R Z6910 u74 74) u105 105),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2342 u105 105),(R Z7517 u89 89),(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3462,Z5860⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z6018,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1531 32),Z6970,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2401,Z7566,Z2401,Z2401⟩,Z3555⟩,⟨⟨Z518,(R (R Z6245 u75 75) u85 85),Z518,Z518⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7109 u85 85),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2749,(R Z7665 u85 85),Z2749,Z2749⟩,Z3828⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6514 u89 89),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2004,(R Z7224 u74 74),Z2004,Z2004⟩,(R u51 Z3019 51),Z5089⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6810,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2204,(R (R Z7338 u75 75) u85 85),Z2204,Z2204⟩,(R u48 (R u32 Z3274 32) 48),Z5645⟩⟩,⟨⟨⟨Z263,(R Z6058 u89 89),Z263,Z263⟩,⟨(R u32 Z1579 32),Z6993,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2432 112),(R Z7586 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3618⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z6352,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨Z1853,Z7132,Z1853,Z1853⟩,⟨(R u119 Z2816 119),(R Z7702 u89 89),(R u119 Z2816 119),(R u119 Z2816 119)⟩,Z3866⟩,⟨⟨(R u116 Z1035 116),(R Z6574 u105 105),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u48 Z2032 48),(R (R Z7245 u74 74) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u116 Z3080 116),Z5286⟩,⟨⟨(R (R Z1358 u74 74) u89 89),(R Z6837 u89 89),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2249 48),(R Z7369 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3341,Z5723⟩⟩,⟨⟨⟨Z309,Z6118,Z309,Z309⟩,⟨(R u96 Z1645 96),(R (R Z7041 u74 74) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2476 112),Z7607,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3666⟩,⟨⟨Z697,(R Z6422 u105 105),Z697,Z697⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z7155 u105 105),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R Z2866 u52 52),Z7733,(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z4772⟩,⟨⟨(R Z1142 u85 85),(R Z6652 u105 105),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u112 Z2071 112),(R Z7269 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3139,Z5438⟩,⟨⟨(R Z1411 u75 75),Z6891,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2287 112),Z7500,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3433,Z5814⟩⟩,⟨⟨⟨Z378,Z6168,Z378,Z378⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7082,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u116 Z2672 116),(R Z7643 u85 85),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3719⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6464 u85 85),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1960,(R (R Z7187 u74 74) u75 75),Z1960,Z1960⟩,⟨Z2976,(R Z7779 u105 105),Z2976,Z2976⟩,Z4931⟩,⟨⟨(R u32 Z1212 32),(R Z6751 u74 74),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2158,(R Z7318 u75 75),Z2158,Z2158⟩,Z3206,Z5490⟩,⟨⟨(R u96 Z1452 96),(R Z6923 u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2351 48),(R Z7524 u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3467,Z5866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23075 ok23075)
