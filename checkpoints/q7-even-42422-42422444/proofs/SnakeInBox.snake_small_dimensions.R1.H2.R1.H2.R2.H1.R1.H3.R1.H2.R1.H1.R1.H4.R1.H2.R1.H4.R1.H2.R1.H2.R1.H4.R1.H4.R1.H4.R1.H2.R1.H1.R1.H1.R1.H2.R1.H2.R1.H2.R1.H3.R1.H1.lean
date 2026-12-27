import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s36168 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408159) (lf 1062977065475440662) (lf 90117)) (node (lf 29140078338053) (lf 7822131141761518780444) (lf 29140078338053) (lf 29140078338053)) (node (lf 499769) (lf 7896161336625625464904) (lf 499769) (lf 499769)) (node (lf 138003407790235) (lf 7231817306008113594376) (lf 138003407790235) (lf 138003407790235))) (node (node (lf 15944059559941) (lf 3162451) (lf 7748524313849688014884) (lf 15944059559941)) (node (lf 1417261) (lf 8855401011470265925660) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 882794047046451212) (lf 128106595147973) (lf 128106595147973)) (node (lf 1810641) (lf 5534662810227242549260) (lf 1810641) (lf 1810641))) (node (node (lf 114908697043081) (lf 3408255) (lf 129755929526322) (lf 114908697043081)) (node (lf 12416622771) (lf 9298086841542593069086) (lf 12416622771) (lf 12416622771)) (node (lf 999913480378695822) (lf 1157552658589745188) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1675407238955171892) (lf 1044946173620453388) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 10404369013426366930954) (lf 8043681215233716191248) (lf 1108015263993741382) (lf 10404369013426366930954)) (node (lf 16711622809) (lf 6863008546213539004462) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003799) (lf 134153975898228) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204578889919) (lf 1062958373240619022) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 11074117765) (lf 3408169) (lf 7748515301152875118618) (lf 11074117765)) (node (lf 161631296618535) (lf 6862963500321660567580) (lf 161631296618535) (lf 161631296618535)) (node (lf 2105533) (lf 9298239993616737894484) (lf 2105533) (lf 2105533)) (node (lf 14832853197) (lf 7231871349203642138632) (lf 14832853197) (lf 14832853197))) (node (node (lf 112711552835723) (lf 3391835) (lf 134151425392676) (lf 112711552835723)) (node (lf 97318524477583) (lf 7895963155152276619294) (lf 97318524477583) (lf 97318524477583)) (node (lf 120410416455883) (lf 891801246435426318) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908841) (lf 7305586270103599759372) (lf 1908841) (lf 1908841))) (node (node (lf 98966516727940) (lf 5829873768000938803216) (lf 135251876560946) (lf 98966516727940)) (node (lf 31339772698647) (lf 9372062969021915398174) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948557) (lf 891810593559330866) (lf 16174948557) (lf 16174948557)) (node (lf 1684412239320891446) (lf 137454792310796) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1286173) (lf 6346382606463792283672) (lf 1933514) (lf 1286173)) (node (lf 1126004373065261234) (lf 9371900848231422787630) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 135804653068439) (lf 1108013059601661985) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195139) (lf 1126015365093670926) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740205143287027277828) (lf 3424565) (lf 127553684439066) (lf 9740205143287027277828)) (node (lf 57727112224777) (lf 7896026204447548293148) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747322053) (lf 725156514947497992) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054815) (lf 107761266884616) (lf 6376054815) (lf 6376054815))) (node (node (lf 43432789811215) (lf 3441009) (lf 129755929428006) (lf 43432789811215)) (node (lf 3288670225) (lf 6862999530218191224862) (lf 3288670225) (lf 3288670225)) (node (lf 121509793849541) (lf 1157522970835828758) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803241) (lf 6567779557548658819084) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 118209782161559) (lf 6862900443329807499280) (lf 8560235113882099269700) (lf 118209782161559)) (node (lf 105015642841239) (lf 9371765736944066543656) (lf 105015642841239) (lf 105015642841239)) (node (lf 14631485651) (lf 129755526733892) (lf 14631485651) (lf 14631485651)) (node (lf 113643749955258445145505848) (lf 84671925010446) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 52228882915343) (lf 8855193843688383250456) (lf 16778936402) (lf 52228882915343)) (node (lf 12685107373) (lf 9371783759039157452854) (lf 12685107373) (lf 12685107373)) (node (lf 8120901705) (lf 141304023384180) (lf 8120901705) (lf 8120901705)) (node (lf 3326217) (lf 1125984579304505366) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1812045835) (lf 3293509) (lf 9076545771971115532324) (lf 1812045835)) (node (lf 128105521160329) (lf 7822320292945868685340) (lf 128105521160329) (lf 128105521160329)) (node (lf 117661570236615) (lf 1044923633363648520) (lf 117661570236615) (lf 117661570236615)) (node (lf 778329) (lf 115457848393736) (lf 778329) (lf 778329))) (node (node (lf 927837191354310794) (lf 3424633) (lf 7305793456577180106802) (lf 927837191354310794)) (node (lf 1378133375436881971) (lf 7896044219945569435678) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 44535523106831) (lf 891801247240732698) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577380161131920359472) (lf 1125997772773146636) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 119307280507017) (lf 7895981161854204739600) (lf 945866985710436422) (lf 119307280507017)) (node (lf 8120639543) (lf 9298113868637915480104) (lf 8120639543) (lf 8120639543)) (node (lf 134704470319301) (lf 141303083483206) (lf 134704470319301) (lf 134704470319301)) (node (lf 139654822838458) (lf 7748434229762512535566) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 7010483411371519295630) (lf 7896125281440327368728) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341871) (lf 9298239977124063477814) (lf 8523341871) (lf 8523341871)) (node (lf 1558297154291458130) (lf 6051171642093026263048) (lf 1558297154291458130) (lf 1558297154291458130)) (node (lf 3326231) (lf 7748515298953851863062) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1089541) (lf 3178789) (lf 137454792392726) (lf 1089541)) (node (lf 1315079681447600132) (lf 9150296715071022415900) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1056825) (lf 9150548940839411433544) (lf 1056825) (lf 1056825)) (node (lf 9224371956933029609626) (lf 1062934183581794312) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 42333143965709) (lf 3293523) (lf 945866983428735012) (lf 42333143965709)) (node (lf 130304007577765) (lf 9150566931048665137180) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147913) (lf 1157540562351046668) (lf 128106595147913) (lf 128106595147913)) (node (lf 2105561) (lf 7231763265011608305676) (lf 2105561) (lf 2105561))) (node (node (lf 7674638256168252850312) (lf 3539327) (lf 8560235103986494619698) (lf 7674638256168252850312)) (node (lf 134702859460787) (lf 9298113863140357341214) (lf 134702859460787) (lf 134702859460787)) (node (lf 7583965263) (lf 1157559255659610148) (lf 7583965263) (lf 7583965263)) (node (lf 139104664330421) (lf 137452510609420) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 102814874558603) (lf 7600977371862391160848) (lf 9076897071433748742214) (lf 102814874558603)) (node (lf 34638576115739) (lf 7600896323561772761134) (lf 34638576115739) (lf 34638576115739)) (node (lf 103367511432038389123694614) (lf 1044950573076250706) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153061708849987774) (lf 1126008768023805966) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 13221798021) (lf 3522857) (lf 9076680874462378754074) (lf 13221798021)) (node (lf 11745435815) (lf 7379481341585722294300) (lf 11745435815) (lf 11745435815)) (node (lf 1450145) (lf 9372026971011221946454) (lf 1450145) (lf 1450145)) (node (lf 16980353237) (lf 909824990390927368) (lf 16980353237) (lf 16980353237))) (node (node (lf 112711552835717) (lf 3440993) (lf 97867675353126) (lf 112711552835717)) (node (lf 96768768655502) (lf 6420241643651337650206) (lf 96768768655502) (lf 96768768655502)) (node (lf 119860593524939) (lf 141300801323022) (lf 119860593524939) (lf 119860593524939)) (node (lf 66527500509225) (lf 9076473701182937939980) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 116560313417860) (lf 6862891436130552741904) (lf 7748524331441874059332) (lf 116560313417860)) (node (lf 30239992635415) (lf 7822203205952626606120) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948497) (lf 141303083319346) (lf 16174948497) (lf 16174948497)) (node (lf 140204444672183) (lf 9076897039547911536652) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 85837127663781805736280076) (lf 7526974227183351070744) (lf 2048202) (lf 85837127663781805736280076)) (node (lf 1126004372998078618) (lf 9371909855430677545006) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076798002144061571222) (lf 141303620665460) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293443) (lf 15838855182) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110512261111941) (lf 3391803) (lf 137454792425498) (lf 110512261111941)) (node (lf 101716168335525) (lf 9371765730346996776988) (lf 101716168335525) (lf 101716168335525)) (node (lf 112163609419908) (lf 725164211529007112) (lf 112163609419908) (lf 112163609419908)) (node (lf 14967070935) (lf 7748524298456525225992) (lf 14967070935) (lf 14967070935))) (node (node (lf 9961593097067841052682) (lf 3539313) (lf 137452510822438) (lf 9961593097067841052682)) (node (lf 11879702697) (lf 7527091324072197799966) (lf 11879702697) (lf 11879702697)) (node (lf 121509793849485) (lf 129753177833494) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104396091597) (lf 6567788564747913576460) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117659959230615) (lf 8043492064049366286352) (lf 9076743947946906239044) (lf 117659959230615)) (node (lf 105015642742935) (lf 8043681228427855724584) (lf 105015642742935) (lf 105015642742935)) (node (lf 51132995625029) (lf 13154394180) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641238745) (lf 909817294212071438) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 86441664234464075638292494) (lf 7379481339386699038744) (lf 16779116648) (lf 86441664234464075638292494)) (node (lf 12685058205) (lf 9298059833138968330294) (lf 12685058205) (lf 12685058205)) (node (lf 14564384969) (lf 6051162634893771505672) (lf 14564384969) (lf 14564384969)) (node (lf 3211535) (lf 90170020102166) (lf 3211535) (lf 3211535)))) (node (node (node (lf 221195) (lf 3227975) (lf 909824992269975588) (lf 221195)) (node (lf 8560118005452542083208) (lf 9298059818845317169180) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259987013) (lf 1098966828892192776) (lf 57729259987013) (lf 57729259987013)) (node (lf 761937) (lf 127552476479496) (lf 761937) (lf 761937))) (node (node (lf 44531361898509) (lf 3539321) (lf 1062957276144894002) (lf 44531361898509)) (node (lf 102816619602099) (lf 9297996769550045495326) (lf 102816619602099) (lf 102816619602099)) (node (lf 12322848423588720590862) (lf 1044923634571608090) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 132507057660081) (lf 107761535320076) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269787) (lf 9297942718657935556624) (lf 1098989373041311814) (lf 1269787)) (node (lf 3825541145) (lf 9298122875837170237480) (lf 3825541145) (lf 3825541145)) (node (lf 14564368581) (lf 17248600134) (lf 14564368581) (lf 14564368581)) (node (lf 14020102025498824769596) (lf 9076599803072016171022) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 8191210140627843072142) (lf 8855392002071987912728) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325087) (lf 8043681238323460374586) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139091) (lf 909805199181332488) (lf 138003542139091) (lf 138003542139091)) (node (lf 3490073) (lf 909835986446893078) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 2483134469) (lf 3309861) (lf 9076897045045469675542) (lf 2483134469)) (node (lf 810742502202318980) (lf 6862945485923151052828) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1564861) (lf 9372062992111659581512) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 6125057697579801018376) (lf 6241869853) (lf 6241869853))) (node (node (lf 42334217805837) (lf 3424597) (lf 1098989370759610404) (lf 42334217805837)) (node (lf 130304812884109) (lf 9372026939125384740892) (lf 130304812884109) (lf 130304812884109)) (node (lf 119310502109321) (lf 17248124940) (lf 119310502109321) (lf 119310502109321)) (node (lf 9445732885817342951584) (lf 8559928838321111941132) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 14295474329) (lf 6715299469142098378768) (lf 1126015367509590066) (lf 14295474329)) (node (lf 12416622757) (lf 9298122870339612098590) (lf 12416622757) (lf 12416622757)) (node (lf 7583965257) (lf 891803996489564198) (lf 7583965257) (lf 7583965257)) (node (lf 138554908508340) (lf 9002956940865608237068) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 120407194820747) (lf 8855391997673941401616) (lf 1098993771356258386) (lf 120407194820747)) (node (lf 103916399648923) (lf 7600959373956556062766) (lf 103916399648923) (lf 103916399648923)) (node (lf 135804250415255) (lf 1108000967859552338) (lf 135804250415255) (lf 135804250415255)) (node (lf 1056889) (lf 13557153806) (lf 1056889) (lf 1056889)))) (node (node (node (lf 40133315338245) (lf 3457325) (lf 1062958374045925402) (lf 40133315338245)) (node (lf 1384489) (lf 7895990175650529263644) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 9372063002007264231514) (lf 1613893) (lf 1613893)) (node (lf 16980353181) (lf 97865662087176) (lf 16980353181) (lf 16980353181))) (node (node (lf 7527046280383705464964) (lf 3539297) (lf 9076680881059448520742) (lf 7527046280383705464964)) (node (lf 1450033) (lf 8043555122140730982430) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 141303083024398) (lf 1679437) (lf 1679437)) (node (lf 1621361843598065704) (lf 7305604284502109274124) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 47830836387863) (lf 7895909104260166680592) (lf 9076689904751377694788) (lf 47830836387863)) (node (lf 65424633159703) (lf 9297942731852075089960) (lf 65424633159703) (lf 65424633159703)) (node (lf 1522266157846528083) (lf 1107983375673507890) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 17114783959) (lf 7305586271203111387150) (lf 17114783959) (lf 17114783959))) (node (node (lf 12684861581) (lf 8855139800492854706200) (lf 127557442535506) (lf 12684861581)) (node (lf 8389107771) (lf 9372062977818008420398) (lf 8389107771) (lf 8389107771)) (node (lf 1777753) (lf 17248977012) (lf 1777753) (lf 1777753)) (node (lf 3416479) (lf 134149948997646) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110512261243017) (lf 3440961) (lf 1126034057596928026) (lf 110512261243017)) (node (lf 101716168335497) (lf 7896044218846057807900) (lf 101716168335497) (lf 101716168335497)) (node (lf 47834058006599) (lf 801729253485199368) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038159) (lf 945866981549686792) (lf 14967038159) (lf 14967038159))) (node (node (lf 96216999387275) (lf 3342709) (lf 127554489745446) (lf 96216999387275)) (node (lf 11879686289) (lf 8855256897381701435422) (lf 11879686289) (lf 11879686289)) (node (lf 130306960629957) (lf 1157559254720086038) (lf 130306960629957) (lf 130306960629957)) (node (lf 138554573168844) (lf 91268860657676) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 10330428900450345598984) (lf 7600815242275805528080) (lf 9076843027138708570180) (lf 10330428900450345598984)) (node (lf 9076653869361651925158) (lf 9371846801737359360040) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308438262711230546) (lf 1107993271278157892) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9445854497302006923448) (lf 90169483231246) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 87421577519247) (lf 9150404799263056248856) (lf 137455329968244) (lf 87421577519247)) (node (lf 16980091037) (lf 9371873831031705026614) (lf 16980091037) (lf 16980091037)) (node (lf 16711885013) (lf 909804099669688328) (lf 16711885013) (lf 16711885013)) (node (lf 3408145) (lf 7231925400095752077334) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10403045515) (lf 3408201) (lf 9002812838871671652388) (lf 10403045515)) (node (lf 385069) (lf 8043708243428550230044) (lf 385069) (lf 385069)) (node (lf 57730333745223) (lf 725157614727577612) (lf 57730333745223) (lf 57730333745223)) (node (lf 663585) (lf 1108015259832991752) (lf 663585) (lf 663585))) (node (node (lf 44533509398537) (lf 3391869) (lf 7748524321546269409330) (lf 44533509398537)) (node (lf 12483739827) (lf 7896107270340352737310) (lf 12483739827) (lf 12483739827)) (node (lf 122609439695047) (lf 17248239642) (lf 122609439695047) (lf 122609439695047)) (node (lf 9445818463007429755056) (lf 909835985775804428) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 50029725442059) (lf 9297978747454954586128) (lf 115462009143366) (lf 50029725442059)) (node (lf 12416639145) (lf 9372026945722454507560) (lf 12416639145) (lf 12416639145)) (node (lf 16443482325) (lf 1107994368642302022) (lf 16443482325) (lf 16443482325)) (node (lf 139105067180221) (lf 7748515294555805351950) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270361) (lf 9372026936926361485336) (lf 270361) (lf 270361)) (node (lf 17114325175) (lf 9150566947541339553850) (lf 17114325175) (lf 17114325175)) (node (lf 122610245066955) (lf 9002650693891923230728) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277083) (lf 9076689879462610255894) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1122437) (lf 3227943) (lf 91269800181786) (lf 1122437)) (node (lf 98967590576260) (lf 7895963154052764991516) (lf 98967590576260) (lf 98967590576260)) (node (lf 2105535) (lf 9372026966613175435342) (lf 2105535) (lf 2105535)) (node (lf 8389369933) (lf 1062939681140015112) (lf 8389369933) (lf 8389369933))) (node (node (lf 95117487743115) (lf 3359063) (lf 115459727441956) (lf 95117487743115)) (node (lf 8707709976289488437388) (lf 6862945487022662680606) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8560262142083443769540) (lf 1157509776159227918) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2023623) (lf 9076437672385918910476) (lf 2023623) (lf 2023623))) (node (node (lf 12147990661) (lf 7822104113566684741648) (lf 15839150130) (lf 12147990661)) (node (lf 9002857885867424759972) (lf 9298140884738121613342) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027448521) (lf 17248337958) (lf 14027448521) (lf 14027448521)) (node (lf 69827109511223) (lf 9003056020057410568204) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 981871590655615114) (lf 9298239956233342550032) (lf 15570911336) (lf 981871590655615114)) (node (lf 138001528610995) (lf 9298059828740921819182) (lf 138001528610995) (lf 138001528610995)) (node (lf 135804116164807) (lf 15570575464) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105593) (lf 1062964970310483982) (lf 2105593) (lf 2105593)))) (node (node (node (lf 40133852274697) (lf 3277107) (lf 1062964971115790362) (lf 40133852274697)) (node (lf 57727112241189) (lf 8043591149838238384156) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953868503918762827780) (lf 17248911393) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 8523604059) (lf 909834885995724808) (lf 8523604059) (lf 8523604059))) (node (node (lf 1171471) (lf 3342697) (lf 9002902911963730853926) (lf 1171471)) (node (lf 7583703087) (lf 7379481342685233922078) (lf 7583703087) (lf 7583703087)) (node (lf 12249052440094493409292) (lf 1107974028549603342) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16712016073) (lf 84671790792716) (lf 16712016073) (lf 16712016073))) (node (node (lf 1252047979033067543) (lf 6198817656675055681552) (lf 13557596228) (lf 1252047979033067543)) (node (lf 101717107957911) (lf 7896026211044618059816) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410953392339) (lf 111063829061700) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144050661371592886) (lf 6125012664882062114830) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 17044242358287) (lf 8043492068447412797464) (lf 1108015264799047762) (lf 17044242358287)) (node (lf 4094009373) (lf 9372062981116543303732) (lf 4094009373) (lf 4094009373)) (node (lf 5973401625) (lf 2048161) (lf 5973401625) (lf 5973401625)) (node (lf 3547567) (lf 1126034056791621646) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900812294652502148) (lf 3547567) (lf 7748380198661611896868) (lf 900812294652502148)) (node (lf 101716168319113) (lf 9297996768450533867548) (lf 101716168319113) (lf 101716168319113)) (node (lf 179226167328839) (lf 1157533965012746248) (lf 179226167328839) (lf 179226167328839)) (node (lf 14966972575) (lf 1107996568135319560) (lf 14966972575) (lf 14966972575))) (node (node (lf 783713206245908618) (lf 3309943) (lf 135251071254566) (lf 783713206245908618)) (node (lf 16174686353) (lf 7379535385880762466334) (lf 16174686353) (lf 16174686353)) (node (lf 8117504253868195217548) (lf 801725404724740122) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 138554371571884) (lf 7748434228663000907788) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 10268893321) (lf 6420241635954756255760) (lf 135253084520516) (lf 10268893321)) (node (lf 9076653868811560468630) (lf 9298086847040151207976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368595) (lf 945864784204152902) (lf 14564368595) (lf 14564368595)) (node (lf 139654890217690) (lf 91268994875406) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 105014031999119) (lf 7822320290746845429784) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309039) (lf 8855401025763917086774) (lf 4228309039) (lf 4228309039)) (node (lf 16711884953) (lf 76974940848136) (lf 16711884953) (lf 16711884953)) (node (lf 3522833) (lf 97866601611286) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1155085) (lf 3457357) (lf 107763145932836) (lf 1155085)) (node (lf 483375) (lf 8043735265026314502172) (lf 483375) (lf 483375)) (node (lf 99135754527527676485877828) (lf 738678858970333196) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1827025) (lf 16778330120) (lf 1827025) (lf 1827025))) (node (node (lf 79724190736521) (lf 3506557) (lf 9076689894855773044786) (lf 79724190736521)) (node (lf 64324987412517) (lf 7600977379558972555294) (lf 64324987412517) (lf 64324987412517)) (node (lf 999913480378728646) (lf 882795697723179044) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 66528305913909) (lf 108861046964236) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50031738740763) (lf 7527172381168909221904) (lf 9003056051943247773766) (lf 50031738740763)) (node (lf 12416622745) (lf 9371765739143089799212) (lf 12416622745) (lf 12416622745)) (node (lf 48934106587207) (lf 1654817) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445872510601273245884) (lf 9002893891570336563214) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319065) (lf 6862900449926877265948) (lf 1319065) (lf 1319065)) (node (lf 9371806279240076607646) (lf 9372062984415078187066) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003676356763) (lf 909809597227909128) (lf 138003676356763) (lf 138003676356763)) (node (lf 3440925) (lf 1107996569074843670) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 17314168836) (lf 3440927) (lf 127553416003606) (lf 17314168836)) (node (lf 1315079681447624741) (lf 7895918118056491204636) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 499761) (lf 8855392028460266979400) (lf 499761) (lf 499761)) (node (lf 9224371956933029675210) (lf 7305604282303086018568) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 24740152582149) (lf 3195219) (lf 108862657576996) (lf 24740152582149)) (node (lf 4094009381) (lf 9298122869240100470812) (lf 4094009381) (lf 4094009381)) (node (lf 110514274869385) (lf 891801246301208588) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105565) (lf 5682236762817187397644) (lf 2105565) (lf 2105565))) (node (node (lf 114910844559497) (lf 3441023) (lf 13557448754) (lf 114910844559497)) (node (lf 134702591025331) (lf 7896161313535881281566) (lf 134702591025331) (lf 134702591025331)) (node (lf 999912930287337614) (lf 141303083204644) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104933028053) (lf 129755929214988) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10404369013426501148682) (lf 8855337954478412857360) (lf 134153707094086) (lf 10404369013426501148682)) (node (lf 1531963) (lf 7896026214343152943150) (lf 1531963) (lf 1531963)) (node (lf 65427317907479) (lf 141303620386932) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204578693311) (lf 108861181181966) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 13221601413) (lf 3424553) (lf 8560172040397571784730) (lf 13221601413)) (node (lf 161631833489447) (lf 8043555121041219354652) (lf 161631833489447) (lf 161631833489447)) (node (lf 1515697) (lf 9372026969911710318676) (lf 1515697) (lf 1515697)) (node (lf 16980353243) (lf 91268592222216) (lf 16980353243) (lf 16980353243))) (node (node (lf 112709673787525) (lf 3318163) (lf 135250937036836) (lf 112709673787525)) (node (lf 105015105872015) (lf 8043537107742221467678) (lf 105015105872015) (lf 105015105872015)) (node (lf 113813212455051) (lf 111060204134414) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528037642313) (lf 909809597496344588) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 116558702772356) (lf 6198808649475800924176) (lf 16778674226) (lf 116558702772356)) (node (lf 65424767508503) (lf 9372080983420424912926) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027432081) (lf 111062621102130) (lf 14027432081) (lf 14027432081)) (node (lf 1684415537855774774) (lf 134149814779916) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 33537051025421) (lf 6715317487938654404632) (lf 135255769563254) (lf 33537051025421)) (node (lf 9224227824150620029082) (lf 8855401021365870575662) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 135804116066455) (lf 1108013062487457896) (lf 135804116066455) (lf 135804116066455)) (node (lf 3219847) (lf 127552879132686) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205152083120300036) (lf 3359031) (lf 9003056027753991962650) (lf 9740205152083120300036)) (node (lf 89464347826477860678582280) (lf 8043600157037493141532) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 112713432342661) (lf 1157502079175065608) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523604047) (lf 9076680864566774104072) (lf 8523604047) (lf 8523604047))) (node (node (lf 43433863553039) (lf 3457393) (lf 13557350438) (lf 43433863553039)) (node (lf 7583703081) (lf 8043591150937750011934) (lf 7583703081) (lf 7583703081)) (node (lf 130305886871749) (lf 882794047717539862) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789159081) (lf 7231862344203410636812) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 118209782210711) (lf 7379409277394614468624) (lf 1062964973934362692) (lf 118209782210711)) (node (lf 135802505322675) (lf 8043618178033072422952) (lf 135802505322675) (lf 135802505322675)) (node (lf 1744981) (lf 141303083466820) (lf 1744981) (lf 1744981)) (node (lf 113643749955257345633878072) (lf 1125984578767634446) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 52231030431771) (lf 9297915701458217795608) (lf 15839592552) (lf 52231030431771)) (node (lf 12685107357) (lf 7896107283534492270646) (lf 12685107357) (lf 12685107357)) (node (lf 5973286937) (lf 5239505895649074839560) (lf 5973286937) (lf 5973286937)) (node (lf 3178765) (lf 7231862349700968775702) (lf 3178765) (lf 3178765)))) (node (node (node (lf 106507) (lf 3342661) (lf 1125991177313894436) (lf 106507)) (node (lf 6789194545579406164104) (lf 7896107269240841109532) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646665) (lf 1157552656710696968) (lf 1646665) (lf 1646665)) (node (lf 778321) (lf 9002956938666584981512) (lf 778321) (lf 778321))) (node (node (lf 1187857) (lf 3449251) (lf 909834888814297138) (lf 1187857)) (node (lf 168228903354419) (lf 8043618172535514284062) (lf 168228903354419) (lf 168228903354419)) (node (lf 52232104501263) (lf 1157533966220705818) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577380161131920359472) (lf 7305793435686459179020) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 12416393353) (lf 7379481334988652527632) (lf 1044946177512767558) (lf 12416393353)) (node (lf 3825639465) (lf 9371900844932887904296) (lf 3825639465) (lf 3825639465)) (node (lf 14295916741) (lf 13288128545) (lf 14295916741) (lf 14295916741)) (node (lf 2072701) (lf 8560090969007209201678) (lf 2072701) (lf 2072701))) (node (node (lf 8191075032088930599054) (lf 7822347312344609701912) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341855) (lf 9372026953419035902006) (lf 8523341855) (lf 8523341855)) (node (lf 1558297154291458074) (lf 6567680476157833232392) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 3408153) (lf 8560172038198548529174) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 872488965) (lf 3195173) (lf 134150485868566) (lf 872488965)) (node (lf 99517413531813) (lf 9297870667660967264284) (lf 99517413531813) (lf 99517413531813)) (node (lf 401441) (lf 9298122893429356281928) (lf 401441) (lf 401441)) (node (lf 6241869909) (lf 84671522357256) (lf 6241869909) (lf 6241869909))) (node (node (lf 42334217707533) (lf 3342675) (lf 1044946175231066148) (lf 42334217707533)) (node (lf 130304007577741) (lf 9298140883638609985564) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035269) (lf 1044923633632083980) (lf 128107132035269) (lf 128107132035269)) (node (lf 1777825) (lf 7305550241306580729868) (lf 1777825) (lf 1777825))) (node (node (lf 7674638256168252833928) (lf 5756068777307456864272) (lf 1062964972726403122) (lf 7674638256168252833928)) (node (lf 12148170917) (lf 8043744273325080887326) (lf 12148170917) (lf 12148170917)) (node (lf 5436465169) (lf 1107975679092113444) (lf 5436465169) (lf 5436465169)) (node (lf 138555110105300) (lf 8560235083095773691916) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 120407060603019) (lf 7896125277042280857616) (lf 1044950575827714130) (lf 120407060603019)) (node (lf 4228341787) (lf 7896044228741662457902) (lf 4228341787) (lf 4228341787)) (node (lf 119311441748167) (lf 129756466258002) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105473) (lf 945866981952339982) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1122313) (lf 3244331) (lf 1126007669317468186) (lf 1122313)) (node (lf 12282306727) (lf 7527055294175667142684) (lf 12282306727) (lf 12282306727)) (node (lf 2105521) (lf 9372062999808240975958) (lf 2105521) (lf 2105521)) (node (lf 14832803997) (lf 7748434226463977652232) (lf 14832803997) (lf 14832803997))) (node (node (lf 112711552966797) (lf 3473761) (lf 909834888008990758) (lf 112711552966797)) (node (lf 104465417232526) (lf 6862963501421172195358) (lf 104465417232526) (lf 104465417232526)) (node (lf 113263389532298) (lf 945844441963970574) (lf 113263389532298) (lf 113263389532298)) (node (lf 1621361844068098120) (lf 1125982379610128396) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 954862087519273092) (lf 7379400270195359711248) (lf 8560181070686570725444) (lf 954862087519273092)) (node (lf 65424633258023) (lf 7895990182247599030312) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728595) (lf 11945787425) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 1126034056657403916) (lf 16712130775) (lf 16712130775))) (node (node (lf 10478164998020239958028) (lf 7822122132363240767512) (lf 1108019662308687988) (lf 10478164998020239958028)) (node (lf 4094124085) (lf 9150666020136072118318) (lf 4094124085) (lf 4094124085)) (node (lf 9076770979996205891734) (lf 135255769227382) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3318163) (lf 1099008060980887566) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92919001391241) (lf 3350935) (lf 134150754304026) (lf 92919001391241)) (node (lf 92919941079177) (lf 7379535384781250838556) (lf 92919941079177) (lf 92919941079177)) (node (lf 116561655931012) (lf 1157509775756574728) (lf 116561655931012) (lf 116561655931012)) (node (lf 14967070927) (lf 108860778528776) (lf 14967070927) (lf 14967070927))) (node (node (lf 9961593105863934074890) (lf 3178869) (lf 1062964971921096742) (lf 9961593105863934074890)) (node (lf 11879702673) (lf 7600878300367170224158) (lf 11879702673) (lf 11879702673)) (node (lf 130305886871693) (lf 141303083089942) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091565) (lf 7231871351402665394188) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 963870386419859607) (lf 9297870661063897497616) (lf 1126015368717549636) (lf 963870386419859607)) (node (lf 135802505322647) (lf 8855337967672552390696) (lf 135802505322647) (lf 135802505322647)) (node (lf 64327135158341) (lf 17248583748) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445854497302812360920) (lf 7748371179367729233934) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 86441664369572614550798358) (lf 7379517368183718068248) (lf 16376496244) (lf 86441664369572614550798358)) (node (lf 16980091061) (lf 9371846809433940754486) (lf 16980091061) (lf 16980091061)) (node (lf 16711885015) (lf 6567671468958578475016) (lf 16711885015) (lf 16711885015)) (node (lf 3244303) (lf 9002749780780306956310) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9597722763) (lf 3260743) (lf 8560090981101837107236) (lf 9597722763)) (node (lf 8560118009301034123400) (lf 8043699236229295472668) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 40136939708425) (lf 1157559253780561928) (lf 40136939708425) (lf 40136939708425)) (node (lf 729169) (lf 9076842994153359736840) (lf 729169) (lf 729169))) (node (node (lf 26939175854089) (lf 3187075) (lf 107764085456946) (lf 26939175854089)) (node (lf 102266796671155) (lf 9371783745845017919518) (lf 102266796671155) (lf 102266796671155)) (node (lf 114912858300615) (lf 129753177866266) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153054011597586608) (lf 9002893890470824935436) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 32437673631771) (lf 7379508356586416799760) (lf 1107996572296069190) (lf 32437673631771)) (node (lf 8120639529) (lf 9371909852132142661672) (lf 8120639529) (lf 8120639529)) (node (lf 16443449557) (lf 1157559257941311558) (lf 16443449557) (lf 16443449557)) (node (lf 1711438235534327868) (lf 1125997772907364366) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 1318945) (lf 9298113859841822457880) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 8043699252721969889338) (lf 17114325179) (lf 17114325179)) (node (lf 121510733439131) (lf 7748272096877392019464) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522841) (lf 7748524306153106620438) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 4630618117) (lf 3326245) (lf 1126034057328492566) (lf 4630618117)) (node (lf 98967590600869) (lf 7379454319987958022172) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564857) (lf 9150548943038434689100) (lf 1564857) (lf 1564857)) (node (lf 6241820749) (lf 6567779555349635563528) (lf 6241820749) (lf 6241820749))) (node (node (lf 80999653353768227677749252) (lf 3473749) (lf 1107996570014367780) (lf 80999653353768227677749252)) (node (lf 846773498580074636) (lf 9372062967922403770396) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 128106595131529) (lf 1157559254048997388) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023657) (lf 1062927586780364812) (lf 2023657) (lf 2023657))) (node (node (lf 12147957893) (lf 7379382255796850196496) (lf 1062977067354488882) (lf 12147957893)) (node (lf 12685058213) (lf 9371909846634584522782) (lf 12685058213) (lf 12685058213)) (node (lf 5436416017) (lf 945847192018108454) (lf 5436416017) (lf 5436416017)) (node (lf 1135043461982617780) (lf 9076743917160580661260) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 120409073901723) (lf 9298113855443775946768) (lf 1108000970611015762) (lf 120409073901723)) (node (lf 138001394393267) (lf 7822320302841473335342) (lf 138001394393267) (lf 138001394393267)) (node (lf 122609976631495) (lf 137453047652434) (lf 122609976631495) (lf 122609976631495)) (node (lf 1056881) (lf 1098989369283215374) (lf 1056881) (lf 1056881)))) (node (node (node (lf 22541666164741) (lf 3359023) (lf 108861986488346) (lf 22541666164741)) (node (lf 26940786663461) (lf 8043564128240474112028) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412161093) (lf 9372063014101892137072) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 9076599799773481287688) (lf 1826911) (lf 1826911))) (node (node (lf 7527046286980976582794) (lf 3178857) (lf 1126007670122774566) (lf 7527046286980976582794)) (node (lf 3288719405) (lf 9150359766565317345310) (lf 3288719405) (lf 3288719405)) (node (lf 44535388872717) (lf 10805690382) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712081641) (lf 7748326142271943819276) (lf 16712081641) (lf 16712081641))) (node (node (lf 47832447000599) (lf 8043483056850111528976) (lf 945866985576218692) (lf 47832447000599)) (node (lf 93694038668630720082395158) (lf 9371729708147047514152) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 185823237144659) (lf 137450900168754) (lf 185823237144659) (lf 185823237144659)) (node (lf 17114783927) (lf 909809597630562318) (lf 17114783927) (lf 17114783927))) (node (node (lf 14832345229) (lf 6862900447727854010392) (lf 9003056058540317540434) (lf 14832345229)) (node (lf 4094074925) (lf 9371765743541136310324) (lf 4094074925) (lf 4094074925)) (node (lf 5973401685) (lf 16510099574) (lf 5973401685) (lf 5973401685)) (node (lf 3449251) (lf 135249460641806) (lf 3449251) (lf 3449251)))) (node (node (node (lf 756688309946753156) (lf 3473729) (lf 7231871364596804927524) (lf 756688309946753156)) (node (lf 128104447402121) (lf 8043618171436002656284) (lf 128104447402121) (lf 128104447402121)) (node (lf 1468220762757857351) (lf 882794046778015752) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114587351) (lf 1044946173352017928) (lf 17114587351) (lf 17114587351))) (node (node (lf 96217938927759) (lf 3211639) (lf 15839051814) (lf 96217938927759)) (node (lf 16174686381) (lf 9150404802561591132190) (lf 16174686381) (lf 16174686381)) (node (lf 130305886822541) (lf 1157560354231730198) (lf 130305886822541) (lf 130305886822541)) (node (lf 138554573168812) (lf 7231925394598193938444) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 10330573028833030774806) (lf 7895963147455695224848) (lf 15839297604) (lf 10330573028833030774806)) (node (lf 9076653869361651925142) (lf 7822347321140702724136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308438262711230532) (lf 1107993269130674244) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9445854496202495295672) (lf 9002749776382260445198) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 105014032031895) (lf 9371765728147973521432) (lf 135256305746036) (lf 105014032031895)) (node (lf 4228341815) (lf 8855392018564662329398) (lf 4228341815) (lf 4228341815)) (node (lf 14564368537) (lf 7748263089678137262088) (lf 14564368537) (lf 14564368537)) (node (lf 3440913) (lf 7305712376390724501526) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13624270987) (lf 3490121) (lf 9076599815166644076580) (lf 13624270987)) (node (lf 3959791627) (lf 8855364982673246896156) (lf 3959791627) (lf 3959791627)) (node (lf 57729259986953) (lf 725162012774154252) (lf 57729259986953) (lf 57729259986953)) (node (lf 106390194915959185433296928) (lf 137454792278024) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 82209907429036952849072140) (lf 3416479) (lf 8560181060790966075442) (lf 82209907429036952849072140)) (node (lf 1482805) (lf 8043681222930297585694) (lf 1482805) (lf 1482805)) (node (lf 113813078204559) (lf 1157559254988521498) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 7748524300655548481548) (lf 2007157) (lf 2007157))) (node (node (lf 50031738724379) (lf 9371765723749927010320) (lf 9002956972751445442630) (lf 50031738724379)) (node (lf 12416639129) (lf 9372062974519473537064) (lf 12416639129) (lf 12416639129)) (node (lf 16443416773) (lf 137452241600545) (lf 16443416773) (lf 16443416773)) (node (lf 9445872513900345131196) (lf 8560172033800502018062) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 270353) (lf 9372062965723380514840) (lf 270353) (lf 270353)) (node (lf 12819226783) (lf 9298140900131284402234) (lf 12819226783) (lf 12819226783)) (node (lf 138003676356819) (lf 9076437670186895654920) (lf 138003676356819) (lf 138003676356819)) (node (lf 3293467) (lf 945866982489210902) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 11074084997) (lf 3260711) (lf 1125991176642805786) (lf 11074084997)) (node (lf 1368103) (lf 8043537106642709839900) (lf 1368103) (lf 1368103)) (node (lf 1548473) (lf 9372062995410194464846) (lf 1548473) (lf 1548473)) (node (lf 6241755165) (lf 90169080578056) (lf 6241755165) (lf 6241755165))) (node (node (lf 112709673787531) (lf 3424599) (lf 127554355527716) (lf 112709673787531)) (node (lf 1433647) (lf 7379454321087469649950) (lf 1433647) (lf 1433647)) (node (lf 7969930299079227113608) (lf 747686058359308302) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2023591) (lf 1125977981563551756) (lf 2023591) (lf 2023591))) (node (node (lf 14295474309) (lf 7895891089861657165840) (lf 1108015262651564082) (lf 14295474309)) (node (lf 1499191) (lf 9371927861033094037534) (lf 1499191) (lf 1499191)) (node (lf 16174948559) (lf 1157559255793827878) (lf 16174948559) (lf 16174948559)) (node (lf 66528440148023) (lf 9076842996352382992396) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 981886983952629915) (lf 9372026932528314974224) (lf 1099005865984163944) (lf 981886983952629915)) (node (lf 138001528610971) (lf 9298086850338686091310) (lf 138001528610971) (lf 138001528610971)) (node (lf 118211661586583) (lf 15570313320) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105585) (lf 115458251046926) (lf 2105585) (lf 2105585)))) (node (node (node (lf 40134926016521) (lf 3309875) (lf 115459056353306) (lf 40134926016521)) (node (lf 26940786663433) (lf 6863008536317934354460) (lf 26940786663433) (lf 26940786663433)) (node (lf 1459208065542299652) (lf 141303619682337) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 6376087583) (lf 7748515291257270468616) (lf 6376087583) (lf 6376087583))) (node (node (lf 17043571204107) (lf 3285391) (lf 9076689888258703278118) (lf 17043571204107)) (node (lf 3288703017) (lf 7600842271570151194654) (lf 3288703017) (lf 3288703017)) (node (lf 114912724082885) (lf 141304022548494) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712016041) (lf 9002704739286475030540) (lf 16712016041) (lf 16712016041))) (node (node (lf 1252047979033116695) (lf 6346391609265000529936) (lf 1098989372907094084) (lf 1252047979033116695)) (node (lf 135802102669491) (lf 8855256902879259574312) (lf 135802102669491) (lf 135802102669491)) (node (lf 119861130461395) (lf 945863684692525124) (lf 119861130461395) (lf 119861130461395)) (node (lf 2039929) (lf 7231817309306648477710) (lf 2039929) (lf 2039929))) (node (node (lf 34636696870935) (lf 8855148807692109463576) (lf 137454792884306) (lf 34636696870935)) (node (lf 8389107757) (lf 7896044233139708969014) (lf 8389107757) (lf 8389107757)) (node (lf 5973385289) (lf 2048129) (lf 5973385289) (lf 5973385289)) (node (lf 3383707) (lf 1126035156303265806) (lf 3383707) (lf 3383707)))) (node (node (node (lf 900812294652559497) (lf 3178821) (lf 8560036937906308562980) (lf 900812294652559497)) (node (lf 128105521160357) (lf 9371783744745506291740) (lf 128105521160357) (lf 128105521160357)) (node (lf 118211393167559) (lf 111061480046600) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587295) (lf 137452510576648) (lf 17114587295) (lf 17114587295))) (node (node (lf 927828394321764490) (lf 3342711) (lf 16778575910) (lf 927828394321764490)) (node (lf 8855234388183685070992) (lf 7527109338470707314718) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8707854109071898132620) (lf 1157522971104264218) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1974385) (lf 8560090967907697573900) (lf 1974385) (lf 1974385))) (node (node (lf 12416393367) (lf 6715389541134645952528) (lf 16778821700) (lf 12416393367)) (node (lf 3825655861) (lf 9371873823335123632168) (lf 3825655861) (lf 3825655861)) (node (lf 121510330785989) (lf 1044943976006484038) (lf 121510330785989) (lf 121510330785989)) (node (lf 139654890217658) (lf 7231925395697705566222) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 122606218043535) (lf 7896107267041817853976) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228309023) (lf 9150548930943806783542) (lf 4228309023) (lf 4228309023)) (node (lf 1794139) (lf 9002641686692668473352) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 1125997773444235286) (lf 3211543) (lf 3211543)))) (node (node (node (lf 15944059559947) (lf 3359055) (lf 9002893903664964468772) (lf 15944059559947)) (node (lf 385035) (lf 8855392004271011168284) (lf 385035) (lf 385035)) (node (lf 99135754527527676485877768) (lf 1157515273583230988) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105567) (lf 9076897037348888281096) (lf 2105567) (lf 2105567))) (node (node (lf 97316511015049) (lf 3539325) (lf 1126008770439725106) (lf 97316511015049)) (node (lf 93091568025198314593337380) (lf 7896125284738862252062) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8191291231262545068174) (lf 891802896977936420) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727329169461) (lf 9002902897670079692812) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738707979) (lf 7600959357463881646096) (lf 9076843028238220197958) (lf 50031738707979)) (node (lf 16711622837) (lf 8043618180232095678508) (lf 16711622837) (lf 16711622837)) (node (lf 52232641470535) (lf 1654945) (lf 52232641470535) (lf 52232641470535)) (node (lf 1720445434923302974) (lf 9076680867865308987406) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 1319057) (lf 7379409283991684235292) (lf 1319057) (lf 1319057)) (node (lf 516153) (lf 7822347338732888768584) (lf 516153) (lf 516153)) (node (lf 138003407855819) (lf 1062931984558505992) (lf 138003407855819) (lf 138003407855819)) (node (lf 3473693) (lf 137452510691350) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 1138821) (lf 3490079) (lf 9003056025554968707094) (lf 1138821)) (node (lf 1315075283132653572) (lf 8043492070646436053020) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1056829) (lf 9298113886230101524552) (lf 1056829) (lf 1056829)) (node (lf 8191345281055680184474) (lf 7748326140072920563720) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 42332338626565) (lf 3227987) (lf 9002902910864219226148) (lf 42332338626565)) (node (lf 3020201997) (lf 9371909845535072895004) (lf 3020201997) (lf 3020201997)) (node (lf 114912455614601) (lf 111061480079372) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810593) (lf 6051171644292049518604) (lf 1810593) (lf 1810593))) (node (node (lf 7674566190327676371080) (lf 3473791) (lf 1098989371699134514) (lf 7674566190327676371080)) (node (lf 103915996995749) (lf 8043735266125826129950) (lf 103915996995749) (lf 103915996995749)) (node (lf 1712209) (lf 11007172644) (lf 1712209) (lf 1712209)) (node (lf 139104933028021) (lf 13557137420) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 87421711769739) (lf 9298059812248247402512) (lf 135253218738246) (lf 87421711769739)) (node (lf 4094124083) (lf 9150404811357684154414) (lf 4094124083) (lf 4094124083)) (node (lf 65426780905495) (lf 16778870945) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445881521099733975230) (lf 9002902898769591320590) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1351813) (lf 3457321) (lf 107762474844186) (lf 1351813)) (node (lf 161631833538599) (lf 9297933718055750565916) (lf 161631833538599) (lf 161631833538599)) (node (lf 1515681) (lf 9150666042126304673878) (lf 1515681) (lf 1515681)) (node (lf 14832853149) (lf 9076545756577952743432) (lf 14832853149) (lf 14832853149))) (node (node (lf 95118293082253) (lf 3375457) (lf 16778559524) (lf 95118293082253)) (node (lf 855780697969049742) (lf 8855193846986918133790) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 120410282221707) (lf 111061480095758) (lf 120410282221707) (lf 120410282221707)) (node (lf 66528037642281) (lf 8559964867118130970636) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 116560313417880) (lf 6420169578360718196752) (lf 1126035158719184946) (lf 116560313417880)) (node (lf 34638307680295) (lf 6715398561528040243240) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948553) (lf 945853789087875122) (lf 16174948553) (lf 16174948553)) (node (lf 17114800375) (lf 135249326424076) (lf 17114800375) (lf 17114800375))) (node (node (lf 51129237069837) (lf 6862891440528599253016) (lf 16376217716) (lf 51129237069837)) (node (lf 1126004373065261210) (lf 9150548926545760272430) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9076798002144061571270) (lf 1108013060339974248) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227907) (lf 9003056021156922195982) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740205152083657170948) (lf 3424567) (lf 15838953498) (lf 9740205152083657170948)) (node (lf 89464347826477860678565896) (lf 8855256896282189807644) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 117111478853765) (lf 725157614459142152) (lf 117111478853765) (lf 117111478853765)) (node (lf 6375989279) (lf 1126007668109508616) (lf 6375989279) (lf 6375989279))) (node (node (lf 43433863667727) (lf 3482023) (lf 1098989370893828134) (lf 43433863667727)) (node (lf 7583703057) (lf 6863008537417445982238) (lf 7583703057) (lf 7583703057)) (node (lf 112713566560397) (lf 1157532866440626198) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835670185) (lf 909817294077853708) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 100066162573463) (lf 7526983229984559317008) (lf 115461874925636) (lf 100066162573463)) (node (lf 100617327796375) (lf 7600959370658021179432) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972369477) (lf 13153894433) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775554793) (lf 7231862345302922264590) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 52231030431767) (lf 7527046284777389129752) (lf 134155988795496) (lf 52231030431767)) (node (lf 16980091067) (lf 8855337975369133785142) (lf 16980091067) (lf 16980091067)) (node (lf 8120901657) (lf 5534653800828964536328) (lf 8120901657) (lf 8120901657)) (node (lf 3244301) (lf 909817294748942358) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1812062219) (lf 3162439) (lf 7231925407792333471780) (lf 1812062219)) (node (lf 8560118009301034123428) (lf 8043681221830785957916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535120453701) (lf 141303082975240) (lf 44535120453701) (lf 44535120453701)) (node (lf 778273) (lf 9076743914961557405704) (lf 778273) (lf 778273))) (node (node (lf 9346855575561) (lf 3473785) (lf 7748515314347014651954) (lf 9346855575561)) (node (lf 168229171789875) (lf 8855274911780210950174) (lf 168229171789875) (lf 168229171789875)) (node (lf 12322848423588720590862) (lf 945844442769276954) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 132507057856721) (lf 909834886264160268) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14563877001) (lf 7527055287578597376016) (lf 129755929690182) (lf 14563877001)) (node (lf 3825639449) (lf 8855401018067335692328) (lf 3825639449) (lf 3825639449)) (node (lf 16443416787) (lf 13288874054) (lf 16443416787) (lf 16443416787)) (node (lf 1711438235534524508) (lf 1062947378124177422) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 8191210140627843104918) (lf 8855364980474223640600) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325111) (lf 9372062982216054931510) (lf 12819325111) (lf 12819325111)) (node (lf 1558296054712647706) (lf 7231763262812585050120) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 3424537) (lf 107762206408726) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 2483101701) (lf 3227941) (lf 135249997512726) (lf 2483101701)) (node (lf 99517145063557) (lf 9371657643955939688476) (lf 99517145063557) (lf 99517145063557)) (node (lf 1056817) (lf 9298239987019668127816) (lf 1056817) (lf 1056817)) (node (lf 6241869901) (lf 9002704737087451774984) (lf 6241869901) (lf 6241869901))) (node (node (lf 42333143932933) (lf 3375445) (lf 129755929411620) (lf 42333143932933)) (node (lf 130304812884133) (lf 9371927859933582409756) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455598217) (lf 141303083008012) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105553) (lf 909805199449767948) (lf 2105553) (lf 2105553))) (node (node (lf 10537345157) (lf 5829855753602429288464) (lf 115460666966066) (lf 10537345157)) (node (lf 134702322573477) (lf 8855401012569777553438) (lf 134702322573477) (lf 134702322573477)) (node (lf 7583965261) (lf 801732003941990438) (lf 7583965261) (lf 7583965261)) (node (lf 138555110105268) (lf 1062964970176266252) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 120409073885339) (lf 9150503874056812068880) (lf 129756466593874) (lf 120409073885339)) (node (lf 3959840795) (lf 8043618181331607306286) (lf 3959840795) (lf 3959840795)) (node (lf 119311441748119) (lf 14094180434) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056895) (lf 1044946173754671118) (lf 1056895) (lf 1056895)))) (node (node (node (lf 13745036271621) (lf 3309867) (lf 909835986715328538) (lf 13745036271621)) (node (lf 12282355879) (lf 7600842270470639566876) (lf 12282355879) (lf 12282355879)) (node (lf 2105505) (lf 9372081014206750490710) (lf 2105505) (lf 2105505)) (node (lf 16980353229) (lf 8560090965708674318344) (lf 16980353229) (lf 16980353229))) (node (node (lf 6346382602072256233604) (lf 3490145) (lf 8560172046994641551398) (lf 6346382602072256233604)) (node (lf 855780697969049742) (lf 7527046288075924013086) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 119860459298954) (lf 1044923633766301710) (lf 119860459298954) (lf 119860459298954)) (node (lf 1621361844068098088) (lf 6125012663782550487052) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 1237015) (lf 7600761199080276983824) (lf 108864805060676) (lf 1237015)) (node (lf 65424633258007) (lf 8855220874082240544808) (lf 65424633258007) (lf 65424633258007)) (node (lf 50033618231379) (lf 11946434610) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130743) (lf 1126035156169048076) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361549) (lf 7895909108658213191704) (lf 137455463907446) (lf 10537361549)) (node (lf 4094124077) (lf 9298239972726016966702) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002144061472918) (lf 141303754883190) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326211) (lf 1108015260235644942) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110511187435657) (lf 3375425) (lf 135250265948186) (lf 110511187435657)) (node (lf 128104447402149) (lf 7527109337371195686940) (lf 128104447402149) (lf 128104447402149)) (node (lf 116561924366468) (lf 738678858701897736) (lf 116561924366468) (lf 116561924366468)) (node (lf 17114587355) (lf 9002902895471056437256) (lf 17114587355) (lf 17114587355))) (node (node (lf 9961593105864873598986) (lf 3277173) (lf 115459861659686) (lf 9961593105864873598986)) (node (lf 16174686383) (lf 7896026205547059920926) (lf 16174686383) (lf 16174686383)) (node (lf 130306155323589) (lf 10805755926) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 909818393589497868) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117659959279767) (lf 6715371526736136437776) (lf 1062977068562448452) (lf 117659959279767)) (node (lf 135801968320663) (lf 9150485872852442087464) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327403610181) (lf 1157559257807093828) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445854497302812360888) (lf 8560027918612425900046) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 86441664369572614550798350) (lf 7896026202248525037592) (lf 16510713974) (lf 86441664369572614550798350)) (node (lf 12684992669) (lf 9371864823832450269238) (lf 12684992669) (lf 12684992669)) (node (lf 14564384921) (lf 7231754255613330292744) (lf 14564384921) (lf 14564384921)) (node (lf 3293455) (lf 7748380190965030502422) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10403029131) (lf 3293511) (lf 1062947379600572452) (lf 10403029131)) (node (lf 8560118009301034107016) (lf 7822347314543632957468) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729796874311) (lf 1107974028146950152) (lf 57729796874311) (lf 57729796874311)) (node (lf 1056857) (lf 15838806024) (lf 1056857) (lf 1056857))) (node (node (lf 44531361898505) (lf 3219847) (lf 1126007670928080946) (lf 44531361898505)) (node (lf 12215287987) (lf 7600959365160463040542) (lf 12215287987) (lf 12215287987)) (node (lf 114912858300559) (lf 141303083122714) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011597390000) (lf 9076680866765797359628) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 50029859676187) (lf 7379517363785671557136) (lf 137452511084614) (lf 50029859676187)) (node (lf 8120639513) (lf 9150566937645734903848) (lf 8120639513) (lf 8120639513)) (node (lf 134705007206597) (lf 1107994367903711265) (lf 134705007206597) (lf 134705007206597)) (node (lf 14020102025498824769596) (lf 7305793436785970806798) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 270367) (lf 8855401009271242670104) (lf 270367) (lf 270367)) (node (lf 12819292335) (lf 8043735281518988918842) (lf 12819292335) (lf 12819292335)) (node (lf 138003542139083) (lf 8559928836122088685576) (lf 138003542139083) (lf 138003542139083)) (node (lf 3195163) (lf 108861718052886) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 4630814725) (lf 3162407) (lf 1126035156840136726) (lf 4630814725)) (node (lf 94569275629700) (lf 7600815248872875294748) (lf 94569275629700) (lf 94569275629700)) (node (lf 1564849) (lf 8855392031758801862734) (lf 1564849) (lf 1564849)) (node (lf 8389369941) (lf 7231862342004387381256) (lf 8389369941) (lf 8389369941))) (node (node (lf 81000834017446539126980612) (lf 3490133) (lf 137452510806052) (lf 81000834017446539126980612)) (node (lf 1062952877965025444) (lf 9372080982320913285148) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 128107132035209) (lf 1107974028415385612) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908935) (lf 78074720927756) (lf 1908935) (lf 1908935))) (node (node (lf 14295441541) (lf 7526956208386795044880) (lf 127555295051826) (lf 14295441541)) (node (lf 16443220149) (lf 8855419026968287068190) (lf 16443220149) (lf 16443220149)) (node (lf 7583965201) (lf 141303083221030) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 1062977064804352012) (lf 2023543) (lf 2023543))) (node (node (lf 120409073868939) (lf 8043744265628499492880) (lf 137453047988306) (lf 120409073868939)) (node (lf 138001394393243) (lf 8855337970971087274030) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804653068499) (lf 141303083761768) (lf 135804653068499) (lf 135804653068499)) (node (lf 2105599) (lf 1107996568537972750) (lf 2105599) (lf 2105599)))) (node (node (node (lf 40133852209157) (lf 3162419) (lf 13557252122) (lf 40133852209157)) (node (lf 31338833174565) (lf 9297942725255005323292) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734143692805) (lf 9372081028500401651824) (lf 46734143692805) (lf 46734143692805)) (node (lf 6376087639) (lf 1125997772504711176) (lf 6376087639) (lf 6376087639))) (node (node (lf 7527046286980775231620) (lf 3211625) (lf 909835987520634918) (lf 7527046286980775231620)) (node (lf 3288719401) (lf 6715398556030482104350) (lf 3288719401) (lf 3288719401)) (node (lf 51132458639373) (lf 17248141326) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175145161) (lf 8559982881516640485388) (lf 16175145161) (lf 16175145161))) (node (node (lf 47832447049751) (lf 8855139796094808195088) (lf 1044946177378549828) (lf 47832447049751)) (node (lf 93696104730989123407757334) (lf 7379517376979811090472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 185823505580115) (lf 891820489163980868) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204310192311) (lf 82472901722126) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8117414157133615939724) (lf 7379409281792660979736) (lf 9076843034835289964626) (lf 8117414157133615939724)) (node (lf 4094074909) (lf 8043618184630142189620) (lf 4094074909) (lf 4094074909)) (node (lf 5973401673) (lf 17248993398) (lf 5973401673) (lf 5973401673)) (node (lf 3482023) (lf 16778379278) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900803498022609028) (lf 3506497) (lf 7305658340891777351716) (lf 900803498022609028)) (node (lf 97318121808009) (lf 8855274910680699322396) (lf 97318121808009) (lf 97318121808009)) (node (lf 179225630408775) (lf 1157532865501102088) (lf 179225630408775) (lf 179225630408775)) (node (lf 14967038111) (lf 129755929182216) (lf 14967038111) (lf 14967038111))) (node (node (lf 113810124955787) (lf 3252619) (lf 1108015261846257702) (lf 113810124955787)) (node (lf 11879653521) (lf 9297978755151535980574) (lf 11879653521) (lf 11879653521)) (node (lf 130306960629901) (lf 801725399423000602) (lf 130306960629901) (lf 130306960629901)) (node (lf 131957301805228) (lf 7305712370893166362636) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 84628054252200188107210760) (lf 8855193839290336739344) (lf 1099008064604766276) (lf 84628054252200188107210760)) (node (lf 9076626847213796245654) (lf 7896134297435675148328) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307530437) (lf 137452108128324) (lf 119311307530437) (lf 119311307530437)) (node (lf 139105067032763) (lf 7305658328797149446158) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 122606218076311) (lf 8043618169236979400728) (lf 16779214964) (lf 122606218076311)) (node (lf 4228341791) (lf 9298113876334496874550) (lf 4228341791) (lf 4228341791)) (node (lf 16711885001) (lf 8559919828922833928200) (lf 16711885001) (lf 16711885001)) (node (lf 3457297) (lf 909824991330451478) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13624369291) (lf 3539273) (lf 909834887874773028) (lf 13624369291)) (node (lf 483373) (lf 9298086840443081441308) (lf 483373) (lf 483373)) (node (lf 44535120437257) (lf 1157507577001721868) (lf 44535120437257) (lf 44535120437257)) (node (lf 1827037) (lf 134149546344456) (lf 1827037) (lf 1827037))) (node (node (lf 82209907429036952849072136) (lf 3441021) (lf 108863597101106) (lf 82209907429036952849072136)) (node (lf 31339638579237) (lf 8855337962174994251806) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609439694991) (lf 1107974029354909722) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727597867093) (lf 8560181039900245147660) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 32437673615371) (lf 7379535378184181071888) (lf 9076743949046417866822) (lf 32437673615371)) (node (lf 16711622839) (lf 9372080988917983051816) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406084) (lf 115462278226002) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445872513900345000124) (lf 1062957273728974862) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319071) (lf 6346391615862070296604) (lf 1319071) (lf 1319071)) (node (lf 17114325167) (lf 9371927876426256826426) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356811) (lf 1125977981295116296) (lf 138003676356811) (lf 138003676356811)) (node (lf 3375389) (lf 1044946174291542038) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 13221568645) (lf 3309863) (lf 97866870046746) (lf 13221568645)) (node (lf 30239724216359) (lf 9297915703657241051164) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548465) (lf 8855401042256591503444) (lf 1548465) (lf 1548465)) (node (lf 8389369885) (lf 9002749773083725561864) (lf 8389369885) (lf 8389369885))) (node (node (lf 95118293049483) (lf 3490135) (lf 15839035428) (lf 95118293049483)) (node (lf 3154436111) (lf 7600815249972386922526) (lf 3154436111) (lf 3154436111)) (node (lf 8560262142083443769480) (lf 801729253887852558) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1630375) (lf 5682272791614206427148) (lf 1630375) (lf 1630375))) (node (node (lf 14295670941) (lf 8043465042451602014224) (lf 137454792622130) (lf 14295670941)) (node (lf 31339772796967) (lf 9298239963929923944478) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027448465) (lf 1107976778603741222) (lf 14027448465) (lf 14027448465)) (node (lf 69826975031351) (lf 15838838796) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 981886983818403978) (lf 9372062961325334003728) (lf 1108013065238921320) (lf 981886983818403978)) (node (lf 138001260109979) (lf 8855392014166615818286) (lf 138001260109979) (lf 138001260109979)) (node (lf 135804116164759) (lf 17248878696) (lf 135804116164759) (lf 135804116164759)) (node (lf 3162371) (lf 9002956941965119864846) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40134926082057) (lf 3326259) (lf 9002956948562189631514) (lf 40134926082057)) (node (lf 57728185999399) (lf 7379517370382741323804) (lf 57728185999399) (lf 57728185999399)) (node (lf 1459212463588810756) (lf 134151224172660) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 6376054863) (lf 8560172030501967134728) (lf 6376054863) (lf 6376054863))) (node (node (lf 25839664226315) (lf 3375473) (lf 945866983562952742) (lf 25839664226315)) (node (lf 3288702993) (lf 7895990176750040891422) (lf 3288702993) (lf 3288702993)) (node (lf 130306155323595) (lf 725164212468531222) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638012073) (lf 1125984578633416716) (lf 15638012073) (lf 15638012073))) (node (node (lf 100615985504407) (lf 6420178585559972954128) (lf 1107996572161851460) (lf 100615985504407)) (node (lf 101717107859607) (lf 9150404808059149271080) (lf 101717107859607) (lf 101717107859607)) (node (lf 14363033811) (lf 1044942876494856260) (lf 14363033811) (lf 14363033811)) (node (lf 66528440393833) (lf 7305604285601620901902) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 52228882915351) (lf 6715371531134182948888) (lf 134154512400466) (lf 52228882915351)) (node (lf 8389107741) (lf 8043618185729653817398) (lf 8389107741) (lf 8389107741)) (node (lf 8120901717) (lf 2105594) (lf 8120901717) (lf 8120901717)) (node (lf 3178761) (lf 7305604289999667413014) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1138699) (lf 3195205) (lf 1062940782530707492) (lf 1138699)) (node (lf 128104447385737) (lf 7527172387765978988572) (lf 128104447385737) (lf 128104447385737)) (node (lf 14430052551) (lf 945844441561317384) (lf 14430052551) (lf 14430052551)) (node (lf 9371950412022486253726) (lf 8560235080896750436360) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 927837190414786698) (lf 3375481) (lf 9076897053841562697766) (lf 927837190414786698)) (node (lf 1466419) (lf 7600896314765679738910) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 882794047985975322) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657395039200673840) (lf 1062947377989959692) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 14563877015) (lf 7379472327789397770256) (lf 1126034060415500356) (lf 14563877015)) (node (lf 3825655849) (lf 7896161319033439420456) (lf 3825655849) (lf 3825655849)) (node (lf 134705007206611) (lf 1157552660871446598) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144052860663316666) (lf 7305712371992677990414) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 122608365592727) (lf 8855337958876459368472) (lf 122608365592727) (lf 122608365592727)) (node (lf 8523341879) (lf 9371909859828724056118) (lf 8523341879) (lf 8523341879)) (node (lf 51133398278171) (lf 9076428662987640897544) (lf 51133398278171) (lf 51133398278171)) (node (lf 3277079) (lf 7305793441184017317910) (lf 3277079) (lf 3277079)))) (node (node (node (lf 42332338626571) (lf 3457359) (lf 1126007669988556836) (lf 42332338626571)) (node (lf 483339) (lf 9371900838335818137628) (lf 483339) (lf 483339)) (node (lf 114912455614661) (lf 747686058225090572) (lf 114912455614661) (lf 114912455614661)) (node (lf 1826977) (lf 1126034056388968456) (lf 1826977) (lf 1826977))) (node (node (lf 114908697059465) (lf 3359103) (lf 945866984368259122) (lf 114908697059465)) (node (lf 11363716799950966136868) (lf 8043699237328807100446) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 936862535504150670) (lf 111061681578020) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1675407239156768852) (lf 9076689873965052117004) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 10404224882845128286218) (lf 7822320286348798918672) (lf 15839313990) (lf 10404224882845128286218)) (node (lf 12416524441) (lf 9372026947921477763116) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003847) (lf 1654913) (lf 65426781003847) (lf 65426781003847)) (node (lf 14093889002893308837950) (lf 1126007668512161806) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1351717) (lf 7526983236581629083676) (lf 1351717) (lf 1351717)) (node (lf 516145) (lf 8855365006862502707272) (lf 516145) (lf 516145)) (node (lf 120410684874907) (lf 82472499068936) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490077) (lf 115458787917846) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 1130628) (lf 3522847) (lf 9076843001849941131286) (lf 1130628)) (node (lf 1315079681179164676) (lf 8855148809891132719132) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 466993) (lf 8855401035659521736776) (lf 466993) (lf 466993)) (node (lf 9224371956933029675162) (lf 8559982879317617229832) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 24740957921293) (lf 3277139) (lf 9076689887159191650340) (lf 24740957921293)) (node (lf 11068316686594672459788) (lf 8855419025868775440412) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 119310502125705) (lf 945844441829752844) (lf 119310502125705) (lf 119310502125705)) (node (lf 1777873) (lf 6124958620587021942796) (lf 1777873) (lf 1777873))) (node (node (lf 7674638256168252850316) (lf 3506559) (lf 1107996570953891890) (lf 7674638256168252850316)) (node (lf 12685058227) (lf 8855392005370522796062) (lf 12685058227) (lf 12685058227)) (node (lf 5436465225) (lf 11006910500) (lf 5436465225) (lf 5436465225)) (node (lf 136905641074869) (lf 1107996568403755020) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120407194837147) (lf 9371846788543219826704) (lf 16778838086) (lf 120407194837147)) (node (lf 33539064487963) (lf 9297978763947629002798) (lf 33539064487963) (lf 33539064487963)) (node (lf 103367511432038939215052822) (lf 17249026250) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153061709118423230) (lf 9076689875064563744782) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 1613957) (lf 3506473) (lf 9002893898167406329882) (lf 1613957)) (node (lf 100617059377319) (lf 6862972507520915324956) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105529) (lf 9298239994716249522262) (lf 2105529) (lf 2105529)) (node (lf 14832804045) (lf 7231925392399170682888) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552868493) (lf 3408225) (lf 909824992404193318) (lf 112711552868493)) (node (lf 104465417232550) (lf 9297915704756752678942) (lf 104465417232550) (lf 104465417232550)) (node (lf 120410416439435) (lf 111060204920846) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129453998121) (lf 82472767504396) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 116560313385092) (lf 6715317483540607893520) (lf 909835989533900868) (lf 116560313385092)) (node (lf 34638307680279) (lf 7379481348182792060968) (lf 34638307680279) (lf 34638307680279)) (node (lf 14027399313) (lf 1044932980890206258) (lf 14027399313) (lf 14027399313)) (node (lf 140204444672215) (lf 16778362892) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10478164998020239958042) (lf 7379400274593406222360) (lf 16510435446) (lf 10478164998020239958042)) (node (lf 1126003273486450842) (lf 9298122879135705120814) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8191327264458147414166) (lf 2105580) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260675) (lf 9076842997451894620174) (lf 3260675) (lf 3260675)))) (node (node (node (lf 84122371432581) (lf 3522871) (lf 1099008061786193946) (lf 84122371432581)) (node (lf 97318121824421) (lf 9297978754052024352796) (lf 97318121824421) (lf 97318121824421)) (node (lf 116561924391109) (lf 725162012505718792) (lf 116561924391109) (lf 116561924391109)) (node (lf 8523603999) (lf 909835985507368968) (lf 8523603999) (lf 8523603999))) (node (node (lf 9961448981879765196810) (lf 3506545) (lf 1107996570148585510) (lf 9961448981879765196810)) (node (lf 11879702701) (lf 7379517371482252951582) (lf 11879702701) (lf 11879702701)) (node (lf 130306960629963) (lf 1157552657650221078) (lf 130306960629963) (lf 130306960629963)) (node (lf 1117024664621220008) (lf 90169349013516) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 117658348617879) (lf 7895918111459421437968) (lf 9002956971651933814852) (lf 117658348617879)) (node (lf 135801968418967) (lf 7896107275837910876200) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327403610195) (lf 13154656324) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905775554777) (lf 7305649321597894688782) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 52231030431759) (lf 6862972505321892069400) (lf 135255500439656) (lf 52231030431759)) (node (lf 12685058221) (lf 9150485880549023481910) (lf 12685058221) (lf 12685058221)) (node (lf 14564384981) (lf 5682227753418909384712) (lf 14564384981) (lf 14564384981)) (node (lf 3293453) (lf 1062939682079539222) (lf 3293453) (lf 3293453)))) (node (node (node (lf 122891) (lf 3211591) (lf 7305712384087305895972) (lf 122891)) (node (lf 8560081976655523119240) (lf 8855337961075482624028) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 48933166964805) (lf 10805641224) (lf 48933166964805) (lf 48933166964805)) (node (lf 761945) (lf 1126015364691017736) (lf 761945) (lf 761945))) (node (node (lf 26939175854093) (lf 3506553) (lf 8560172053591711318066) (lf 26939175854093)) (node (lf 168229171806259) (lf 9150422816960100646942) (lf 168229171806259) (lf 168229171806259)) (node (lf 1504253957957607438) (lf 1157540563290570778) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 132507057856689) (lf 7748515293456293724172) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7969822190145161576584) (lf 7600842263873569800208) (lf 13557612614) (lf 7969822190145161576584)) (node (lf 8120639541) (lf 9150548923247225389096) (lf 8120639541) (lf 8120639541)) (node (lf 134704738771141) (lf 13288611910) (lf 134704738771141) (lf 134704738771141)) (node (lf 1711438235534524476) (lf 97866064740366) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 8191210140627843104910) (lf 7896161310237346398232) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325103) (lf 9372080996614564446262) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439179) (lf 7305550239107557474312) (lf 121510733439179) (lf 121510733439179)) (node (lf 3473689) (lf 9076680872263355498518) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 4630585349) (lf 3260709) (lf 16778444822) (lf 4630585349)) (node (lf 99517413499013) (lf 6715371533333206204444) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788214909369626001440) (lf 9372026963314640552008) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 1125984578364981256) (lf 8389369947) (lf 8389369947))) (node (node (lf 42334217674757) (lf 3391829) (lf 13557334052) (lf 42334217674757)) (node (lf 130303739076749) (lf 9298239962830412316700) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906181) (lf 10805673996) (lf 128107668906181) (lf 128107668906181)) (node (lf 1712289) (lf 7748272099076415275020) (lf 1712289) (lf 1712289))) (node (node (lf 12147990681) (lf 6346364587667236257808) (lf 9076743938051301589042) (lf 12147990681)) (node (lf 16443154611) (lf 9150548917749667250206) (lf 16443154611) (lf 16443154611)) (node (lf 5436448785) (lf 882796797234806822) (lf 5436448785) (lf 5436448785)) (node (lf 136355885252788) (lf 115458116829196) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 102815008776331) (lf 9298086833846011674640) (lf 14094516306) (lf 102815008776331)) (node (lf 11584834534455804051482) (lf 9371783754641110941742) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 119311441649815) (lf 17248698450) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056893) (lf 129755929231374) (lf 1056893) (lf 1056893)))) (node (node (node (lf 22541129293829) (lf 3391789) (lf 8560181047596826542106) (lf 22541129293829)) (node (lf 100067236446375) (lf 7822203199355556839452) (lf 100067236446375) (lf 100067236446375)) (node (lf 9445588753034933305504) (lf 9372026973210245202010) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832738461) (lf 1062947377721524232) (lf 14832738461) (lf 14832738461))) (node (node (lf 7526974222789667537028) (lf 3514795) (lf 107763280150566) (lf 7526974222789667537028)) (node (lf 104465350049934) (lf 7895981169550786134046) (lf 104465350049934) (lf 104465350049934)) (node (lf 119860593516682) (lf 129753177767950) (lf 119860593516682) (lf 119860593516682)) (node (lf 1621357445551554600) (lf 7231817308207136849932) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 30238650343447) (lf 7822122127965194256400) (lf 9002902928456405270596) (lf 30238650343447)) (node (lf 34638307581975) (lf 9150368779262130241576) (lf 34638307581975) (lf 34638307581975)) (node (lf 1522266157846528083) (lf 17248436274) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905775308983) (lf 5682272792713718054926) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12684861595) (lf 8043483061248158040088) (lf 1062977069501972562) (lf 12684861595)) (node (lf 4094124061) (lf 9372026949020989390894) (lf 4094124061) (lf 4094124061)) (node (lf 9076798001593970114710) (lf 16779149473) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3350935) (lf 137454792327182) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261177481) (lf 3408193) (lf 16778477594) (lf 110512261177481)) (node (lf 97318121824393) (lf 7822257242551085383708) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630279) (lf 747686057956655112) (lf 1630279) (lf 1630279)) (node (lf 14967070879) (lf 9076689871766028861448) (lf 14967070879) (lf 14967070879))) (node (node (lf 87420906365067) (lf 3309941) (lf 9076743931454231822374) (lf 87420906365067)) (node (lf 11879686313) (lf 8043600158137004769310) (lf 11879686313) (lf 11879686313)) (node (lf 130306155323533) (lf 17248206870) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 8560036924712169029644) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1253401) (lf 7379454313390888255504) (lf 127556503011396) (lf 1253401)) (node (lf 7010591510958326464662) (lf 9298059825442386935848) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544200349672429731908) (lf 1107993268392067105) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 9445854497302812229816) (lf 1062939681542668302) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86441664369572614550765582) (lf 8855256894083166552088) (lf 2048236) (lf 86441664369572614550765582)) (node (lf 16980091053) (lf 9298086854736732602422) (lf 16980091053) (lf 16980091053)) (node (lf 14564368585) (lf 7305541231908302716936) (lf 14564368585) (lf 14564368585)) (node (lf 3375377) (lf 91269531746326) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13624254603) (lf 3342663) (lf 97867541135396) (lf 13624254603)) (node (lf 3959808045) (lf 7896134290838605381660) (lf 3959808045) (lf 3959808045)) (node (lf 44535120453641) (lf 137449759113224) (lf 44535120453641) (lf 44535120453641)) (node (lf 1056849) (lf 1099008060578234376) (lf 1056849) (lf 1056849))) (node (node (lf 44531361882121) (lf 3375485) (lf 909835988325941298) (lf 44531361882121)) (node (lf 12483723443) (lf 7822320294045380313118) (lf 12483723443) (lf 12483723443)) (node (lf 114912858267791) (lf 10805788698) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011328954544) (lf 1126007668377944076) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 32437539397643) (lf 7896026197850478526480) (lf 8560235114981610897478) (lf 32437539397643)) (node (lf 12416639157) (lf 9298239969427482083368) (lf 12416639157) (lf 12416639157)) (node (lf 14832804037) (lf 1107994370789785670) (lf 14832804037) (lf 14832804037)) (node (lf 139105067245805) (lf 909834886398377998) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270365) (lf 9298239960631389061144) (lf 270365) (lf 270365)) (node (lf 12819292319) (lf 8855419042361449857082) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139035) (lf 78074452492296) (lf 138003542139035) (lf 138003542139035)) (node (lf 3244315) (lf 9002902903167637831702) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 9463472261) (lf 3211559) (lf 90170288537626) (lf 9463472261)) (node (lf 98967322140804) (lf 7822176177757792567324) (lf 98967322140804) (lf 98967322140804)) (node (lf 1564833) (lf 9298239990318203011150) (lf 1564833) (lf 1564833)) (node (lf 6241820701) (lf 909817293809418248) (lf 6241820701) (lf 6241820701))) (node (node (lf 81000834017453136196747268) (lf 3539285) (lf 1062964971786879012) (lf 81000834017453136196747268)) (node (lf 1062952877965025420) (lf 6420223629252828135454) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 128107668906121) (lf 725164211931660302) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908903) (lf 9002650696090946486284) (lf 1908903) (lf 1908903))) (node (node (lf 14295670937) (lf 7600743184681767469072) (lf 9076843017243103920178) (lf 14295670937)) (node (lf 16443154597) (lf 9150566932148176764958) (lf 16443154597) (lf 16443154597)) (node (lf 14027448525) (lf 11141390374) (lf 14027448525) (lf 14027448525)) (node (lf 69827109511255) (lf 127552744914956) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 837756402579759242) (lf 9298122862643030704144) (lf 129757942988904) (lf 837756402579759242)) (node (lf 105015911276699) (lf 9150485876150976970798) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609976631447) (lf 15570108449) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105597) (lf 137452510625806) (lf 2105597) (lf 2105597)))) (node (node (node (lf 22541666230281) (lf 3195187) (lf 8560235090792355086362) (lf 22541666230281)) (node (lf 22542605918217) (lf 6862999529118679597084) (lf 22542605918217) (lf 22542605918217)) (node (lf 1459212463857270853) (lf 88520082333708) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087631) (lf 7305793433487435923464) (lf 6376087631) (lf 6376087631))) (node (node (lf 7527046286980976582788) (lf 3309929) (lf 108862791794726) (lf 7527046286980976582788)) (node (lf 3288719377) (lf 6862972508620426952734) (lf 3288719377) (lf 3288719377)) (node (lf 1495245659191222284) (lf 1157559254183215118) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16175145129) (lf 1062934183850229772) (lf 16175145129) (lf 16175145129))) (node (node (lf 1252047977422454807) (lf 9297861653864642740240) (lf 129755929673796) (lf 1252047977422454807)) (node (lf 101717107957927) (lf 7822239234749645635624) (lf 101717107957927) (lf 101717107957927)) (node (lf 185823505596499) (lf 1157533969039278148) (lf 185823505596499) (lf 185823505596499)) (node (lf 16577650871) (lf 1125982379744346126) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302559) (lf 7895918115857467949080) (lf 15839412306) (lf 1302559)) (node (lf 8389107765) (lf 9372026952319524274228) (lf 8389107765) (lf 8389107765)) (node (lf 8120901719) (lf 2048033) (lf 8120901719) (lf 8120901719)) (node (lf 3514795) (lf 9076897040647423164430) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812294115631236) (lf 3522881) (lf 909818395200110628) (lf 900812294115631236)) (node (lf 128104984289445) (lf 9150422815860589019164) (lf 128104984289445) (lf 128104984289445)) (node (lf 179226167279687) (lf 891801246032773128) (lf 179226167279687) (lf 179226167279687)) (node (lf 17114587343) (lf 13557104648) (lf 17114587343) (lf 17114587343))) (node (node (lf 113811198828687) (lf 3277175) (lf 134151559610406) (lf 113811198828687)) (node (lf 16174686377) (lf 9371765731446508404766) (lf 16174686377) (lf 16174686377)) (node (lf 8707854109071898132676) (lf 801729254693158938) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135039063399170220) (lf 909824990659362828) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 10330573028833030774792) (lf 9297915697060171284496) (lf 134153572876356) (lf 10330573028833030774792)) (node (lf 9076653869361651826838) (lf 8855364989270316662824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771155) (lf 111063963279430) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204578660539) (lf 8560036925811680657422) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 122606218076303) (lf 7600959361861928157208) (lf 16779231350) (lf 122606218076303)) (node (lf 8523341883) (lf 9371900852629469298742) (lf 8523341883) (lf 8523341883)) (node (lf 14564270233) (lf 1062926487000285192) (lf 14564270233) (lf 14564270233)) (node (lf 3490065) (lf 7748434234160559046678) (lf 3490065) (lf 3490065)))) (node (node (node (lf 909811796654784651) (lf 3391821) (lf 8560172045895129923620) (lf 909811796654784651)) (node (lf 368651) (lf 7896161312436369653788) (lf 368651) (lf 368651)) (node (lf 57729259970569) (lf 725164211797442572) (lf 57729259970569) (lf 57729259970569)) (node (lf 1827033) (lf 135249057988616) (lf 1827033) (lf 1827033))) (node (node (lf 82209907429036952849055752) (lf 3473789) (lf 9002902918560800620594) (lf 82209907429036952849055752)) (node (lf 33538661834789) (lf 9298059819944828796958) (lf 33538661834789) (lf 33538661834789)) (node (lf 122609439662223) (lf 801730904430362660) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727597867061) (lf 1062958373106401292) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50029859659787) (lf 8043618164838932889616) (lf 127556637229126) (lf 50029859659787)) (node (lf 12416622761) (lf 7527055302971760164908) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 15839346849) (lf 1761367) (lf 1761367)) (node (lf 9445872513899808129212) (lf 107761669537806) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319069) (lf 6715326497336932417564) (lf 1319069) (lf 1319069)) (node (lf 17114325151) (lf 9372026955618059157562) (lf 17114325151) (lf 17114325151)) (node (lf 122610245001371) (lf 7231799291609604079624) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391773) (lf 13557219350) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1155205) (lf 3326247) (lf 1125997773712670746) (lf 1155205)) (node (lf 1324087980348211239) (lf 9371702679952213475356) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1548449) (lf 9298122900026426048596) (lf 1548449) (lf 1548449)) (node (lf 14832853205) (lf 9076536749378697986056) (lf 14832853205) (lf 14832853205))) (node (node (lf 112710479093899) (lf 3359067) (lf 137454792507428) (lf 112710479093899)) (node (lf 11142112670088899641358) (lf 7822176178857304195102) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8560262142083443753096) (lf 882794047180668942) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 135255501095078) (lf 7231799293808627335180) (lf 135255501095078) (lf 135255501095078))) (node (node (lf 14295670917) (lf 9297843639466133225488) (lf 134152364916786) (lf 14295670917)) (node (lf 31339772796951) (lf 9372026940224896368670) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027432137) (lf 882803394304573490) (lf 14027432137) (lf 14027432137)) (node (lf 1684415537923154006) (lf 1108015260101427212) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 981886983952621706) (lf 5829873772398985314328) (lf 137454524383336) (lf 981886983952621706)) (node (lf 855787295844221082) (lf 9298113871936450363438) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122609976533143) (lf 1157559260223012968) (lf 122609976533143) (lf 122609976533143)) (node (lf 3187075) (lf 9076743918260092289038) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740061028098951421956) (lf 3391797) (lf 9076743924857162055706) (lf 9740061028098951421956)) (node (lf 57727112241161) (lf 7822239228152575868956) (lf 57727112241161) (lf 57727112241161)) (node (lf 1459212463857246212) (lf 16778535041) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 8523604055) (lf 1062957273326321672) (lf 8523604055) (lf 8523604055))) (node (node (lf 25840603766799) (lf 3408241) (lf 1044946175365283878) (lf 25840603766799)) (node (lf 7583703085) (lf 9297942726354516951070) (lf 7583703085) (lf 7583703085)) (node (lf 114912724082829) (lf 1157515274254319638) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803273) (lf 6125057699778824273932) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 118208171548823) (lf 6715326490739862650896) (lf 137452511068228) (lf 118208171548823)) (node (lf 105015642841255) (lf 9297978760649094119464) (lf 105015642841255) (lf 105015642841255)) (node (lf 14631469267) (lf 1157552660737228868) (lf 14631469267) (lf 14631469267)) (node (lf 113643749955258445950812216) (lf 7748326143371455447054) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 34636696870927) (lf 7379454317788934766616) (lf 135254024044626) (lf 34636696870927)) (node (lf 12685107381) (lf 9150422830154240180278) (lf 12685107381) (lf 12685107381)) (node (lf 5973385241) (lf 1157560360539963508) (lf 5973385241) (lf 5973385241)) (node (lf 3211529) (lf 84672461881366) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1006739467) (lf 3260741) (lf 91270471270436) (lf 1006739467)) (node (lf 128104984289417) (lf 7600959364060951412764) (lf 128104984289417) (lf 128104984289417)) (node (lf 14430101703) (lf 1157540562082611208) (lf 14430101703) (lf 14430101703)) (node (lf 778333) (lf 1062964969907830792) (lf 778333) (lf 778333))) (node (node (lf 927837191354318991) (lf 3408249) (lf 1126035157913878566) (lf 927837191354318991)) (node (lf 32439284441139) (lf 7822257243650597011486) (lf 32439284441139) (lf 32439284441139)) (node (lf 1695823) (lf 1157532866709061658) (lf 1695823) (lf 1695823)) (node (lf 1657395039200477232) (lf 97865930522636) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 101715094462601) (lf 7600833256674315042832) (lf 1126035159927144516) (lf 101715094462601)) (node (lf 3825655833) (lf 8855392010868080934952) (lf 3825655833) (lf 3825655833)) (node (lf 14832804051) (lf 129755660951622) (lf 14832804051) (lf 14832804051)) (node (lf 138555311210682) (lf 909824990793580558) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 122608365592719) (lf 9298059816646293913624) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228243487) (lf 9150666024534118629430) (lf 4228243487) (lf 4228243487)) (node (lf 52232909905947) (lf 1125976881783472136) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293463) (lf 909834886935248918) (lf 3293463) (lf 3293463)))) (node (node (node (lf 42333143932939) (lf 3539279) (lf 909835987386417188) (lf 42333143932939)) (node (lf 1342104577880981514) (lf 8043744272225569259548) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 119310502125765) (lf 801729253753634828) (lf 119310502125765) (lf 119310502125765)) (node (lf 1810649) (lf 1126035155900612616) (lf 1810649) (lf 1810649))) (node (node (lf 97316510998665) (lf 3383707) (lf 1044946176170590258) (lf 97316510998665)) (node (lf 101716973740197) (lf 7896134291938117009438) (lf 101716973740197) (lf 101716973740197)) (node (lf 999913480378728590) (lf 945846092506480676) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1675405039931916340) (lf 945866981818122252) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10404368998033204142090) (lf 7896107262643771342864) (lf 1099008064738984006) (lf 10404368998033204142090)) (node (lf 16711622825) (lf 9372062976718496792620) (lf 16711622825) (lf 16711622825)) (node (lf 47834326425623) (lf 2105546) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204578889951) (lf 8560181040999756775438) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 29140078370853) (lf 7600770212876601507868) (lf 29140078370853) (lf 29140078370853)) (node (lf 516129) (lf 9298086864632337252424) (lf 516129) (lf 516129)) (node (lf 138003407855771) (lf 1125982379341692936) (lf 138003407855771) (lf 138003407855771)) (node (lf 3359007) (lf 9076743922658138800150) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p36168 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f2c2e0879b04621e5c36884b10da60a0417d8be7259a2ecc1058db10dea2f5c2b18117023a274c52492c71a0234fc10180151026491421f52c78f2e1e545f383bd0c3a1e645f2836d03e21e6c369820b084e1a5c955802b02ae1f8c3d887f7035601e496352cd8f2a1e645f2879717ce1bdc6d852c38d7a1e543cd87970da61b4496682fb0f322f945f38d9f0dee4b0c5d952cd8f321e5c34686890e16110435e92ce85f71e543cc8be50f362f8c3cb868d0d121a8435286a316822f2c17d86d30da21c2c966844109314b2e1358dc18d3a127217dd2cb0f2a1e645f2879717ce1e6c5f186a51682109c369927117661bdc17d92091b814b2e3ca879b17c61e645f286a317961a945a086a105da4b0e3cd87970856109c36986d1041609b40248007014249da17dc7950f362f8c3cc8be50d462f2c3528b410d421e5c5f3878b0856109c96592d105ba1b4c36892c309a6110c2208bd70dea1854969826d03fa082c5d983b706ce0bec420c76d10824b5647188f4a5a71e543cc8be50f362f8c3518bcb0d4a2d040289277024d4b0e3ca879b17c61e645f286a317961a945a086a10f2e2f9c34686890d0610842ba849f17ae012402886f502464b0c94547eb8f721faa968d2cb0f2a1e6c5f1879917ca1a8c5e586a516821e5c5f3878b084e1b4c368927117661bdc1db92d1086211045eb85bd0c2a1db447a87b31122154a968c7950f322f943cd8be30d462f2c3528b410d421a3434486830aea127c0248051024d4b2e3ca879b17c61e645f286a317961a945a086a10f2e1a3434486d325964b3e24c92cd8f321e5c21584270e1a1a741058264a5971e6c3cb86d10f2a2f8c3cc8be50d462f2c220870aa5930c5c38652c78f2e1e6c215842105261b4a961c1ad25861e5c3ca80070312062c962c75d1b814b0e6498795085610840128d0905260a145bc52c1873a0bc295fc071033d4af63cd87970da14aee29b88878006221c45d87a6a5730e740cb52b783a2066291dc043102a1ef647587bca4131e5c3ca92090eb1207e40f923b08ad4ad61949204a56701c400352b18f2a195c34852af8c4a062c0da418f87d2063c0f352ad8d821d4a955c2cf0416098a512d2ab07620eb451252ab94420eec52c52a58a3e4a92947d28f03554aa620c867b03cd06260c48006a50f19cc9438552a54f0b1c14b52a58882126a951c06d000d2e4628c864b25362e4434884a12543173c2264ec9865a0cc4764529f8cf619f4217529d8882189c26c46f18f361bc294dc61f0c42113294bc84f081d2e4628c92970d2113fe03a84fe95db2bb406180c115712bb657680bf17212136426840ea533082c136529788fe13ea94ac06d01594a4e3dc88b0a5231ecc470528f8ce61fdc47988a6964b2d041f08b24a513182c944528d84c61a5c13652898c6a4a22945c1f70c5e02ac0da52898b6614b4339854f250f229c942c8f3111d22b63db88ad0ce523f633988a50f7623f492c484d909a4a0e47f88fca503128430247db91da1f6a41fc8f3107d1fbe46a87eea4ff15cc18c527d8342048293dc399067e0bc293cc6c50ea531ee63d8c79085d49de16783c704160a4a93ac1f902ce1a24217527383560bf43fc88e3108149c610583c7063107860fa81e0a4df110424f526d8c5a1de2935c009000d49a61f2839ea4cf0c441248216a44f489c3ed526586160bba931c5d302cd4986185812082cf07e40b3525f83ea0fa40f04817a44e205a92ec86924b723543e5477d8f1a18fc3be52598f1a1df292bc78f0c3a103c0d5884f24ab23cc3fb52538dc2103c46188c510a549462b1853e913323fc44c487b917a20c647f887a850f1fec3da8831050d20be207884f0f6220bc143524f90361f7645d87dca49b1a34216842b014e041a436c8a310d91e963d280028f5f207c29b87af1115492e8fb8814a49347c43f7524780d6481a612c79b0f323092922c7af10c5490e00192418f561ea291fc7af103d48f640f845924771ebc43747a38f46219c22c47ed8fda1f2647687c8a473166c0a6523780360852902d205044948d600e8448a46700740035231804a001a5efc79b0f321a9c3548bde984b1a9c3548c24a45f15f4916c459245714dc914c867244f23b44414c918f2e1e546488758a44b10fc911c85b0f3e1e763ce8002a443005410452158f5e204a648d2091922363a907c023098a1132648c797241e1a0c33d92090c0a1e648f485db1b62485429a88810f3e216c64852158a96485290fd1eb1101483e3cb8795241d478e00191e304114876172920b0a69486e4518888a43322ec4435217804a086290ac79b0f2e369c9098d4a9923369c3cd87970da212c426184cb1a9632442a58013087d484e26186d0a4231294003520f884210641cf875aa41b14dc173920b9112228c41d52098bf635fa903c023000d481640b87a3106e0b9a901c025025148063cd87990d1a1a2434a849b0d8d47fe8ed8836a3fb0b8c41b87a3102e088a8fdc32b05cd47e641a91f791d620228fac2f905c91f0e47587c2a3e71e643cb85650e1520e645d8838a3e323543d251ef80d603725d8c71d176147b63d18817043d47ae475885aa3d30c3c38651e7840e479600191e3901223ac3ce51e1802e477e0358006a3bb23b4433482b91aa20aa8edc8ed102d14c62bb8530a3b3144416186a70dc1) (ReplayFast.packedGroup 6 0x230e68a835106560122460d245040921de3fb88f30fc5208e3da88c285f7316462a846918c506a62158427014b0994135801b000d01263cd87990f2a1e2c5f18be500922f2c28885c10d46208c4e981f106da21dc5bc82bf0dc623043d987e502ae029403c87951046274c0248bcb0d1a10b4215802b0072042c4b940a58f2a1e6c5f18049179614443cc8be50d461e5c5f3887716f21e2c15f86e311861ed4455885311821ecc3f288bf0f621fdc05282fb1b521bdc5d9882313a60db40f88bd70b8204740a981a9149121de3ca879b17c61e645f2804917961a8c17d879717ce10ac21088770dee2ecc6ca829511c31e6c3cc820b0d8d20a63dc882890ef029417d8da8904702945eb87950f322f9417d879717ce36a437b8876814b2f5c3ca879b17c61e645f2804917961a8c288879717ce1e2c379870d014a2de415f83bb0dc622fc3d888f10eda187408e8a48814b208c3cc87970f36012438686970d8e1bcc5eb82fb0f2a10ac21384212556082c015829925ae01e43ca879b17c61e645f2804917961a8c2e085110f160db43a188e10f662d040f887d3149202944b982c501ed2d063ca879b17c61e645f2804917961a8c2e0879717ce1e2c9004877822e2eca411c2fb0f2a1e6c5f1804917961e645f286a31b291436013844c80931a34024802b0d122d0424e86a117a210c43ca879b17c632345e6850d0f2e2f9c30c878b085a10ac4118079097221dc3d888bf0dc60b144b9924702112d065e882fb0f2a1e6c5f1804900561e645f2842b084e12046ca86a516821a7413548238f2a32345e6804900561a34216842b10452f463ca8c8d179a0124015868d085a10ac5e888238216208c4b94bd1809200ac344868d093635843ca804900560bec346842d085601b403592a919da04246588ad712e606e40608ccb17a2116c0a64bd78f2e1e545f3879917ca2f5c37a82fb25b236a2646c2fb191a36a4346868325b2110496984dca5b31e643cb870aa5a70bec34686830882204c26b4d61803e001a646c2fb0f2a1e645f2879717ce1a3434186f517ae110426b84dd1027007c23cc06f000d012617d8c650f2a1e6c5f1879917ca11e43528b410f2e2f9c4098051009e274c4b981f10a2a01245e68619104601e407b87d117bb1ec443b84b690471e5417d842b08423234045829716f101263ca879b17c61e645f284790d4a2d04027897300a2274c0248bdd10260bec3468683085a108441184dd09b611046b092d316f2021c52492cf836a4b1e03a80069ac30bec64648238f2a1e6c5f185150f322f942e281f100f21b7607b81c58fa61ecc3f28156835304b43cb879517ce1e2c33d842d083218741de86730352103c0e2816903ca2b5a244c0a1000d11e617d87950f322f943cd8be30f2e2f9c3c58c6510261b7446087b311c22f7423c8bd70dea16f43a144798f2a1e645f282fb18ca2f746ca848909261e6c5f188130dba23043d988231a863584231854308f216dc2e289d300a22d0412280152587115c21e8c39a3d621925eec36b06da2d0402889d288f30bec63287950f362f8c40986dd11821ecc47087e518721e645f2879717ce1e2c3a187410dee11e45d9815525ad1b763ca879b17c61e2c36e481385860b145a0804f12e511e6096871505f61e54344867b1b2a12246b085ad0b0a2f7217dc7950f322f943cd87970d121a0c368881305f616f42e085c517ae2f2c4e984410aea045c38642fb90261e6c3cb86d105f61e543cc8be517ce1e2c344868325861bcc37a86f717ae2ecc2ba8117023a10c422089d314922f2c30e83bd08f221c63d888f10ed511e63ca879b17c614443cc8be506da07c43c586890cf61f8c43888df02a611e43a0812d0b0a1c542d48bdca5870bec3ca879917ca1e6c5f1879717ce1e2c346842d08564b0c52481ef0c3a0ef4900876d080e0dac1b688f111f22d044e987b10f6e22fc3fe86e30356144428a8079179625cc028810aa5871e6c3cb86d10da60bec3ca879917ca2f8c3c592c30e86237c47088e70f621ecc3db88f111821fa496789d303e2055c01592c712e64b4616285150dc54b3e3cb879517ce1e2c088810f17ae2ecc30a92cd876e1db2961c36d06ce274c0878bb2a4030ef430e87430eda237c6a5c8f311e1204e3ca879917ca204c5a0836b0a561e6c3cb86d10da60bec5f3878b25862f5c6a592cd259e1d0c37b8bb325a248049638973006e4b5e08b89d2a58f1a34216842b258d4806631856324014b463ca879b17c60b0c3cc8be506d60bec3c5802b048a208c41287b30f6a23043f386e30ce2144428a8157179625cc02689d2a59f1e2c3cb879517ce1e645f282fb0a56204c5a0836b2586352c5eb879b17c60b0c368868d0d1219ac2db85c10dc62f745e588c108821ecc411845d048a00ac24d52cd8f2a1e6c5f182c30f322f941b587970da21b4c17d878b0d1a10b421588e111ca1ecc3da88c1104a1b8c1228515005625cc963c0a702154b0e37a85bd0c2a1d0c2a8928511bd352e409879b0f2e1b4425886d305020bec3ca879917ca2f9c5eb8d4b0aca158c6cf8d3f0dee0054961843e9a971e545eb879917ca12c43cb8be70f361b1c23184411a960bcc37b870d1b61352e6a58437002a4b0e43192150411204e8f98812a497492c111524590223406451886090271e543cc8be52586)) (q (ReplayFast.packedGroup 6 0x1da2549c1111996027c04e8c230dae1bd46d441c78f361e543cb8c350c3a144c3c585c103de229c33986411852213c3e883bd0d12109c07b80f3005600e40e389f1081e059c1b081410091261e3cd87950d1a1a0c216842b08421364252807300ea128c6178107036a4aa460c899b15222c7c060816d193123863c588f10ed921861b6873f02ae239c3eac8af0fd11b8e15c86e28f5701cc00342fb8282059a089c3bd0355035637b92cc8143318c17d8d3708e634fa025c7990f2e150c95e80d502261bd4025870b0d121a3424d879b0f2a10ac2138c6b1a9a35ac2358c0f01421eac5a88be504d91eae3cd879904621a943638d9e81431e6c3cb8025000e1eac369820b11c227cc6cf404b82261bd406a92bd0962150c3cd87970d1a1a2400c80a109324b646cf8d4d1ad627cc2348007009634243d5820b0da51eae3468683084204a410c80ab0faa4a2a025c7950f36303c11880190c2a150c3c58015087621843d58811040e081417992c9024e1454025898681431e643cb870b014121c63db81f10fd2055a050c69700321e6c3cb868d0d061a4c3698a9302b2001c05088709527346c668842708320d5c6df8331009127ce3cd879513e61a8c93949f38f361e546768c0e933b10ac2139298832b1e6c3cb86d28227035408981948a23153c4524195a57a065400c85110a861a34341887189b21ffe341842d08424b3c09146fb8ce619ae3f288e3115106563ca879913e61e6c2a187970d1a1a24216842b09362dcc60885110216267401c82fb25b21b4c5f28c6b11c20652288d2bd003e0afc04f8006857f150c09141138cd61e643ca80d5257a18543468683085a1ffc54983bd10e21bec5dc8113000e144459082bf18621364050809b252a01ac95442bf8d1a1a0c33d842d083200ac0ac82bf03ca1f5603a84d88a231e643ca868d0d0610b4215851100560afc26c807517f2128c0398c991836041c060899c857f1e543cc879b186601e4050809b03562dfc4ce87fb057e145407b87b58f6a1f52288c7950f321e6c619878b0d1a1a24341867b093630442dd85111862136403c806b251e13ec3228c1a98631e643ca86890d1a126c608807517f2337c671846b189521c63cc8795257a03543ff8a93077a19ac30a85430f161a34341876d11f21edc3fe81ab034e01e426c88710226001c5fcc1690f321e5421684a500e630c4954816d164121c63cc87970f2a1a3434487131a9a35ac0948019093631ac2358c108fff1a34341842d08420434003809f09b201d40da466b8f321e540f781f1152627cc665810f1876065637d8bb881ab4af42a187990f2a1a34216842b004e134c22592d301aa07c40f989f3133a013408540d58f321e5496980270a86112c95e84d30986185434686890cf610b4213842101aa198433585b30b7e30ac4f9928902d221c42d38167009a14fc003899d03224abc0ca807116422a4c5fc84fb07aa0ef40d38c1b0fea03043dd87ff039921c63ca87990f3630cc3c5868d0d1210b4215812d02b2050409f810b093a0124590899d0d420f6c43852898f2a4b4c3cc80d50b6630ac2df89f30cd61984013854308964af426984c30d0619ec2168421036a2a4c9448c910c114a263cc87950d1219ec61892890a7e169a944c7950f321e6c619878b0d1a1a24216842b025a05640a0813f021612740248b21133a1a841ed816d10e30b1437181cb0cc722f42a7c8ff0ffd03563cc879525a61e6c61992bd0986009c30a878b0d1a19ec96b887101aa19cc28484f91835035695e8431004e130c96992d709a61a0c21684210cc603540da854e81ab1e643ca868d0cf6035461881911642191460d92b309f506460c8800681ab1e643ca868d0cf618dc31d8c1b164213ec06a80068a9f18543cc87950f161a0c33d928918621814295854f0ed64b5444852898a861e643ca878b0cf610b420c92890c7630ac59081e5027e048a438c6150f1621c445352d78f321e5421083bd07620eec5498bf916fe062494552d3886218543c586f50b7a154c44887b311ea1d92964c2bf07761db447887b1117e1b7a955c15710ee06aa922c7231b5b20dc469c8ed11a5230e46192d89b2b092c10b4d5d8a66482c1714c65910e14ca3d3c7a70005230e632869d1b2a319434c88c29a8701b49544c6597c61a343448c6509321a4c6ca869711874af44614d0382b20522632cbe318ca4af468187990f2e1c32681c019062e045c02c823105e6001c02e8d431a0600548f34c659aba4af46d68c6498c70bec23b8c629b5b1a24346849b0f361e643cb86c725922f926aec6951ab936563cc879723d134a6922843c918734a46d684270832230a6aed2bd18cb35743468689093e1e6c3cc879518ca36546198c0f24e71aa45b84d5d8856109c3cc8797259209b2632c68d0d12127c3cc87951b2a350c6328477182233b63528b5099971e643cb8111021e1c4a658c71b185132363cc87970e1a04743854c6388d635725b9c79b0f321a24346849b0d8e1e5460889f316e600f417d4c598f361e643638795186627c45b88c0f0d5200f46314be58856109c34b826297c715cc2864bd7884e108493f4bd1892611225e6c43f179749141034bb38f721f625bcd2bd1b4d2d06346842d085602dc05a806b021129260f7927292e70c5c90b404f8d1a10b4215804f0215) (q (ReplayFast.packedGroup 6 0x30d41de861d03de02643cc8c330f161a34216842b0dea16f43b488f10f621f8c453867316f2128460c850b0a0e266c607810b009e01340158b7113e20dac0ab40a18f361e543cb8c35077a02843d888f10c3a1e2c3b540e98f2a1e6c4788797186a0ef430e879918661e2c37a876c81cf07bc0d540a18f2a1e6c0f7879918661f8c05089f10b8a0db40a940a18f2a1e6c0508bb70f321e5c0738b73022e1c2c66840e781321e543cd868d085a10ac073899b02b2042a073c7950f321e6c61980eb185216dc45388010f2e30d430e81ef01321e2c07383fb06c2012409e8159163e190433981cf01da03a462140e791be1e543cd80a1176e1e6461980eb185216dc07388a7109e20043cb8c35077a18740f780990f16108420c840f16e6056439f871b009204f458f864107aa19cc5fb82e9073e05a41dd81c901da310a073c79b0f2a101c16082bd16e22df43ca87990f3630cc3c58b7302b2039c3a140eb8f2a1e6c0508bb711be213c3cb8c35077a07bc04c879918661e2c346842d085604fc0a08b1f00920d841ed840f16e6056408b810b1846266c2de82c1057a1d0c5b88b7d01cf1a844ce40a1909e20043f187970f2a1e6c61a83bd03de02643cc8c330f161a34216842b0dee0d9c05089f1022619842db85bd0b8230a46118c0f056604fc0a08b1f00920f6c20781cf0172041c4cd80e701d50ace04c8cd1022a0aca073c79b0f2a1a2421383fd0582039c5b881cf00a22c7c09f816681d71e543cd87991866044c2e08c0f0b6e30a433087e3014227c41b3884f10021e5c61a83bd03de02643c58c75027e050458f804907b6103c0e782c101d62dc40288c428777229c40087970f2a1e6c61a861d03de02643cc8c330f161a34216842b0e36012409e8b1f0c8219cc0e480b901d2041c4cd41138f2a1e643cd8c3306ce1e5c61a86f70f16237c3a187e3014227c43cb87950f3630d43cc8c330dee0bcc04c842b084e108420c811324ea334400c87130567230c0e3c573130e001a089c6a10f2a1e643cd8c3306ce1e5c61a86f705e60ef430e81a10f1610ac213815916f2044c4f9826d03fa210417e41138d1a1a2424f8027088204a2050c36703de17140a940998f2e1e543cd8c350f3230cc03c8a9313e207c42e2836d014230ec00f80070f2e1e543cd8c350f3230cc04c8bb70dee027404f86d7118636a2050c79b0f2a2a4c4f88c11163e04c4614812d0f2e30d43cc8c3301322edc37b801f17f21a2433d869b0b52001c93e8a91013a027c36b91f31b5102660508099003e1e543cc879b18662a4c4f8836d0b8a07c403c8797186a0c2c0e3800700d60acc0ab87e30f621fdc0898a91013e2de2159c79b0f2a1a34216842b084e00ac136810916e200dc4cd40a18d2e2fe204ccbf90d2e2fe4050868d05661a2404c8dc08633231441240998632028400f8a9300a6026407c8bd70142007c10a924d16f10c6605082b317f21a34344869d093109be0f892aa81331e543cd80a116e2304458f879918662a4c4f8809904de1fa2159c01f1526016462c426f8d362fe20e3c7970f2a1e6c61a861d0c2a2a4408e8c228133007c3ca879b18222c7c3cc8c33152627c41b685c503e21e5c61a878b084210640968153000e1f9403687b3073e21445fb83b107aa103c16082bb133602645be40a18f2a1e6c6088b1f17f21e646198a9313e20db42e281f10f2e30d43c584270f6e49c45be83bb014204b40a981450fca089c3d98baf10a20f7c159840e81431e543cd84270f6e49c45be8bf908420c64125869718222c7c54989f10f2e30d405081c7184618545bf826f1835071e3cb87950f3630d45be83bb003e304458f8a9313e207c403c8799186604740038a911682026c30e81ab0882266c3fb8c0f057a23cc0e347e9884e10641a98049025e3344663873d19a51ede11882f30f2a1e6c6088b1f0f3230cc54989f106da17143cb8c350f16109c20c86f3062e230c2588cb117ae1edc097804906a61c5439f88df0f62323447047b78f2a1e643cd8c3306da17140f88797186a1e2c0a98cc1197e33143f187e9002a2f343d887b7040e185444788e71012154439f879f0a561c5441a8c9905c52f5e3cc879717ae1c2a658c8c30de6007c3ca87990f3630cc54989f106da17140f88797186a04b40a980070fc6027c3d888e1952218741de88e099331e543cc879b18661a2433d8cd30b5232c2631c7990f2e1584385426f8f2a1e6c00f8bf9084210641138baf04de2fdc951839e81431e543cd8bf90d1a1a2424f8c0f0d3a0282625c8e30fc930466088d6098772a4430e811310ee054a618c851081d3046216806b1a852fe600f80070f361e5c3ca842d08561064035806d18220a949548baf163e02fc4cd809b01321b5c5fc8d14983704bc0244c1180d601b46488cba97f31e6c3ca842b083202e4152829d175d1b760f886dc97cb1f9447187d29773308c08e8bb6912b1edc44a4b7f8f2a1e643cd8c33152627c41b685c503e201e43cb8c3519a2054c37a86f70fc6308c5db87b1023a1fdc0898a90952701e400f879b0f2a1e5c61a878b000e2a4c54881ef0c3a0ef408987fd0f6e23e43b68b738f2e1e543cd8c350f3230cc37a86f71846045c5db484791d20cd43dc8846908723fc4214a938f2e1e543cd8c350f322a4c6194b5182262c863fe87b711f2) (ReplayFast.packedGroup 6 0x2cf43518b34904b04340a240498f321e5441280490e321c5c5c140498f2a1e6441280490e362ea24cdc1d101c11ea63d48002931348f411249878d462d9a478c8c30d1a1a2424c923309392386011844891871e6c3cb87951b7a1d646bf84a50da2369a460c965131203144a2488f95da25ea3e5c0cd000647c43e5487583de0da40ab485b80720af404386dc90a30b44083484f8c9a1e22420c6530b4920965c28bb11749201e1a082f107d20512084c52905b204223ffc51f0c421a42370c7930dc11ff629381068fef0ae436f47e98e1218a43ba47e58f2e0dec382874e8fb30ef43b547d78cb60fdc34987888f7700745e847b98b92194428c86908a2319cc28881ce8f6f1b3c28647b3804a085a0d5c1f30112186c0d547b183de0ee404381aa8f3f000c924817c8f17159429f476986da1714335c6730cd6054a37bc81f044507160f9836d0b8a071407a4683918210f21b5c36b0489179626285c180de02ba2dec7d910b221d22dbc8c70b0722bc3eb44db858a145407944458ae6009c22543bb877a0d9e0f7861d16a1071e0368d60822707bc08941958b36051a0c3c01d09061122089c61d077a044a09ec8af0ff904ae34a849e823f047c003404f809e2a3452d81791419013e0278aeb02da2fd2077c30f05dd03b627984ae8143110426e40998f72201a027c17302d62c6a026c3170525012e3cd87950d1a1a0c216842b084202640268a91036a028400c804f1996230c025800700e2261c08380eb89060152025c42101321a0c21687950f360134548804f1186028400c81b50f2e30d4346800700ea261c26d85730096308a027c42101321a0c21687950f36013454880a10032013c0da8797000e062495792c48143013c04c80eb0142324a075cb7901321e543cd804d15221e5c3cc80eb01da071c38940ed8f2a1e6c0268a910842026434180eb19962de4346842b023a0c5c3ff84db05260652075c7990f2e046408d871281432de43ca879b0d1a10ac21680990216266c02786830842013454881b50d1231ac0728cb700e202844f88039181e03ac01384d9093613cc257818701b503ae3ca879b085a02643418421009a2a4495981b481431e543cd804d15220434003404f8f2a1e6c0268a910f2e30d43cc8c330dea1bdc5dc404d96f21e543cc879b186610ac20c8421084e028409680ed24ea27c41b685c50d1a10b404c810b133601343cb8c35077a187407786f5184603ac94e8c0f0072013a077c0ef0d1a0264026868309b2009c3ca87990f3630cc21584190842109c050812d01da49d44f8836d0b8a10b4085899b03421e5c61a878b18d648046498039006e1a840438c0f16e22df494e899d025503be3468099009a1a0c26c87950f321e6c619842b0832108421380a1025a03b493a89f106da1714216810b13361e5c61a83bd0c3a07bc3c586890cf61bcc631876d11e21ec445388df0e7e1c542d48c290b02160c6448c5f01de19ca076c7970f2a1e6c61a83bd0c3a1e64619802b01da308c075813d13e217141b3404f83de013a09ec0eb0f2e1e543cd8c35077a18740f7878b027903ae02680a1025a1e6c3ca86830cf610b420c816903ca2c7c0b68c2f0c0a03ac4f88b7323e6360a076c04d014204b43cb87950f3630d41de861d0f3230cc3c586830cf610b420c86f50b7a0eec0b481e5163e05b461786050a561da447a87b301d90eee3ca87990f3630cc3cb8c350dea0ef430e81ef0f16044a1b3c1ef06da013e0ab8877034d0136027804d028301d4074c019000d013e3cd8795009a05a4074804f184503a63ca87990f3630cc21584190842109c050812d24ea27c41b685c50d1a10b404c810b13361e5c61a83bd0c3a07bc3c586890dea03a40d387b10ff21f8c46f87b302ae1d0c44880390d42154c6078431093d013e0268075000e150c3ca879b085610642108427014204b493a89f10d1a10b404c810b133601340278c2f0bfa00240a08c0f0072310c62f80890a6a2204013879f18aa216c21f41418f321e5c3448683088a15d408f870c809f1e6c3ca804f0c6a30a4050812d0d1219ec31b8c19083210b431d8b1f03d213cc2d3852b0f2e30d430e804d02d205043dd889f0bc905063cb87950f3630d41de861d03de0502159c027000d07262138419069e1a6c1a9404f809a05a43cb87950f36013a0a0c7f5034d01363cd8795009a30bc3ca879b083219ec050812d085a079458f863b02da1e5c027cc35077a18740f781a70fea1eec44f85e2809b1e5c3ca879b186a0ef430e81ef0f16013402789f1027b2dcc089cb21034d013e02687950f36106433d80a1025a10b40f28b1f0f2e30d43cc8c330d0604c40978c290092044c0278c230a721d6c303404f86da17141de861d03de1e643cb878b084e10642a186f519e6069c389830f0fee013c1a9411381421e543cd84190cf604b421681e5163e04bc09887991866171402685db0f2e30d41de861d03de0e0c0758c230dea33cc0d38713061e1fe466d87b3241a03b64488550809b1e543cd84190cf60284096842d03ca2c7c0de80ed009a308a076c7950f36106433d80a1025a10b40f28b1f01d627c40dc8b73022a001c03984a5118632da075c7950f36106433d80a1025a10b40f28b1f0d1204c40978c29009214e439b85a8809f1ec438a88df0e7d01363cb87950f36)))) (q (q (ReplayFast.packedGroup 6 0x88a175c2f307060baa5ebc46908ad1c7e390871f0f1a0f744f9c9f30ef503e607c805697a311cc22b4987862e261a5e6c23104292f1e23b8e02978b1cf437f4bb988922ede22684630a862ec622b8bafa45214ca5d5c1390fba1e9a5d4c00f24852e96921883b05c52e8e2a18532972f0e4c1774395872a0e6c2174b858bb2049a5c1c31304312dfe454883496fb039404a4b7985e60b925b9c46b08ad2db61208b67801a08125a8c3cf0ef12d26072800b0f4a1f1404a4b4185c62cf68fc8208965f0d141784b2d868a4b02590c06d240d2c7e1e082969527152c2994a4982b2048a4f9c8ad120d23fe0d680b491e700a422648ed873a0bba475d21b0a65238e014821891ab1e84466d1dd08ad232e299921f087d20ce0368832918b008495148bb8dbe22d641188a4916707bc947467b80ea19ea42dc51310b51da60f88768915f0ed452448a38f1e4802430c79110c11f5e0f792568f2b1e543eb44ff80e213fa106c075041921d62df88748fef1e4c3fb47d98f1e1f6206ac79101a91b8e3c986e28f331e64956489d8f3249e23a1c7910e851d063c88740834f07bc0d3477b8f1a1dea39fc7910e7d1d9e3c7876681ef07cc07b40f383e603ca0abc1f102ad054e0f8815282a307c40a8415583e205523b6c78f0ed91d963c787648ed71e3c3b546df8f261b7a439c8af1139212e4578872900b22bc40240039096000a41ec84b10791f8642587e08f83212c3e047f391461fca3efc8a30fbd1f1e45187c690fb231443e4879918a21e244dc8e3113522464718890908b238c42248a191e62282424c8f31091227e47f889e916322ec46647f191761fc23e2c8d50f8922ae47688b48f7f23b43df48a991d6232a453c8eb116519ce4588672914b22ac3394855915219ca429c8a70ce5213e4528672881f215420747ad90a6103a001c7ad00051e863d08002839707b40e541cd83da073207ac1f301e9073e0f681ce8fd31e5442747978f2e1fa2428c1fb10a11ff60fd87fc8bcb008c2f2499d8052112a26dc1f309b5266e3c992d0930f006c6ca48f18b9e4a920c7c1f5031d235e3cb926c91870ddc938479b804a499a085c1fb021504160fd8104820f07ec08341b583ee06d20f4c1f503d107960fa81e48ddf1e6c37746ed8f361bb2375c79b0dd522263c991d88ef31e5c3bc47538f321d4a3c4c7950f111d463cc87508e9f1e643a7474d8f321d323a5c7990e95078e0fa81e283cf07d40f347878f2a1e1a3c2c7950f091dde3cb87768eeb1e5c3ba47738f2e1dca084c1fb021121661e6928a90af103c339929310ad20ce0d6819c9013202440a47cda49608123d4c40f10b2215a38cc1d101b5140e0e892be89fb01c44cd42af8a0619e427e42a98552105415746a391fe20ca346c4c505311a268ee880a8cf712bc0c980e08887005c951442ba3ba20da213c8a30f9910862c28458835300641314047808e06a46de4047808e48246c344198e7a1c82106c5fd095d06a602387970f2a17ec3ac40a588b21c8443580499176235a023c04703521a7458f80a50aee02e420c842b055a1a644618db51a320124033831b044a207400388a300121ea2052c1a90d3a10ac34a88c3084e029402381a90d3a2c7c05c841908560ab434a820d08ba1a8a106c04701721a7420c842b055a1a544f98d9c835306a434d88890f2e1e54106875b1b79083602381a90cf602e4344869b0b4a10ac20c82ab1afe1084221822b0419110e461867b0d1a011c05c85011afe12ac34b8d9d0e32110c0034889930e36d2221c68d0d12110c24c452f818603144a341a9808e14bc58f80b9083210ac156869311e206a4351cd9d0f321a8a210c7970f2a108420c83a1073e18043ac41a9918606a2297c52f1b691a8e4ce8a93165e1a8c59346f596da1a8c5a4452f8d1219ec2d28047017210ac20c82a5163e261c024831b0cf61a3402380b90a02230c3cc8797174e2e9468c8d8f044a20746bf88a3095e22242ed852f0a861bd43858db0963f0a7468c47198f321c6458f49879ad215f46c747198f321c646128986963f1c6460486a5168d2c6e179870c901323ac4048204951b476c42e499d8f361e645464229844a072600192411039011e6de80470f2a1e5c3ad839d1921011e2158419008e1a6c15386990f2a1e5c6de875b0eb2230c3cc868d0d1219ec210839f0c0217fc27c8cb5133607242d38738808f36f44ce80470d3a48243ca87970eb60e743ac85db1186001c00482288e331e6c38c42299b6a35a46c78cf10afa01a495d404b868a0532023c99d0d3a1a5c3ca87971b7a1d643ad88c30d1a1a2433d842108320e7c30081930bfe13e42d28cb511e2011c07081c90452012a575c57f10cd26763ca87971b7a1d642ed875b133a0e0c21384191a3236d46489209073a363c1a88d2f065648342bb858114b6333a4cec7950f2e36f43ac8c910c0232a238ccb65184a301a025c7991ad236746da8d8f133a15f4025871916ce3094604420d9186001c176842b084e08bc1068019251927ce3cd879913e52a4e35286a7172d2a365d58b2d0d522e5252dc1d10299012e3cc8795009630ac3528b6a93e72e9459586a5174527c62c2886788b210b6001886711da1e82023c8c3085a1a342158147000e036c00f8047021526763cd8799133a2f7c5e286a5178d26763cd87991676) (ReplayFast.packedGroup 6 0x17140aa8be501e916ae2d786770b554e8e2e485a4a74302fc1ef81cea73f0dc4164822704d54e761b6873ea7374e74178925fa4be0fa40f3859727354e761f7935b03ce4e6e327854091c313144705399851a0a241d4521f8a66487c21e479787961e5a9cbcd01116d1ede03984f309551c4e3db8712a72b15fc29953938a3a4e463258500a71f0084265828f01614ab600d92ad06f2085a956c0530ffa4ab29c6c7730ef219d431187890ec14e2e1fb865b03cd08461888210a71311a421d53878c9a1d5c3c253858052113425691d90b9e192c30f8519085d4d863249360a7072b443b6538184320ddc10a537f86224dea9bec53525ea2f129bdc01b04b2085a9bcc47708754dde2e385aca6eb0394021537380e612ac36984bd0ddd4dc629286eea6df0f2c998536d8036092c9b547c18f82010a879d0f308d6439a9b5c215078e085a3e0c7c110c51a36261868ca6d311ac21d53678e7a4ccc358536588d210f29b1c5fb0a814d862e487fea6bf130423f842ea6bb0dc49ac535b87de050c32a81e8a6b30b3c1e083a8a6ab07ec0fc9354a6af31f496e8c72a6ab006c9aa52dd83ea07e496e53558496014a930c02503ee07e4930534ba69610fa9a9c9730ae94d464458532a69f007c056534d80ce000a9a5d21f0a694d26231805aa68f15fc916534583ea07dc20f8429082e0a4c14a80691a46335c26584ad0c024d0e1d08196a68308dc1108c939926205299fc02702454cf60fb81f902454cee0fd81f90032014a99cc02907961b243cb844ca66f1b4c36a83cb0c5a1dd299ac51b059a1bba999c86d116d4cc636c86d3265f1484377532d80161e82995c0190ac61434225853d0a7e124432487fea65319540f153278b8e4c96328842ea64700248ee87bf23b6115c02282230aee053c18d8148a64317ec2564683802a1a0a938c32924e14c7e03984aca63b1cb465d45cb8b961d4298dc5c70a7216a298cc59d0a7922761bf889ca62f16e40a9435b87a60d6c94b53158c3a4c4e6a5876aa623130c255530f879e1b3c3bb530d847e1ac494c8222a61717242eb8148a6131ad4378418f8caa063a983c5fb0a7d346626988e099531884313853e808f011c68c4b91808e32a21cac04707291ffe02387fe8f73011c3dc4691808e2e42217c0470d210ea6023842e874f0e9c20883a8a60b01d41cf530383720cb4566530189be12ba97fc4b109be12aa97ed2e116314bee0b68a58a5f3017c92152f78e0214d497ad21b119d2f2e00a8bcb08794bce26f8454a5e308c410b48fd8c8e0f8c47e52ef87c61dea465c54b11954bb6501812f1359268e4fb813113454bae5358afd02d62faa558c5ff03312aae4fa8ab102e62aaa974c29b25cf08fc11052e586520b8a971c35916cd1c6603887188b47168c1a852e197e605ac54552df8b361502065c7c901954b761a28144a5b7094c15352d9802a10ea948d29110a94b5e2a5843c91ff01b447f52d58962176c25452d380ce032a968c01f035a04a2400c1cf1002495407352cf80e60382966c0750bfa12b2964c4dd035a0662962c06f098a12aa95fc5650a794af608b8146a55f1c5492c52ad8036092c02c529d80364a72955c20b05292626195898881f3005c07c52a9802a10fa952c23904414a761258214a53348fc45c5293907a47d2947c31b05e60bb2945c23119d94a265d78458a4fb09c44088204a4f301949214ad19a96214a4e7c9cf02622b425bec05f16f92d2602f8b488fef1fdc93ac8bd24e74a0c3bd52718392088a936c00b24851f4e3e992679896055a438c871081d495e03784cb095549360098c8ca49711a421d924998721152920c3bd0c3a23e43b5437586ea1d42904c1f3114a21543da8c4b01ea101c0ab5207800a041c08282d500b148060da83c9024d47ce31583c3036947c630f8608a3b300a42244e11879a0a5a6e0c5ff0a7d36fe21684549b7b009410a4db581c2036c6d8c2cb021536a62be84589b4f10ac1714d9f903a08826cecd4b252d36562c085329b1f030c07a4d878656088a6c1c29d1ecd35fe19882229ad715dc6b4c5430a7935362bb85430a75350e2ff85409a7f0a045e64d37877e0e7a697c32d05cd346e0f280e09a330f1c163842e99133224643842e99cf339c672842e9a2b13a443d86e09a131cf43584cf38a961c02678c32b05c50c161828b9699db0bcc10b4ce3865631d6111823118e9337e10b870f04621cec11187210093012440d4c7598ea085a66dc1450b9a1692669cf5b08d6378a668c46b1c0d31562c08c54999f15f422b484d909a1dea04bc1a1012d332e2918850998f003c7084c33892630ca05bc8390f4d02ce05b8005016533163af875b07e21fa2660c7610eb20f143bc4cbf87961de265dc3750e9d0d66617881086ab0d642098354996f0e348fd4cb5847e088a658c55f0a7d32a62f485f30d2132663af877908221e22649d1f716cd32462b0853c991b488c21d4c7585e60b8a635c00f2449318e00787a498bf118c2234c59803a015a62ac3310275310e00e8483089530ee1b6885696cf08dc5b34c33803a112a617c00d248530ae14e8c2986620892612c7db0275308e402840e91d723ac46c4c1b853a089260cc027089130462e5874e981f176c29b4c0982b2006402c4bf9802a00347104bf785f20b8a5fac4630a86112a5efc7210d52)) (q (ReplayFast.packedGroup 6 0x1a140fc93cd15161de418688e58e0a1c0c0924871806e0b04438430d8d0a107c0fb93cd15161de437981f5140a0f540fd893313721a3c2148a8906da17149e986f1150e0b1428a93d7075a0eac1c38a2314724f6450d80370d4a1d0c69388e5061a1ed414c807901ed4f6620f842925554f5e0fb81fb12661454162836d0f2207ac3d488c90dbd4f563b08776a7a71a1420f87770ec24f4633e8417279f1a4c3c453cd9b5e1d8c3af53cb837a054a9e4c70714f14f1e0fd81f512820b145724a5783ea07dc573816d14ad4bee0fa81f725f526960fa81f703f226940b689b2a78b2a240b58b16a78705ac30e8b18937307d40fb81f9137205ac4d752918f220db42e292910e814f0634784290d821bc2611c12f06be308c0e752fba5f62ba2156c3f5055a4efe34d8788a7770a1410253b983e207b42bf813682ff1fbc0bf53b783de07cc03180928fdb07bc0f981ed04ea09c40be87ed018d4ed631281b48287050c32a81e4a6d30dec3838752a6bb0b44085456d80ca000a2b3c5670ada10ba9a7c4c309594d160348002a6730f3c1638292a64f12b428b84aea56f1dbc3af4d778a361bba654c6d526721b62639c00f26d1311e00292b6934f196c3c249758a962f12095c6770cf204ac230496d87ca08649ae82168f83145c6548541264e14fa14ad3110c9612b203ec6850cfa269c295807d0c0a180c3e08295004601740fb81fb015e134c6bb429583f607dc02e934f00ba07dc0fa896d0152065c02e8295051e0e0c1ce934512ea33f214ac1fb03ee107c34786850852135c05993b705291e8e1c1921c80fb01f49dc407f8f46220a03ec0270bb6269c03f84a1276a018c26f81fb03ea07dc0fc805d245a15dc2bf807d015e051c639407d889e1a2c0fa868f03f2051c6398cc3002e126c623846b00f94ee602e8006a76f07ec0fb8021015d4ed69da807f09421edc4b68b3ca76b01fc250805d276207ec0fb87f48b4710940fa841703f205142d18146a763018c6415357861a085a03fc1fb00ba07d406d807e995f015400d826498f7006402a407f80ce2cf492b8cae80fb01f403f4bd983ea07e45ec8b0d025e27b2638c577028d2cf603193b894bb15fc194920c92f307ec0fa80da80fb07ec0fb807d12f201ec52e4ab98d1607ec34781f900a6016c00e8498947b07ec0fa89fb89e6036a4e4c46300a9269e6bd81fb03ea07dc02e8067134e01a40318a3d13f600844e480ae947b109420f8429082e32242fe8c7693f71a2c0fd81f7083e1a3c21485e513f60a5426580af0f6e005c24d807f147a33742fe8d3a947b28f42fe8d5908d6317251ecce108d631224fdc1fb03ea07dc05989c98942036a4d3cd7b195617f40348c9692eb07ec0fb81f900ba02b4140896b05e604824b5c00112d525b60fd81f700ba1fd24b5cb3d05c91fd600f80ae832b07d40fc81948f83018c64242e1834e072c2a787f480ff007c03f41cd82a6312c61841a98c8e0f8c0e640bd877a1db205dc68b0cfa1a6c34e85ac80ff07ec0fa807f128606a49db8ac7134e272454d82271572001406c8c71017a009c6408009084a107c2148417004a31ec0fb81f900061e7443193b080ff27ec4d38027190200240fa81f90032310403f81a9276e4eec10d82e113921f046399357028e31fc2bb80bb12bb02dc17347c1882e10a4212841f004a31ec00c8c41001207dc0fc8131017630bc001881110c628f2170c01918824edc0d48025001207ec4b689750f8225ac17082e918fd0b8620b8429084a107c63d82e1106e1efc02182410d2e322a3e0c0191882009c6408025001207dc0fc82f3024a150c4ae87c10879257620b8429084a107c63d81fb03fe0a4c4ae49fb934e009c640800903f607dc0fc886510d647ac41c93b50462272402d892b18824edc9dd89fb12ea10f42a1812505e60ba41708c7ea76b47740138c810012109420f8429082e00949da8c7a939307ec0fc8231006e016c62049a783f607d40fc8913136a06a49db89a7139608b44e453bd89be036a9ddc00503ea07dc1c1816b032e31da9dbc1a90d1619f40fd81f503f20c6c0a28c73276e08c402d8c410d361a7464a85ad190616149d3803713b54ede01293bb0032310205dc0bb276e31c29ddc0271902105c2148425083e31ec0fc81f5063605146398009276a47743df804502664ef41038811277630ba9dec009276a47740fc81f705e604942a1843d10c6000c9ddd3b72773019c63853b7800a07ec0fa80db09be114c64184f319094ed60fb81f91016217451e53b38a8604920d4c0271902002421281fb03ea107c214841703f231f40d4805b1882009463d8237129e2a6c4df89a72766087c18d812f028a31ca9d9c1f703f2207440a8d01276347dc51ec43d040e28a62a182f30249269e00281fb03ea269a4fdc1fb03f22cd44e5803712d9269e14d80bf01b231c20d4c425085200940d4407f805610940fd81f7085207e449589a7006e284c03f89fb044e009413149fb83f207dc4d381f513f6051451e812f18e501fe0fb81f513f607ec495800501b228a405f8c7080fb07ec0fb807d00fe24aa9d7c47708d2315a36bc4cb00de1b5c3aa84aca75b11dc39e843d272e1ac29d5c021051e08629d4c2a3073d214602980590a4e21429d3c947025e246a9d2c36f042d2f9602c80530b92149c21745af86da) (q (ReplayFast.packedGroup 6 0x1e2439887330296280c4fb81331999070e3b08dae814307ec0fa868f0852070c4a080a10a2a144c572930915b102860fa81c302de26940fb89f90142295c2e283b70c2207ac18c804f0c7222b420f868527aa490497d431982de26940508a570b8a0db41db81f503ee070c4fc86110cfa07ac20f8685082e1b1445688e711f21e2438a83190e7d1bb63f581568d8b05bc0fa81c309b718d457082ad8cfa105c398878881430edc0fa81c302de07dc37680a1055a18d431c8ae106d6013a1dbc1f5038607dc34784290f261e34572804f27a21bc2050c1f5038607dc4fc816f134a1a2c21285bf0b72170c56f8ae115b20dac02784db278e028436287510ea64da4397870315822b1497d83b706ca0f743eb46c589b64f1c0fa8ae50dda07ec4a086a10d8a2a6401b80f70b06231c37040a183ea07ec4a081f713f21a3c34280790112028456d44db8d1e10a426d46ed83ea07ec4a0868f085214542898ae515b2136e35f86f0855b05bc0fa81f7038627e430881eb115a214c33988f924aa4a143f5816f03ea07dc0e189f902e218444d2841f0d0a0ab418cc6f30ef21f6497d42ad83ea07ec4a081f713f2107c34280bd15d21de4381870515be2b041b283b527664f5a0e1c1fb03ee05bc0b6892927ba295428a82c503ea0ab4027878d038618ec4d2868b084a07ac20f86850ef6241448388230dc21a843b0877725f6183c45685c514ae1d4c37989011a96241c0f581f70c1e1db445683b70b7e28dc3838a4e855b07dc0b7816d0d1e10a415686ed14a90ab60b7816d03ee0ab451381fb125218ec4d2867d083e1a1420b878906321c5452b85c509b6183c52c87790de64e74398873311ba294451d854f026a4e82156c1c302de18ec0b689a50cfa07dc20f86850852105c3c487150632295c2e284db0c1e29643bc86f3273a1cc4156873311ba294405c8a3b0a9e04d40e744db82de26942e2836d03f607dc0b689290a2a0b143c981c30c7607ac20f868508524a4442b88ad0d4a239c508873f0de61de497d8a25076e4aac51b431983ee05b44d281f503f21ca41b58a3b029604bc66441c383ee05bc0b681f507c60f6c02793d3147505be0b7868f0852070c18c430d8c8e4bba0e1c1f902de27541868bf10b8a0db458b81f714a607ec4bb81f515c607ac20f8429058a14540e181a5076a0ee40d18bb516f61b7401b92ab1685070e0fc89d503f625dc0fa8ae303ee0f8c0df81bb07be0f6c02785af171a2ef49e8802b006e4e7c5a141a5838614541628857081e06942c187d509b606e40a941c3858a070a0e6c2c50b8a0db41de87690387070c0de81cc8ed30ef430e8515058a17141b6885703761da2186cb1702de07e44ea81f714a607ec4bb81f515c61a2c21281eb083e1a14693830d06d20d7c1b28b43177a2ed49e0872917de013c28a864727061de43a7889d25c21c545f4861d0b8623f29c1c1f913aa07dc52981f515c607ac37987070e0a2fb497086170b7e4e0a58bc16f0d1e10a43c983198dda2fba186c16f2796349c18681f913aa07dc52981fb12ee07d457181eb083e1a1420792970faa352c58b8b43006e21d45f683190ef24b849e6c61d0fb12c5e0b793cb1a4e0c340fd897727822c5c28a8beea79707d457181f707c60f6c02787291779349e0fb816f14a607d4571841f0d0a0ed41de8bb527b64b8258bc1f913aa07dc52981fb12ee07d4571868b03d6103c94b87d51a962a245f4889d06322fb430b85bf2796215a544c7d50b864eca18cc6f30e064b8430e876c861b07ec4bb82c1058a2d0c9e08bee82df07ec0fa81eb03ee26e4186816b075e25240b786610cda199c2df85b90b8617145828b0b15e62c5c18c836b009e1c9c43887a905820b1455193cd162921c634581f506d20d945518ac30e0e2272393c68b084a07d448488fb24b21c543a786f30e062a221b5c67d082e1c9c3c4431983ea07dc1e983d7159e0a66394804e82df07d4186816b03f625241d789b903d607dc0b78aa3006e0b041b48d27009e4f7458a87930a2a21c41e98acf0e522c5c35286dd06d20b0401b81f503ee107c2148079010e2aac0ab82990fce07f418c836a90e30da443853dd8d1e10a43764d2793720da40fd81f502d625241d781eb0f1a0f5c438416f83ea0c340b581fb129226e40f581f7083e1a14693816f07f60d7c1b68365159e2c5c56193c1162a1454394804f19761c543978b0b0c7e496448388ad27864f6e3828778997707d40b581fb12920ebc34584250fca1d4465d93c316321a84379876d11ee208c4cd47298cfa105c394878882df0e2c0b753d98852105c15353d38cfa105c618c7330f1105be186816b03f607d44a4868f085205bc16286ed16292a263b68b1882df0c340b581f515122b0c4dc81fb129207ac69383af1862312c20793b3027a1ea444b88fb02de107c34293d30ef21bcc3848b050c2e4f5a544c1eb061a05ac69383af1862312c4dc8a8902ad4f5e0ab81ab0aa600b464653d3861a05ac0fa93c30fb22c629e6c68f08521b0c37853b38072055a693c1f50f261e4458a93c1162d2a260fa830d02d607ec4a489b90d1e10a401c8af315121e4c9848b1495130c340fa816b137207ec4a4803915e600ac17983af0d1607ac0fb868f081e04f40d592eb15122c142208a8b8d7a127a544c1f703f24eca186c1f7083e) (ReplayFast.packedGroup 6 0x7e44d781fb126607ac6118a430e522ef41b687ad081e1ed440280f5039e00ac01c813114ca29fc22d88f0834b07dc09e8c3b0346185453c81f511761864975865f14a60ec43c7816b140a0f540fc89af03f624cc0f580c11846290c3948bbd06da1eb43da887d01ea00ac01c8a6511e2113c27241a3987607dc09e8a5307621e3c0b581f5140a0f540fc89af11761a2c21281eb0ed623bc47c88fb25061ea41af836d06ca290c5de8a390e52013c3239259115a1c542df93c90e9d05ae0fb813d14a607d450283d503f226bc0fd8933117602840f584290cde19a428785150a164bac5438a710d9a1b2461d8a250ed623ec3d4836906da286c5de86c11aed04f645d81a3027a05ac1c581a482d707ec0fa88bb034605ac4a480a103ee1e4c3c78a8716321b243658afd0166022461b413d83f607d445d81a302d625241628a87014207dc15e8aab0d9a2bf436593c318760ebc3ec88f9027a06aa0d2c1f51176068c0b583af137207ac0fb81a50cc2199c2dc85bf0b8a170c5858b05177a2bcc1b58871009e1ea439341a583ea22ec0d1816b137207dc0d2835f06da0d945678bbd15861ca402781cd18764f0c3ae87d911f223bc94183670c7e2c2c397898119762a1a1b3c1fb03ea22ec0d1816b129207ac456851524b22a1c38a8980839b107c3428705037f1d843ba41a583f607d445d81a302d625241d789b901421a2c0f581f70d1e1eb43d49297081e208c47d92550faa2a2457981a5037e215c9e1861b0c2e4bac0ab8b050d9200ac2208a87093e1a8469341bf9176068c1d7865f0dbe2a1c0df81fb03ea22ec0d1816b129202840fb86cb0f622aaa0dfc76b187506960fd81f51176068c0b58949075e02840fb850f0a2a4bac54386c9262a30ea0d1c1f913aa10045de85c50f220d9c0d181fb12ee07d457188bb03d607345f782c50a2a06940df81bb07be0f6c2d78b8d147600ac01b803916862fa435e939e839b07d457188bb0cfa07dc3478429082e07341f1804f279e1bba0e6c1f913aa10045de85c506ce07340d181fb12ee02840f5868f085219b435086ee8cdb1e44451874317e623a436587a9057a2dea200c367039a068c0fd897703f2275445d868b084a07ac9e58401187a1d4c3508d2717de1e6435f8b4300b600dc634440191764f2c1b381cd034607ec4bb81f913aa07d457180a103d607dc95b8b15009e1e342008bef058a06943d486670b7e23ec5f6876d0e062fca200c0a1256e33221b3c1cd034607ec4bb81f913aa07d457188bb014207ac0fb840906be0db41b28a3b177a2ed4394804f0c8e1004382870718762fb430e85bf0eda0d9c47c8087011222b45bd92eb0a2a1b345f7440183f227541b68bbd06be28ec345931c839b07e44ea868b0de607341af836d14764c745de41cd83f625dc0e68b7b057a068c0fc89d5117607ac200866d0cce17143d88bbd027a4f2c207440183f625dc0e68b7b010e0af40fc89d511761a2c0fa81f70d1e216c5f484010cd2186c30b86dd25d62fb4015803708822a2c5a1440183f625dc0fc89d5039a2dec42d8be9010e0af437981a303ea2b8c45d868b03d61ec413787f9027a00dc6258b4302a622740dd8bbd0f22103a0e6c6f3034607ec4bb81f913aa07d457188bb01421a2c212924118761e3c30e81cd080e0b041628b4317de1e643668bbd17d61714287808901ce22cc3fc81bd1896054a0e6d241187618740fd8977014207345f786cd17d6143c044840103f625dc0509241187607345f786cd17d6068c3fd81aa839b18743c781a303f625dc0fc89d503ea2b8c45d868b084a07ac0fb81cd0a2a2ef43a993cb0d42266c46388c91046160c3d48ceb06be2d0c51d889d0e522fa402785c30c8e2292920c1a303f625dc05086cb0d9e2fbc5f580890c3649043fd80e6a48307ec4bb8515080321e425b41a39176028420084030772068c1da83bd16f62ed45f986cb17de49040fd89770a2a07e44ea868b01ee1b742c185bf0b8a231c5f68bbd0dc21a849b4524196f62ed40fd897703f227542128429005600dc01c8b4317d2082c35e826c9b5f1db42878ad09a4f0b1428a925297bb07dc0fd893314a622ec05082bd058a288c3658a86962b19f420b8786916b145445a899a91cb143c0448bdd10a51e1645d8d2701424adc37981f503ee07e43c2804f11ca07d40fb89f907c618ec97d860f162a1d92693c0a1256e1bcc45d81f503ee05cc0bc8785009e18e41eb8aa314160ec43b38b15a4e623ba551c1f903ee2392543c1f503ee2a1c0b58b14930322ec34584250ea226e40fd81f90d821afc02d8aa318de00dc01e8980954707d40fb8a1b02d62a8a664cbf1199133ae01b836901ee068c3d44cc98d1610943a881fb12ee07e44ea86c10d7e2d0c02d803718dd2fc634784290e8a1bba3c2c67d082e1c943c24bbd91762ef45f84c3b917607d40fb92fc977b07d40fb93c4947722ec0fa81f7177a2b140b68a3a962f07d40fc814695d301bc2564ae18afa2ee2560c49900a929663b08a518cfa105c9df48bb83ea07dc0cd8cee8faf16642a047698852105c1554733858a1b7a378c2c50a2a22ea362c5c5187502ee1788541068a02ea1dbc06f099612b2050c1f503ee066c0508cea8633097410a41c38afa26220b7d26710a902860fa81f702de02840bc817303f2267c33e84170386))))) (q (q (q (ReplayFast.packedGroup 6 0x18ec0fd89290de604f44d2836d0b8a1e440f581ab037a29540d18403057a288436686cb149a36bc97d41a383ee07ac4d281fb125207d44fc863b037a29541f181bf034506f61628515034506ae45d80a102d64adc05d85dd0f16364a0b5c1fb03ee02ec45d81ab02da24a44d281bd0c1a182c527816b006e089c508416b917602ec0d5816d03ee07ec494816b14aa1454162813d134a0db42e281c5037205543f388230dbd089e0fb8a4d03f624a401c82270d7a292a0e2c1fb03ee24a428a82c50389089e0fd81f712521a2c347802b007249bc52541bd83f607dc05d88bb035605b4494816b14aa18ec09e89a50b8a1e440de41bb83ee02ec45d816d03f624a40bb813d134a0db42128429005600b4135939f2486086c51d883b025e0b94199416b83ee02ec45d81ab02da18ec09e89a50b8a1e4405081eb06ce06ec508816b0ce622944568bb30fd621e447c83d514420dac1138a4c87ab0d9c0fd81f7125226941b685c5084a10a436592fb01aa28dc1058157005600e413686c314950dae0fd81f712521a2c34782bd011603dc25c802b007210c452586c3093d089e1b381f70d9a1b24512876b25f505ae05d88bb035605b40fb81bb142207ec494851314961b0c0b541bb814222ec05d813d134a0db42e2879102da07dc0fd892903d6269431d8367044e143c52686c925f61b345128037058206fc3b581bb11ea312c0aa436783ee183c30692fb0d922932113c0370582068e0d18673176603d20dfc1fb03ee24a40f586690a1e293436686c9144a4bec3d488fb0ed506ae09e88bb017626941b685c5014207ec0fa81f7128227e430881ab153200dc11381bf0a1e145456d8ae505331b3455583b9010e09ba113c1f503562a6409e80bb117626940fa81fb128200dc1b685c50cfa105c37688c9044e2b949e7816a844f1a944cd41ab8d1e10a40d593c70d6e1bba0d5c0bb03ea07dc4fc861103f6250409e88bb134a0db42e28791014207ac0d5804f0c72070456c81cd037e143c28a850b15b62b9456e86cd0d924cd455592fb156e0ee43b583e11b3906fe45d80bb03ea07dc027863913f2184409e89a50b8a1e440f5841f0d0a22b447c87d9037e4bea0e6c1f503f625040f586a10d8607320e0c0390a2605ba0d5c0bb03ea07dc4fc861103f6250409e88bb134a17143c881eb0356070435086b7039b22d457241c183ea07ec4a0868f085206f43778ae4837b07ac37841ab83ea136c05d416b8d1e10a4377413d817622ec345842503f607d40f581f703f204f40b6861102e625044d98ae7035606f444e87530f322b64350816b15ca170c3c9899b118e2a24456835f0c720a6451d41bd817622ec09e816d03ea05cc5738611014207dc37992b7162a2a8c02792fb0c720ef43b688ef250606f41fe877a837b1bcc09e88bb017605cc0b681f515ce2a8c97d83bd0c2202843b688f7104623bc94181f7256e2c540278639035607ec4a0868b084a06f41fd92590e2a1d4435086c102d61b8457241bd8de604f445d80bb02e605b40fa8ae715464bec1de861101421db447d81f7256e2c54027878d035607ac3d481bd07ba28ea0dec78d03ea07ac21484170f520f8455b8227054d06ae05d88bb027a05b40fa817303f226cc0fd894101422a6401b81ab256e4cec63741ab917602ec09e817303ea05b4573868b084a06ac3a7416b8a2a144c57286bf15b104f605d88bb02d61e1409e84250d1606ae3498752834b1f4c07a416b83ea07dc52b8179141104f605d868b084a1e143a740bb91761a2c21281fb03ee04f4529893301760b041628a1b150e05ac5de87990d822fc43a8416b827a02ec45d81f714a607ec49982c5150e05ac1608a1b056e28cc20381f5140a07e44d78425082e17140d28155025a04bc0988a4314fe089c39b8356834b04f405d8bdd187607dc0fd8933057a288c05088bb14a60b1454386cd14d6186420193130fc5068e0dc81c10df605520b5c1f703f624cc1608a1b03f226bc34784290072299436186ee817707d40fb813d035607e40fb813d135e07ec49980bb006e286c01c8a6500561a2c212868f08521af496540bb834605ac0fb813d14a607d450283d503f624cc050868b084a07ac07a8583037a02ec5de874f034a1f9495b8a39187e0eac20740bb83ee07ec09e893302d607d450281f9135e1a2c33e8425082e16bc096812f0262290c53f835306ae02ec2d441bd83ee07ec09e893302d603d43e792830b06294c0fa8a0507aa07e44d788bb0e2a07345de85af025e04c40de8a4314fe496439a804e839b068c0fb813d14a607d450283d503d606941b3840f075628e439281cc86cf07dc45d81f50f1a1c9402741a583f207dc09e89af06be0d945218a390e5207320d1c16b03ee04f452988bb03ea28140ba83d503f624cc61d81a30cbe186430a92eb14f20694027875d06ce100407a87cf06d64a0c957440183f207dc4d781fb126600e40168a65191a0ebe2208d5486d707dc09e8a5318760ec43c781f5140a0f540fc89af0d1610940f587d10b06352c207876706da1bcc3a78bbc86cf07d40fb813d035728140fd89330852105c05c80bf055628ca0d2c1f703ea04f450281fb126619f420b81a5017e28cc9ec8a590f0d069609e81f7034a29c461d81a30c2a29e40fa88bb0c324bac32f8a5307621e3c0b58a0507aa) (ReplayFast.packedGroup 6 0x82413a91f493f31804257494988d625224f9c067248527562c2930282e711a4437886308aa4bfc0b949b98aae14ea4d7c06511d206e44d749b3a0560e34876473389be1cca4d2c2391349096661288368423096410849afa4ba03224d2c329044519ce339813702761fac4d249a7826e04ec4d2c35f02ad267e001898190de222c39749778afe48ac4524949a49231ca0bac883241a1f6c0ba813a92830cb492248b388d6152c459493388d6115227cc6750d0213e2494c469249205ca47fc46b1cb923f6235872891f3235c3af48e98afe1162399c57f0e6501fe2bf807f2729239e26f872891cb488c0dd48df87e6079245dc4af0956176c258934a916f221c9ca48b5a71a3312459c43d187222962bf845691470ea494f868b0b4d135626a842e913b192c8f8487180de12fc21784eb095521861a3814890b713c425f485786f217340b340ad83ee07ec056484d8342060240bc4ab0c96181a3fdc231040d1fe634484548feb482c29941b388d62f2a05ac1b301691fb62358c8c8fcb48a422944c987ca0ea225fc4bf09911f8e278859302551f663aa83c50ee91f4e1c682e48fa312bc99393248f9f218c21e47b58c9e078a3d8c069071a1eb605b82e48f5307e40fb812085230a4414583a88d531aa437f479996fe1c023c3c34505d91e1630f86270959058e0b180588edb17443a5476b8662088c024c04908311d9e2f885ac8e872d9c13882208e6b16342ac853c8e67176c916472f88b2137c60784ae8e53492421e4727802e001a0e0c46903811c162fd93210df71f0425746f1a3ee20d48fa46ed902e14ca36fc7db02711b2e17c92e48d9301a41c680b723e91b1625892a88993132421746c18c0e013a35fd2f50dfd19be9b084ae8cdb01bc2fd9321076e132466046698242498c09446678bb6186231cc57f268a4d4230cc4b10959183e25885c588c632322dcc54b0a66220c44091dd23d610fc97f84588b5f07c43624553801e4eb2287c06f0fe906ae2df81aa89cb1e4c45a44db83e6349a25cc1f30de1101e03487ec880707b447e440184964ab21adc3ab06b50ff623e935e87f74e1425543e38b86216a1f0c1f110c103ce16280f287af00449dd43d586e24e9214ac4c305290ec60058b7c875f017c99643ad86ca4c5a089c78f022509a628a8732817b187405e426784d2108c133438b80e627ea1b5c01f11fd0d9e037938e857b192498d414387de050a156c5d126d10a660398a3c844f0fdc4d341eb8baa22720e6c3eb270d0716316930e8383152c0dfcccf037b15f45d741bb801e11dc21e418f8986061a0b9c46925b103ce28a80f30b6e1cca0b8c415052505be0ac8d03031e05120b5c58508ad04f6311877481e30b1c15240d585ae1adc6bb40bb80420a3c10a40a18976112428c84aa809f07d40fb88bb02d6013c05d80d502f205cc0508635055a280a050c8bb01aa0e2c0fa81f7117604f405d80d502e607e40bc899f0b8a07ec4908791014205bc464817115560eb415e80f10cd2183c3068a0b13fa1b2436f8a0681e323ec0fa81eb03ee19cc3b580f1141505c60fb81fb03ea24840f581710ce6143c28a89fd0d9a281a0b8c1f503ee06ea0b7c13d117602ec06a817303ea07e40fb8179133e0db40fd89210f2202840f58171155605bc0ddc60f0c1a282c36789fc82df22ec0fb81f5017603540bc81eb027a1e440b981fb124207e44cf836d02e22aac2e280a102de282c36586f1140d05c61d682bd0f5105be09e88bb017603540b981f503f207dc0bc899f06da17140fd89210f2202840f583b10ed61ea447c82c5057a22b45038aab0a1e1b344fe416b827a22ec05d80d502e607d40fc81f702f2267c1b685c503f624843c880a103d618e41eb816b1416183c1d8876b11f223ec45687a90a1e145415e89fd140e1b34555416b81aa0f5c05d8639027a22ec0b981f503f207dc0bc899f06da07ec4908791014207ac0b5860d13fa1b243678a0715560b141d6884c82d7028445d80bb01aa05cc0bc80f107ae18e409e81f503f207dc4cf85c50f2207ac4f940f183ee07ec0fa89210a1e14544fe86c9140d035609e8791017622ec05081fb03ea07ac0fb89a50b8a0db40b592b701aa05b43088941162a013c31c81c1017607d40fb88bb014205ac95b80d502da2c54027863903f62504308813d134a17143c881eb11ca02ec45d80d502da07d40fb80a102d64adc58a804f0c7207ec4a081710c221bcc09e89a506da17143c88adb01e20a640fa81fb128207ac572851502dd06ae0ab855303474a143f140f183ea2b6c56c81fb128217143c8868b0d1e00ac01b802d1532490c64681cd01e2127c46f8441250a154c56f40d5814205ac95b88bb017626940fd81f503ee24a44fc8177034600e40168a4b01aa18343058a4d191a0ebc52740d5817622ec0fa81f713f207ec49489a5034600b40bb9243007200dc050816b256e2c5402783e30c761bcc09e836d0b8a1e440f580d501e2239c47488ad0f52143c28a8a4d14aa1b343648a2481e322dc1b685c50f2207ac3a186f10d5d03560fb81fb125222ec05d89a5034600e45258037142207d44fc80a102d64adc58a804f07c618ec09e85c50f2207ac16282bd056e03c452a8a21144e213c45686c30d96210c47c92fb01aa06ea0d1c1f503ee22ec050816b256e2c5402780bb13f2)) (q (ReplayFast.packedGroup 6 0xb92397c07f04b205dc1c6806f00e63b3c7ab8013070e18e21b1c25900d20d8c2348a3d12ee10b4435886f0bb6004c00a8839247e349c75f83b720b90d8e1c6806904b215fc03f817720b60054001863910de222c1c3872f1ead09661b1869d04b10d8e65d90c317da2f741b1800f05fa32ec4fd8f8f23c2395265dcbed06c630f6004847897db2fb41b18bef80263c125f6c36300263b441b18009000e01cc00989fb1d292f761b1801500263b1c0048479211d2a8e10c8bed042909661b1800f04b22a8c5ee8bef1c8e092c9204bef84b229c41b14bdd84b20d8c00a907e9547096485a8363002a096483f8a7105fa4592538c0131de109661b18013001229c43d58aa300de3a2c1c681b90d363bf42c0832d04b129c685b836300260054551807314e12a8e935836294e327ec7c08e8b1e8e0bf47aa4a6b859e0f3c14b41a1834229c2529c3c1073d292e3b78758904332d454681ba86c70d8c34e8cdf1042461241fc08b0085209e01d809490431a6c1b1c36317d201a45ee90d88dbf08e43e6438780ca1e9c41c87dd0a8606e453543638d3230f217ec32917dd091617987d282f7137c254407f8d2e1a8452981770d26091403f800f0d4205dc0bd825d1c4a242465d407f801e0054830890900fe119c51042458d261a845298177071201a431c838d2486150c2a5883b21ba0b9486f82f30e221dbc86a417782ee05d20bdc009042e0bcc1c682e5187e20ea0bcc137029e002400082f305be2a8c0904177801e00542bf8329187e207441d822504460b9c17182b5070e0d8c122882710421f5441f82fd144a23ec44184670dbd05d62bf832902f205d40bd8177149505e6194857f0f4e4aec0bc895c95e71f8441e82e5026e2b66179814f024d1cbe039872e94d729643cf8a6b05c9294e34b869314a6421c0048013002a003c34a8af3216e420c57e854315b1421e34a8c3ca10b47945b34c3d97d242da529c69514a6152c3498c3d002600540078cbb15e7421c727825d15e530f6529854b0d2632ec5f490ba94a71a54349918921720cb45299085187a004c77d8bef22fd294e1968581002a2f745298ae700c220747c28efb0446478411b8e4ca48b01bc074416782ce19fc0da524181764592333c88b10c6199a916c0131d8d48ae17987b0a45309743d94a0980ca06e41948a08a44f1dbc36c521f8656306a905c57d1b3947ee23481bea3e311a466790cf90d621bc41c8ce3a47e338a3fac57d0fe92ec62a58bb09b5f10541cf4d9d802a487a6aec31b045d349e194822504f20b9a36fc1570dbd1fee17987fa99d71aec38749098afe0cb41c48435187e25dc452883b10d634bc0bcc7dd02f204ea390c46900d210b21c4c57f065a2f740ba817b02ee096612c8d2e82eb15fc0ba853680ff01fc9ca888311a61f6c2bf8ae3065a0e2439187210272190c484877a99bf01a45ee4cc98e221c2c179873b05c636b43904cbb871a2b8a579cefd210e02ec8c04ad986524614841858115e51fd63fa85331106222c8ed883d15b233c263ac32918e92b6617982df15b11fd62be87f523f531ce2be853298df4c044334c3f90da486c45284352729288e0098a228e8b1d143854c3d97d242e261dc25d017530de3b786d094a7294c9214c25a44e14ca611c14f1391303e3b792b70eb64cc420a87e897e709f413d920496fb1c349bd8b7c97e30a747cd4befa75602ec5f6c2f3046247f2529c58114a52fae1fb878894a71f7c90d8a5297d301a41c6895c97bb160419687a725761f7441c813b02f234ba5dec32d0b0235725dac0b71a5d2b3e3b78acf256d2dfe1c68b7e975f121c2304b8d8ede1c425bfc32b14a924261b6890896fb17443a84afd8b0214cc1948afc96f7035436a48998c0a013a360c8990b0d0e8e20b8685083e0e8c3604b4386ea1c3a58cc7890eb12c56194832d219d2c2e11b8e6094a7294c62a4ae780ca06e457387a6960b1a748614a5980ca06e452c87a68ddb30a42c086ec9213055c3f5c7eb12112bf6441888b23b620f4111928b19e1269600989a495e70c5c66f4ae78fba04ea572c00f11c92b8e2c087f51a5d2b7e92c81cf0132242256ec06100ca3a5256dc7450e1d19be14c84f30cde1eda56cd2f104452b3e3ac8ac387d61e2255bc62d09b9172e1bd85ca84530ca41144aab86522e92551c1a102f92576194895c9533003c2aec4771919135626784d48a7710bc5c8855d0a752a2e27b84ef085d2a2630083b6941328241734a87853a4a9253cc601095929c60a7812494d70bcc0d0852d024a053c09b4871903a088a42dc85b0bea17b44384a6580ca323252cc7f1030523ae2c0832d11d6106252bd21b11b1216e257885b0959199e21f86670a6927ee1c689fa94ab0a749024a5382ee14da527c2d905ae015a0f2c3e903c92936427883109cd292e12c82e68d4704ec0bc82e6853f1a8c14f4a4384ea0b92139c27305c928f623488a4885b10b44524a3b802a004c7624a398f8e204251bc01100c60a148f14a338cb20792513c23907ad202611c8809254928962a59394944701840014a21914a48a49ca48fb8afe152c5d788a49193014c3fe805890531fac47d4243848620a44644a1b8a964d924d2c06124851b2e36591ff134928463e480c89413060c3f9883a940b11a422a92ff271127ee14e92b493e70be44f988111076) (q (ReplayFast.packedGroup 6 0x253669890c51a6900ce4e889cd0e2e274a017c1fb03f200bc4a6802d137900be0fd81f9006600bc4884d3d8e7a4c32698d0c51a7a11cc62949c9884a07ec21481f9046209ac4e486f6986304c44334b4d865234c2516c41f082e12224ffc1f503ee28b405f89fe94a3476c61549bf8cfa107c34284170742180c027463b8cfa107c34284170c7524660fa81f7083e105c5589342913320ac13f43bb87763292447c1fb03f2015435e80528deb0a74404468d828e14e4091425380a6094c24c463b873e2262107c41f08521a32078c4310cfa07d40fb841f0d1e1a14214841701520a5c14984d90d9e03c425084a3009e066400383a5073e083c1768c310eb103c620f842901520a4c07885af804a45fa078c429083e02a4149802501e10db601e891881e34374342868f086202a426c8429083e0a5c36686cf0d1619f42128417000e4b1c2528073009e0e943ac876927a2127c3a98a5101e2431434c878881e31094214826b01e20db21ded24d188103c620b80f10776326c656823f18890eee0fd81f5111d0db60fd81f503ee07e45a589bf1536284c5a78b4d129e2c9c3c982c506da18741de851507be16bc1dd863b0c8a1bd42508b44a1bb02a486e5197853a088286ec429083e0a4c86e801b22ff0c5c3d450dd8852107c1499261003607ec0fc87a91186014a244d261073d02a605484888873488c21c50d58d1607dc34281f90f52048c18b8574a18b4ebc630846b1ab542fe347867d0a0210c4345849b03f607d46b28c67196611ac447caed111e258c0628942911f07ec0fa888ea177176c1c1804ea1730e7c027484782ba15ac09145698ad215bc2174741908e1d02845c37f210f0b3c135505d85fe0bb27a3c0251e8d08ae11582eca0b711cc358933308ad3d5e178841507ce201c4d38159251930fe0148255187e016a7aac4692585052e2e9814a9e8f1ecc9ac82188ef3150429f85c70ca216b23b9c7730ef217a4314853e9d9f1e243f486530a813b3624c849d003a1132450c2d5021519c61f7814903c5178e2f188528ccb114423d440b88a213a21ffc67108160ffc33292750dc1178e45085e29c4b06140f34e1180322e126cec2d10525349e0c5800692bb14a44ae4cdfa5f221c265dc2cf1c2130fe168821497db0ba42a0853f023a066c0ce807126b52f7e39e847726190bee1b982fa816b01bc056842f097e02d2264c36f0991187e3b792b70eb6193430f860497bb234c8ed91dd0afa0cac5ef8cce870b32dc03480b686770cec18082ec847700640ac885080ff0a74033800b01ca490c3d2807f103a20b492d8c1b044209fc96980c7063a0c9411d838d070a1914207880503952e1609081270c5606d217dc5cd05f5040e081825f092a016a579c029042d2b6619f822e94f30cdc176833906f20512519c19707de0bc24fcc0d9146603724d7c5290ddd18c631881b4934f0d14117498782b2051a4aec2d9020d2426171883723ba05aa3a5c5d50e9523ee388870b0baa0dec3a848dd8daa1b441e788af8c521dd237dc6fb095922162398dbe9107187c2e38649085d1b7636e844a90cb2e1438748558a4a1b4239fc149028e0fbc1a8472fa64e4ac425746dd889a4d8429f46ab8a963672351c31b1a0519be262844882f3100c00484790806004c0bc866f00ea3ae2337d26b080518662a5866689cb0c5c10b44db89e60ada25cc05d1175100e1948bf300fd10060f984e487c31e4c25c43bb8f26136a1c4c78d08050e1e039866e86c7108c20043278f1e0eea108c02504210c7e28486e281d7007407542b980ea29e215bc07513f10a7e1c1819e84b31e848ed8c1a82ef0a740338228819b04e456c82e280ff257413c8228800309642bf817902ee01fc2348a3d144223ec4bb886510d221ac43785490a8a24242ef88a724b61f7441c8a23268a1a8c0008009001e0c7c0668007053e01ac34d8f94853f1a6c783407f82ee0adc0bc807f053e003c15c8e53049602ec8cb42b980263c020bbc2b702f209642bf82b9002605dc2348a3d11f625dc61f886b10761f7435183291d9a431418b93ab21810ae60bc825900fe05d439090be856f05e412c82b7147a21bc9a28015211d0ade0bc807f053e0054845429f82ee05e412c807f07121a6c8ce417784b205dc0bc807f217d05e612c857f053e05e42348a3d144223ec4bb886510d221ac43785490a8a24242ed85df23d6229c92d87dd1072288c30c86a300020024007831f0f560adc0668479057103369dc857f0372033409b89a709c20f8462586ab0f26215215ccdc3130e3a5a15bc25902f228f4437846912ee176c43291eb0c320024003825902f211a451089770bb628f44378a230afe21948f58619002a00243d5854300de3a141c681b915e505e614f82590afe01fc15b800900261eac003806f1d2206e41c68179272a1a6c48491c6856f096431c934507120e3414f857f00fe260403983870d363e9a14fc2590afe0d8c0fe872f08d228f4510897711f62194434886b10de15242a289090bb647ac45387ef10561f7441c8a230d460c7c19483270c320004004838d05ca0bcc457821702fa08c40dc82190d5e1ac4140873f04fe237415c829e819b15fc0dc89af019a04dc15b83e10dba1454355461980064e2402e86188e5f0d8c397923082f3220c442888b0fb61fbc41e813b02f2) (ReplayFast.packedGroup 6 0x7dc34281f90f52048c17985430aea48741878d1e8a1f320427dc48909963502244c4fb118612242878c80891336e446182b9138a107c214841700f2243c2ed804f09120a4a487cb4d09f636e446182b919ba243c64f81b9032a10940fa8417192e347c6598011001633e462993551a1e0d3c1948927159132ce27d890f1b72230c15c8cdd071a2c5a64bc4fb121e327c6dc88c30572337403289c50502333458b838324c20bbc6988cf8921f13ec4618db9121e2d324e2c4fb1b72230c15c8cdd169a27140dc8c9f121f01cc14c8d0d263e4c8469a84df0bb64d1c69d40918122243a4d0c1fb03ee07e448a89a10116242a4e2c4fb03f607dc05989a9190105fe5a687a70fe205fa461c4fb1a71170617c8a3689f713ec6bd45af969a31fc9aa8c7d065207ec0fc80530b5e1ea44618aa289f72714009800903f607dc27d85c11a6513ee6dc84fb138a004c00a850f18f2271400490d4938b2d3420f84291af6271403c8c97196606e44d4829319ce009486a4ce79b72498427d4cb39b7235ec15c8cee992f27146dc8d7b05722d34212841f0852105c6598c9700e60a6498f8063264233842ed8d1d19cd32ce6bd8d4700e632ca6a3c9c500c236e46bd81fb03ea10a420b81f9264212ac26f8d4719560a646ac800310de1154231846b08d231746c4805b25b603626a3cd7b1a8e0a646594d47969a351c2bf8d649a8f35ec25685db138a018495d49f583ee07e42a1830f02492716647850f1af526a66a389f4922b07dc0fc89a903f607e44e28087122905fe0dc817d217605fa6a3c1fb03ea07dc6a389fd010e25126a3c1fb03ea07dc048808b124134ce00a8cd69a630bcc8f14caf85e632ba68ec57f257534360398978955b160495d49f583f607d40fb8aad13ea022449d4ccd8022333267fc1f703f2268404489c499ef356464e8ce099eb00640914cd7a4c231e2666d26119f105fe0dc817f0f49330e26f886692b3013c33e81f503ee1a1430389590c0528a651482e4924f07ec0fb808d010a249a65ec53508aa150c62f450f83f607dc28740af847e2302056c017015a02ba48cc1f503ee01d448c8198995f00448f1443f887e15b44314c9d83ea07dc64e40ad81e202b264ec5fd193701d40cc4c7188c626725bbc5e51af52d360ca8ccc93a327440988bda962f065466e8c9f14b2330a01ac1fb03ea07e44a1803512192be621281fb085207e4657826a945b007c0564a2b969a34724c5c195197a161467a42038472080a4b0c043129b1ef43ce4931a476088a40fc81f044923060e48220815f07ec0fb8017015d0a9600e8493077506560ca8d7a84a728b40274195854a065402781f503f205141748253000a1ea23d7cb3116b203145534253832a07d425781f9028e094c33e868f08be1402152c195009e07d40fb841f082e0e7c698819884a7065402781fb03ea07dc20f8429082e01cc06c82a725ba06649d4419583f607d42148417032a4b746bd8253054a35ec2fd8db8854b07d40fc8c71054a007c0ca92dd054a230415281f503f2051418d8009084a107c21484170f5e32ac644829d044a4be440e47af80121eba460c00900fa176c95d8d12854b07d40fc894d1af611e42148195083e0a9493082928f5f01f4253c5db25750a960ca8429082e4b741528d7b0f5e326c63e88c1094e001a492c93112c202444c548c1a42223023d7c1950852105c96e82a51af6176c00384a5094e32cc46087af190d23060fd81f503ee24944608af916ee021c5154af9817e030c57c49c9a4c233fa3d7c7af1835257e622845716e6118c2258c9e929b0c6c0a24531802a081a10fc29d043d06560ca85311a4624662fe860112bd14c648c863b0a6201bc00f868d83f607dc05680a9015d14c60ca8cd7123234942ed81f503f231fc2988d1f1446222c63885368a63065463f8cd7123234942ed81fb03ea07dc0fc868d1a4203ac628800b268a222c0138123028e150c298468d832a31fc4a68cf71392002c3468c50939306544a68cf70052065466b8d250c7607dc0fc81230f56150c64e85350ada222a4a6c41f084a07dc0fc81fd004e1ea493f81229233065469185fb1a651a369aa89c91a19168e2588c8c89f7107c20b85fb009e0e7c6988918877707ec0fc805484a701cc15380d8832b168c0ca825303ea07e40a28b170a720c6c004807d03ee04941798ba484a706542d181f503ee07e4346419585ba107c20b804f073e351c2d1819505ba19f421281fb03ea07dc347841703f2066403a8071000a13ec0a381450b3a0d4412980550d2e1da44a683ba84a71a2c0fd868f03f2094c24d4d479786168a698c41f082e4c12466c8cd106d2f0e0fb81f90ac64cfa4ffc4c3089127260fd81f503f2006c0a2814700a60c6c2bb825d1391274e006823723cd06ce2a581b2816f47d400680b6937f0afc29a4737a17e351a2d1c2dd0e6e1a742d147378d1619f40fa81f9162e051439b85a492bf0e8c0fa81f7083e105c4df83a112b301d40cb43a38cfa0e8a496c1fb03f20074029805509262722492c1fb03ea24b44af8925012224ec0628958924b07ec0fa81f7124a0314490495f83ea07dc04580c1011227d2496c92d011227fa496c1fb03ee257c048892c939707d40fc89d3139626d409a89da93a7274c5e18131158d274e099812f15e127362bf85851b21)))) (q (q (ReplayFast.packedGroup 6 0x12240fa81f700ea127c0cc807d2572256403d84b1169a07ec0fc805b218a272c17481250a8610e21dec6850d1e122426e81f503ee02b415f8075033201f403d84b103f607e41de84d70a1e0afc24f8425082e1a5c0ca869306ae0bb41de81f503ee02b403a819900fa176c95c848900f603c411886b7266e000c44585af13ea14d22d7c2bf091202b40fa81f700ea066425089790d2e0ef403e8c9d1a2632ac27dc29d1181135e20b82bf0852122405681f503ee01d40cc84a112f20aac39b449f815a246415f43bd815a0afc03a80090d1a18ea15fc4fb0d2a0afa1ddc54b24490afe30780ad0912171426584fb053201ec15f8c8b195a004c1de849f0032118c1dd449f80f612242588a64877b2d3430780ad09f60a6415f8cad091217142658c8b03721a2c0fd81f50d1e07e424f8c6101ca250c486803d12721a7457c42bf877a118c2d783bb00f6122425884d7153202b42e284cb03ee07e46208013057e48922d7c07b091212c426b8a99015a171426581f703f2002400c8c41244a150c0128125189a0bcc51b43bd80f6122426b84b1077a16bc0048c8c877b01ec24484b109ae2a6405685c509960ef22d7c0ad0912171426584d700f612c46468015002634cc2d78c788c1f07ec0fc8701189231ec03d80ad091217142658c770026135c307470189ae01ec27d848909622a6434a8ce88b8b02b4244807b01e21a2c33e868f0d0a171227dc0ad091201ec078868b0cfa1a3c34284fb0b8b02d426e44fb891201ec07887011b7a1c040568489099613ec6418cef09ae01ec258823110e2315c54c8d5b0d2609342e28d6e90e301ec6418013169a4d54688927124c23482380c4fb19de135c3808cfa904f20441eb470180f602b424484cb1906004c25881fb03f21c0411888271a22323411b8870904f02b424484cb0e0208c403d8c83002612c4142888f18ae318c64687c5104d223e34b8ab890e34d2462b470180f6320c1eb89a5102117165a68d11134a0cc443844fb815a122426584d700f603c40fd81f90b8a18ec001886f10c613ec34983190e02118c63d4701969a01ec24484b125b205ac685431980360c6227dc4d719de02b424484cb0b8a18ec3498b4d00f61e848ed800310de07ec0fa84fb0d2e11ac6278c6d18520cc42c2842105362b9c26f80df188918ee244807b01e2002400a8013001e31e418c8c408b8b2d340568489099601ec07885c500120054009800f18f2335c620935518fe32cc63e45c5891201ec2588c8d00f6122425881f703f24314912854319e9168e2348c8c8a1f171402d44d780d210dc252c06318ed10de056848900f603c425240b5803e02d2064c4b1244902b60fc81f70d0a1a3c24484d9003e01ec34681230a86017405684b118d6316a056c48900f603c4342868f09b2135c25881fb03ee10a40fc80ad002e01b402a8463111e032431d87a902461594179854326621d8c21b885f11621c046c044fb80f6168c24440c98d1e07ec342848909b2005c0fc807b00aa014c118846303ee49843d4812305e6150c5e58cfc80f734e428780c900f6176c027841f082e13ec6408ccd12320e7a287c06919ba07d40fb807b0bb6094e02e8198819301ec2ed81f503ee032464d8d7a819334e406484df00f6176c027841f082e0e7c257800500de32049308cf9050a230a064c6850d1e122428784d900f6176c0fa81f70192326c03d85db04a50326342868f0912143c26c800310de01ec2ed8b4d124e032414c8d3510ce23a42bb85411a75249e03d85db121f07d40fb8c9a8193327c67c850f0f4a496c3ce91f719022d3420f81f919ba05fc0dc80c9010e0394629801904120bcc5c248c39902107c0fc8caf1709143e27d8d38894b01bc516407b9a72143c03d8d3b09122d340ca842503f607d40fb868f0d0a105c03c84d9193a33742528009002233340058cf91a3e314c3d59355193e343c1a781b9065227dc040893e894b01ec69d86850d1e122403c84d9193a129469a8299162e0e0c6aa85fb009d12966aa807b1a761a14347848900f2136464e8cdd00c217ec9b1804f0aee0e0c58b807318dd01ee2448b4d0d1e1a14487807909b2129414c8d350afe01ec66e8061257601ec66e86850d1e1224487807909b2129414c8d35169a0044666800b118633e468f8c5326aa2974687407b80f60024493407b969a1a143478489121e01e426c84a5053234d42bf81950cfa14ac34585a700e601ec257807d2575249e342868f0912243c03c84d9094a01cc0fa81f7192d1296244890f00f2129464f84b105022d24629852b083e10a400c90d50525230e666838d1a3d1296342868f0912243c03c84d9124e265425288c3009d265649386850d1e1224487807909b214ac0ca868b0cfa07ec0fa8ac9053234d42d38ac101b601ee5a6857f03f607dc25092bb14fe01ec4ca4ac18d0a1a3c244807909b20a6434581fb03f200440058cf918a60c645604ac9924e243c5a68ac9002233340058cf91a3e314c9aa8d0f19670ca45514ac99592327a64bc19711870e0c4614ac9921e017c5648b4c924f2d340fa81f700120014493819900fa2b2695d85810afe354434c8d34924f122448784b119ba01844938c9f003200946298cf9138b0a145a4492780121a143478489121e01e426c8b4d0532347469a490f8a1e35ea461c52b0d16) (ReplayFast.packedGroup 6 0x5fc046813301ca2464018807b169a07ec0fa81f7083e10a40fc92b912b202b44e480270242498414282e90526256c097893a811b00b4046417f8062327403d81f703f617940168425083e10a420b92bb191104ce0188c9d053201ec0fd81f70bca2cf404280e500f607dc0fd85e505322cf40fc8031005a247430092bb006232746c940b5907634ba056c02d2575023695d8c5c810b00b495d8caa806301ec018867d083e1a1420b83a5010a013a043c4c3262200142244031810e02b40188ce113162d3403d81f703f635ec2f280b50d16065433e85ad005a4d8c672808d0f4e000c2319219272a26042a180050895021e03d81f703f635ec2f280b5015a1a2c0ca867d006216b40168b4d010e4d8c0998d911ade15fc661807b00e64c446d54133815a1a2c0ca867d006216b46bd808726c601cc5a6807b03ee07ec2f280b5005a07d409989cd277a219a099c0ad0d16065433e80310b5a35ec043936300e601ec0fb81fb0bca02d45a68d590b02356403d802d2576176c9a78d5e81e300743d54087815a1a2c0ca867d006216b46bd807b03ee07ec2f280b501e204cc043817f169a00b42b6888b004e2f0c6ac858104d905fe5a681b900f607dc0fd85e5005a16140bf886711aa2b9c26f8323262207d40fd894703f226dc20f842907c60a5c5574087969a03c40dc807b03ee07ec6bd85e5016a02b434581950cfa00c42d6802d03ea35bc64a817f178627345738947011203940438afb18da2abc107926126aa28aa099cb4d03ee35ec056868b032a19f401885ad005a07e40029363026635bc6c881230a8618e2099c0ad0d16065433e80310b5a35ec9b18005169a03c401681331ab216042b6888b04db2e8c99e4133815a1a2c0ca867d006216b46bd8b4d01e206e403d81f703f6179405a802d03ea1614433852f0ed22af2078cb4d00f607dc0fd8d7b0bca02d4056868b032a19f401885ad005a328465c85850f421e9c00188d523ba48642319363195614cc2a18981000a2d342c281fb03f201544af40b580d21292046c02d169a273446a4031816a107c20b90b900f619f4342803103f201ec0fd80eb015a0654345867d084a10a404685fb0b521a7434a826b0065023603d808d016b498433e81950d1602b401a85a903f201ec0fd80eb084a10a434e82630067109420b819506ae04cc34a80b501e21a2c212875100662f6c59c86a51b3100ce34584250ea2105c33e878903ea00cc56b8ad30e2e36ca019c68b084a1d445a681f90262274401989bd0d4a368a05acb4d03ea07e405a89cf17b104ce34784290d2a1bba078cb4d1a2e0cc46d940b5969a07d40fc8bd9026a04cc4dd40ad80f62f0c6778d8d00d21a4c34c802d00f62d340fd81f91b323594216846308e6319c00e8054811b2f0c1d140859786181a01acbc300f500c65e18604805f1a642d4402d80f607dc0fd8b77005a01ec01780310022002c1528c4c806300bc03d8c79001a0a94620402f80f60024212841f0852105c5e19261005e31fc64480310d2601ec4ce8543169a325457e869718f900c620b842500f62f0c20f8429005e32245a684811906118c00481f703f200c4091402f805e498403d8bc30d26002c62e8c51169a0654345867d084a105c1a985a918da16041968084805f01ec0fd81f90926097402d402d816a00b4017807b169a0654345867d084a07ec0fa81f7082e07e45e19261011a0d4c2d48034811b498403d8bc3169a0654345867d084a07ec0fa81f7082e07e434d8699069e169c01ac035010a04c44d18081122102160fd81f7148202044b74035969a07ec0fa81f703f204d49768081274d00be01a8c8303f201ec0fd80eb016a07f466b869d18fe31045a68195084a10a420b8c7d069e09ac194802e806b01ec05a81fd169a109420f8429082e335c5e18c7f191215fc01a935518fa0ca449640359916113c03d8b4d0d161a3c620849d08e62674018c543144100b605a8085005a01ec4ce8543169a00c401a8c61178649842b98c5d18a231a44758c6d011a1a6462b408d969a0654345867d089e15fc2d380ac806b01ec5e181f900f607ec07581950d1619f42d380ad03f201ec0fd80eb00b64d540049261057e1ea2018c07b03f607e46208bc301d60232016c1f503f200d401680311369023620b8425083e10a46448b4d032a1a2c33e85a7190615fc078408580f602d45a68425083e10a420b826d010a2f0c644857f0b02320c34c8c94810b01ec345868f001602142209261011a12745e1935503ee07e40928ab9057f082c0048b4d057e15fc6898cb31a490afe0048b4d1a2232cc690408d80f62d340fd81f901d62f0c62e85810d3231b2042c1fb03ea07dc0468921010a27f2046c1fb03ea0234040894484db0afc13680ac857f02d4078826d80f60654212841f0852105c5e1845d114503c60fe8b4d032a10940fd81f5082e07e44a389b7005a310466b935518fe0d3c63e8329159902d66828011191d02b60fd81f503ee251c0408a0280f702d434a84250d3a10a434c82bf093e105c0ca835705da07d40fb80ad00ea4ae4244807b01e21a14347843709ba1bbc1879336816b1224056807b01e21a2c33e868f016a09b424f807b002634ca136c3bd08720afc24f80ad00ea1094214926101d209b221cc68f0d160ef424c81950cfa02b415f8c9d0b4e)) (q (ReplayFast.packedGroup 6 0x19fc22584d8876b05fc1a7936f04310ec603783b0875b0efc20b41a7876a0eb443b81a692f3192c28b81948e371c6c37f40cd8fba20e4066496f80de0ea24b6c59f09e211824afc395088217d4256495b854208ba4acc4d30f7510ae2a18c70884310842158d2e878b01d42fe842483131c4401382ef02520f140c48630928f0be40088285168125161748cc4911f223c11044e5804a13924a0c32b19691fe623987f916d924fe01384490896145c21b40fd888205640758c3f0a46026c08384370b3e009c0ac898700aa076c07e8436927740b40378eb0925b0fcc0a24927924e11a46684927978e40ba492c01902b2248602c80530a4e1262419c477123907a6036801f035a20cc8ef81e9033124761958d3c923315dc6b4843c922b21b4680845525fe10ea488d1bd05f24262487d08105f245ca486c4df056d23f69c4843b08ee39222f5c5eb1961230e2b18dc0916715946e048a3a402048a42bc857024522762e68122911f030c021488380c2002c3d347378c7e1cda20dc4ab095201d420d41e7a58e079a19ac35d043a0cd236ec1f10c2e19aa331c5c908b61b72121c88900761a9c12146478c8e031456f431f863e03141ef866290f7142468a44e98a120c7c43d84e88b870e643b083f105e1073e1ed8645039d00e601c835f0b860552438d2a7058e1044155485b8ab614322dbc6d126721b52297c5c9032910364cd85b70a5d10269048409081a06923ffc37f02fd1f460f7861d15a24f32361c2d70d864dc227bc48f0895126e3a481948257126c27b812a8837193c0f342638836098a285c1ed0a1603043e0c6450a211ee62cf812a83d30fa40f447a9988e4aca3b4c6270a3e065239bc71d24b11cbe60883810241102e31e840a85c3190409a82e08a5f14542974707850a3bda0f5c71103d516562ca854084c710741e583cf242e098a133c75304ce09ac16789728e0b0efc1f3817e845708ac10b4701a6224d3c0fa89fe8df715540ca46dd8a321272366c4c504a51ade198858502711a9600780131b911a464a08d2e8d1f14640ca46638cc6073a346d0d10482417a345ce1b1c620be473a46858a721c4233ed0f308e611dc87046718caa169231dc655028a16aa307c4370895179611b800d118103ce14e80f28b8b005469482088b5f19c40f345a98bda12b22b4c3c102e20e7a2b3cee1071a3af22a9c2851d6d14ee36882d3052514be16280f4805b009c2b1802c869b17fc9608bed11d906461a6859d263205240a68541022a0642287c64b025502760028159024202741e68e1089ff07440a344d78c9e19542a044d5844a493c09d4251849e09440bf44c98a2e12fe2458448894f14f444e8540894b1584016449f88360ddc5c244898b8e1692016c02d0a79120691e822088bb0efc0bf4453847e154a21cc00f11f900b601686dc886f00b42b4442f805a1cba214c02d0fa1109601686fa883f00b44414417805a13221fec02d1e8d0fee01684d487c700b429d43bd805a2a2a1d8c02d10b50ea60168704874700b425f4291805a0a421cac02d0acd0d3e0169398864700b45f242bf805a25b2152c02d0f810a66016932a84db00b41fe4253805a0fea023c02d008d083e0168b9083f700b41ca41f9805a1ffa0fbc02d0f7107d6016869083af00b49584195805a10ba0bfc02d075104ce00788b2815b12ec056812f800a12aa056c47d09761122048c02d00e6118444184ae811700b4278842f0c52022a046c02d098611342238005090211fc23e8295269e10bc311808b8da21b64044c2d326e102160098f5480fb0d1c178407b814e4d7201ac029042a2bcc8ec844b0d9a1b1c34985d10e0e0dec3a7403385120b5c10a403180e2075c6da402d80f607dc0fd8b77005a00c4019807d00ea01ec5e18003111607e40fb8005024600d42208543169a19f43478d75272a14cc6ab857709fe1182027ca39076100ce019808b010a00c40fa81f7009e0e0c04492b91a462d3403e802d248620ec0fb81f9145222da027c033169a022c2bf807d009e176c056408b810a00c40fa81f701122ac46ba40899b0a021603d8035098600c464e8d8b00662d342bf8088806700cc01881f503ee0212044c07d005a129c04640858bb6066201ac031025e05fc01a8085193a3292042cca100fa2d34655857f194a04cc2ed8084806b022401a8c87190a05fc6418b4d0afe01f401684a7026502260bf803100f60654345867d03f607d40fb841f085235ec03a8c9d057204cc2d385db0066022c14b82932622137c048825315f6280c0448946812301ec8ec846303f607e40488253041e246a129cb4d0afe364a107c1f703f226b404489e0812301f40168b4d0262000c4378452811700cc03e802d169a26a404880c11862022a048cb4d1352024409881fb03ee24920bfc44f0066176c0998d7a812307ec0fc891501222682099c90f006104be018807103ea07dc0cc812f00fa2d342ed8033006a35d42bf80ac811724540458cfe825f00c415c8db8811b00c40fa81f7033100ce019807d80fa00c40fa81f704a500ce0168003011a00cc445807b03ee07e40138bc3137e3562019c5770d3a07e403d81fb01d61094214869504d61a64019408d806205a46bd808d19ee01ec0fb81fb0bca4ec4056408d806235ec03a8c9d00f607dc0fd85e503f203ac14c8b3d010a) (q (ReplayFast.packedGroup 6 0x9a62908269129e2d3c5a38b4b168a187419a4269862a0e24289878f017a1f4447b882304d22d9431e8b56862b254c4a8831512ad148650a8a131246285c50c8a1d0c7a141c0f9885287132d845b48b5907122dba250c91b1216245c4898315123d048e3b780bf11f62e34385838106f61d4436885210ebe1284055c1cd088a2b5400f80ab02451486026876f0e162e341bd80bf0ea219dc5614499865a33220c6c18d10b101363b7875b14961c2c5c6837b017e1d44343867f11f6172c36881cd009a10541458acd0c020fee22284d8809b1dbc3ad8a4b0cee19fc5c6870b06f607ec02684cb07b714f4302404d971a07341e3804c858b0fec02640bf971a1dbc38581cd0da21d1c1ed80bf01530f1c18b80a90525090e162824287c312645ae8b37153e04d41f044998816496448089071a9620142028b69167e2a9c3d78b59026a073a205cb6b16ea2d6c5b88a1f0b661e3c28487d087c32d8c54f8b2914ca2d4a1edc4bd098e06542fa877f149502fe0e684150ede1c2c3a386d1171a02fc26884cd032a1dfc3ad8a4b0bf22b3205fc76f0e1602fc392875a8713185c19ac63d07c10b862d98852817f0b8405f81cd058e0a2c3b7870b0e8e1c5436886f30e4a1a64396872b1496126456585ef031a25e40b484d90a0a0cd460f8c0b185a2a0c2dd8388866b044c5378a41150228c4542864507b61fda170c0bf039a0a2c3b7870b0e8e1b4439286990e56292c24c8acb0bde064c0c6897909b22c3457f8a0316262bc45888b030a0a1e4c32181cb8b761f4205fc76f0e161b442bb8acb0e4a07343b7870b1b8205a416882cf058e0ac43a387150da21bcc525864f0bde17e40c6819512f207e4282872d066a16cc0e580bf05c214841ee8737120224146a5887d080a2bdc55f8b011296030c20540bf8b6607b4320813510a62f2459f8bcf170e2f844b88451017e1a9c43d41cb8b66072c29081ed0c82214c5e78b8714ca2f9a290c52113ed072e0e582e107ba1cdc31f85b31202240c6a5889b0b0e101457b84511601101630a876485c32c8c0898a0c839716cc0f6864107b6214c0e586470a9e185c1708405109d0cd657c8641147e04d41ed81cb1006201442289070e6e2d8c19a8ba0947f28fc0898bd495f328040898b0890a71e3c30a885295970734145876f0e1614f4565872514952b7e20a8acc95ab19fc34384d890ab0b4c37744998932147c42a4acd861e294a565c6210c0a19e426c485390a6352c3b243d98cea1884567435d826a0c7a199c35d043a0f641994ac787ea011a121c35d043a090a24dc76f05a607ec0bf875f0eb61e0c3c085ef09361a1c37287508937126c377464f8ede1d6c52586210c9e064c3024a758c4219240ca44998baa1262505c30f1719117652592b70f061172323ca75152a282c51a8a4707ba191a53fc6210c964a02290cacb158e2b5418ac63d0a0e1e3c3e841cd971a0c3c18a8a7f171a0c3c18a92270ede1b4c290870b15be18840ca87490bb217543a38445039a1d6c57c8acc9507185c30a8a8295f318840c686010246007c26c41cd839a303a56fc76f0e16292c95b83eb0e4a1e2253fd2270ede1b4c290870b171a0dec33b8adf14961e0c53f86e702fd2b7e913876f0da6148438585f90c9a1d6c3598acd9b5e1bba42bca391c7a08e471047998f320b922d1c0130b45124e2498c33245209745664391868a01c40e88a7907220bc41cb817f12b60a8416a80d8872306bc1c881968613215c29e430386060c240bf4ad78bf612a2569c38d05f21e648fa4ad189864a844ff411d89864c4414a850d1832146421b40b3823a02ca566c11700b52b26037923095830c5c901422b804a08aa55ec0bb09a6346414786c30da900d612e849300692ae60d69294927f13c42758027086e24fc136844c81131dbc224922701121b42558c76f0da529f60ac8a8a91bf4c842fd84b1095e137c92547e781b6237c06e477d800a12921b2c87d0fcd068e38e877c82a70d942a881a302a529de51f8a770e3a29f2557c127000a067a54cc4a9095601d43034a8b800a015253fc77f0ea2108c3774a6587be191a15ac2b5006e363a51cce1520ee08fc8294a2d87de05fa3bdc63d0c7e2d6a3b6c6430ef51c0e381876c870317641c0875094572c941ee83d916650db6515836d12f928ae01d803713b128a6508868d1c45284611b82391cd11df61ee877c8b4f19e434385a689df4e2461c8bd688fb13bc23e846093fb12ec0ca495f8bea10da337d2c50cde483c28c895e86170c2c93242ad8ba20ab41ba82ec93eb158429f40ad89d602b24f0c31712e61394845870e93a311a446a4307860e2e5a4e7c073075127362c989cb8ab606524e4c02706170c2c15f82ec937f17ec3c546858eaa1a124dececf0eb126ee28c852701b516862c885a103292466234891917ad26de27684aa936b05640a249ad804e340c0ac869b0c764e8c225492d845e24b4023422b861608aa4d4c23115e5268e03786cc934316046128c54932b18ac2ba498b861e0bb237cc57d014a116494486f91b4d1f860dc841902761f8446d4909a4d62424037800f1cad242600780131bb121de0078de890930cb448445d788d2333a2e9c5230da9095e12b821487570cdc82e438f80be039450887a081db01cc076435b87560b7c1ad8849071d105e2eb85d30d0e) (ReplayFast.packedGroup 6 0x2ecc41180e113322eb415a89ee818716fc2dd89de817b037c05e40c1980a30845ea899304862e7a05ec1ef0de6185c06082c3017a231c44a85510b762e64061898481832c746068999175a30d41ef80c10b761e343e040a9825a18749e688ef11ea23dc2a788431122208c06280e10152154433085bb13062e549d08af4815330545838bd301522642062c12d027e0fa40bf82b10dc2294c16e80c5173a0ccc5e940c58aa216fc2dd89dc807704b437980c5027e0fa492f817f01720ac407a8a73151e2a44533893514f626c432185bb0076185420440f58dc222f446388bf2506160c6a580f5080a044c09840f5925e0db407a4113952a291c1ee876c818b1bcc06f80c5022604c449b8a8f018628d2089c765080a197c53d8a6d145e0c7c50040c591de23dc2a78823018a038616186e0818b29cc5228a07126a02a606081ce809b1dbc3858b8d06f607341e386d1006e1d243a283d9015600f403d8697008e1a84379804d0152141433c84bd159e1d5c0c680e1018a29dc20288f710460f6c0fd82b10dc22a44522871d150103163b786d10e1600dc3a4874507b202ac5c6837b039a0f1c01e807b015212f433c8acf009a1bcc06240e18ede00dc3a291a6818b044c0b483da815307343b786d1018a00dc3a283d90e161d240ca85f5171a1ae422284d9051602a2062c76f0da21c2c01b87490e8a0f645c6837b039a065435c8a4b08ba1e0c14583fb0ede1b4438580370e921d141ec80ab171a07341e382b7061e0e7a03dc52305a201ec0538107032a05fc61984d903be4b3a026cb8d0ede1c2c1bd81cd007a00dc3a28697008e1ae4368874907b202ac35d8039026201340ca8633018901363b786d10e1600dc3a4874507b202ac5c681cd0d7600e435c837b0d2e011c01e81310d2a1a842828679097a2b3c026875701be03846138bad17c22c7461a81350e3a2992070c2c302461b84463884b01c2030e061840d1eb20c5c11b8f5082632ffc5e78b9b131e090c60b40c5806e1dbc38586b90da21d243a283d901561aec01c86a1018a30344cc8c2718422eb42dd850700760b0406186650b7a03d2062c76f171a1c2c1bd80370e8a1a5c02386b90d2a1b443a483d901561aec01c86a1018a048e4c2899712e225a4228821d216d031616180bd118e212c45e88310a120314070cb9f174e2e642d9803b0cc9031628480c309cd02fe3af864d0eb502f628486e08157145c4bc81d7149500e63b7870b006e1d243a286a10da22e340e683c706f61bcc05586950d2e1ae402383d9018a1d6c525803d031a29d432485050a4616b409680bf027e0fa40bf82b1007202f45b08b75169e2cfc50e89c30f1a16ec1af8b590c861b7205ec405017a285a01cc8f511ee312c41186e1169627044aa8039167503163508795158e194c42081950b5a37042828523025a216405fc0bf0cbe031445f8d4b0eca2d643228aa6818b0314322895113362d5a062caa50dc62a5a05fc0bf142a2d144a88b5716a62d6430e85bb080102fe06280bf16de2cc418f8aa6818b2a7c594831f16bd02fe05f840510a623bc2dd854f15362c9c9d0894e815700dc3b7870b0d721dbc38580370e921d1436881cd171a0dec1ec80ab097a0adc0ca85f508ba2b7c95b40ab8ede2e34385837b006e1d1434b80470d421b440e686f3009a0314282852301562b1c05f812316aa2a845a38b5d16d219140704123824618f43208a9c8247048c1708b5916de2d3c59887af08a213a2091cb37153e2ca45a9835d16bd02fe0f681f3127102ae0628505015600dc026876f171a1c2c1bd87450d2e011c35086d1039a1bcc3ad803d031a28ac091877b07c202fc3c781310e3a283c59a81cb166d04c62058b6282472d545b58b4716ba2da45b283ff0c8603862dd8852818b00dc026844501561dbc368874507b22e34385837b0d2e011c3a486a1039a1bcc0ca86330c9a17e43ad8859007a28ac1f084d900f20a441cc80c516aa2a845958b652206126418f40c5817e0c9c50f871d141d02fe5ba871d167d02ae01b876f0da21d141ec8b8d0e160dec0e68a4b256e2b3c1f5867905220fea026c0370ede1b443ca853d0c9d011e4a28cc507ca0d4201ec3e7008d00de3b786d1171a07341e3870b06f61bcc05f87510702172c47d86870cee16c40268ac70246282c22280ab09964d8c15b8859018a00dc93b8268806f2164118805b006e03840f8803d02aa04c418a81a50c7a141c42983351331069653981a5182d0cd60f8863d10a62a3c5d686170186102218aca81184e069643a8829279904c64c88a7b1842307460a85130f1e04c20aac03d06d21a9c4448e5d1c0e38b471e88c700021f540aa40e18462016c250851301c226ac4f489eb13ce278c3c981318c7a1f42070c51303e603844f789ed062a2792070c03b0a260b040f987930d4e22247358e5d1c0e38f446385490b06212c45680f508f6177c271922e806f216401b84a113b2277c4ed89dd13ae07cc19a40c585a2041c0bf807307ee038201bc1f110b20e245f58037180625f46008bfb180a2e4c57787930c3a031201bc617006e260c6038c0d17fa2e5457a878f018b0f7c098850a806f1e4c01b896312f6250c28483df018a25fc0f8863d0262144201bc2c306d200dc576851503490e264958a6714be298c5348a61066b145418ac63d05c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xca437b43c9803a05640748573089a292409383c9013d03f60c38c4301fa03a23b4d367199d0dc62418370885700a4867842a8ecb15f4239936717a11d5e0148573024d10ae01487f50856333a284c57d0a111d2607f825f00a51d1e2a587f484cb29f41328c0886e329f4604874504cb0b541b882648e8b03a400c8d03136a167c02c4741a5ae4e5c684473782b20d5a250c57d09410fbe235850a8423340c4c383ef06a20c4404e82108e4b11ac0f6403d84964a7401e822e8207163410783d902b2040a388c1bb151a4b9a317c59b0d3a340c4c383ef26fe0d42246c49109190346923824f04a20074003817f045e0de406841b5895a4c9c55b409f8c5e027c0da46f5850a004437a470b8afa1bfe2a18c648dfb4a4c445452f8c9214ba37dc3291fcd06a62c583bc813321fc04c81a88dd70a1476e46e38b5e051a370d1e5144d18c688e838d209114965258657159d0f461e88630818b0f9c06283a489db146c292808683ef158464881f7088d04f6909934f027a1b521bac4ed06e91b76039811c8c9f1b54368813d879e04f223fc47f0c9d1b166bb80870dd51476011806f0e0104d608281350a3a021a35cc55b05c2065432f854088ff155423f84468c9f02b435c84f10c9d1b062b1844c8cdf1c3c337870a8d7f1554170426d84da1182337c3cb0eed13ae2e389ca88b71afc2c9858b0cde13ac22d89cd088d1afe2c9858b0cde1ae605682e109511a9e7868285212d0b3e1678b1e86f70dec60846419982013464c4387815a01cc07684f30f6e0e1c04886490c024b143208c430d411a964268128891b12340ca468f8cde156c56b868f08910ad601182b48d431f9c0858db1082a346a344c33109a919be26089fc82f7176c0bd4429898e12f453a84288ccb17a465845998b320132330c0750239197e32486510951196e03989b68c9f216c0ca412f888e113428c812e8c9b133424692348c8f182c2f146218f6e1884076464189e625b425d84610b1e065231ec561006d083e0ca820f0b2e1502319c013001e37122e9c8571472174c12090ac8c3f004c0078dc28c3b150c066461785e20efc1764615a196442c81c838523710b862f882e08c0b131c25e81948bdf065426e86490951179e2f38011001638522f3cec3001a37322e9c2371471095e12b817e8a6308dc29845cd84122264406440b801a102a2e5cb7f204116f6123824902fd16c67f7854b1fd5052e2e3814a8b4f0b3c3ff44d7914a2fd49ca44d583720a7426a41138226447a0f2c4d703c9161e0328e8687ff06e4745436d87fe0db22a7c54b0d7e2a4a2a6c76319e514a602e80028a4f218c96b452182b233d2282c4eb0a09145e2f885e70df614f228ac54b0b023192289c2070a231a245e8450b8a96482a284c24120b5141625e84aa89f7056443044e99526295c20c437784ea0b9a067c27523c501660ac8a7d00b20b54067826508260ddc712812085970a7497340d1800a016402980d105961ff226cc77307962e5a0c4c30f03110676002839d11da180408c819c894311ac5d8424f849e256a24dc075075112662be898088f706e422ec57f02750f4e39a892484e7005490a883d000609cc910419f80ea18040cf43618dfe0f4c1b08740883f1534233843c881b1e3c3c886fc88170a148424409846e0f72202c581119510062e68a74805f1a1c33c802f0b4d029e0538cca87ff0dc41bb82ec87f7148c08243f78e221b641f0c5430d890b6637882d887bf11dc9ba43dd80ce13ea1edcb9705da0cdc0bf43d9860e05fc180833986720bb21cbc00b18c90e3e34990a2871306e44d043818f0a173c1bac4f503290db612f817e86bb16043f0435b80d2018c7584359929a011219ac00d0022372a199c27d04ee25aa193c581065a04ea18fc0111d110c561ac8206831b0ca40c6430b9eee0a748574309861204a2170c5e703290b6617c820685a71c3438885d106e90b464c381590cb216ba0efce8f050a3d2a095c1df088204aa164c0250615081e120800d040d04ae33c812a858b187c01b42c386823d5a160c56b10c90ad6037866e851707f451441538b7e054a134c00f0fd9099e005838e84870dfc133409189e60242018c679006107ee65488e2831315cc0c441f3872e28ca0f8c01f157107be00a86a4806700a401941ed802a10f20efc5cf0ed1075e31187d8839f196c5f541cd85da045c0a241cb8b862c6202ac7ab000e01540379206834b018c001418d865a42c20aac5a7083d04d6293810482633d3c1428e92824714a42e9410f821e0512089d00b2096455c00091bc81eb171c44e40e18ee2367206fc2d9135d031620e82a681870f4c1ad40c185920a9a05ec015080502ae7ff832b1fad02a6033829d0bc901ee8ff82e480731b0442740378ede1c2c0e6803705a600e43598d768073073401b8b8d078e1dbc385837b05a605fc24d86b30dde1a0433c86870ea21e043958a4b078e0c5c29e829324ae181201bc76f171a1c2c01b87450da21d2401c80bf0ebe1d6c3f48415039a0f1c162404d8ca62b0a01cc0370ede1d1402680390077292c3298ace807301343b7870b171a0dec0e683c70da200dc3a4874507b202ac01e807b0d2e011c35c86950d7600e435086f314ea19243ab818d0a0a16942d6852b1b8204b401d80a90262030430b80bd027e030c2a888971126) (ReplayFast.packedGroup 6 0xe341eb8285043b0b9c10e827e8c5b025402b8069002a490c416881d232e08e4406409580ae02542ecc015092f1a4c7d983851ecd025602b8693012a47345bf9118812b1a4c09f8069002a000c0e5849700d20054921881d232e08c404a4497802a186424c91d28397005401b876f0a8610fc25892270da20a043598b1b23c5015e03487370472072c7d181cb027e015c034873704720054001888b2486207460d831b05e2262c24b8619144a05bc800405780d2005400188632486207439b8239039618b40f68463087e12c411885d901c2001402b462d8a86152c01b84968bb3005430c8497006e1dbc2a1843f09621ba425544979e320e061c08a3683971a4c24b813f00d21cdc11880150862072a2c7c58f00ad072e001886f239a15f46678da90fee260423184df0bb6001425480570a46137433a862d0395125e09f80690e6e08c400a8003092e176404ac693002a000c431886f000a025425880e100ae118c35a8ccf25ae1b443b791d2812b001400a87a50f8a489464685430a96118c01b80571e46038c04a45d98d2621bc21886190bb212ac25685a909be17d46d4819523a61b9461b45d98d2618142fa81b5095e474c26f8da8892f1a4c034873704620054001844f0d0e19dc28080550c3212bc25585db096248942a180370fee474a02ac4970d0e001402a80570bb2163e4ae86c682c3163c0b086e2827f204c09f40a3896219dc8ef80a323de1f9c14d858f08c2118c985843b063647b442e413f90821a5409f88910f6e12c4136887f070e01a49a2924310c620445138ee926f237621c3c0692486204450883d71e2d09b607685f50c4213cc3db838704d9224609f88410d2a01a44448011001a3762444d2431022222411c8a2707ba3a52444ca11110f0f747d1487f802a179a1c5ca110e6d04fe420838b043605a409f80730f6e13cc31080ed0bb617d40608195090e11842bb838700d24aec351c0150d4504fe420813f031e21fc7d486f51e3921fe03486951f46061c258818f09061a5443f80111e2921fe1ee87a504621f1462c80e31e2a02561428094827f01a44208695043604fc185914f254a207492186a380223ba209fc8410d320054351887f10623d9c7d9813f1d290fde00a80692486000c8f3881110c60bcc102828102621dbc1fb487f80d21a547d19243105a1a54406c29d101a0a1478b480d84fe0e3488a46a390fe0e2c351884081c3257436a80e10da11a8e074805d101a03a402e80150d2a1a6492187a7103a48647d191c5238e2a4c28a8c1b0aee1a8c801487f90821a6410d816901d200141b9480d84721cde00a880c86e70c1c18780ef13162e141cc83730e6d21f634a8699055921ee03980e88de31bc4104487585f20e3414291f523f248822e4c2850b9121964e9800305f2186487048578a9622ea420c8131082004477c484d8d2646121c0c2f30702306a420c8131082215c4268ef890c300dc77d484d8dc245da420c8570d263be4142884d00e63e0c42085c9853a4be44168a370b9209fa426c0e910992166443853480b74e8c02d485782d20d6a429c01d0e01213e26187ba909b392c034823725c6490c1388d9e90970a0469848458472203692191e70f8f2074242c2f304460e0618d82ec814302840fac8e10046131496281f515d1028603788e1241e4b140508380871720344228695109635841c5884d0f8e1edc24247c7847212c4787848500c20f5c14284f3101620448ed87c7012a038c07480dd25d23982426c6952361212e039806f108f46c4242cf0f0dea3e6a1c5c011001a03a46e9413f944e47e465b40c189e61214291846107161f9c06e813f03b2030402d46e9a44e1b4442a86e91aed21164069170906308e41ee480d906220343c4c78915ae117c9b14789937e16669b185990b26162c302466d8bf60ec433683b715d219dc3c448438bf6210c257932708be13c41f148438b1626e2406c5fb0f1620320dad327095e1a4c29281b509ba1d7c3ac86751585210687a918516fe3e0a406c96f1082273c40648418bf61a4c420866d00de0edc57484af0cae1e263c4841107d623e2420c69321ea3be48c291830656251a418c5fb0a8214fc2e388310d32117c2c984a9039618142b284d8906317ec212805d12de273c418880d901a45da418c53f0a8215dc2e18693230a3b3c7c18ef90eb20044314882308163fb40818e4a905317ec2a0853f0b8e109400284c30cbe1a3a2ccd30726c617ec3eb85930c8218a43af85990eb1208e1988ae6901b3e0c37a8ef88ffb1ff48264805a09a1a648194803a0321ffe34e90328ffb1a6c80c479389a60222156c76f006e0ab48f443c98f2600da0d8c565006d057601384450ae60acc1e4844d0a3e127433f815d108e228c0d8809e8fef15f495d47ed8e7a1c7a288c51116d91f868ee893281870b7c66c8cd501851f6692188d88fab3ae48f08f408fa34b8c70547c19e86383c8f08ebc8b930e0c2e447af803e477a2d0c5a11a051e4e2a181ec8b930bcc1774265800e26d468180590b9219c202cc265136a340c32a80588dbf0cc436f47458e8a0994074479184723ad23c7c5771a051e3601280cc8ef715cc01b47778a8600da30ecc650c3a1e9a389c31712e615cc38947578afa2dca028c317088a01443ab4773862e15cc56d89e08edb272493246f78afe)) (q (ReplayFast.packedGroup 6 0xbc44c582ed07060e64179830104fe05fc140909d21421b9c2a686d28c2b010c84c86150b5218b40218f5100861a2c35286a980163b1a352c043043641e470d848318861a643a2854321460e247e4468b87ba427484d9079031e08fc70d462d8086420a313c50d01c2045c0294615808642642d485c9808641bc034922d248620742e48f510f3a47ac92188cf103a306c18d82ed05e60f7484d90a10a961aa496b45c993160c6c60d8f508b53010c34a90828af74d140b9453188d609a427ad2ff1b7d0e8e03784f5095612bc2fa83a289eb01bc27a8375074616a226cc0e91cc112160748df2868f150c29686a48087204c021434386860e6417842f7a6462172100d345130104fe261934f2622176c26f8cbc80ab4d3c98885db09be48ba021c04300aa03ce03982b28087080477480550402010c09f8069002a01cc26c8f0e808708041a38ee900aa01cc05c813f002a01a49a292430f4a22e424c883b0fde03a42428043071a05d417282e70cce260417b83250a9215ec29681811002060a021c0150f421efc6e58edb046e11ac2f286af01e6010a242c0150c32199c34985431e5200dc78f43478402015409f8ee900e600542428069268a211424c80e91baa1a4c6ee420180aa04fc1a3820100c200449218811105a20ec298828521d608741eb453180c20044921883b105a204403984d9050a0f5c886821d871a087226cc5fb26420e1e26c84ae840301840088055027e086c921881110f60e1c10085d307ad0806039801100c2000c24c828525c608021c3c87b00e6004403080030932490c408838b0402289c1c3434780aa04fc1a389cf228a21ec4e780610b91121611b846b122a204440e84850a611726730838b80221e843df823708d64b8c41f8268868f015409f834710f60044030924310221724030838a8b93289c8a7434790f601cc0088061000612641a386930816390a1a3c0610e6e08dc100c6931ced02a6436921b05b50156054834700aa02a4034829d0b923c5c11c92a507ba206440d882b10723b7c1c6827f04020b922e4c0110dea4be4416880c80ab02a402a834780d23a5400892431022289c7d14055815201a409f80550b920d1c14e85e50c2a3c5c11c92a511822074004886d0c5a189c6ec462d914a118c4ff8f1c8c4f3c74753843f10a5185622785d984361a7a2e4c06906450156034805506463ba2275c5fb24a105ee0bd8534892f222c437849906db001416dcc7317ea333a054c2db1d2a02a416d8011092d0b6e054806905b60db42758693053a17942ec85c90f76040c61945d99e262dfc76c44eb80d2102c14280110d260a7410d92f9105a09fc1c684eb0f7638c2275c169098600b430a436d85b61a4c14e80a900d217941b684eb0b93372c5bf8ddc89d71eec2618edd16fe3c7a1b6c13f053a01a42f282db0152004414292f907ba1e9441682310f8a09fc9db838d1c621a4c3dd85d90986446a16dc0a900aa0b6c02a806901520a14008829d25f220b413f838d21d50b6e7698b7f0d263bb2081c4bb0c4e130c16d40a980aa02a40818f770d263e6c04ac5fb105227d404a410380d2040c14e83230bca37621a3c02d1e1d0c8e00885c8820702a4034805502050bae1a3816e82070bac004801102061eec61984c30c4e12ec78782db8bf627d49b181cb09d5040e77385fb26c64c1c1838cb10b8615dc1b681031d3e1a2426a8eed0636165417681170645072e3298cc0815301a416d81cb001a08dc921881101520f5c74a438185da0bcc4e941cb80d20e040e58dee870300446ec41cba4862074416829d18360c6c0e58dd885b701a402a813f05b60e040088e9487031a4c03482db0c5a3a641c08e888c5b1e943e2924310220a149db83d704623ecc2ecc00310de490c46c857d0fee319424c8ccf10ce177c2ee800508c616ec283871f0e76163a1c0c70b18650b6e175801105b50bae921881d105a0a7460d831b03960b6e774884f1e39072e1428a3705d609fa02ac1cb00aa01a400a888883970b6c03480550bb204fc3498015000621bc921881d0f421efc1fd81cb1bb21a2c51b41cb839638bc5bf8e7085b701a402a813f05b600541fb800324861e84437881d0f7e0e040efc1df25c637aa1c0c3fb0702374a1fdc015046e24cc235888e85b7015409f869300d20054001888b2486207439b82370d660b6c6f886711be50b6e00a80690e6e08dc921881d0d660c1c03480150006222c921881d0e6e08dc118821b0552306c18d82ed05e20bcc180839923c605fc14082db1cea152c31642db8dce1b541fd82da8d67262c18d8c1b1bdd19c62a58c728c5b31cc73844d98962137c9128d4d10cd015e2c2882280ab005409f806900ae01541fb884680ab1a4c02a443f868e05bc03e405580ae01a400a813f09b201541fb8f61070a3e7a02ac069002a04fc21f84d900ae04fc227829d00d2005492183dd103a08c460d831b0c5a0154055462d845230a4887405581d2340c4da80550ce1136602b8069002a04fc1fb8f9b002a04fc03483f700ae00540349243103a306c18d82ed05e628dc78743f78bf614fc2a185410aee219c1fb9224887f4d8c98385770a86219c21f83f789be12c456b409589b2170c4de405780d2005409f924300062044416883b10c6015c04a862d0d6608e45138a1b07ee3a5a359cf631d22) (q (ReplayFast.packedGroup 6 0x324c8cb404f809e04d411982b7057201d40ce84df053e130c76e81c305be00340748dd685bf3a4c4188f1483871a4c749829d03863c7a14fc233057212c415b84df00ea04d402782df053e019c744894901d2370a14fc29f07163a244948e908717219c2bf85772486207414e837118364a940db831b029a3a9216fc01505750a7e433857d0d263bb44a480e91bb908ce0228eb9026b08cc09a829f0572130c00880e11f510a7e09a82b700ea08cc027806309be00449218867102215f40708a271f46004407086931ef60e2c2424135846601140088134846708cc15b82b90c0201d426f82df098606741428011053e3d920cec07503390b7e119804f050a004403182b709be36fc03a8601033a0a7c0748cd2846701147a080c38022018c921882d103a0a1414e83dd183609fc1198a370646030a09acf4101c3018c14292f9053a2074416822504fe0b7c8f1404f809e0384078c0750565038602280e101e201147588f3d1f7a004402f87a123b630ac40240f1809e011410d9033026a03c47a04135801200440068695026a371a15dc0e90bcd0a7e03192f9053a0dc441681b7053e09fa078c06701e1013e022804f204a3ba415c8075050a0aec7bb86f50d2a453a15dc4b11eda2d240748e36809f013c0228015057601d475c90331e821a6497c904d103a487a15dc015009e0aec15c84b101d20ecc1dc8e9500ce4d3491292430c32150c40e8f23243e1a6401b91cc8773005416e8dcf1d16019c91292e310ca150c430870687670a1403192e3071e37bc37a86951cd10e3e142806325c6392a1b8c067053a1f2a15dc04501d23ae4143c28500c61f42027c287009d07e603a9024809f01140fc804503120ae40ce84b11ece3b7c1428e31009e2d9a0cec19d000d0a1e02280e903f301d40c4d03301c33d0475c86f501c103c614e9243103a4a94070c6952081011602280090a561eac070404581e214ac0708073008601149a28188808b03c4295804501c201cc0218069070a4d14431838f20f2426c23484f5271105d645d846b11cd03c629580e1011e011402183850151039e24381f881c303840fa80431ea205d407080f1008a010c1c68a5506360ca407380431f92002468185770dd242720bac0e103ea011407881750086020c0019243103a20ec1c28f51008a0e34173831b008603840788189000a428c3498fc9213a426c26182cb17721e3c70d4189911621bc09f909c81c301140218189050e038483c428780f2010c034838d248620b441d82e705ca0c9418e8d071ea201a414e83dd04fe101c15d83b3105d06260218189245a41e2132cf4500263a120c4c045071a010c04180f124860e1441d82e505e60624002826520f21e943f7800310c621bc84d846917ae0d1c21e4265870a0e3a0c4c08300b30e3c763907900b2426a0c0c619214104d61b8800681e301140218f5116fe02a684186992145028e11f83de810701840328e8480b311a427a85a2808b010c84c805901460114923804320f1011602c808f00b2020c05180690f3a1ef4921881d268a21bc0548043213641e40788e1b047e11cc5e88cb5008a10b42bb831b029e05247e440a980e6010c43d80a901cf1aa470d40a980864d1405440a381461a2a060c46b1229028e051808300b201cc021808f268a21bc4318a052135028e041805900e6010c034808f0006126407485310d26387a047c0090f55020e02c80730086020c83387b704da1a54258906520d61eac004801f01d23b0470980610ab9020e02c8083008618b413690788107020c2d483a300e6010c0b491e12136420c8ef87b709e6386c004823f0145020e02190990b5210c40398043043605a4034909b21061eac3db84f3001212c442b855d2142386c07685f50c421edc03980c110fa137202cc083011e016402180e7026a419428e906c826b010c032806f026a05f6007853081cf0164073804303ea41e2073c08f00b2010c84c806f00f2010c070829d00ca490c00187a507ba207441687ef18360c6c4c0866705e21524296838304fe060415d83b9050e039a09ad2451c25038600792451c3502a624c838e811f010c7a880590b5230f4032804324862074922909b0596386a02cc04321320164021906e80b30164041c0431ea10206001849680b3010c76386150b921534021805920f2428c313800b001201a402180830102023c70d40818fe6109c14e857f03721354063831b01020bc41c1817c811f4274380843f1f91020e14e821b103a20b460d831b05e20e0c13f82a9213a023c04184c301c2259202cc627001601a43528009053a113c02187150afa1a2402c80a903121c540058009053a086c40e882d18360c6c17882ed07060c0413f874d011e020c38582651c3a386409a873d09862632385c7151f8e16ac7e584c30e7a304a374c4c3176e27fa02cc44f043638547e1800700b20994231831b103d189e0349243103a1a941ee823f18360c6c118804320f20bb4013909d1c36130c31346a58086426a2e4c043213217242a6c68b0a9a185403480431d8e1ba400586a48dd3010c83c8e1b0f761ace261909c8d4b010c001869320f2125c851454d8c2a010c2a6868b808642622a6c54d1d82288c445906d0d2641cc2be8c731526150c01b90708a9b3d449168069060e000c92188d1103a20b414e8c1b0636) (ReplayFast.packedGroup 6 0x80c14080ff00860b7c78284d306d503fe47692c106de38e4772806d060e06b40f881f301fe05fa158c043002e40d412c800d0022005415d82b105bf3c0c5909136857744d45908f008563395c89c89591e090a7e11883dc84b3010c7c880432206010c00b903525820c6c0338258853311ac006800311aa218c2bb8d690e4908d6006823724861f1c4e9421f8d923e4a07bcd7f0662161435b82350e4604ec0ab87eb0619020e2aa820e802f005c03e40578f164afc077830f0d09005e00b804300ae020c00a800d005a38e2041c05700ca005c02180830f42476c72b87bf000621bc1fd82908107020c03280570086395c3d091db046e361c02181ff234d020e02b80170086020c03287a123b61efc001886f005a395c11b83fb04460c6c1c090e28107015c021808301ee1a5487740f780ca087c11b87a123b6274c17980f6843f1a54723408380ca1e8404191db03bf08dc8cb40f785da0c6c10f40839ca621147144057802e010c02b80150521015e02b80170086077c0b4804301ee1a4c032829d16fe08a47fc40578106015c00a801700860a46016913880af005c02181df02d203dc7fb8057036b1a4c8d34083810606d40218017050e158c62141b58106005400b80430532449a0c4cfd91afe4482041c1010086020a0c0ca510f41020e03287a123b6020c0da4151a5be166c0ac81510be616ba0a8c59b130d0406021810281ef1994074873500ee083c24a810114f9005e00b807d80863e4200bc0170086463a00bc043030206241438017001a05a410d82a916fe0e3403e8e5714aa0ca418e832506360a7422782af001a48cc0ac89b502de4e2c5c48b8f138e138c92c87eb02a101f652a83291fed005e021818103120a1c00680171cae010c22782af04360aa414e800d002205a4782829f220635e46be91a7060e0cec1a1817f056203fc03e8ff703c206e426a8321065e2aec49e84e101ee160c207828323420a44554407d80fa0bac919429f808615dc2bf9103234e13ec7fb4017801a010c72b8043002215f4782844f0d12440c7fb87150436005c34f4287802a44e20ffc69922cd06260c0804323420034008801522ce3c1489c8e57090634620c0c043231e06040c4804303fe3e340348239043b490c93e88c083ff07fc3498f9483ff15f46538ca300d21fdc43388d518ca177c2ee85070b7629320efc831233106d654390fe8313010c0c0818924f220ec4168065036a0f74880821d071a07fc17241b5a4f220ec416806502d20a741ee81b52206070e36491a4836b0b141c1827f03fe0b94881418980ca21148cc91a1031249e440e856d00ca0a7460d85e506360bb417882f30732478c14081b50d26222c43781c32272008c4ac82db1ced070e44591a50ce2469a0dacab10dce0c0a0c4c06506463c1200bc01702b2201c3a483d88303010c0c08f908213042436a4083a486207404191988303010c0818180810708e4041418180ca490c40e829d254a4662081c69522cd020e111928f23cd011601b83e1256e1dbc91383930a75010e022896f008a273c0418043008a0ea403a901681070114275804320f2010c91681030086020c83c83f70089040e08180450bf64b7c02185410fae15dc7a88fc90d12428a081c0432105011602180452131023e00580e508e608fc4b04043808a010c30082b705720a94047810301e64512081c0430c020adc15c82a50962023c27984df00e601148b8809792921362021c08f139e010c022903a811f023c4b78096818701bc34c88430cd9025e0478043008a025c79f8a891f31025e0228043011e40ec15c8a89098a450c0478015248a011458583dc811f01140478097056e0ae43008075054a030c7b892331d1e018c0ef40c3808a023c04b8601056e0ae415280c31dce130c78640c3808a023c04b80a90c020adc15c82a5033a4394261910a812f0114021808f012d02a600880e0812f40ec04b84eb1e75025e2fd829d01863abc2a0853f0752040c2bb845b0b8e001449d8ad70d72137c26487910901023e0228097011e0ae430082b7054a3e6c15b82b90c020a9400a80e11e1d025e02180450312005481d80971d06018c1fb4097802a019c1fb408f8c020adc15c82a5033a443202cd36315ae16342cb8604809f05e47f640459026016403982b300b2023c027809700b2011415b8ec709be018c6df88670afe15dc83c8fc908d607444c38e1a80b30164022804f03010166027804500ea06d47428ec300ce02a402c41b5808a01d4031805900260aea02cc097008a0adc26f807510ce15f404b804f00b1025e04b804f008a0adc2799082812f013c04b804503031acc15c4097809e025c76340a981d207ba04bc04f008a067415c84b120de018c03a8097030202a47a28f4d01d215746f040a983024be440e921f0151025e02780450c020ae4258806300ea06d40c080971e8a0eec7a9418180124b1a04bc075269a060483c4045809e011480b404f809e03c40e1404f809e01cc0e182b70572180426f84b1050e03a416f85e71dd20a14031829f0f3a1ea43e1809685bf12c44a48dd90962252403180152496219c2be8e770d2639a214fc01100c6219c2bf8fe4850f070c02782b709e63be402781c300e603a415b84f3071d070e02281c31d7108ce90a81728387013c039804501d20a1a09ac285046e)))) (q (q (ReplayFast.packedGroup 6 0x4c6e84151a3520544114c2c9002d054600b822908fe05447ea447f84522c145bf90351a86166c7fb4229a272440c582812d00ce2dfc14e8229206a004c6a185ff1e0a164c0f444798d36469a03ec8db0831005e00b807d08f2423c03ec01708b614e403e445b815a116c28b854088f31acc23f41818d3246b203ec017160a116c9b180bc802f01f400b8fb480fb01f427d81810853010c852418189f601f434e906303020ea498393630d3a01742a1845f20a6032456b41818d3a1364829407d8d2a14ec00a801700fa20c48e4407d80fa1a7400b869921bd01f627d80170d3a14ec0c0807d0bfa4b3403a854125be162c214900880fb005c34e853b030247242a6801709f61bd48078f2700fa11e22a6c69d002e436a0c0c067002a060486d453b802e456a02bc009002211e4774401789f6005c9b1845f15ae015c2cc4539860646a2296c34d235113ee24a908e892f1a648d344958d3a46a4212c3032185045683a8495001e01b43938e1680fb001408a401780fa005c00291030752448a03ec01700fa00147c883a91f6901f600b800500fa125a08ac1150849125e84783a9214901f600b8699000a01f427d83a9092e0f1428741158be20452287d1d716fe413a08ac59b0229125e00b807d000a1a6427d8005092d13ee7fb9139234e166c34a869d0a7a46648618543065620840748e5680fb005c03e800902ed01f600b800500fa125e1d480bd8d3a436a03ec017001244e434e90c300fa02f208ac53d022a1b8a00bc017092e448a27ad2c72039136600983d9248a3afa24bc69d092e005c7da90db09b24b1c82744d98d322dfc8eb44d58d2a4722264c5fd0f15127e1c68bb4817b02f48644497a352005e3c48017092a1a7424b908e892b28ec772801120e9005e34c869d092a030c9519035093e429c00b9068893f125c849838520ad125e03e90c2892b030c34e840720ae005485544078606423a1f5c40707d506360c681b91569054634e8150890b41f40068e4489030f840058eae88fb2424710800b1d9510fe21f8015001e384a21fd065001a389a1eccbf907b10c7e30f8e8900163792132c265002a0c7a213c4271bc200546f24427801a003c7a2441f80263aa2207c32b1545102e3198e9f001637da203c00f0026372a1f5ce2700163b4a1f1c3e31c8a004c6ef43e38016003c77743e19c02004c6e343df87b6390c0098ddc87b7002c0078eec87b3331c82941518b36350c96f85f30dc614f434a802502a2056c08b80ea830f49c41ec8aaa808f011c16940eb842e421c10c409b8906061c07580070a46026c90343d985e626a21e5cd3f07b90eee10b8cbb04310cfe18887b28677166c95f4337866e0cfc19d817f07962512187c565257e162c4c5830f16850ee61968ae6819b0cb406643b38aaa1a3a1c7c5550d710e2e0118792811f017c04740a38026028a0b0c67702c10e06012812686f7130c46e413d898604f21b9c37b0e5d0b0e1be849e845708ac161436f80a21dca097c4bb025d0d0e9b886c4867749ec1ed412b8b9e04aa197c6490a1d028601180a0864b1a54426405180a21392191c4c30db10c86260885a83df07bc2f3430d801e4de20aac53902a90c0e0fe801681171464045404786de011a0cdc34513590446088835107ca066a15dc2850605087601b90a0836b1bfc01b41018bfe04046e04083a5be17a42cd847d010501162a187a2802f06d400b8239008a0872130c7771ce9011613b827b1011005e1308045002e010c07b830c84c30aec130430d9e02478472942bb80c61b82130c0450086466212cc3eb1a6d08d602191a682c70064130816282034acc08d87a8808b010c0228e5701ef03dc18640f980c6102a07bc27b04ee4d02022c045002e038600c92b2808b01140708043002e03dc0168043008a003400a8e39002e011400a8011008603e207bc00d002239448f08efe808b01140168320808b011412c4053806e489c2a180c8808b010c81a80450d26440c1c291a6808b010c81a8069008608d472b81010642010c8d0801723c21e843ed800310c6490c46c881d046a010c3498045234a469c20f80f700a63fda022c00310c6011401b82bb0be6155c29c86e507c50c8602180e1231d0aee01b876f0a860324368404d8eb201343af40e181c206d6006801100860aec00b40e181c2010c81a838503690c763649156861b4b8c13885e486070be437842eb858a15a455840e181c2010c88140e18086005c07082df801a004415dce5723c23c12081c57d0afe3f9a07cd1e11dc90386021903501c201a4081800310de222c89c80270d260aea070c043206a005c034821b0206000c11a8737111608c472b801900a63fdc2168a2508c6469407c80e080a700640ac880707b2097c07d805285770b6c8d340e18d260dca00bc0e100fa010c00b903516420ac60088f0484b3010c89c40ff89c2138c2dd864681c301f40068011002a010c00b90351dca110c71c407d80fa03fc021801701c240d2024c32b0092487a070c067053a03841ee92430bca08e440e921f04b21a4c72984431e01096678384431cb1080e03381c98392487a0f9c4031e6506b6521922083430bcc0d040ff8086005c81a825901fe06b40088b211dad06b600a90e281ff010c00b903511da4b0418d82f304b200340088015056208e4111881523ee) (ReplayFast.packedGroup 6 0xc860e88cdb14b50bae190908e833316742a0415582aa16b432a819883370d1434d81590336340c31d84888197002c07280cb0f41022600e803701120bac2208a4f265d0c8684e832110524292190c1e5213a42640de830f8d36428a184c1c909864c449a7813d09da0b8435f8447091e198c29e41bd8afa130c0de42fb80de0472162c07306ea12ba15ec00b022908d62618be28393130c3be8321039108a60f2908e842308fc3b241bd80aa00144ff844d08c6150c0de845683ef222c16d41e58852417a0e7c46b001e24520e4c1f7262106a626f8dbe83470c6c4c541939b621c620c6c00f1ea9057e03983750c0a12aa08ac47311a904462a19306821701c415940fd80ba0aca062c01f1e5902a63e081c71bbd026e6d682e2808b440c24b809b008a2c140628483133a150c00d80fd0186222c6ca8ff6808b011481a809b160a006c221800700ba01c434c9139234e3e445f781c8813702a45828495002e422410d801d0906011481a8443000e01c47a4829d211a1934224844b09a21a6404d85432126105c37681951f8a057c08840a98152011481a8b05022a110c762818d25f2207490f810a8153011481a8b05088602a4181801925663e5a054c30301523c220c6c0e11e91011e023913c83030cb42c0861c82231a642cf81d508c20534325811082ef049c4ca8120828720e45bc40cd8b020332022d103160a01140628699090600748d491a70606112c8478543071a2b8c07e8ff6808b0114881412b99be4a2c5d24045960a44e40a1804502ee1a6400d80070d2a0314000821b02d23fdc8cc812b234d05de0a1908e808b423c0628001043605a48d291a90d2a01147fb40478e2a125a022c0170d324684022876f0bb6011c0268759039e05320a1cb05060606041818b7f196e3e5c41a869523c247dc8cf8a271e1104ae108832b0aee13a2085c6992125031600b918e808b011401b876f05e62df2022c037008a0b12061c83d19c502ae58a80ab1f99020e0c68036802f005c061859b0a7a020c27987b7018a04ac2304083810646a2062c0c30b36005c27980ed02ee1eda041c0170186166c29e80830a861e2434a8699018a44e40a18303211e042c8d291a72332114c72b41438f122c12085c2c90215047e00783e08217030c34c862e818b0cec061c699005a030c08f80170f5e031403984f303461f8c08587b705f6137208fc01710f60316062869d023e46b40628234823f005c15e90c681870b2406140c581860b2434a845b043608a408f86750cfe1a0433285eb1962042c17080c5094d047e11480c3002e0c3c22d81430a8214f41978559077a0654230851f0f6e047c30481e50771047e038811f1376064c1774143802e15dc2c58593035206540a180730f6e0bee29183c50fcd050e11480c3002e1ebc187845b028646a40f2c3032122386c7e2833117be426a0a1c1ef0436174c1d390771f861dac83d410b8d02005c3d785eb0abe32c43508625000a0c22062c6810186005c3d785eb0abe32c43128309000a050c30b82f103ca03141d280d9082a042a0a1c2fb028604941808357082a0fb408580d888b7005c58282bd939e068c8e742298d2a08a415e845b08be068c847445f8346005c8f08015074f0c0c7848285074d068e0d1801688b7456c114878907730c0c83a42bd84520af48e743a7a33e1b7c7fd42bd8f120c0c8464229802e08a458281a380e6068a114c0170d3a21ec86042278d42148c3f341a3802e13cc10681a281871a5401680c322461e2488141e380d240d2061c0c3201e1e247fb40c38d3a030c0f18403044e47548ad91c90d96473c00990a505fa3c9a113c4030f120c0c89c80132342423c17e8f0483c7430c3c490da8187030c00b92b30012100c1e290c28187030c8d481b12341068e25580ed24ae12f42f882e10d42162c5d7418d857a00ea0a8c255246d030e00b807309e603b431084ab108617c43f3852305c2162c2ab8461090e175435092570cdd005e1148151002e030c2cd93631f69030e061801709f63d02061c02d002e3d9c00b869d1eb23cd47da81511eee030c74a801317d1005e0a8845b002d05de23085f101cd005e0c6801709b205dc0a8904f0bfa4b7a0c6c699031a1364891418d831a166c26c8169074e1a7415480170a56113c1c681e321b20a7452a8b8b063648e41138b8f0c7e162443989070345078e5bf90da831b136434e80171fb640345bf8fce82ef13ec7e040178d3213648eb815109b21a7427d818d002e078c80e81772035078e00780131d7a491470740178d3a019400b9243103a078c61590a883c7019424f40178372005c0a884d90d3a13ec0c6800f0026078c71a92451dc1078e096835509f60e9c19683b90a2e159c11381e303c22eec5e0867708261c5c95f874f177d0ee60a8806f071a2b140f187b509e212ba00bc4d902a204b427d93290b26162c2bb80170d3a06341aa8ac907723af40098067203e0cb45da87a708be1e3415e84a90c0a18c21dcc1b90a2e004c1dc88232151145e1d385671d922b120c6c30b025a0d5415483a7031a26cc1139329171e2e0438e8b8a89f70f140a844d982a21a6426c85fb26c6166422f84a8831b0aa4185871521d6063481244d982a217ec0618017108600149b1930700760134384821714d608620a8cf91005a054424b447f801e)) (q (ReplayFast.packedGroup 6 0xb7a100c2eb04021a5c725856d10c645dc8be912d0eee06ea175c69700ce0ad477c82df850a392c617881116da45da130c69d04c10b661428811105a20ec1eb827f05ce08c41ab42b380ce0acc17c8315146e3bd215dc4c30571022604486c90567019c8bc8e4d1df60904617882684c3098492280e900ea0ab68c190331df20e3415d4261a2fa0ab47258a8904c240ca156d1830b823be2130c00d0d92460a103c00d1cad080600a800d1c6d076e20e8b84835f09044b04197802a004474f411b802a004477740e18d36035a06fc67d08a9035e06f811b220600c406f811b032e1a5c06b80e1206a0e348cc81b1234a0b6472b91e105763c12070c031032e005c070419781be046c8d4419383a2065a08dc031139e035c01883c502361eac0048073002e1a5c8c3915b239215ec827411b80e60406919830881bf037c8d040e18bfe01c495981010235037e01889cf239d035e0188017021900c634e803081a747945b640b9802200346e840a5802a0982044c011001a373a018c0310172463a02dc011001a374a018c0b922e2022406986dd00621a5c039819d0172064c34d805b060e1ebc07480a5207e45248da8f13144605ca052c031055a1b74039869707ca04b43d5800924f606742c283b9040e0bcc17782ed063608b44fc80df1b3a1b4c3aa84af09be029439e91b080b702e47fe87ab001200c404480d324f602e434b81930dba01cc597878701ae0e4c02d83b881a746dc05cc089017204340698031055a459c34d87ab001203847f6918500e60674819918300d20acc28a912c81c31eac00480730d2e1a6c93d8b2f0f0e035c1c982f31016203c90a805b115622c48c291772306392c39e8619178a090435882eb2259034e05c917c80b70d1434d824f04a205fc117837914f205240ed80d300b5035e039878705e62cbc068820905421c141408a792662035c3aa84ae81a31e1c3fd89a68173022434d810d0062080405c91a7055a1a5c2be8d792332469439e85091cae03447fb80e1206a078c16f857d24862bac68e8639085a236431b860b0a8e141c38f40d1a4f62cbc1a2878707260344179854f227102e634d80310d2e06743d5807300120f0c05c91c723a6413403481af201a1b742bf85b922b106be34d878705e604748ac854b0a6211a473b85c5248a0a1479240b98f560024039819d0d3602e436e833d00c601a43ea81ae8403022401891a10d3647343d5800900e606742be820120890ab634d8697055909860068e3a81130224130918e81130224130910281130224130916684ef44ec89a84292279022634d8261088607940188277206a0e3404491a70afa44e422991a50dfa2a4a229c0370a8647ec2294089806240d41c681e3248e116c34b80891e0a469415dc0110575116e8d3857d1cae3c1415e84538d2e466213bc1e504c201c434b8007001203a48d3857d1cae466408a82770a21110e13091a0888300540068e38885315f420c426184c2443413091710f5609840c9800900e600c48db80f30f5e00641e1869707ca0be41dc820687cb46cc8a38f111cc60a1411943c3806e15ac2b8815f058b17d4162420784120a1478582071ba50ee64089145018239821d0c32310aa484a119c23316d90c8688a91211dbe38c42be82850a21098634b869b021a03cc3d5803104c244b48be80090f5e00648c291771df2392c1208477050a1d0434187772305098634b869b021a1eac01883210742007c00480730032098429880c100c609dc4088b6d1e2d09867348e7708d247ec285826087431eac00f87ab001201cc00c8f1d1cda018c298432181e61eac00f869b0f5600240398ee922b215f4190433d800612620d7d025209a382c1f7904a8153150c3924031a3821a748d487ab003e02a401880730d36413c8c38f270786475a077d277013902a68d487ab004e456a018c69d238246a4852803100e20acc07483b922b6461c03880e9038e0e4434d8169015203bc4c5822d0cf6137c8078aeb018b018c79340a98f5602e40d7857f0642031405483ef1e550c86031899e835f37fc80a83ef202500c601891c08327079484040318d3a448c03880e90d3600c2086c1e5210500c60e39187074200c42ed8071056607bc8ad810d201e25dc196846b1ced0436807857f1a3a09f4906403180620c8408683e50c061a040c9410d86920cf40e885db00e20acc3d584290706065c0d7810d02fe13fc15086970aee13f48e4853709be456c23487e488530c6c906857d23ad0e860e3807105660e8434b9187235212b425881ef2392403c8ad857f09dd0f9627c83e48063192c01844178afa1d5c5e8914c87db08fc1ee43e58c96180a0c9c19309f90f860e483748787288c24c43bda69e1ccc9884375a6220a5409e84ed0a01032e02f80ca85d7150c2618c5e83cb429417581e520f2423c021930712de4d8c82f85431d8e15dc0428374877300248ef81ee87434acc0e885030f520f0c1d083e510490e9e29f93770a8105562fe853f0a82171c2d686510419046e29f8541023615640aa430f82b216740cc89870be216ba115c5770a864b0a10ec3450f0e0f149cd8145022e4c1c1a2878705e2185c180822b0749079684781e521320bac83c90a5213a087418791fb06eb1a5c84d421d8a86152c10e43578536357219dc2b705720cbe26f84b11291) (q (ReplayFast.packedGroup 6 0x4d3c26281311f560be419991e2814b022401180a500ea113c058837523a20be451b81c71e4102c603a860105724d3c25884c5138a3c72052c075089e02941ba8e72814b01d4300934f0572131473a82f9146e375a011c0a50046003421f833505b638a2011c0a5203a02940588f5f014a02c4011808901a601a4001886301c6334c7ad80df03d9038e0e48f6481a701a47b0800310de034c6698ccf0d363da2069c0690006034a058c023014a022407180b1005a448c2b68863015243aa058c0e30112008c05280b103924462071c0a522060224052802301c638c42b6886f0d3606be875910d0eae4482071c56d01a7222c437869b01a6444488e912506da04fa069c69b0d2e0ad4190910c8047008c05291028047029404482ad0046378c0698f5b00d2000c431872501bf150c9838f6a81a73d944148f6a80470ab40528089004602c6058856d01a61a5c037886f089e038c92b84df01bd038e874857b2225034e2b6886300d2113c07180d30d2e19f48738edb03da150c0d040e3850a3b7a058ce271c6a25bc9b193070d2e372c2bb8543010a38b2011c089055a029416c869700d2008c0699114804701a414082851dbe01bc28e84c5004602c488980e308e606ba16dc51d1c5d0b662758e34855b0294156808905b244320d0c79d0f861ef40728285146e024c0d0804085b338c4034911f21d611ac0ae42ad814a3d9c052910d011215b4445886f055a001434d82db22410ab60448e31023a15b424c911b055a07d437542ad80d2034c349911284574c1c1159362843f11ac437886312664bfc96c415da4464b5a088d11700aa442205cc47305590296088805b8112016c22080a50012057405c84d30d8105760068e54814b003400480b91caa1104269869b1ca22b8472c405b80b60054242800d002239b428e8dde80b7003400a805b0bf602940f783b71c7d02964148e6c80b700340ae805b014a147472f415d801a004400a815d03de38fc1db92570bb6137c917869b1c850576736851d037a1a6c6ee411182223d04088808902ba087c7cb934510c637a416c87250a8600dc7c742d99f1e1dec7b7415d8222057416c831d011226fc03482991be90c764df8f7d03923eba16cc15d0222022416c9345063a21bc7d0869b1bea1d5c7dd431d9efa08d47d742d98d2e0b64218934510de218c18e87250a8600dc7cc84170d363eb218ecdeb1bda175c34d8df285b33ddc34d8fa91f3606f47d9415d82220e3403486c924860b644098e9682a71a6c7db41118112044481a815302ba0c742b68863015246a218ed1a9227218f48d0415d82a60224088815d063a40d42b6886f232a10c41ab8ccf0d3646b218ec111206a054c0ae856d10c60224054d1a11cae02a401b415da35244e43bd91a082a704440e19034822302240a9815d063a113c9a68863068e413c34b8927022207b21a3c9bf005a40aa18ec15d02a6022418e8067269a1e9c4318839068e033e17c80cf23e90d1e70687250a864c1c828431d863a019c82582f9019e02da18ece011c1a0be451b8dc70a3a38220aec15301120d1c0ae831d0726454c8ad85fb0d3600ec9b143938efa07241d491ce863b1b2418e91cb105247521a3c3471cda06c473c43478d9239d20aec0650531054e0a9903b011205740a98e0b269a21bc10d90250eae1ff217ac69b201906ae2a5872482a7022403287a10f7e49e441d856d10c621bc0ae81ab05ea1b241c6914508d61c94134893311aa184c27184e10b661f4c2a8888d1126227c43c84b701ca01042f08a5902a50bd603287a70fe249e441d856d10c61b241c682e505e60b641a382f522a61a6c1c983b98afa45621c9c88b0a6626042a1806f006e3bba1a3c0650f4e1fc48ab82f588d61c9429888d5000a0d1a0d5d27900ca0e3416c81a7902637620aec08902ba0bd40d38573241e143425884c30aa62d2475b41a7834e40f403382f9062a1a5c81b41a7804e019c9a687a10f3a222c0d587bf0f860be4823851d098627fc75d850d08c603941428b490a860104049861b116e069c29942f58ada49e443782f5088a15cc231920f0a1a12c426183930d4e2d24786439380ca333c1c682d90d363c7a17ad27900ca1b241c682d92396147479141ab80ce0c5434b904082bb382c1c985730a1a130c72f85730a1a130c3799279107610c422787d305ea06ac6fd869702b906ae03287a70fba06e468e81ab116d0e4e93c80650d92204c6ed837f871a0b620d5c57f0bba06ac09b43799e6a3e6c0008f7686af396c235913e867b452c34d849922bd0c268a8849922810bae44281731c75022604482df8d3a461a159c1c71d350ab6120826180be0baa044c0890d3a43d2044c08904b31a748b340898d3a02247c1417184e61862044c69d21061a740b880890d3645c42fd9363007645f2044c1710d3a0224922917109360ab2044c69700ce02244b7890f1c920c548b7408981120acc724849b1c05080616f8ef882e31a741308201248a1a7434b82590d3645f401b876f05a60bcc1848383181e4adc3ad83c702e21fa2184c0370a8648742ed8525056e40ca12cc169071a1a6c8be80370ede150c16982f3243a176c5258259256d0b4e38682d30ba21d441bf822f0826108c15542ef8c9a1dbc1d042eb81ca2582100c6970436080416f8ef922fa2a2440142df80ce) (ReplayFast.packedGroup 6 0x235405c8e568237046c0b9c69d1f05012e0fa8023098616dc2769335095612a4043841b000a4a6c297804a82371a748c382590d2e046c0a9c69d22ed046e0a9811b0d3a44b417781728237008c0d6817b033a063c261918322e240cc34d923524f6066c8c2874b0b56078408d8fec835b05cc0bdc69d225905ce34e851d0401054e34e917c8267484c27683a082371cf40dc8581161d033e2c288cd1a5d0226431886f1231016e2318132804702240f2805b00460a1c016805b00460a1c067802300b602248d084d30d360024088d1a715c2463a067c0230562016a011c05b00460224067811102a6491408d41538012113c34b8153248a0044790411189d60442067c69b0046016c0678111a48a1a8a067c02300b6022400892451e3a3c940de8f0e80b7016c0678fb480b70444067805b09363e4202dc0cf1f22022402d80cf02223ddc2fd8fa9076e3d0456e83f68223008c067811102823e42088c0cf1ece033c7da80cf1f2204440678023011205cc7cd924502f61a5c01b876f0a861a6c16982f31f4611a48fd85c5050a3a620bdcf411f6221d474a4173819e3ea2088c0cf00b63dda069d115010a3b7a067c11101a6033c044910300ce0fdc8914111819e016c87540d3819e022402d806721d61a6c088846911aa44342be9120819f05cc069808900b6008c0bd91390006218c06786970359033e921883b019e46920d6d19908d20f248d441ab8afe15f47fc4173804605ec0b981ab01a6022401181ad00324b1c34b90410d9247240d891c4835b000c431846911aa35ac0f6417380ce022401180d30356490c41d881102e606b20d7c697236106b600c9245258e1a5c820837f1e2d05ce001886310de11a40b981ed00ea150c0d6903b23821b2401b91bc835b11a40f685430032175c51e81ad05e6049c0ac82f48357034c02d80230356491477441ab946e0bcc17c915b22ae00dc3b786970d360b4a069d11901a646820bdc05d01d1034e01180d300324b1c82286c9239e26fc8e540d380b602248db806701a61a5c8e140d3a2a61e848ee85d701bd016e069805b1ecd05c62ad85fb26c6072c1d9405b81a6008c00e805b02e20154881417181a64404078805b80b6034c881405b81a6008c34b805b01120074227911902a719340a941338a8602960018dbf111605ea02dc0d300460224099805b220602948864133a232034e044802301a604cc0b8844f003a1a5c32681530343230c8d441718112113c011801d0d2e034c099864d02a640d48d4863d0385054e41481c913fe2b4426183a11d9a18a43ba837b083a0d0a099c0d3234213ac8e740d38266034c0788f908267034c7c88f41004600747d484c3089a150c34b864d07421d8c5698fb50ef63ec2069c0890046034c0a9801d00aa463c07e801d00aa04ca0a9c0d301e24682069c02301a6054c8c7805b248620ec2618be3207624443e941538112008c069805b014a04ce001801d026611e2052c003111621bc00e89ff0986118c052844c81c7000c09940d3a36e008c044801d00ce000c34d8133239902962a185350bb64bcc254405b80ba019442990348047016c011405580ea1c02011c02301c6015404480a51c6243ac069910281c7038c02a80a5004638c404490eb08d6440c34d815309624b6442e91dd035d054e03a844f095612b42fb85010a361b54140823302231a5c88a4055805a1a6c0448023014a038c02a9103089e01d426182952622137c28084ed0daa0a0434b87f90221015671480751c5638a402a8e32826721bc0fb40e3814a4462054c4df056e440a052c0a91f22029405480231f6a04c47d440a9814a02a40118089005a13244598067227e0a6472d40b988e64662054c089014a008c05c80a900ce4d34071919500ea452c2988e6681c7218c07180370a8604c489987251ca104c630082b70d361492071d18d00ea1a5c15b84df05d646ba054c0a9235202a4033934d00ea1a6c24c833d0a6239fa054c067248620ec9a688631116038c3b780370a8614d42ed92b714960e0c17282f30e1a174409880a9227104c603a8785085d038e033934d10c6038c89b8e5504d211ac39284b10a86068478192d110960daa071c2b90962454c1348e6c8173022405280230172038c0988661232904c605c91bb01c71dec8db40b9a69a038c9a6888b01721a6c8d481bd23ad02e601b869b0d2e150c1c58c731e4a39dc05c91c681c7468403a849901bf1a6c8e640a581c6037c0528023011237a47c982f91f2e350c2bb85130d2e3e3206fc08900460294071821b1bd23e4c7c582f901be3dbc51b8b211d19038e03392431076033c8d280a580460f1405240d388d6083496684df0962034c96c40b1865e4b32052c0a50046022405880e304363ee47be8fa101be37d2071c2b9096201d407182f9026204cc6f5846b04e6218c96c413385f205c2098ca371d122a247ba40e3857212c46f88f9d1ef211ac96c885d23ba333c0a940b193e602c206fc46b05f206cc0d5854b02660fbc355824110c6217c2bc883d116247d41b08bf6816302c404480a5004601d49a6915d043e39f2058c9f30161034e3f0885c8163008c15c84b1014a01d4044806701622a248aa82691cdd02c6033934d016227141348eea8163398c24c869b1cf50296052802301623ee417c8a37056502c603a86010572))))) (q (q (q (ReplayFast.packedGroup 6 0x78609b81e0837b06f401384c313fe14340fd88dd05124dc20f0c64d0b4107760138219000e4acc04e81ac839b133425f41c3838646a20e2ceb90016382a0e1c173037a009c26189ff017214340fd88dd0cbe0d3c36181dd257a085a0dec57312e611142728be3062e1c4c0e281ea817302e48ec88f3091610da0dad1a9239e130c0d9cbe301fd06c6005812a835b009c0d641af8192425436e909e835b2bcc16180ea835306a48ec850d0ade12320d4c027098212ec246860e834f39d45a48f22814f1eec18c80a7092502ae16e80aa8337002c130411f890210c408f419782e60ff20cac363004505ee018905881c3038401140d781ae008a0b9c25b067d00c601880228117173c0454089944602220b7d0a502ab010c847413789a215bc28640ff811a0dec34a83430266107445740d18afe21b43ef921b11d2229423d853301fe14da064c023045102e601384bb098210dc27b8194812b11cc48e40838ab2228a02bc0030111008e011804b8d3a0432011c69b00ae008c0258083069a0f147cb40838106015c7da408380ae3e44041802300964e6c02b85fb02de3cd2041c0571f22015c7da808300ae02e4096804b002e17ec9b18779095215dc34b84b11f063ddc2778fa28107015c7c880570046012c7d480950335015e011804b0106015c1e281ac80af1a6c09b91a900ae04dc011804b2736020c93d8ff70d2e0d145978a790c2e00b40bf816f0eaa44e400a80c901a20b1c16686d3234104de011804b2736020c09b821d201d04de0338017260e25bc9b180950a86171c0bd85ad032e197c25892251fc9032690a80892331020e34d804b0046020c29680c90106015c0258023206a055403380150f421f6c9a2886303722b9c09b831b06be0bb417882f3070628dc8f18a590f3e0a0c2ed86110a7e150c21e872508ce09ba0aac585234d032604182910095020e09680570046012c00b808302aa03242bb858526c6475a064c01500ce03248278ae706360bb4178861705e60e948f383e704622b62064c067025a005c2fd93070ef2150c06484a88107012c1e2802300964e6c041915b0336473a041c12d002e17ec983896f26c602540b9804d0ef212a434b80830d9e1c0c8ac9025229e3ba48ab81b90e7a0a14559419b802e07241f084c3000a113446e84ed071d05ce00b85fb260e25bc9b18095074e1de42e386750cf217ba0b7c17b0a7d015e0b780570046012c1a6939b02e6005c8b38017260e3fb40bdc345039905ce00b91670d3604b400a80170bf60ea49839363074e01742a180c90cbd05be0b7804a80af008c025805702df005c8c3405780ae1a6c00b9131012a45aa02bc0170e2a459c00b80952259012e0258057231d012e02580571f21012e34d80570096469a04fc57d1a3a2bac3d0842d013e177c2ee84e10fb6119c23581b90ce5012e0b7857d0096015c03380150d2e27448cc416f84b2015e02b8f9b00ae012c011817302de47040ce8ffd0f0e1a5c81d82f3236200542bd8a3700de3c3a0b9c057009605bc0b9801500ce161446a8469035d05ce34d91be82df015c34e9170813f15fc6328aad11aa219c2a4854508ca138c2f14057813e012c02b8fb50d3600548eb934d10de175c34b91c8813f1a6c04f411b80d23cba04fc02300ae012c00a809f02de3ecc79a857d068a2cbc3c3869705e63e8c289811b1bdd05be0ce86971e821c847d1411b82de03a204fc0230236019c93d8015269a490c408809f201a4734597878701a20bcc15582cd058e28dc36b8f24813f21bc0ce857d1b5231945b985d72576126426f85430bb612a41838697013e400c2908e688237019c00a857f269a21bc4458a3d144a1a5c8e281b52385015e34d817305be012c011805700ce49ec00a869d1fda0d1459787870c2e1a5c1c182f322ee0c54725924504a23be44d382850536173202bc19d002a015c34e918480af019c28a858100ae0c6c57387fe80af262c34e91828097015c025913880af012c8a2804b00ae3dda05cc265248a109a02bc69b0096015c025811b0046456c0ce83b900ce1e843d3886711aa234c90c8d451a92456481284e309c214dc29985dd010e1a5c8a7408788e21fb4943404b8236012c05c918f010e1a5c8d0864d089e008c1588d1909a6118c2488ecd0a8628840cd8ff68173012c0438011017205ec28e8f0e82f7491478640b98236012c0438011001202e426189ff089a118c2a18a210a3a113c011819b1d4d02e60fa8f1c810f003400881a7040d012e08d80870096463c34b91b7003a214c09984c313fe017422684630c5212348e084c30bea06a4254404b810e463c043811b23821a5c34d91b70266012c7cd8ffd00ce02e42c291be8173235473084732361021e05c811b0d36021c8d3801d24660174071408782f6008c22781b110a6066c02e80871e6906c67d4817b8d36019c02d80818102473205cc69b023605ec8d38f910d2e019c2be80b8835b46a45968ff682f7046c0bd8fb3239a019c02dc7a123ba1e9c90c84c3027e0014224805b0899021e575842d09be118c043417b835a1a5c08d844f00463ea4261813303623cd41a281b30097008c1a2851d098649ec59782ed00961d540bd89a6836306c41de41ad835a046a0d9c7870f2e111c097930b093906c602e8080835b019c040417b8952035493b86d48173) (ReplayFast.packedGroup 6 0x392c61d8ef88093459c34980492272014410191a680933e2c7ca8f9300921fd2028c00f0026395c61d8f0480933e2c2a58f6e804f00b40138135006b0c0c0aa4027806a009c09a876d009224fc078911880930124013876d21e900d60f68027806a009c0288695026a1db41368045043603f401a813500a209b401392b30d2a1db4022805b206a32dc41b91db04da0e1472b894100163c0202dc035026a09b405c4051806a028410d813500a2009c02d89a3127e03c408391cd06562fcc78e8fa9036239b2083c93f01e2310c24181a90ade11842fa81ca81e302b404684c3086e17d4254405b804e086c01a805b0eda011407880fd838a4682078c0b9065600d407e876d008a016c01380f11cae250440e9243020b002c78240f19f1a394c0d88f00817302848d340a79b4239ac7d38da5014e3c6a02dc695006b00d405085d8806b0284024802700b600d455e80b90dba02a41958aa31ac6359c7258ef91f060a0403f40b98092459a054cd711ada3e1c7278efd014f002c1e5807e80b7028409a8049014e02e433a805b01e246047c08b7f2061029e02491648143009c024821b00a2029c34c86930142041436e80550266130c3b188f30a863e0c819918313f60e347f6879901520bcc0d6410580921a648be40a9a6fe009c03b81e104aa0d2c1da40a783fe012609a8303009205ba02dc6770589012605380490dba1db402d9102814f1db402d911880d71eac881405b826a0c0c0f2804900b601ac366805b157a468202dc0490216016c09a830303c9016e02d80a700921b7416e81c2814f463c094805b8092009c3d591a1026a1a4c0139035231e0e3402d8e5726fe07ec7fb83290afe29745518bb90bb60d3c36787810eb1016e78281e30092086c936800b1076061c1728ff705e60772024c05b038e086c09a830301920144024805b0eda029c0548075023a3d92054c135060603243b68f5e814f016c07880a700b6086c09a83030192014402481430eda113c87f9107220a43f488082110e7a15f4714937f0c9a1d3405485ab06aa3f541988bda8153009c074815900ee08c412a8769020e118c54540a7826a0c0c064821b00a2012402d813506060324053821b0eda113c0138e291dae039414e9101039a041415480a9055e259a0a1c21b026a0c0c0648051089e07d403a811d028501460da8050817f08c403bc23b0429012609a819700920c0c0f580c88093065c05f805b026a0c0c064876d004e086c03b8055035e06f49bf82012326464402485770b0a07dc7f94201826a0c0c064802700b6015409441bd835e06f48c99191012a39420dec42b037907de0ac81471a06074c1a8407780b6009c9638077032f016c01381f700aa3e44013805b03ee015409a8303019202fc0cb918f03f635e46be8ff701a30ca460d80d1103907ee9bf802703c20c6c1a5834f154507de09a805b089e46840a1c2b90976050c0c4c501056d02fe02d80f1017d01de09a830300ee032205fc693026a0c0c0c480c880a315cc02889e080b704d405f805a838b134c14780bb27021b5416b826a817f0c0c0648abd0142468203bd18d0856468a02dc13500ee02fc18180c90eda113c10d805b00a24dfc0d486770ea61a7c2fa877f038a050a02dc05b026a02fc18180c90eda3d9c88a8e31011e3b7a02dc05b089e02fc2ec41eb9f6610ac7cd405b826a01dc05f830301921db410d836f00b64dfc0d486770bea1dfc0a18753038b1d843ac84c30ee2197c9348738828719d42fa877f1981016e09a83030192086c1b780bf00ee113c013805b1f52130c56889ff026623cc0d6849d0ec6150c17985190952176c7cd92f71f61016e09a80bf0606032403b806703d6050c822903b038a016a0a1c21b06de0e340a18e751cda130c09981ad11e61d8c17985430f31050e1c6821b0596206c0a181ac83d746c40f5805b238507d609a8303019207b63b69102835f462c215919c80ef06bc03b80e883d739a40058f16837b39648ce808f1e0d06be05f8f91032f3c1472b808f233102fe09a830301921db405f9103026a0c0c0648693017e06268c781298856469a05fc1350606032405381730eda009c10d80b90d2617d405f84630252130c38084a911e6197c02e84df0cae1964154845510d221ac437882b107248fc0c4875d0ee2065c08b814706aa0fe41a78256832f0864579834f046206ba0c4c173070647cc0cb9269029a19a417982e5037a0a045e68188837b360c13f419788220c4c0cb4129843604d418180c9017e02e42fa8675036a029c2278027037a0864579812916a20b3c478875d0cae12a20dec21b026a0c0c06480bf08c606d405c85f50cea1db401382f3062632fc0de84150f060a5c3b0821507060fa411881eb10d621bc41c923f04420b9414e8f6483d7115c22a857709be19720e1d1b7239a10ac88c4129877604a205fc1b50172029c3b6802713fe476405f88d70bea19d40de8783198106f61cf875e817f1044189936b04c6065c05f41b5888a1af427241af8446088418d829b07f104d60168134826f3f642bf90f4826b473c09a81b5037904d68e78137004e46a426189ff0a1a2f8c46e813502664dc420e8774826b473c8d484c30f760bec36e81af1f6a39e409a8f26837b06f401391a9098627fc28684630a86461c8078a21238106f60e181bd2351)) (q (ReplayFast.packedGroup 6 0x207a053cf13033e3ffa04ac07b011e11a401280950f562b24053832b01d6030c419800f047e24c478880e51f3903ae01287ab004e025c03b820b1545030e6e98deb0026487c5bf881d01fa3812053c0250f563c4c7cf801300c60a744608231047e085411d8e64812b11a48c991910252464c04a8e5108d2009477f8013070a40d495980251f1601dc90f82310249023e01291b523162b247858013070a4b1c81b407b804a009c8a49133004e1eac7b892c70b95016e02480a100fe086c0d4802500f6016c047846923e2029c0bc90111592107c09c40a783562ec48d5408f818605e480387472009016e10d80490352009402d91f1014e1eac56480eb1f6e3ca4033829d011e004c46080bf1cf503ae01287ab08d2009c10d854b176215dc0758311062604e41ef807704aa340c51689868273152c2348a1b0e5204e443140eb8352009410b809701d60f7c161890d0e51029e01291f108d246ac053854b17620a3c2bb8aa30636340c72c800f03761c44431827b0005029e78381972355016e01280c30f56016c56480a680b71fd402d854b00ea3e945bf9042814f00947d380a71e36034603b8013053d030e8cd8747233901ee02480a100fe086c0d48025004e051c0ab8107159201ec08180c31aa6353c7bd80d11fcd030e19580c317ba016c46d883700ea106465b902680f7041c0a582f300f62f7441b8cf080f700940138eed1ef6023c7218077258e08c48149197071a01ea0a5c107043606a40128027042e025c07583d505860df403a8177056e049c02d814b09be3dec1ef81b706e1025e9bf8159012d055e89e832b0186236c13b4147804a009c8a891350186041c1848f7300ea2dfc8114129817608c46c38125a532342204bc02504324eac0908127051a0d3c5c2862b0aea171c0e9814680fb030c03e407f8142012401280270436025c03f897309ca0c5c3b78037051e0a3438685430ad6169c121878114961d6c2ed8383057e0e6c1f489b5024a463c81d8ffd078628241bc41258a6a297444580b91d4d01fe04b80a1009201fc09491b1004a463c3d58bf11f3604940338f0f00262304118823f00ee398207ec075122901fe04b80a100920624179831100fe03f40d6828f05fa02ec0ab8ff6835b06d40bc81ae81fb06b417e8ac91fe901fe012807f08d206f414780bb15460c6c0d8821b234a2ec42bb8d0304d6395c16a800f03e203f20dec025036a1eac0de8231047e01dc6ec81971ce906f623491fd063606f47918e950a962ec40338ae50aee340c6ec41bd802602e41ee886314363ec20dad1a5032e3c1203fc02500fe46640d8c7ab024901fe01281b1046208541408f171b36365c8cc87ab1f4601dc03f8e6883633c5c8cc80130f56221a0c4c097014201240128217275608c40c481ad08d21bdc0d7d00b032e3a9a0d6c1ad02f2400a0d6cff51e02067e00984028313028401282170092009c10d81ad01d60f541be81770b22052209cc4df0271055e92b84cb16f504e625c8002824b495c1b39393076d025e0508049004a009c10d809712e6139418b876f006e0a34118870d0ad61cec2d382430f02292c3ad8383057e0fa44da9139078617d418586050442481461b881506521b6c45386ad1fc5025e0508049004e453c8a2812505e6025c7f283290afe47f4171823f047a20dc8ee87db23b62294474845d0272306c23885070c8a055c1b284e6812f009c8a78025012e08c411f80bb042a44e472087ab0475025e179802723fa0c6c0c4883705ca0e0c1c69025012e44e40cf81d303aa079a0c4c21b23b6088489c87ab0615049601380a1228a0124012821b042e4eac0c482311fca0ca4111881d10361f7c90d88390afe04ec09c93950a6e0b9c0db814f0a86176c1c181250ebe2abc1e84189a756009410b81ad01d60b0c1be81770d0e19dc2c884ff031244e20d6c02504320a349d5937f02b20d3c0908127170a074c1a5862b029615d20d4c4e5062e1dbc01b870d0ad62df4121418780260f72050c0a1004a061a0cbc4690a96004c05c87ce830f1eac8d040b980c6004c00140a1a2fa009c8d080a1017201bc8a98fa9208a01940be92451cd902e6013802522a63ea478e9045134a207441d91970462091410b40498092139418b815501720124272831712e6468435d870f0e1a15ac1d18a6a817301242728317017205563b786bb0e19050e01391388173009c34980b9234104d6009838482570c6412e92450475042e009812a8093012408580250f56459a087c0272259042e02480250d26042c08787ab231d04a67fe82fd0806004c787410f804a1eac8d28747234d042e0139139020f00943d540fda06a078c9a2815d111611ac549878f1cad025e038819303a2043a02dc0c30931012601380490d2603f404b8f83225a461402d8202812f1a4c01380971eee3e6c0128fb30fea152c7d840978d26042c08391bf16fe40ec15c8075056e12c426f8096820f019c14e802502f2041c19587f50afa080c21a881e820f1a4c01291d3201a152c0948439020e39da094c4df056e495c8268f250026288c0ae888b08a22a4a085c027228a0094013810b16fe030c0fc84988217009c8ac410784ba2b2403b40fd804e02e60508fa9239a2dfc82240a18c020ae403a82b7264e140432c86752591012601280270092468202dc00f0026) (q (ReplayFast.packedGroup 6 0x86c164849b139e005c013869f033240948758f7713f63f9202dc02f008a0b2424d89cf002e016c19290f51f062dfc819405b805e199402285fb26c61e2c349806b004e273c24d857712de0b2402d804d0ec64c1c2a1802500f6407476f8f672242004c344822b1fb211ac0958e3080f7126c03d8e951f6604d47a0407b89360a7403d8eb9209a004c4c4840309be01647df407b871a2dfc8e98f250f32004c17992f107b901ae66086530c81016e87591591eee2dfc812404585920112028c5651581012600b80ef07a50116022802f002e459a022c02f002e086c022814323421a7c0248dc11a86150c2bb859d22063fdc8cc82fd010a3c12024c045028600bc8d0801704361a7c3329103233240d40238f0527560a3c17e8ff70e6a083c98c84cf024602ca022c02f0cca009c0b98045227246848818693234e014420183851fee40d439a820f1b82350c3a786e50a8615dc961846308d61b1c12e8e56808f004c04440458aca139418b8cea805f0b24017910d0592016c024802f004a01ac10d91190d32011c7b38045004a13d48814045804a01ec022911f1c6244842a58ac907123b7c0688fd8808b0114714407b801e01a43d388b124321e848ed83dd183608c410b82f3223e44842a5871b1525016e164802500b61eac03e405b80b60124017807b00fa43d45648025043601fc27283170ede00dc0d482c10e1a150c396872b0486445476f8d03026e021203fcf6700ce445488f8edf08d2004c0ae407b80b60124017807d159243d4349807b02563d9c8908d2d1a563b7c7ec80670026027a03dc07b0d26447c71884a1224101f6017910280f7139418b815480b700bc88c4049805e009c16490ea805f00bc02482dd004a016c03d91df00fa46dc7cd828f00fe132c084836680ff464c5bf88c5206901f6922804480b700bc012807b00fa016c3d58eff23264acc00983852069016e024807b005e01f47cd805b00ce0b740128045028246fc195810b16fe3aca02dc02f00f601f402d8025231e46fc1c292c7207501f6013914480f71a64024405b8026003c6e940478d2a06a2017c04900f6011c012802f02f21eac02d924500fe01f434c80a880ff0ec433b860103d101f6033811a80b705e401287ab00fe1a64047814100b6004c03e405b9d023a745bf8ea8805f011c0178027014d00be03d8049008e009c02d80a10f6e03b434c84f30bb617d40738461005e02442bb8401070214dc179888b107a0b8c67886fa8143009c02d814104360c2c7f28329240a0e34812405b80b61edc03984db01da13cc2fa822680b71a6402d407b80920b7402280470d2a009401380a10156477c34c80a3001e01ea055c2dd008a028423f869900f6001c038903500020e147fc407b80f6080c0f940a19fbe38e4201800b01423b92054c07d001e37f2053cfe505fa454a051cdf905fa3952050c2fd226d023e319807d00ff019c0318e8080fb490c40e900d243e3cd202dc05b00ce018c744405b84360c2c8ac832b044a20748ed9243063e39041d78ee8808f012416e8025004e001c02d91df118a01bc81a80450d2a011c34c807b16fe21dc1c2407ba33a39647ca800f07d9011e7b78b7f008d016e03d8049004a001c013807f00b61eac96380a100fa1a640b0808f05e63c941958cf1106e476c60d8e9480fb009496387ab004e1a6403e80a31e490286024802500f601fc02d92c70f56001c013801301421a640b0808f05e60c5c053820319e220d44548fa312ea3ec2053c013014e4be47d940a790760b941c6904c8143004c012805b258e1eac003805d0d320284051c203070a3d02050c0130f3a1ef473b8fb30146471a02dc2dd008a11fc012800700ba028495990350d320e1410d919d1cb211dc02d815d035246aa050c2dd008a11fc921881d0d3202847c68de912823e52050d21f07ba467411f8e5880ff01ec01391390092009400380270f564b1c03f869902c2023c1799159065633c441b91db18363dda047c159004a027409381210c564d4a03fc027043600943d5830b258e001c02e869900fa490c40e8225065645447bd82cb1c8501f608f83df16fe0c7a03dc6950091016e1c291a2809f003c05740498092009c10d80a100b6013c0d4807d225245d48b79173065620cc03d8e491fd6458492280ea80fb086c02480a1009e06a402d8025004e023c03e807f02f23fc41958ac90f563a84798809580c6042a03ed12b225e44c47ee832b0b0201f2047c21b0092028402781a900b600940478095014e009401387ab159202a404b80770462082c2078efd030e3e1a054c0a906562fcc0558833001e080c7c240ab9bce042c6e740a785ba086c8b4916b10660cac72384e926fe05642bb873e812b45ec19591630f563dfc564806702163bd2047c0272262449c1958025004e1eac7b68ac904063b8c075800b1c6d01ee20182fd00263bca027c05b22e2016c0508049004a086c027897309ca0c5c3b78037051a1c342a1856b0b4e090c3c08a4b0eb6176c1c182bf07d214d44da888b107a0b9c1948fec809f016c050802700f644b4027807f9fd20bf4538840280f7012402d807b22ee00948b387ab15923e0c8c18ef900ce152c00988e507ba02fc725407b821e016e0508049004a086c03f81a900b601ec0478469012a02ac551828f014e3ff42c280cf04f2) (ReplayFast.packedGroup 6 0x44009802f006900563ec8418802746a40088e7900f600bc009801500321eac7da83dd00ce08e492191c9102220743498c1b23ae0cc4807924502b24b1c01d8f26802721ec06440118072473c0098049004600e40088e6d0036001c011803d00de0654011824b00361a6c9b6929d10e20a5c117841500ee0d4a01ec24b00360eac34d935724f60c14048821705d200f2024c039002201cc0748e6c8073004400980390062008c4e78011002600e4011807301d239e201cc2c900222b2400980391cf21a6c02486970d3a1dbc09880370266150c73b8e411cd2392c02a91fb1cc101260098011059200e473c869b0092130c4148029089a1a744ff854308c639dc73081bf1c9501260098049049a004416480390d362b2473b8e751c82013403c8e60809b39a40e0869d1c95012600881070026004416480390d362b24024804d0d2e01e61e28055802e37647208e4b1cd2011c705404d80261a5c34e8e771cd239d47308e4b03823902024c01300220b2401c8e790d36130c41480290d3a11344ff8af315a201542a1811708c60bcc34b849d0cf2146404484a90dc6176c72580791cd239d49be8e6080732b2400d824b253a085c01c84c30dba113408b88508073092c27286970496006c94e8289042e1a6c9b6869d1592012401c814126fe020c02680af0636026c1f887610bb6028417987ab0226027c0568f77228a45648a78fe506ba4092057c14105e61a6c1178ac705460fcc3b0823b0bb616ac050809f015a3ddc8ac8fe5204a275487540ad88d246c4801904100024452050d0f5100644b48b880011fd9027e03c809f109225dc886409f8226400c7f281c11ff901e68df8977201900e634e849b00710126125801b042e1a6c94e86970d3a2b2403c83c5007303a402480391242045c29e87670a7d01e68ea915b2246092c00d821705e61a6c8e092c70a9601e48078bbd0002413204ec08f165e1e1c1df85bc81370f541a4834e810f16f41a78b8280234684009869b1cae004412c4079a53a0a2412580bb0d2e006c9bf8079076900468d380110036092c34b929d042e02ec8cc828905e60b24881937f09ca0ed48d280791fee1614196809b083101e6125801b00ee05641a481d9028901361d6803c8023469c8d4844f0062035c011810d069a49ec8f08f050022013412782ed0c2e0272026c1e324f60c6c1168345066e3fdc07d858513f22eac46a8005184500ee142807900320f5c104823105e6076c464401d8afa15b446a88672576319446d846d09c6177404340139c46430c43d8e23003a004c857401d8076433486990c321b6063c00e864d098648d485b844d08c6150c51084371f9e17d432f89870cb212a2009d0c3009a005400980c915923b42026d0c30282436c869803b219a02147ac806721864d34445804d0aee489442c84b10bb612a404f82d11f9d027e2bf8d95216e1a6486c40858a86152c050404d9526027c299403ba186434c86d80171052126c2fd804f216e42bc80c83b71da2004c05685410a7e15dc2a1808521a21a4c01d804d0456435c3b883d108c60dcc0b1858f04ba097c0f2817f0d92170c85440ada1a6430c86d8829215e17ec1db8ed10026126c80c8069002e42dc0398387263d02ae8b6830320fd02a625693910955029e40b84ac814722e435740a1806e435a04fc77721ad023605680ff052a0e54046405f813e3ce402f8eac813f01842c3409d860205fa04bc00310c623f464688ff22dd025617f8338812322d4178408f87320d041784089a7461224225408382fe0d3c0a8407d84620e3467687ac80d712944148171260d016e2618252809f00141d4402f859201f4017806a8073059401c402f805e016a01cc67f010500be5648039004a1eac0178025201e3ed419480951e4d00e6012804f00721eac0178077258e08c4187808900263a6c7968b7f1d7902261ee809080ff02c4106404f809e00bc01287ab2351013e027807c80a302244b9878b257e01441e68649276a18945648608809f01ac03f802f1f6a0a7403391c9009e39e203fc07f005e00940138693012e023c04e840f16fe0a3c7d7409d959246b204bc3e30a1e02467a183851f75023e564903480ff00bc03f91a8811300943c58d2700a101fe01292c6808b01145c24039859200e401791c0807300e403ec02f00f7009c8ad4039807201ae0179122807300e42728231062e25cc02d802f004a05e403d806b0f562b2475581871e6d01ee01c805b102600943d584e5046200bc01383e307ba3ed2035c0e900ea027201cc02f004e456c01780392246016c0178179201e016c0178027248a01ac8e7403980b600bc891802f004a009c8ea8ac90f560f8c01c8e790a9647247da806715c900e63d581790d2a39e401c8f891d3611ac05c85268073152c033934d04064894445886311a22a4c29a92d7081a16d431a860d08ea11ac6b9803880d700943d580e9012e01dc93b933712ba1b0c53e405b805e46a2022c1670cd100be01780450592273c00b805b00d643d424d85fb002e086c34f80170e2a06644028f8313f63fb2035c05b005e01142fd878b12de4d8c1648577260e15642a18665004a01ac069801704361a7c1d4805d26c615dc4b785fb033216543988cc10c0a2b5c26f845910ce21ac4378013107248fc63a8ea680d7016c01780450bf6)))) (q (q (ReplayFast.packedGroup 6 0x8543828005059a12bc0eb86d2807f006c02984cb00b2004c01884bd00320044015803f1f3601cc02780dd114236f2027c0110056004c00d8053097a132c02781d900b200c400c82a126e61dc43cd817e809f01cc06d8db1259d00fe009801b00a60044015869d09960164787806100620224258801901ca013c0db8057007e053c0a2831b0f4e025c5a4883906ee43aa01fc011007e0104118867d2456084a02bc0611299013e009801b00a6132c02c8f0f00c200c404484c709620064036800500ae08540a78231009d01b60088f0f00c2022425785db0f4e2d243f882750305015e00d8031003e00149c08215048e4cbc369877102fe0d2445181490b8e4d4a029c0130032006c00e805924ae12ac254803101123c3c00280730bea4e0410a869b0d2e1b5436c8231048e1a743b886ef02fe1a1c1a485a50292053c7cd805d009f0044072894d007d007600980190036007402780310daa03546de401d803a1eac011401d842a1a5c36a82471aed004e00c8013003e006c80c801d000a0174039806f1eb23b4402984df0946489c86b806d00f2433400b93070a86015a03cd0af0022002c072854b0f4a032c13388590f8a05b4138809280db006c008800b002620a4224844d219a118c2a180830101014e0088013003a01bc768800b00ba001400c801b00b2433402990af0986113436a84a909da257a029c01300a6435c2a5885925aa4892029c0530035010e8578011001e01b200ec3a90032007c00d801d064601ec0218011002642bc0079019219a006c76880610a6242dc04284f30cce15b47ac40438022004c857800f219a006c04288ba803b004c866801b002200ac3b790d7003a495c988847d10ae42ba00ec01300361dbc86b9019219a0044015801d076e12b49a7847d1da212c4857806104d2186485b856d09e63d6200ec01b0bb60474009801b0ede435c8668011215e003c2a58535008622048f581bb00f242da00cc0130036007400b8829260e01642a184df0032015e00890af087242da00cc01b003a016426f801926c615dc98385431052005c037805d0d2e02240088057229e0454896405780222b944339176803b0064037807300fe021c04486970d36017400f8057228a35146a48f7722b2453c812869d003a44b202bc01f00320174039806f000a01fc01186970036015c043808b01120a040088095207644348d88f9b071a11dc047819a812b01cc011806f00ba001400f801b002200ac04885430a9601f401b8fb10866069a048c697002214a4431843d037611ac0a9407d803600442a1854b006e3ec488f904b00fa066a047d28b0f59022e044801b00223ba47878f1708ee057457287771e450226008800f00163ba2043c01b00e6008c00286970d3601bc02e801f002200ac261869d13fe2b44226849d08c6150c33c84890dc6053c08b8af30462021c0058f0f1df206fc792408786b2004203fc01900de017400280130036004403f84c313fe11342318543219a3b44005808110b21a542ed808b0951020e49f80f08103029485b407f80264334008802b00260064037847d00ba1e748f590af00fe42dc34a801b002202140dd90d080ff006c008846b010a10f203cc69521a1006600f83a90032006c144811d0062004c00d8011005601e200cc01900f70ea400f801300362b24018801100560bec03cc3d9203242bc8668077a68a02143334019a4620062036c011215e14c485b4057811e02541a740358a6245c200cc29307820f3c208801f0036004401583a900621d7c2fa85ed0032057c343935d054e037406c8a7f006a35dc36840358f2a1d6a00cc3a90026007c018801b002200ac00c805f006900e6282801a806b032401882812486204410280350d261fa43ad4035802200ac145401f8072007c16e803500ae430c01a8039080e01e202bc0310322035a02ac0f7002100d601c801b006a01c4852915b09864b34018807721b500d603a8039003610c401a8013093601b201ac039006a00c403c90da806b004400b807f230d007e01c801100ae01d40389123214a015400690db046e01dc8ad801f230e030401a401f802200e4852800d078a470402a90db046e01dc8ad8695258e1a648e4801f23ae11dc7938741050a47540d187cc80f3004401c80f7214901de00d801105f603e4793407180ea006c009849b057601b654480310079015e8d49103165a23b41ce84250072032495980710232064a02ac3910045013614c90aa808705d4008403d89360044015847d003642bc86680851da206943334039804a001c01c802f00ea430a01cc0050072006c01e80430692021a024c01108e6000c0514043807a001401c801b008605140e980868087053c01e823100da01c403a80111e0a3e4400580e5007e1efc1d7403d80ea001401c801b042e085434d809b069e1a74117892d07ea0f9c1f991a9022e1d840a68dc1031617e407a85a4807348c400283d50622056c0908185028900d6408881d0e85006e01a91a1239e004c86980390d2e470c275801b22a500ee4e78022807346848e7801321a6004401a91b7006200e48a989a31e3a1a6c0058063010100e68d091cf0026434c0088035001e11ac19d904500d223542be80de806b46848e7801322fa1a74869401b8022003c46f805d00ad0066004870103dd004e01780428023) (q (ReplayFast.packedGroup 6 0x384006400f802a007401280070022459c89c918f001e11ac2168ff6804b005400e800d00221a5c6a18dc1233215dc8b391390a86063200ac01d0342006c00e800d000e00440188029004a134c00a916d232a3c2400587a10006477444584d71ff5005600d801d004a134c006800700221a6c00a919322c23fcc77f86970b0a0af48c54015801a006c34d801d004a134c0188029000e004401a8543006e112c231869700723fa4877916922d63bc48b1832d0b02002c00a4039801a1a6c00381ab0022041446a40358072003400d869b003a0094269800700221a5c3bd803508e63fd4780800b116d00e6006801b0d36007401284d3000e004434b877b006a06ac51083971d4500d60038fe921de45a48b588eb22c50096006803100521a6c0889166803b003400d8075003a130c02d92cd00610076006801d004a00d40129186806b01d4008802f82fa456a012c075000e006c008849b056e2a2409884df0d3600940be802f1fc23b9c8a4800b13e100be00880070056040c433800b08160f6c775832d0df1009600d849b00621a6c15c84b102622a2403a8007002200bc8948fdd22623b8c0058025030100be0188011001e00e401780348073004400780070b624892017c011001e000c3d392250c32150c8c480250199007603a800d000e006c008802b005e126c15b82b9151204c426f84b107d61a6c00e8fd321e2438487b840521f1007603a801102fa007457590e4805f004487d817d21d9007600380111fa20cec7ed400d80720074006802f0082006c00f807500b6010a020c01f21b600e400e802f001a007c003804900a23f3c00d8ac9003e42dc76890190082433486c88290d2642bc02390d080a3007c8544049803e013c02490a8809f001c00f8fce809300e400e802f001a2b2400f801100921a4c85b8ed121a215fc15e404980720074006801f21b22b24020c01f00223b4480c926d007b0e3405a402f801a2b2400f800700223b4434c800b005e40647e790a9093e4362017c01f21b6006c03a82bb0079003600f90db00e2007c80c801f001a436c00b90cd000e006c7e790a90002020c857400d803e42dc006802f008201d4008801f003605f408e90b28083007c80d402f803e01c480c400d803e42a400f80071f9e00bc1c6800c807f007c00d8829219a04fc00284d6801b004400f801b03ca003405b800321ae218c01b85430e4a22dc8578829219900e600f90c3006700bc00f806900c63b4400f801b15124062017c01f21b5009e00f80c920aa03b434c80170bb64184556817a803f0154017816e8013040400d4007800e002400ed1a921860c0c017908e803302ac85a4009803e001c34b80190022002489c800f206a46648c780690039006600880070036006400480272272003c8d480bb04620a3c34b80172462199402e8735041e133c36a86db233201248b340278f5e008a00cc009003e022400381e300321a5c8cc801d84b2004400381150afa11e200cc01f000e40d40048f052272463c00b869722ce011c8cc4009805a009c0038009002700c48614009803e001c00d801100522af40f18f050016430c8c7869b234e038c5829166800f006c008802b0026001c00280090986113456884490032007424e80330d6a0dea019c009046a006a00ec01b09861a0433c84ed0a320dec0e48a988033006c00484c3002606ca004c00700de01cc00980111f6a022400480230192102486d40098026002401780bc8013004400c800f000e01cc009806f00ba04b47da91871e4e36dc6dd80088033004c8ad40098022039423587a1000609a40cd8dbf0f7e218c25984b509c6010421e85bf06d219aa003c013003e006c00880191f6a00748c3808d000e456c004904f00ca000c431803309620c3426a40338036004c00e9187002e007c01c84ad014e188c01986d90d2a2152019c6d10035007600c8013003e006c227801d22b6130c98880a90a361a04097813d0ac2029a00ec44f0022004c00c8fb5003e073c40e801d095612b4054851b0c961a043038033004642940ef90da8067006c028864e803b00440e7881d08d6003c0098019096210ec42e92310f7e47747da8011004642941fd90da8033004c00d801101e6456c00c8017230e007425884bd1292137c257873505c1007600980110032005c8c380f322b612ac256865b09be0b8421c858d1ad1006600980f322b6007c00d801100561eac00e84b1098e014c86d802f214a08dc019918701da006430340338022003c23582f70875007600980f322b6007c00d8011095a196c3db80a7230e188c0e788110db21b441408855003a1a5c86d401d802200bc5b390a4803313c43dc401380360064009803f003a130c41486d5006213b401986970ddd00fe0098019003e006c34b869b244e2ac4607932f082a107416b82cd134e0e7a00ec0130032007c01f852b00622b24044801d009e009410c82f300ae40943d890ea80af004c01f852b0062009400e923100ba1eac34b804f1592022400f80110116024403e854b08ee471200ec01d0946004c01f852b00a748c4018403f803e006c029803f207617ec1528058807f006c02984cb007e128c1d48f0f00c2004c00d84cb0946022434e8035806a004201fc013009e1a5c01f4035806a4512027c01b002601640188019165e0eac04e8787134e) (ReplayFast.packedGroup 4 0x6007800d003a0384003801b00222b2434d800500b600040128069011205f492190eb1fca00f48ac40258036016c5648025002205f4812402580c63ae2000c00515920d6c00f88030036016c00390f5071a44b47f6800100490016002800700e601747f6801f1006004456480291eba3b5400580208053004434d8ac9071a00948c28d2f106e20e43ed888307fe0c9a012c69b1592009441d8d2f2309009600d801124862ea40058ef310523b8a002c011000a006c34d8ac9004a002c0448f25098601ac5708f0e804b0094008800500362b24003802b00521ec41798217043209241468044805301cc02e80071dbe3f640108f66804b2b24008802500163ae2012c0110d2e017434d80070f4247747df904d208211cc0b5401d801e00340708ac9230e00a48278007201e2b2406280251f6a01cc00e40298022002c793402595923c9c010c7a10f9206e400880e504ce031c26f827104f22d2496a8a58803b006c008805b005d003e006800f003a00840708ac90189008602e849b00a50076010801d22cd00860038ff6803b0074007806700c60054006869b1e0a3e5401092b2803b003c0b48011003a11bc881832d0b0a019c13e8d2f08421a4441b86430fb6139c04c813a803b003c0b5886b107209f46979102801f007400791a8802b))) (q (ReplayFast.packedGroup 3 0x1a54346400d803e0004003819d2032013c008800500560f6400690cd139e25bc7ac805f001d003600f8005002200ac1ec8001000e067480c804f001a0174039806f1eb2003e0108ed0801b007c8578005002200ac1ec8001000e067480c80770035001e000801f0022001c8d482c9001a415c85e8017069a00b400c81e3009900360258001235200440fe8031002e0d3401681e322ce0a6489c40078a56007c009800585920006006869d000200340038011000a003c34b919922ce440c8d3847310923fda007c2f30002003c00d80152756078c002800d000e004434b9167234e466478282bd0b0a3fda002c69b0019) (q (ReplayFast.packedGroup 1 0x312000c005000e000401d803080030004003819d000a007c00d8011009e406400682fb00663b4400588830006490c90c886f102200fc01383d7216e) (ReplayFast.packedGroup 0 0x28007003e004400090db0062008c00b8073230e00248ad817d1026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36168 : (runProg 6 (evenMask 217) (s36168,get4 s36168 0) p36168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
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
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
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
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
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
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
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
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6659 := (m.poolC false [51, 54] [63] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 60] [63] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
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
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h67 h73 h74 h85 h115 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have good : Claims4 f s36168 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3462,(R Z7383 u54 54),(R u1 Z4 1)⟩,⟨Z900,Z5066,Z900,Z900⟩,⟨(R u32 Z1632 32),Z5768,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2341,Z6783,Z2341,Z2341⟩⟩,⟨⟨Z258,Z3697,Z7532,Z258⟩,⟨Z1095,Z5179,Z1095,Z1095⟩,⟨Z1847,Z6062,Z1847,Z1847⟩,⟨(R u112 Z2478 112),Z6885,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z392,Z3882,(R (R Z7707 u37 37) u54 54),Z392⟩,⟨(R u74 Z1336 74),Z5290,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R Z2028 u119 119),Z6380,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7010 u37 37),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z643 u9 9),Z4863,(R Z7789 u54 54),(R Z643 u9 9)⟩,⟨(R u96 Z1458 96),Z5521,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2205,(R Z6618 u37 37),Z2205,Z2205⟩,⟨Z3250,(R Z7140 u54 54),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3509,Z7446,(R u65 Z67 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5091,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1651 96),Z5848,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2376 112),Z6808,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z283,Z3735,(R (R Z7561 u55 55) u119 119),Z283⟩,⟨Z1180,Z5202,Z1180,Z1180⟩,⟨Z1899,Z6134,Z1899,Z1899⟩,⟨Z2628,Z6923,Z2628,Z2628⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4751,(R (R Z7728 u55 55) u119 119),(R u74 (R Z506 u73 73) 74)⟩,⟨Z1368,Z5311,Z1368,Z1368⟩,⟨(R u112 Z2070 112),Z6498,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7030 u54 54) u61 61),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z671,Z4906,(R (R (R (R Z7808 u37 37) u54 54) u55 55) u119 119),Z671⟩,⟨(R Z1514 u85 85),Z5571,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2234,Z6665,Z2234,Z2234⟩,⟨Z3319,(R Z7157 u61 61),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3566,(R (R Z7475 u55 55) u119 119),(R Z163 u3 3)⟩,⟨Z1005,Z5132,Z1005,Z1005⟩,⟨Z1749,Z5954,Z1749,Z1749⟩,⟨(R u48 Z2408 48),(R (R Z6844 u55 55) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z309,Z3828,(R (R Z7607 u37 37) u54 54),Z309⟩,⟨(R u32 Z1218 32),Z5236,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1955,Z6252,Z1955,Z1955⟩,⟨Z2672,Z6948,Z2672,Z2672⟩⟩,⟨⟨Z548,Z4773,Z7748,Z548⟩,⟨Z1398,Z5362,Z1398,Z1398⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z6550 u54 54),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3077,(R (R Z7078 u55 55) u119 119),Z3077,Z3077⟩⟩,⟨⟨Z739,Z4948,(R (R (R Z7829 u55 55) u61 61) u119 119),Z739⟩,⟨(R u96 Z1547 96),Z5662,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2259 48),(R Z6708 u61 61),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3359,(R Z7306 u61 61),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3639,Z7499,(R u1 Z199 1)⟩,⟨Z1035,Z5150,Z1035,Z1035⟩,⟨(R (R Z1813 u67 67) u97 97),Z6006,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u48 Z2457 48),(R (R Z6865 u55 55) u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R Z352 u67 67),Z3860,Z7688,(R Z352 u67 67)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5262,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z1984,Z6314,Z1984,Z1984⟩,⟨(R Z2865 u55 55),(R Z6991 u61 61),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z600,Z4807,(R Z7769 u37 37),Z600⟩,⟨(R u32 Z1420 32),Z5401,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2170,(R Z6584 u54 54),Z2170,Z2170⟩,⟨(R (R Z3157 u117 117) u121 121),Z7121,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z771,Z5023,Z771,Z771⟩,⟨(R u32 Z1581 32),Z5703,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z2316 u37 37) u61 61),Z6734,(R (R Z2316 u37 37) u61 61),(R (R Z2316 u37 37) u61 61)⟩,⟨Z3430,Z7355,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3488,(R (R Z7391 u54 54) u61 61),Z35⟩,⟨(R (R Z908 u17 17) u50 50),Z5070,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u32 Z1638 32),Z5776,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2345,(R Z6788 u54 54),Z2345,Z2345⟩⟩,⟨⟨Z262,Z3704,(R Z7539 u37 37),Z262⟩,⟨Z1134,Z5184,Z1134,Z1134⟩,⟨Z1854,Z6076,Z1854,Z1854⟩,⟨(R u112 Z2482 112),Z6891,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z404,Z3886,Z7712,Z404⟩,⟨Z1340,Z5296,Z1340,Z1340⟩,⟨(R u48 Z2038 48),Z6392,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2991,(R (R Z7015 u37 37) u61 61),Z2991,Z2991⟩⟩,⟨⟨Z652,Z4868,Z7794,Z652⟩,⟨Z1478,Z5534,Z1478,Z1478⟩,⟨Z2215,Z6630,Z2215,Z2215⟩,⟨(R Z3262 u119 119),(R Z7144 u61 61),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3515,Z7451,(R u65 Z71 65)⟩,⟨(R u115 Z969 115),Z5105,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R u96 Z1655 96),Z5859,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2386 112),(R Z6831 u37 37),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z292,Z3760,(R (R Z7584 u55 55) u119 119),Z292⟩,⟨(R (R Z1197 u85 85) u119 119),Z5208,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6140 u37 37),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2648,Z6930,Z2648,Z2648⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4757,Z7734,(R u74 (R Z510 u73 73) 74)⟩,⟨Z1374,Z5333,Z1374,Z1374⟩,⟨(R u112 Z2076 112),(R Z6516 u54 54),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3032,Z7034,Z3032,Z3032⟩⟩,⟨⟨Z695,Z4912,(R (R (R (R Z7814 u37 37) u55 55) u61 61) u119 119),Z695⟩,⟨(R Z1518 u85 85),Z5576,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2238,(R Z6680 u54 54),Z2238,Z2238⟩,⟨Z3325,(R (R (R Z7163 u54 54) u55 55) u119 119),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z183,Z3591,(R (R Z7482 u54 54) u61 61),Z183⟩,⟨Z1017,Z5137,Z1017,Z1017⟩,⟨(R (R Z1761 u97 97) u114 114),Z5970,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2428 112),Z6849,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R Z322 u3 3),Z3832,(R (R Z7611 u37 37) u61 61),(R Z322 u3 3)⟩,⟨(R u96 Z1232 96),Z5249,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1959,(R Z6274 u54 54),Z1959,Z1959⟩,⟨Z2774,Z6960,Z2774,Z2774⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4779,Z7752,(R (R Z562 u67 67) u73 73)⟩,⟨Z1403,Z5377,Z1403,Z1403⟩,⟨Z2141,(R (R Z6555 u55 55) u119 119),Z2141,Z2141⟩,⟨Z3092,(R Z7087 u37 37),Z3092,Z3092⟩⟩,⟨⟨Z746,Z4969,(R (R (R Z7839 u55 55) u61 61) u119 119),Z746⟩,⟨(R u96 Z1557 96),Z5670,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2273 112),Z6717,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3384,(R (R Z7316 u55 55) u119 119),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3645,(R Z7514 u37 37),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1039,Z5155,Z1039,Z1039⟩,⟨Z1821,Z6018,Z1821,Z1821⟩,⟨(R u48 Z2462 48),(R (R Z6870 u55 55) u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z357,Z3864,(R Z7692 u54 54),Z357⟩,⟨Z1281,Z5266,Z1281,Z1281⟩,⟨(R Z2002 u55 55),Z6326,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2882,(R (R Z6997 u55 55) u119 119),Z2882,Z2882⟩⟩,⟨⟨Z618,Z4824,(R Z7773 u37 37),Z618⟩,⟨(R u32 Z1430 32),Z5406,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2177 74),(R (R Z6588 u55 55) u119 119),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z3181 u61 61),Z7126,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z775,Z5038,Z775,Z775⟩,⟨(R u96 Z1601 96),Z5712,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2327,(R Z6740 u37 37),Z2327,Z2327⟩,⟨Z3437,(R Z7362 u37 37),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3495,Z7395,(R u1 Z41 1)⟩,⟨(R Z930 u81 81),Z5077,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1643 96),Z5787,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),Z6793,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z267,Z3710,(R Z7543 u37 37),Z267⟩,⟨Z1141,Z5189,Z1141,Z1141⟩,⟨Z1859,(R (R Z6088 u55 55) u119 119),Z1859,Z1859⟩,⟨(R u112 Z2487 112),Z6895,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u74 Z498 74),Z4739,(R Z7717 u61 61),(R u74 Z498 74)⟩,⟨(R u74 Z1347 74),Z5301,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2047 48),Z6414,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2997 u114 114) u121 121),Z7019,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z659,Z4885,(R Z7800 u37 37),Z659⟩,⟨Z1498,Z5543,Z1498,Z1498⟩,⟨Z2225,Z6646,Z2225,Z2225⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7148 u37 37) u55 55) u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z154,Z3531,(R Z7456 u54 54),Z154⟩,⟨Z989,Z5109,Z989,Z989⟩,⟨Z1712,Z5867,Z1712,Z1712⟩,⟨(R u112 Z2390 112),(R (R Z6835 u55 55) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z296,Z3764,Z7595,Z296⟩,⟨Z1201,Z5217,Z1201,Z1201⟩,⟨Z1924,(R Z6152 u54 54),Z1924,Z1924⟩,⟨(R (R Z2652 u50 50) u51 51),Z6937,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z519,Z4762,Z7739,Z519⟩,⟨Z1380,Z5338,Z1380,Z1380⟩,⟨(R (R Z2105 u9 9) u33 33),Z6526,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u115 Z3042 115),Z7059,(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨(R u74 Z714 74),Z4917,(R (R Z7819 u55 55) u119 119),(R u74 Z714 74)⟩,⟨(R u32 Z1523 32),Z5585,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2242,(R (R Z6692 u55 55) u119 119),Z2242,Z2242⟩,⟨Z3331,(R (R Z7167 u55 55) u119 119),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z187,Z3616,(R Z7487 u61 61),Z187⟩,⟨Z1023,Z5142,Z1023,Z1023⟩,⟨Z1770,Z5986,Z1770,Z1770⟩,⟨(R u112 Z2432 112),(R Z6856 u37 37),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z329,Z3849,(R (R Z7619 u55 55) u119 119),Z329⟩,⟨(R u96 Z1241 96),Z5254,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1967,Z6284,Z1967,Z1967⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z6967 u55 55) u119 119),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨(R Z586 u10 10),Z4791,Z7757,(R Z586 u10 10)⟩,⟨Z1408,Z5381,Z1408,Z1408⟩,⟨(R Z2159 u10 10),Z6562,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3103,(R (R Z7091 u55 55) u119 119),Z3103,Z3103⟩⟩,⟨⟨Z761,Z4999,(R (R Z7847 u54 54) u61 61),Z761⟩,⟨(R u96 Z1561 96),Z5686,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2280 112),(R Z6723 u37 37),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3393,Z7343,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3653,Z7519,(R u65 Z231 65)⟩,⟨(R u53 (R u21 Z1046 21) 53),Z5167,(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,⟨Z1826,Z6030,Z1826,Z1826⟩,⟨(R u48 Z2469 48),(R Z6876 u54 54),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z372,Z3874,Z7698,Z372⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5271,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2014,(R (R Z6336 u55 55) u119 119),Z2014,Z2014⟩,⟨Z2892,(R Z7001 u37 37),Z2892,Z2892⟩⟩,⟨⟨Z627,Z4847,(R (R Z7778 u55 55) u119 119),Z627⟩,⟨(R u96 Z1444 96),Z5414,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2181 74),Z6595,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3193,Z7130,Z3193,Z3193⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5053,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1605 96),Z5744,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2332,Z6745,Z2332,Z2332⟩,⟨Z3446,Z7368,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3501,(R (R Z7419 u55 55) u119 119),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z934 u81 81) u114 114),Z5082,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1647 96),Z5834,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2362 48),(R Z6801 u54 54),(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z276,Z3716,(R (R Z7548 u55 55) u119 119),Z276⟩,⟨Z1147,Z5197,Z1147,Z1147⟩,⟨Z1865,Z6112,Z1865,Z1865⟩,⟨(R u115 (R u113 Z2615 113) 115),Z6899,(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩⟩,⟨⟨(R u74 Z502 74),Z4744,(R (R (R Z7723 u54 54) u55 55) u119 119),(R u74 Z502 74)⟩,⟨Z1355,Z5305,Z1355,Z1355⟩,⟨(R u112 Z2061 112),(R (R Z6436 u55 55) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3006,Z7024,Z3006,Z3006⟩⟩,⟨⟨(R Z666 u73 73),Z4899,(R (R (R Z7804 u37 37) u55 55) u119 119),(R Z666 u73 73)⟩,⟨Z1505,Z5549,Z1505,Z1505⟩,⟨Z2229,(R (R Z6658 u55 55) u119 119),Z2229,Z2229⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7153 u54 54),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z159,Z3559,(R Z7469 u54 54),Z159⟩,⟨Z993,Z5122,Z993,Z993⟩,⟨(R Z1734 u33 33),(R Z5934 u54 54),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2404 48),(R Z6840 u37 37),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z300,Z3800,Z7602,Z300⟩,⟨(R u32 Z1210 32),Z5225,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1950 u54 54),Z6162,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u115 Z2662 115),(R (R Z6942 u55 55) u119 119),(R u115 Z2662 115),(R u115 Z2662 115)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4768,(R (R (R Z7744 u37 37) u55 55) u119 119),(R (R Z536 u3 3) u9 9)⟩,⟨Z1389,Z5357,Z1389,Z1389⟩,⟨Z2110,(R Z6538 u37 37),Z2110,Z2110⟩,⟨(R Z3048 u121 121),Z7069,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z735,Z4932,(R Z7825 u54 54),Z735⟩,⟨(R u32 Z1533 32),Z5651,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2249 48),(R (R (R Z6698 u55 55) u61 61) u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3339,(R Z7171 u61 61),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3620,Z7494,(R Z191 u67 67)⟩,⟨Z1029,Z5146,Z1029,Z1029⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5996,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2436 112),(R Z6861 u37 37),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3856,(R (R Z7628 u55 55) u119 119),(R Z347 u67 67)⟩,⟨(R u96 Z1247 96),Z5258,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1972,Z6307,Z1972,Z1972⟩,⟨(R (R Z2785 u114 114) u117 117),Z6985,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R u74 Z593 74),Z4799,(R (R Z7764 u55 55) u119 119),(R u74 Z593 74)⟩,⟨Z1412,Z5395,Z1412,Z1412⟩,⟨(R u74 Z2166 74),Z6574,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7103 u55 55) u119 119),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z767,Z5014,Z767,Z767⟩,⟨(R u32 Z1577 32),Z5694,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2287 112),(R (R Z6727 u55 55) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3399,(R (R Z7349 u55 55) u119 119),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z247,Z3675,(R (R Z7527 u55 55) u119 119),Z247⟩,⟨(R u53 (R u21 Z1057 21) 53),Z5173,(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,⟨Z1839,Z6046,Z1839,Z1839⟩,⟨(R u112 Z2474 112),(R (R (R Z6880 u55 55) u61 61) u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z380,Z3878,Z7703,Z380⟩,⟨Z1316,Z5277,Z1316,Z1316⟩,⟨(R Z2024 u119 119),Z6362,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2962,(R (R Z7005 u55 55) u119 119),Z2962,Z2962⟩⟩,⟨⟨Z634,Z4859,Z7784,Z634⟩,⟨(R u96 Z1451 96),Z5453,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2191,(R (R (R Z6613 u37 37) u55 55) u119 119),Z2191,Z2191⟩,⟨Z3210,Z7134,Z3210,Z3210⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5062,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1624,Z5751,Z1624,Z1624⟩,⟨Z2337,(R Z6771 u37 37),Z2337,Z2337⟩,⟨Z3454,(R Z7375 u37 37),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z3463,(R (R Z7384 u55 55) u119 119),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R (R Z905 u17 17) u50 50),Z5067,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1633 32),Z5770,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2342,Z6784,Z2342,Z2342⟩⟩,⟨⟨Z259,Z3699,(R (R Z7535 u55 55) u119 119),Z259⟩,⟨(R u21 Z1100 21),Z5181,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1848,Z6066,Z1848,Z1848⟩,⟨(R u112 Z2479 112),Z6886,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z398,Z3883,(R (R (R Z7708 u37 37) u55 55) u119 119),Z398⟩,⟨Z1337,Z5292,Z1337,Z1337⟩,⟨(R Z2029 u119 119),(R Z6384 u54 54),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2984,(R (R Z7011 u37 37) u54 54),Z2984,Z2984⟩⟩,⟨⟨(R Z644 u9 9),Z4864,(R (R Z7791 u55 55) u119 119),(R Z644 u9 9)⟩,⟨Z1466,Z5526,Z1466,Z1466⟩,⟨Z2208,(R Z6620 u37 37),Z2208,Z2208⟩,⟨Z3253,(R (R Z7141 u55 55) u119 119),Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3510,Z7447,(R u65 Z68 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5097,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1652 96),Z5849,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2377 112),(R (R Z6814 u55 55) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z286,Z3756,(R (R Z7562 u55 55) u119 119),Z286⟩,⟨Z1191,Z5203,Z1191,Z1191⟩,⟨Z1901,(R Z6137 u37 37),Z1901,Z1901⟩,⟨Z2645,(R Z6924 u37 37),Z2645,Z2645⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4752,(R (R (R Z7729 u55 55) u61 61) u119 119),(R u74 (R Z507 u73 73) 74)⟩,⟨Z1370,Z5312,Z1370,Z1370⟩,⟨(R u112 Z2071 112),(R Z6502 u37 37),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7031 u55 55) u119 119),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z679,Z4909,(R (R Z7810 u37 37) u54 54),Z679⟩,⟨Z1515,Z5573,Z1515,Z1515⟩,⟨Z2235,Z6666,Z2235,Z2235⟩,⟨Z3320,(R (R Z7159 u55 55) u119 119),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3572,Z7476,(R Z164 u3 3)⟩,⟨Z1014,Z5133,Z1014,Z1014⟩,⟨Z1751,Z5956,Z1751,Z1751⟩,⟨(R u48 Z2409 48),Z6846,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z310,Z3829,(R (R (R Z7608 u37 37) u55 55) u119 119),Z310⟩,⟨(R u32 Z1219 32),Z5242,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1956,Z6254,Z1956,Z1956⟩,⟨Z2673,Z6949,Z2673,Z2673⟩⟩,⟨⟨Z557,Z4774,(R Z7749 u54 54),Z557⟩,⟨Z1399,Z5368,Z1399,Z1399⟩,⟨Z2136,(R Z6552 u54 54),Z2136,Z2136⟩,⟨Z3078,(R Z7081 u61 61),Z3078,Z3078⟩⟩,⟨⟨Z740,Z4950,(R (R (R Z7833 u54 54) u55 55) u119 119),Z740⟩,⟨(R u96 Z1548 96),Z5666,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2260 48),Z6713,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3372,Z7310,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3641,(R Z7500 u61 61),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1036,Z5151,Z1036,Z1036⟩,⟨Z1818,Z6008,Z1818,Z1818⟩,⟨(R u48 Z2458 48),Z6866,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z353,Z3861,(R Z7689 u37 37),Z353⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5263,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1995,Z6316,Z1995,Z1995⟩,⟨(R Z2866 u54 54),Z6992,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u74 Z605 74),Z4816,(R Z7770 u37 37),(R u74 Z605 74)⟩,⟨(R u32 Z1424 32),Z5402,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2171 74),(R (R Z6585 u55 55) u119 119),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3158,Z7122,Z3158,Z3158⟩⟩,⟨⟨Z772,Z5029,Z772,Z772⟩,⟨(R u32 Z1582 32),Z5704,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2319 u37 37) u61 61),Z6737,(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,⟨Z3433,Z7356,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3489,(R (R Z7392 u55 55) u119 119),(R u1 Z36 1)⟩,⟨Z920,Z5071,Z920,Z920⟩,⟨(R u32 Z1639 32),Z5777,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2349 48),(R (R Z6789 u55 55) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z263,Z3706,(R Z7540 u37 37),Z263⟩,⟨Z1137,Z5185,Z1137,Z1137⟩,⟨Z1856,Z6078,Z1856,Z1856⟩,⟨(R u112 Z2483 112),Z6892,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z405,Z4733,(R Z7713 u54 54),Z405⟩,⟨(R u74 Z1341 74),Z5298,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2039 48),Z6394,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2993 u114 114) u121 121),Z7016,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z653,Z4870,(R Z7797 u37 37),Z653⟩,⟨(R u21 Z1480 21),Z5536,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2217,(R Z6634 u54 54),Z2217,Z2217⟩,⟨Z3264,(R Z7145 u37 37),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z141,Z3521,(R Z7452 u61 61),Z141⟩,⟨(R u115 Z971 115),Z5106,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R u96 Z1656 96),Z5861,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2387 112),Z6832,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z293,Z3761,(R Z7589 u37 37),Z293⟩,⟨(R (R Z1198 u85 85) u119 119),Z5211,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z1920 u97 97) u117 117),Z6142,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6931 u61 61),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R u74 Z511 74),Z4758,Z7735,(R u74 Z511 74)⟩,⟨Z1375,Z5334,Z1375,Z1375⟩,⟨Z2083,(R (R Z6517 u55 55) u119 119),Z2083,Z2083⟩,⟨(R u115 Z3033 115),(R Z7035 u61 61),(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨(R Z697 u10 10),Z4914,(R Z7815 u37 37),(R Z697 u10 10)⟩,⟨(R u32 Z1520 32),Z5581,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2239,(R Z6682 u54 54),Z2239,Z2239⟩,⟨Z3326,(R Z7164 u54 54),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z184,Z3613,(R (R Z7483 u55 55) u119 119),Z184⟩,⟨Z1018,Z5138,Z1018,Z1018⟩,⟨(R (R Z1762 u97 97) u114 114),Z5972,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2429 112),(R (R Z6852 u55 55) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R Z323 u3 3),Z3842,(R Z7613 u54 54),(R Z323 u3 3)⟩,⟨(R u96 Z1235 96),Z5250,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1960,(R Z6276 u54 54),Z1960,Z1960⟩,⟨Z2775,Z6961,Z2775,Z2775⟩⟩,⟨⟨(R Z563 u67 67),Z4782,(R Z7753 u61 61),(R Z563 u67 67)⟩,⟨Z1405,Z5378,Z1405,Z1405⟩,⟨Z2144,(R (R Z6556 u55 55) u119 119),Z2144,Z2144⟩,⟨Z3099,Z7088,Z3099,Z3099⟩⟩,⟨⟨Z747,Z4992,(R (R (R Z7843 u54 54) u55 55) u119 119),Z747⟩,⟨(R u96 Z1558 96),Z5671,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2274 112),Z6720,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3385,Z7317,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3647,Z7516,(R u65 Z221 65)⟩,⟨Z1040,Z5160,Z1040,Z1040⟩,⟨Z1822,Z6020,Z1822,Z1822⟩,⟨(R u48 Z2465 48),Z6872,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z359,Z3866,(R (R Z7693 u55 55) u119 119),Z359⟩,⟨(R (R Z1302 u81 81) u121 121),Z5267,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2004,(R Z6330 u54 54),Z2004,Z2004⟩,⟨(R Z2888 u119 119),Z6998,(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨Z621,Z4828,(R Z7774 u37 37),Z621⟩,⟨(R u32 Z1431 32),Z5407,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2178 74),Z6592,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R (R Z3182 u54 54) u61 61),(R Z7127 u61 61),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨Z777,Z5040,Z777,Z777⟩,⟨(R u96 Z1602 96),Z5720,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2328,Z6741,Z2328,Z2328⟩,⟨Z3439,Z7363,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3496,(R Z7396 u61 61),(R u1 Z42 1)⟩,⟨(R (R Z931 u81 81) u114 114),Z5078,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1644 96),Z5804,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2359 48),Z6795,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z268,Z3712,(R Z7544 u37 37),Z268⟩,⟨(R Z1142 u85 85),Z5191,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1860,Z6092,Z1860,Z1860⟩,⟨(R u115 (R u113 Z2603 113) 115),(R Z6896 u54 54),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩⟩,⟨⟨(R u74 Z499 74),Z4741,(R Z7718 u54 54),(R u74 Z499 74)⟩,⟨(R u74 Z1350 74),Z5302,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2048 48),Z6422,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2998 u114 114),Z7020,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z660,Z4887,(R Z7801 u37 37),Z660⟩,⟨Z1499,Z5544,Z1499,Z1499⟩,⟨Z2226,(R Z6650 u61 61),Z2226,Z2226⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7149 u37 37),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z155,Z3536,(R (R Z7457 u55 55) u119 119),Z155⟩,⟨Z990,Z5110,Z990,Z990⟩,⟨Z1723,Z5870,Z1723,Z1723⟩,⟨Z2401,Z6837,Z2401,Z2401⟩⟩,⟨⟨Z297,Z3793,(R Z7596 u61 61),Z297⟩,⟨(R u32 Z1203 32),Z5219,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1937,(R (R Z6154 u55 55) u119 119),Z1937,Z1937⟩,⟨(R u115 Z2659 115),Z6939,(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨Z522,Z4763,(R Z7741 u37 37),Z522⟩,⟨Z1381,Z5339,Z1381,Z1381⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6530 u61 61),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u115 Z3043 115),(R Z7060 u37 37),(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨(R u74 Z715 74),Z4926,Z7820,(R u74 Z715 74)⟩,⟨(R u32 Z1530 32),Z5597,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2243 48),(R (R Z6694 u55 55) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3333,(R (R Z7168 u55 55) u119 119),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3617,Z7491,(R Z188 u67 67)⟩,⟨Z1025,Z5143,Z1025,Z1025⟩,⟨(R (R Z1787 u3 3) u33 33),Z5990,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2433 112),(R Z6857 u37 37),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z334,Z3852,(R (R (R Z7623 u54 54) u55 55) u119 119),Z334⟩,⟨(R u96 Z1242 96),Z5255,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1969,Z6288,Z1969,Z1969⟩,⟨(R (R Z2782 u114 114) u117 117),Z6982,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨(R Z588 u10 10),Z4793,(R (R (R Z7759 u54 54) u55 55) u119 119),(R Z588 u10 10)⟩,⟨Z1409,Z5390,Z1409,Z1409⟩,⟨(R Z2162 u10 10),Z6563,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3104,Z7092,Z3104,Z3104⟩⟩,⟨⟨Z762,Z5001,(R (R Z7849 u55 55) u119 119),Z762⟩,⟨(R u32 Z1573 32),Z5689,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2281 112),Z6724,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3394,Z7344,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3658,Z7520,(R u65 Z233 65)⟩,⟨(R u21 Z1050 21),Z5168,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1828,Z6038,Z1828,Z1828⟩,⟨(R u48 Z2471 48),(R (R Z6877 u54 54) u61 61),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z377,Z3875,Z7699,Z377⟩,⟨Z1307,Z5272,Z1307,Z1307⟩,⟨Z2016,Z6340,Z2016,Z2016⟩,⟨Z2946,Z7002,Z2946,Z2946⟩⟩,⟨⟨Z628,Z4848,Z7779,Z628⟩,⟨(R u96 Z1445 96),Z5416,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2182 74),(R Z6597 u61 61),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3206,Z7131,Z3206,Z3206⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5055,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1606 96),Z5745,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2333,Z6746,Z2333,Z2333⟩,⟨Z3447,(R Z7370 u37 37),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3503,(R Z7422 u61 61),(R u65 Z64 65)⟩,⟨Z936,Z5083,Z936,Z936⟩,⟨(R u96 Z1648 96),Z5836,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2363 48),(R (R Z6802 u55 55) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z277,Z3719,(R (R Z7553 u55 55) u119 119),Z277⟩,⟨Z1148,Z5198,Z1148,Z1148⟩,⟨Z1866,Z6118,Z1866,Z1866⟩,⟨(R u115 (R u113 Z2616 113) 115),(R Z6900 u61 61),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩⟩,⟨⟨(R u74 Z503 74),Z4745,(R Z7725 u54 54),(R u74 Z503 74)⟩,⟨Z1360,Z5306,Z1360,Z1360⟩,⟨(R u112 Z2064 112),Z6440,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3009,Z7025,Z3009,Z3009⟩⟩,⟨⟨(R Z667 u73 73),Z4900,(R Z7805 u37 37),(R Z667 u73 73)⟩,⟨Z1508,Z5564,Z1508,Z1508⟩,⟨Z2230,(R (R Z6659 u55 55) u119 119),Z2230,Z2230⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7154 u55 55) u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z160,Z3560,(R (R Z7470 u55 55) u119 119),Z160⟩,⟨Z995,Z5127,Z995,Z995⟩,⟨(R (R Z1735 u33 33) u50 50),Z5942,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z6841,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z302,Z3823,Z7603,Z302⟩,⟨(R u32 Z1212 32),Z5227,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1951,(R Z6168 u61 61),Z1951,Z1951⟩,⟨(R u115 Z2663 115),Z6943,(R u115 Z2663 115),(R u115 Z2663 115)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4769,(R Z7745 u37 37),(R (R Z538 u3 3) u9 9)⟩,⟨Z1390,Z5359,Z1390,Z1390⟩,⟨(R (R Z2130 u97 97) u121 121),Z6542,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3052,Z7072,Z3052,Z3052⟩⟩,⟨⟨Z736,Z4933,(R (R Z7826 u54 54) u61 61),Z736⟩,⟨(R u32 Z1534 32),Z5657,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2253 48),(R (R (R Z6699 u55 55) u61 61) u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3341,(R Z7172 u61 61),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3632,Z7495,(R Z192 u67 67)⟩,⟨Z1030,Z5147,Z1030,Z1030⟩,⟨Z1796,(R Z5998 u37 37),Z1796,Z1796⟩,⟨(R u112 Z2437 112),(R (R Z6862 u37 37) u61 61),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3857,(R (R (R Z7629 u55 55) u61 61) u119 119),(R Z348 u67 67)⟩,⟨Z1250,Z5259,Z1250,Z1250⟩,⟨Z1974,Z6308,Z1974,Z1974⟩,⟨Z2840,Z6986,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z594 74),Z4801,(R (R (R Z7765 u55 55) u61 61) u119 119),(R u74 Z594 74)⟩,⟨(R u32 Z1414 32),Z5396,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2167,Z6578,Z2167,Z2167⟩,⟨(R (R Z3153 u117 117) u121 121),Z7118,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z768,Z5015,Z768,Z768⟩,⟨(R u32 Z1578 32),Z5695,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2295,Z6728,Z2295,Z2295⟩,⟨Z3424,(R Z7352 u61 61),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z249,Z3680,Z7528,Z249⟩,⟨(R u53 (R u21 Z1058 21) 53),Z5174,(R u53 (R u21 Z1058 21) 53),(R u53 (R u21 Z1058 21) 53)⟩,⟨Z1843,Z6048,Z1843,Z1843⟩,⟨(R u112 Z2475 112),Z6881,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z385,Z3879,(R Z7704 u61 61),Z385⟩,⟨Z1329,Z5279,Z1329,Z1329⟩,⟨Z2025,Z6366,Z2025,Z2025⟩,⟨Z2965,Z7006,Z2965,Z2965⟩⟩,⟨⟨Z638,Z4860,Z7785,Z638⟩,⟨(R u96 Z1452 96),Z5459,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2200,(R (R (R Z6614 u37 37) u55 55) u119 119),Z2200,Z2200⟩,⟨(R (R Z3235 u55 55) u61 61),Z7135,(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5063,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1628 32),Z5761,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2338,(R Z6774 u54 54),Z2338,Z2338⟩,⟨Z3455,(R (R Z7376 u37 37) u61 61),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3465,Z7385,(R u65 Z20 65)⟩,⟨(R (R Z906 u17 17) u50 50),Z5068,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u32 Z1635 32),Z5772,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2343,Z6786,Z2343,Z2343⟩⟩,⟨⟨Z260,Z3701,Z7536,Z260⟩,⟨(R u21 Z1101 21),Z5182,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1851,(R Z6070 u37 37),Z1851,Z1851⟩,⟨(R u112 Z2480 112),Z6887,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z401,Z3884,(R Z7709 u37 37),Z401⟩,⟨Z1338,Z5293,Z1338,Z1338⟩,⟨Z2030,(R (R Z6386 u55 55) u119 119),Z2030,Z2030⟩,⟨Z2985,(R (R (R Z7012 u37 37) u55 55) u119 119),Z2985,Z2985⟩⟩,⟨⟨Z646,Z4866,(R (R Z7792 u55 55) u119 119),Z646⟩,⟨(R u21 Z1471 21),Z5529,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2209,(R (R Z6626 u37 37) u61 61),Z2209,Z2209⟩,⟨Z3260,Z7142,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3512,(R (R Z7449 u55 55) u119 119),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5100,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1653 96),Z5857,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2378 112),Z6816,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z287,Z3758,(R (R (R Z7563 u55 55) u61 61) u119 119),Z287⟩,⟨(R Z1195 u85 85),Z5204,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1906,(R Z6138 u37 37),Z1906,Z1906⟩,⟨Z2646,Z6926,Z2646,Z2646⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4754,(R Z7732 u61 61),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1371,Z5328,Z1371,Z1371⟩,⟨(R u112 Z2073 112),Z6506,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u115 Z3030 115),(R (R Z7032 u55 55) u119 119),(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z680,Z4910,(R (R (R Z7812 u37 37) u55 55) u119 119),Z680⟩,⟨(R Z1516 u85 85),Z5574,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2236,Z6667,Z2236,Z2236⟩,⟨Z3321,Z7160,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3575,(R (R (R Z7479 u54 54) u55 55) u119 119),(R Z165 u3 3)⟩,⟨Z1015,Z5134,Z1015,Z1015⟩,⟨Z1753,Z5958,Z1753,Z1753⟩,⟨(R u48 Z2410 48),(R Z6847 u61 61),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z320,Z3830,(R Z7609 u37 37),Z320⟩,⟨(R u32 Z1221 32),Z5247,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1957,Z6256,Z1957,Z1957⟩,⟨Z2674,(R Z6951 u37 37),Z2674,Z2674⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4775,(R (R Z7750 u55 55) u119 119),(R (R Z559 u67 67) u73 73)⟩,⟨Z1400,Z5374,Z1400,Z1400⟩,⟨Z2138,(R (R Z6553 u55 55) u119 119),Z2138,Z2138⟩,⟨Z3080,Z7085,Z3080,Z3080⟩⟩,⟨⟨Z743,Z4957,(R (R Z7837 u55 55) u119 119),Z743⟩,⟨(R u96 Z1549 96),Z5668,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2261 48),Z6715,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3375,(R Z7312 u37 37),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3642,Z7512,(R u1 Z205 1)⟩,⟨Z1037,Z5152,Z1037,Z1037⟩,⟨Z1819,(R Z6012 u54 54),Z1819,Z1819⟩,⟨(R u48 Z2460 48),Z6867,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z354,Z3862,Z7690,Z354⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5264,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z1999 u37 37),Z6322,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2878,(R Z6993 u37 37),Z2878,Z2878⟩⟩,⟨⟨(R u74 Z606 74),Z4817,(R (R Z7771 u37 37) u54 54),(R u74 Z606 74)⟩,⟨(R u32 Z1425 32),Z5404,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2172 74),(R (R Z6586 u55 55) u119 119),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z3179 u54 54) u61 61),(R Z7123 u54 54),(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩⟩,⟨⟨Z773,Z5032,Z773,Z773⟩,⟨(R u96 Z1599 96),Z5706,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z2320 u37 37) u61 61),Z6738,(R (R Z2320 u37 37) u61 61),(R (R Z2320 u37 37) u61 61)⟩,⟨Z3434,(R (R Z7358 u55 55) u119 119),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3491,(R (R Z7393 u55 55) u119 119),(R u1 Z38 1)⟩,⟨Z923,Z5072,Z923,Z923⟩,⟨(R u32 Z1640 32),Z5784,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2350 48),Z6790,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z265,Z3707,(R (R Z7541 u37 37) u54 54),Z265⟩,⟨Z1139,Z5186,Z1139,Z1139⟩,⟨Z1857,(R Z6084 u54 54),Z1857,Z1857⟩,⟨(R u112 Z2484 112),(R Z6893 u37 37),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u74 Z496 74),Z4734,(R (R Z7714 u55 55) u119 119),(R u74 Z496 74)⟩,⟨Z1342,Z5299,Z1342,Z1342⟩,⟨(R u48 Z2044 48),Z6406,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7017 u54 54),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z654,Z4873,(R (R Z7798 u37 37) u54 54),Z654⟩,⟨(R u21 Z1483 21),Z5537,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2219,(R (R Z6638 u55 55) u119 119),Z2219,Z2219⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7146 u37 37),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z152,Z3524,(R Z7453 u37 37),Z152⟩,⟨(R u115 Z980 115),Z5107,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R u96 Z1657 96),Z5862,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2388 112),Z6833,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z294,Z3762,Z7591,Z294⟩,⟨(R Z1199 u119 119),Z5213,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z1922 u97 97) u117 117),Z6146,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6933,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z512,Z4760,(R (R Z7737 u55 55) u119 119),Z512⟩,⟨Z1376,Z5336,Z1376,Z1376⟩,⟨Z2084,(R (R Z6519 u55 55) u119 119),Z2084,Z2084⟩,⟨(R u115 Z3034 115),(R Z7036 u61 61),(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨(R u74 Z702 74),Z4915,(R (R Z7817 u37 37) u61 61),(R u74 Z702 74)⟩,⟨(R u32 Z1521 32),Z5582,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2240,(R Z6684 u54 54),Z2240,Z2240⟩,⟨Z3327,(R Z7165 u54 54),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z185,Z3614,(R (R Z7484 u55 55) u119 119),Z185⟩,⟨Z1019,Z5139,Z1019,Z1019⟩,⟨(R (R Z1763 u97 97) u114 114),Z5974,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2430 112),Z6853,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R Z326 u3 3),Z3847,(R (R Z7614 u55 55) u119 119),(R Z326 u3 3)⟩,⟨(R u96 Z1236 96),Z5252,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1962,(R (R Z6278 u55 55) u119 119),Z1962,Z1962⟩,⟨Z2776,(R Z6963 u37 37),Z2776,Z2776⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4787,(R Z7754 u54 54),(R (R Z564 u67 67) u73 73)⟩,⟨Z1406,Z5379,Z1406,Z1406⟩,⟨Z2150,Z6560,Z2150,Z2150⟩,⟨Z3100,Z7089,Z3100,Z3100⟩⟩,⟨⟨Z748,Z4996,(R (R (R Z7844 u54 54) u55 55) u119 119),Z748⟩,⟨(R u96 Z1559 96),Z5679,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2275 112),Z6721,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3388,Z7325,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3649,(R Z7517 u54 54),(R u65 Z225 65)⟩,⟨Z1041,Z5165,Z1041,Z1041⟩,⟨Z1824,Z6022,Z1824,Z1824⟩,⟨(R u48 Z2466 48),(R (R (R Z6874 u54 54) u55 55) u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z360,Z3868,(R Z7696 u61 61),Z360⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5269,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2007,(R Z6332 u54 54),Z2007,Z2007⟩,⟨(R Z2890 u119 119),Z6999,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z622,Z4839,(R (R Z7775 u37 37) u61 61),Z622⟩,⟨(R u32 Z1432 32),Z5409,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2179,Z6593,Z2179,Z2179⟩,⟨(R Z3184 u54 54),Z7128,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5043,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1603 96),Z5733,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2329,Z6742,Z2329,Z2329⟩,⟨Z3443,(R (R Z7366 u55 55) u119 119),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3498,(R Z7397 u61 61),(R u1 Z45 1)⟩,⟨(R (R Z932 u81 81) u114 114),Z5080,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1645 96),Z5819,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2360 48),Z6796,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z270,Z3713,(R (R Z7545 u37 37) u61 61),Z270⟩,⟨(R Z1143 u85 85),Z5192,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1863,Z6094,Z1863,Z1863⟩,⟨(R u115 (R u113 Z2604 113) 115),(R (R Z6897 u55 55) u119 119),(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩⟩,⟨⟨(R u74 Z500 74),Z4742,(R (R Z7719 u55 55) u119 119),(R u74 Z500 74)⟩,⟨(R u74 Z1352 74),Z5303,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2050 48),(R Z6432 u54 54),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2999,(R Z7022 u54 54),Z2999,Z2999⟩⟩,⟨⟨Z664,Z4889,(R (R Z7802 u37 37) u61 61),Z664⟩,⟨Z1502,Z5547,Z1502,Z1502⟩,⟨Z2227,(R Z6656 u54 54),Z2227,Z2227⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7150 u37 37),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z156,Z3553,(R (R (R Z7464 u37 37) u55 55) u119 119),Z156⟩,⟨Z991,Z5113,Z991,Z991⟩,⟨Z1727,Z5871,Z1727,Z1727⟩,⟨(R u48 Z2402 48),(R Z6838 u61 61),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z298,Z3794,(R Z7597 u37 37),Z298⟩,⟨(R u32 Z1206 32),Z5223,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1942,(R (R Z6156 u55 55) u119 119),Z1942,Z1942⟩,⟨(R u115 Z2660 115),Z6940,(R u115 Z2660 115),(R u115 Z2660 115)⟩⟩,⟨⟨Z531,Z4764,(R Z7742 u37 37),Z531⟩,⟨Z1385,Z5353,Z1385,Z1385⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6534,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3044,(R (R Z7064 u55 55) u119 119),Z3044,Z3044⟩⟩,⟨⟨Z721,Z4927,Z7821,Z721⟩,⟨(R u32 Z1531 32),Z5603,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2247 48),(R (R Z6696 u55 55) u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3335,(R (R (R Z7169 u55 55) u61 61) u119 119),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3618,Z7492,(R Z189 u67 67)⟩,⟨Z1027,Z5144,Z1027,Z1027⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5992,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2434 112),(R (R Z6858 u37 37) u54 54),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z341,Z3854,(R Z7625 u54 54),Z341⟩,⟨(R u96 Z1244 96),Z5256,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1970,Z6305,Z1970,Z1970⟩,⟨(R (R Z2783 u114 114) u117 117),Z6983,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z590,Z4795,(R Z7760 u54 54),Z590⟩,⟨Z1410,Z5391,Z1410,Z1410⟩,⟨Z2164,(R Z6566 u61 61),Z2164,Z2164⟩,⟨Z3141,Z7098,Z3141,Z3141⟩⟩,⟨⟨Z763,Z5007,(R (R (R Z7850 u55 55) u61 61) u119 119),Z763⟩,⟨(R u32 Z1575 32),Z5691,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2285 112),Z6725,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3395,(R Z7345 u37 37),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3660,(R Z7523 u37 37),(R u65 Z238 65)⟩,⟨(R u53 (R u21 Z1051 21) 53),Z5170,(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨Z1831,Z6040,Z1831,Z1831⟩,⟨(R u112 Z2472 112),(R (R Z6878 u55 55) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z378,Z3876,(R (R Z7701 u55 55) u119 119),Z378⟩,⟨Z1309,Z5273,Z1309,Z1309⟩,⟨Z2018,Z6342,Z2018,Z2018⟩,⟨Z2958,Z7003,Z2958,Z2958⟩⟩,⟨⟨Z632,Z4849,Z7780,Z632⟩,⟨(R u96 Z1446 96),Z5417,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2183,(R Z6602 u37 37),Z2183,Z2183⟩,⟨Z3207,(R Z7132 u54 54),Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5058,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1607 96),Z5746,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2335,(R Z6747 u61 61),Z2335,Z2335⟩,⟨Z3451,(R Z7371 u37 37),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3505,(R (R Z7440 u55 55) u119 119),(R u65 Z65 65)⟩,⟨Z941,Z5086,Z941,Z941⟩,⟨(R u96 Z1649 96),Z5839,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2364 48),Z6803,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z281,Z3722,(R (R (R Z7557 u54 54) u55 55) u119 119),Z281⟩,⟨(R u21 Z1160 21),Z5200,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1869,Z6126,Z1869,Z1869⟩,⟨(R u115 (R u113 Z2617 113) 115),Z6917,(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩⟩,⟨⟨(R u74 Z504 74),Z4746,(R (R Z7726 u54 54) u61 61),(R u74 Z504 74)⟩,⟨Z1362,Z5308,Z1362,Z1362⟩,⟨(R u112 Z2065 112),Z6442,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3018,(R (R (R Z7027 u54 54) u55 55) u119 119),Z3018,Z3018⟩⟩,⟨⟨(R Z669 u73 73),Z4902,(R Z7806 u37 37),(R Z669 u73 73)⟩,⟨Z1511,Z5568,Z1511,Z1511⟩,⟨Z2231,(R (R Z6660 u55 55) u119 119),Z2231,Z2231⟩,⟨Z3317,Z7155,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z161,Z3561,Z7471,Z161⟩,⟨Z998,Z5128,Z998,Z998⟩,⟨(R (R Z1736 u33 33) u50 50),Z5943,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2406 48),Z6842,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z303,Z3826,(R Z7605 u37 37),Z303⟩,⟨(R u32 Z1215 32),Z5229,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1953,Z6234,Z1953,Z1953⟩,⟨(R u115 Z2664 115),(R Z6945 u61 61),(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨Z544,Z4770,(R Z7746 u37 37),Z544⟩,⟨Z1394,Z5360,Z1394,Z1394⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6546,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3054,Z7073,Z3054,Z3054⟩⟩,⟨⟨Z737,Z4940,(R (R Z7827 u55 55) u119 119),Z737⟩,⟨(R u32 Z1535 32),Z5658,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2254 48),(R (R (R Z6700 u55 55) u61 61) u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3351,Z7298,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z194,Z3633,(R Z7496 u54 54),Z194⟩,⟨Z1031,Z5148,Z1031,Z1031⟩,⟨(R u115 Z1799 115),Z6002,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨Z2453,Z6863,Z2453,Z2453⟩⟩,⟨⟨(R Z349 u67 67),Z3858,Z7630,(R Z349 u67 67)⟩,⟨Z1254,Z5260,Z1254,Z1254⟩,⟨Z1976,Z6310,Z1976,Z1976⟩,⟨(R (R Z2862 u54 54) u55 55),(R Z6987 u54 54),(R (R Z2862 u54 54) u55 55),(R (R Z2862 u54 54) u55 55)⟩⟩,⟨⟨(R u74 Z595 74),Z4803,(R Z7767 u61 61),(R u74 Z595 74)⟩,⟨(R u32 Z1418 32),Z5397,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2168,Z6580,Z2168,Z2168⟩,⟨(R Z3155 u117 117),Z7119,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z769,Z5017,Z769,Z769⟩,⟨(R u32 Z1579 32),Z5697,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2302,Z6729,Z2302,Z2302⟩,⟨Z3427,Z7353,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z251,Z3684,(R Z7530 u61 61),Z251⟩,⟨(R u53 (R u21 Z1062 21) 53),Z5177,(R u53 (R u21 Z1062 21) 53),(R u53 (R u21 Z1062 21) 53)⟩,⟨Z1845,Z6050,Z1845,Z1845⟩,⟨(R u112 Z2476 112),(R Z6882 u61 61),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z386,Z3880,(R Z7705 u37 37),Z386⟩,⟨(R Z1333 u10 10),Z5280,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2026 u119 119),(R Z6370 u37 37),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7007,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z639 u9 9),Z4861,(R (R (R Z7787 u54 54) u55 55) u119 119),(R Z639 u9 9)⟩,⟨(R u96 Z1456 96),Z5505,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2203,(R (R (R Z6615 u37 37) u55 55) u119 119),Z2203,Z2203⟩,⟨(R Z3236 u55 55),(R Z7136 u61 61),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z883,Z5064,Z883,Z883⟩,⟨(R u32 Z1629 32),Z5764,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2339,(R (R Z6775 u55 55) u119 119),Z2339,Z2339⟩,⟨Z3456,(R (R Z7379 u55 55) u119 119),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z3467,Z7386,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨(R (R Z907 u17 17) u50 50),Z5069,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u32 Z1636 32),Z5775,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2344,Z6787,Z2344,Z2344⟩⟩,⟨⟨Z261,Z3703,Z7537,Z261⟩,⟨(R Z1121 u54 54),Z5183,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1853,Z6074,Z1853,Z1853⟩,⟨(R u112 Z2481 112),Z6888,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z403,Z3885,(R Z7710 u37 37),Z403⟩,⟨(R u74 Z1339 74),Z5294,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2035 48),(R (R Z6387 u55 55) u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2988,(R Z7014 u37 37),Z2988,Z2988⟩⟩,⟨⟨Z648,Z4867,(R (R (R Z7793 u55 55) u61 61) u119 119),Z648⟩,⟨Z1472,Z5530,Z1472,Z1472⟩,⟨Z2214,(R (R Z6628 u37 37) u61 61),Z2214,Z2214⟩,⟨(R Z3261 u119 119),Z7143,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3514,Z7450,(R u74 (R u65 Z70 65) 74)⟩,⟨Z967,Z5104,Z967,Z967⟩,⟨(R u96 Z1654 96),Z5858,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2385 112),Z6829,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z289,Z3759,(R Z7580 u37 37),Z289⟩,⟨(R (R Z1196 u85 85) u119 119),Z5206,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1912,(R Z6139 u37 37),Z1912,Z1912⟩,⟨Z2647,(R (R Z6928 u55 55) u119 119),Z2647,Z2647⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4756,(R Z7733 u37 37),(R u74 (R Z509 u73 73) 74)⟩,⟨Z1372,Z5330,Z1372,Z1372⟩,⟨(R u112 Z2074 112),Z6510,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3031,(R (R (R Z7033 u55 55) u61 61) u119 119),Z3031,Z3031⟩⟩,⟨⟨(R Z694 u10 10),Z4911,(R (R (R Z7813 u37 37) u55 55) u119 119),(R Z694 u10 10)⟩,⟨(R Z1517 u85 85),Z5575,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2237,(R (R (R Z6676 u54 54) u55 55) u119 119),Z2237,Z2237⟩,⟨Z3323,Z7161,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z178,Z3579,(R Z7480 u54 54),Z178⟩,⟨Z1016,Z5136,Z1016,Z1016⟩,⟨(R (R Z1759 u97 97) u114 114),Z5966,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2411 48),(R Z6848 u37 37),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R Z321 u3 3),Z3831,(R Z7610 u37 37),(R Z321 u3 3)⟩,⟨(R u96 Z1229 96),Z5248,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1958,Z6272,Z1958,Z1958⟩,⟨(R Z2680 u114 114),(R (R Z6955 u55 55) u119 119),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4778,Z7751,(R (R Z560 u67 67) u73 73)⟩,⟨Z1402,Z5376,Z1402,Z1402⟩,⟨Z2139,(R (R Z6554 u55 55) u119 119),Z2139,Z2139⟩,⟨Z3081,Z7086,Z3081,Z3081⟩⟩,⟨⟨Z744,Z4968,(R (R Z7838 u55 55) u119 119),Z744⟩,⟨(R u96 Z1556 96),Z5669,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2269 112),Z6716,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3378,(R Z7315 u54 54),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3644,Z7513,(R u21 (R u1 Z206 1) 21)⟩,⟨Z1038,Z5153,Z1038,Z1038⟩,⟨Z1820,(R (R Z6014 u55 55) u119 119),Z1820,Z1820⟩,⟨(R u48 Z2461 48),(R Z6868 u61 61),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z356,Z3863,Z7691,Z356⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5265,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2001 u37 37) u55 55),Z6324,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨Z2879,Z6994,Z2879,Z2879⟩⟩,⟨⟨Z616,Z4818,(R (R (R Z7772 u37 37) u55 55) u119 119),Z616⟩,⟨(R u32 Z1426 32),Z5405,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2176,(R (R Z6587 u55 55) u119 119),Z2176,Z2176⟩,⟨(R (R Z3180 u54 54) u61 61),(R (R Z7124 u55 55) u119 119),(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨Z774,Z5036,Z774,Z774⟩,⟨(R u96 Z1600 96),Z5707,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2326,Z6739,Z2326,Z2326⟩,⟨Z3436,Z7360,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3493,(R (R (R Z7394 u55 55) u61 61) u119 119),(R u1 Z39 1)⟩,⟨Z926,Z5076,Z926,Z926⟩,⟨(R u32 Z1642 32),Z5785,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),(R Z6792 u61 61),(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z266,Z3708,(R (R (R Z7542 u37 37) u55 55) u119 119),Z266⟩,⟨Z1140,Z5188,Z1140,Z1140⟩,⟨Z1858,(R (R Z6086 u55 55) u119 119),Z1858,Z1858⟩,⟨(R u112 Z2485 112),Z6894,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u74 Z497 74),Z4736,Z7716,(R u74 Z497 74)⟩,⟨(R u74 Z1343 74),Z5300,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u48 Z2045 48),Z6410,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7018 u55 55) u119 119),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z658,Z4881,(R (R (R Z7799 u37 37) u55 55) u119 119),Z658⟩,⟨(R Z1489 u61 61),Z5541,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2224,(R (R Z6640 u55 55) u119 119),Z2224,Z2224⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7147 u37 37) u54 54),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z153,Z3528,Z7455,Z153⟩,⟨(R (R Z983 u67 67) u81 81),Z5108,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1658 96),Z5865,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2389 112),(R Z6834 u54 54),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z295,Z3763,(R (R Z7593 u55 55) u119 119),Z295⟩,⟨(R (R Z1200 u85 85) u119 119),Z5216,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6150 u54 54),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6936,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z518,Z4761,Z7738,Z518⟩,⟨Z1377,Z5337,Z1377,Z1377⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z6520 u55 55) u119 119),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3035,Z7053,Z3035,Z3035⟩⟩,⟨⟨(R u74 Z703 74),Z4916,(R Z7818 u54 54),(R u74 Z703 74)⟩,⟨(R u32 Z1522 32),Z5583,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2241,(R (R Z6686 u54 54) u61 61),Z2241,Z2241⟩,⟨Z3328,(R (R Z7166 u54 54) u61 61),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z186,Z3615,(R (R (R Z7485 u55 55) u61 61) u119 119),Z186⟩,⟨Z1021,Z5141,Z1021,Z1021⟩,⟨Z1765,Z5978,Z1765,Z1765⟩,⟨(R u112 Z2431 112),Z6854,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z328,Z3848,Z7616,Z328⟩,⟨(R u96 Z1238 96),Z5253,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1966,(R (R Z6280 u55 55) u119 119),Z1966,Z1966⟩,⟨Z2780,Z6965,Z2780,Z2780⟩⟩,⟨⟨Z565,Z4789,(R (R Z7755 u55 55) u119 119),Z565⟩,⟨Z1407,Z5380,Z1407,Z1407⟩,⟨(R Z2158 u10 10),Z6561,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3101,(R Z7090 u54 54),Z3101,Z3101⟩⟩,⟨⟨Z749,Z4998,(R (R (R (R Z7845 u54 54) u55 55) u61 61) u119 119),Z749⟩,⟨(R u96 Z1560 96),Z5685,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2279 112),Z6722,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3392,(R (R Z7328 u55 55) u119 119),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3651,(R (R Z7518 u55 55) u119 119),(R u65 Z227 65)⟩,⟨(R u21 Z1044 21),Z5166,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1825,(R Z6026 u61 61),Z1825,Z1825⟩,⟨(R u48 Z2468 48),(R Z6875 u54 54),(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z366,Z3873,(R Z7697 u37 37),Z366⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5270,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2010,(R (R Z6334 u55 55) u119 119),Z2010,Z2010⟩,⟨(R Z2891 u119 119),(R Z7000 u61 61),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z626,Z4843,Z7776,Z626⟩,⟨(R u96 Z1440 96),Z5413,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2180 74),Z6594,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3189,(R Z7129 u37 37),Z3189,Z3189⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5052,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1604 96),Z5743,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2331,(R (R Z6744 u55 55) u119 119),Z2331,Z2331⟩,⟨Z3445,Z7367,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3500,(R (R Z7407 u55 55) u119 119),(R u65 Z62 65)⟩,⟨(R (R Z933 u81 81) u114 114),Z5081,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1646 96),Z5833,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2361 48),(R Z6798 u37 37),(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z272,Z3715,(R Z7547 u54 54),Z272⟩,⟨(R Z1145 u85 85),Z5194,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1864,Z6110,Z1864,Z1864⟩,⟨(R u115 (R u113 Z2605 113) 115),Z6898,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩⟩,⟨⟨(R u74 Z501 74),Z4743,Z7721,(R u74 Z501 74)⟩,⟨(R u74 Z1353 74),Z5304,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2058 112),(R (R Z6434 u55 55) u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3005,(R (R Z7023 u55 55) u119 119),Z3005,Z3005⟩⟩,⟨⟨(R Z665 u73 73),Z4892,(R (R Z7803 u37 37) u54 54),(R Z665 u73 73)⟩,⟨Z1504,Z5548,Z1504,Z1504⟩,⟨Z2228,(R (R Z6657 u55 55) u119 119),Z2228,Z2228⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7151 u37 37) u61 61),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z158,Z3555,Z7468,Z158⟩,⟨Z992,Z5116,Z992,Z992⟩,⟨(R (R Z1733 u33 33) u50 50),Z5879,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2403 48),Z6839,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z299,Z3799,(R (R Z7601 u55 55) u119 119),Z299⟩,⟨(R u32 Z1209 32),Z5224,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z1948 u37 37) u54 54),Z6160,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u115 Z2661 115),(R Z6941 u54 54),(R u115 Z2661 115),(R u115 Z2661 115)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4766,(R (R Z7743 u37 37) u54 54),(R (R Z534 u3 3) u9 9)⟩,⟨Z1388,Z5356,Z1388,Z1388⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6536,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u115 Z3045 115),(R Z7067 u61 61),(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z724,Z4931,(R (R (R Z7823 u54 54) u55 55) u119 119),Z724⟩,⟨(R u32 Z1532 32),Z5649,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2248 48),(R (R (R Z6697 u55 55) u61 61) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3337,Z7170,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3619,(R Z7493 u37 37),(R Z190 u67 67)⟩,⟨Z1028,Z5145,Z1028,Z1028⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5994,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2435 112),(R (R (R Z6859 u37 37) u55 55) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z346,Z3855,(R (R Z7627 u55 55) u119 119),Z346⟩,⟨(R u96 Z1245 96),Z5257,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1971,Z6306,Z1971,Z1971⟩,⟨(R Z2784 u117 117),(R Z6984 u37 37),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨(R Z591 u10 10),Z4797,(R (R Z7763 u55 55) u119 119),(R Z591 u10 10)⟩,⟨Z1411,Z5393,Z1411,Z1411⟩,⟨Z2165,(R Z6570 u37 37),Z2165,Z2165⟩,⟨Z3147,Z7101,Z3147,Z3147⟩⟩,⟨⟨Z765,Z5013,(R (R (R Z7851 u55 55) u61 61) u119 119),Z765⟩,⟨(R u32 Z1576 32),Z5692,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2286 112),(R Z6726 u54 54),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3397,Z7346,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3672,Z7525,(R Z244 u85 85)⟩,⟨(R u53 (R u21 Z1052 21) 53),Z5172,(R u53 (R u21 Z1052 21) 53),(R u53 (R u21 Z1052 21) 53)⟩,⟨Z1834,Z6042,Z1834,Z1834⟩,⟨(R u112 Z2473 112),(R (R Z6879 u55 55) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z379,Z3877,Z7702,Z379⟩,⟨Z1312,Z5275,Z1312,Z1312⟩,⟨Z2021,Z6358,Z2021,Z2021⟩,⟨Z2959,(R Z7004 u54 54),Z2959,Z2959⟩⟩,⟨⟨Z633,Z4854,(R (R Z7783 u55 55) u119 119),Z633⟩,⟨(R u96 Z1450 96),Z5422,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,(R (R Z6610 u37 37) u54 54),Z2189,Z2189⟩,⟨Z3208,(R (R Z7133 u55 55) u119 119),Z3208,Z3208⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5061,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1608 96),Z5749,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2336,Z6769,Z2336,Z2336⟩,⟨Z3452,(R (R (R Z7373 u37 37) u55 55) u119 119),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3506,(R Z7443 u61 61),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z958 u17 17) u51 51),Z5087,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1650 96),Z5841,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2375 112),Z6804,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z282,Z3733,(R (R Z7560 u54 54) u61 61),Z282⟩,⟨(R Z1173 u55 55),Z5201,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1870,Z6130,Z1870,Z1870⟩,⟨(R (R u115 Z2626 115) u119 119),Z6922,(R (R u115 Z2626 115) u119 119),(R (R u115 Z2626 115) u119 119)⟩⟩,⟨⟨(R u74 Z505 74),Z4749,(R (R Z7727 u55 55) u119 119),(R u74 Z505 74)⟩,⟨Z1363,Z5309,Z1363,Z1363⟩,⟨(R u112 Z2067 112),Z6494,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7029 u54 54),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z670 u73 73),Z4904,(R (R Z7807 u37 37) u61 61),(R Z670 u73 73)⟩,⟨(R Z1513 u85 85),Z5570,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2233,Z6664,Z2233,Z2233⟩,⟨Z3318,Z7156,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3564,Z7472,(R Z162 u3 3)⟩,⟨Z999,Z5131,Z999,Z999⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z5951 u61 61),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2407 48),(R Z6843 u54 54),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z308,Z3827,(R Z7606 u37 37),Z308⟩,⟨(R u32 Z1216 32),Z5233,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1954,Z6240,Z1954,Z1954⟩,⟨Z2671,Z6946,Z2671,Z2671⟩⟩,⟨⟨Z545,Z4772,(R (R Z7747 u37 37) u61 61),Z545⟩,⟨Z1397,Z5361,Z1397,Z1397⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6548,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3075,Z7075,Z3075,Z3075⟩⟩,⟨⟨Z738,Z4942,(R (R Z7828 u55 55) u119 119),Z738⟩,⟨(R u96 Z1546 96),Z5660,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2255 48),Z6704,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3352,(R (R Z7303 u55 55) u119 119),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3637,(R (R Z7497 u55 55) u119 119),(R u1 Z195 1)⟩,⟨Z1034,Z5149,Z1034,Z1034⟩,⟨(R u115 Z1808 115),Z6004,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u48 Z2456 48),(R Z6864 u54 54),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R Z351 u67 67),Z3859,(R Z7632 u61 61),(R Z351 u67 67)⟩,⟨Z1255,Z5261,Z1255,Z1255⟩,⟨Z1977,Z6312,Z1977,Z1977⟩,⟨(R (R Z2864 u54 54) u55 55),(R (R Z6988 u55 55) u119 119),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z599,Z4805,(R Z7768 u61 61),Z599⟩,⟨(R u32 Z1419 32),Z5399,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2169 74),(R Z6582 u54 54),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7120 u37 37),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z770,Z5019,Z770,Z770⟩,⟨(R u32 Z1580 32),Z5702,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2308,(R Z6730 u61 61),Z2308,Z2308⟩,⟨Z3428,(R Z7354 u37 37),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z256,Z3688,(R Z7531 u37 37),Z256⟩,⟨(R u21 (R Z1063 u17 17) 21),Z5178,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1846,Z6058,Z1846,Z1846⟩,⟨(R u112 Z2477 112),(R Z6883 u61 61),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z391,Z3881,(R Z7706 u37 37),Z391⟩,⟨Z1335,Z5286,Z1335,Z1335⟩,⟨(R Z2027 u119 119),Z6374,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7009 u37 37),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z640 u9 9),Z4862,(R Z7788 u54 54),(R Z640 u9 9)⟩,⟨(R u96 Z1457 96),Z5507,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2204,(R (R (R Z6616 u37 37) u55 55) u119 119),Z2204,Z2204⟩,⟨Z3249,Z7139,Z3249,Z3249⟩⟩,⟨⟨Z894,Z5065,Z894,Z894⟩,⟨(R u32 Z1630 32),Z5766,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2340,(R Z6778 u61 61),Z2340,Z2340⟩,⟨Z3460,Z7381,Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36168 ok36168)
