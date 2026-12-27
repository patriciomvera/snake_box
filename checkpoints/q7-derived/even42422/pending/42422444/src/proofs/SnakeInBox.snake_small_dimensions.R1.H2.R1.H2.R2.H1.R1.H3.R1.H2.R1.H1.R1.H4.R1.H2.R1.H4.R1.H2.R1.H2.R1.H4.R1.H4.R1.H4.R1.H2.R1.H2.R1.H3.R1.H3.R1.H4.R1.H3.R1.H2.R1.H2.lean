import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s17899 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 9150485876150976970798) (lf 22541666230281) (lf 22541666230281)) (node (lf 16980091037) (lf 765688905285812236) (lf 16980091037) (lf 16980091037)) (lf 16443547845) (lf 3506545)) (node (node (lf 3959660571) (lf 9150666037728258162766) (lf 3959660571) (lf 3959660571)) (node (lf 4899512329) (lf 107760327360526) (lf 4899512329) (lf 4899512329)) (lf 139104933028083) (lf 7527028270378879615000)) (node (node (lf 12349415588) (lf 90170758316068) (lf 12349415588) (lf 12349415588)) (node (lf 14027399313) (lf 1098968476816916516) (lf 14027399313) (lf 14027399313)) (lf 2105585) (lf 7379481342685233922078)) (node (node (lf 64324987412517) (lf 90162369511432) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241869909) (lf 1098986069003108402) (lf 6241869909) (lf 6241869909)) (lf 3326259) (lf 7600977385056530694184))) (node (node (node (lf 1207006484530167821) (lf 8043708256622689763380) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12819226783) (lf 882782497476739084) (lf 12819226783) (lf 12819226783)) (lf 16980517093) (lf 3375485)) (node (node (lf 85837127663781805736280076) (lf 93469293232136) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 120410416455883) (lf 7453223280784909303834) (lf 120410416455883) (lf 120410416455883)) (lf 140204444672215) (lf 7527055291976643887128)) (node (node (lf 24741897609229) (lf 107756703236129) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777877) (lf 1107975676474867748) (lf 1777877) (lf 1777877)) (lf 3293453) (lf 8043699237328807100446)) (node (node (lf 1515577) (lf 909811792090447880) (lf 1515577) (lf 1515577)) (node (lf 16980353181) (lf 107760327376964) (lf 16980353181) (lf 16980353181)) (lf 3293509) (lf 8855419032465845207080))) (node (node (node (lf 9346855575561) (lf 9298276005921082507318) (lf 9346855575561) (lf 9346855575561)) (node (lf 2105533) (lf 90162503909390) (lf 2105533) (lf 2105533)) (lf 17114734767) (lf 7600770206279531741200)) (node (node (lf 270361) (lf 88520082276364) (lf 270361) (lf 270361)) (node (lf 14832738507) (lf 84667093368858) (lf 14832738507) (lf 14832738507)) (lf 1153058410180837560) (lf 9372080980121890029592)) (node (node (lf 12684992653) (lf 909820588183601185) (lf 12684992653) (lf 12684992653)) (node (lf 8120901719) (lf 107760327360550) (lf 8120901719) (lf 8120901719)) (lf 3375389) (lf 7379481348182792060968)) (node (node (lf 16711622809) (lf 882798990016725000) (lf 16711622809) (lf 16711622809)) (lf 17114587351) (lf 3490125) (lf 7527109346167288709164))) (node (node (node (lf 14228553884) (lf 9372062984415078187066) (lf 14228553884) (lf 14228553884)) (node (lf 116561924391109) (lf 8187592718) (lf 116561924391109) (lf 116561924391109)) (lf 7852679219) (lf 7600959357463881646096)) (node (node (lf 125356406538405) (lf 17247977486) (lf 125356406538405) (lf 125356406538405)) (node (lf 14966972619) (lf 1098962979661971482) (lf 14966972619) (lf 14966972619)) (lf 114852675792889672658288700) (lf 7600896313666168111132)) (node (node (lf 11879702697) (lf 141303619682374) (lf 11879702697) (lf 11879702697)) (node (lf 14564270233) (lf 93466676052010) (lf 14564270233) (lf 14564270233)) (lf 3309863) (lf 8855256902879259574312)) (node (node (lf 104466155389082) (lf 135247849635848) (lf 104466155389082) (lf 104466155389082)) (lf 2105565) (lf 3162467) (lf 9371909854331165917228)))) (node (node (node (node (lf 1188972293469110281) (lf 7527109350565335220276) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 4228309039) (lf 909804095509151756) (lf 4228309039) (lf 4228309039)) (lf 8121098313) (lf 3309941)) (node (node (lf 6107160603) (lf 9150666042126304673878) (lf 6107160603) (lf 6107160603)) (node (lf 13960290500) (lf 8187854862) (lf 13960290500) (lf 13960290500)) (lf 139104664330421) (lf 9371702677753190219800)) (node (node (lf 1342130966160048171) (lf 90170758414372) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 16309248215) (lf 7453367401470543560740) (lf 16309248215) (lf 16309248215)) (lf 3350935) (lf 6863008537417445982238)) (node (node (lf 11363716799950966136868) (lf 107756703039496) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6241820701) (lf 134148203790386) (lf 6241820701) (lf 6241820701)) (lf 3350935) (lf 9150503887250951602216))) (node (node (node (lf 112161729937549) (lf 8043735278220454035508) (lf 112161729937549) (lf 112161729937549)) (node (lf 466993) (lf 1098955282677547020) (lf 466993) (lf 466993)) (lf 16174915757) (lf 3506557)) (node (node (lf 14832345229) (lf 107762944606216) (lf 14832345229) (lf 14832345229)) (node (lf 1679437) (lf 765696601867206682) (lf 1679437) (lf 1679437)) (lf 140204310421687) (lf 7379508360984463310872)) (node (node (lf 97318390292645) (lf 111061479538726) (lf 97318390292645) (lf 97318390292645)) (node (lf 1745093) (lf 909820588183601190) (lf 1745093) (lf 1745093)) (lf 3293455) (lf 8855419026968287068190)) (node (node (lf 8120639543) (lf 90163309215752) (lf 8120639543) (lf 8120639543)) (node (lf 8523604059) (lf 1098986069406154820) (lf 8523604059) (lf 8523604059)) (lf 3227975) (lf 9372026945722454507560))) (node (node (node (lf 96767761850508) (lf 9150485882748046737466) (lf 96767761850508) (lf 96767761850508)) (node (lf 1450145) (lf 90164651393038) (lf 1450145) (lf 1450145)) (lf 139654084739278) (lf 7527028265980833103888)) (node (node (lf 1319065) (lf 90170758299662) (lf 1319065) (lf 1319065)) (node (lf 14832738501) (lf 84670583029786) (lf 14832738501) (lf 14832738501)) (lf 68727732002907) (lf 8043492070646436053020)) (node (node (lf 11142112670088899674126) (lf 10805100594) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 5973385241) (lf 8187854886) (lf 5973385241) (lf 5973385241)) (lf 3522845) (lf 7895990182247599030312)) (node (node (lf 67624193450027) (lf 93466675986440) (lf 67624193450027) (lf 67624193450027)) (lf 778333) (lf 3490133) (lf 7600959372857044434988))) (node (node (node (lf 1761439) (lf 9371900862525073948744) (lf 1761439) (lf 1761439)) (node (lf 47834058006599) (lf 1098971775351734286) (lf 47834058006599) (lf 47834058006599)) (lf 16577896691) (lf 8043708236831480463376)) (node (node (lf 161631296618535) (lf 765700457674129434) (lf 161631296618535) (lf 161631296618535)) (node (lf 7583965263) (lf 90164651409444) (lf 7583965263) (lf 7583965263)) (lf 1153060609204125884) (lf 8043699236229295472668)) (node (node (lf 11879686289) (lf 1107996569813041226) (lf 11879686289) (lf 11879686289)) (node (lf 67626206978123) (lf 9076680883258471776298) (lf 67626206978123) (lf 67626206978123)) (lf 3244331) (lf 8043618178033072422952)) (node (node (lf 4094074925) (lf 111058862293000) (lf 4094074925) (lf 4094074925)) (lf 1777825) (lf 3309923) (lf 7822230230848925761582)))) (node (node (node (node (lf 1155085) (lf 7600959377255090946100) (lf 1155085) (lf 1155085)) (node (lf 8523341855) (lf 7453250294686092181516) (lf 8523341855) (lf 8523341855)) (lf 197920146980936) (lf 3309943)) (node (node (lf 120409073885339) (lf 9372081032898448162936) (lf 120409073885339) (lf 120409073885339)) (node (lf 1663051) (lf 1108019656671526926) (lf 1663051) (lf 1663051)) (lf 2023543) (lf 7527046284777389129752)) (node (node (lf 102266259734699) (lf 90170758578212) (lf 102266259734699) (lf 102266259734699)) (node (lf 16242131158) (lf 909817289648947236) (lf 16242131158) (lf 16242131158)) (lf 3178761) (lf 7600896314765679738910)) (node (node (lf 16443154597) (lf 135247849177096) (lf 16443154597) (lf 16443154597)) (node (lf 14832853205) (lf 1107996566926999602) (lf 14832853205) (lf 14832853205)) (lf 3473729) (lf 9150512894450206359592))) (node (node (node (lf 43432789811215) (lf 7379535399074901999670) (lf 43432789811215) (lf 43432789811215)) (node (lf 1564861) (lf 909804098730672140) (lf 1564861) (lf 1564861)) (lf 138554573095084) (lf 3506559)) (node (node (lf 10551960982613844549658) (lf 111061479538696) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 12249052440094493458444) (lf 909811792090546202) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 2039929) (lf 9371756720948718764056)) (node (node (lf 95119232770189) (lf 141303753916454) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 111055640870950) (lf 1761367) (lf 1761367)) (lf 3522833) (lf 9372062969021915398174)) (node (node (lf 8120639513) (lf 93461307244552) (lf 8120639513) (lf 8120639513)) (node (lf 6376054815) (lf 111058862293062) (lf 6376054815) (lf 6376054815)) (lf 3457353) (lf 7527055302971760164908))) (node (node (node (lf 18388238362) (lf 8855364999165921312826) (lf 18388238362) (lf 18388238362)) (node (lf 1613893) (lf 90168141053966) (lf 1613893) (lf 1613893)) (lf 139653413453998) (lf 6862999522521609830416)) (node (node (lf 160532187643941) (lf 93461307203598) (lf 160532187643941) (lf 160532187643941)) (node (lf 1695823) (lf 9076680874462378754074) (lf 1695823) (lf 1695823)) (lf 69827243630651) (lf 7600815248872875294748)) (node (node (lf 3288719405) (lf 141303753916466) (lf 3288719405) (lf 3288719405)) (node (lf 14564384981) (lf 1108019656671526950) (lf 14564384981) (lf 14564384981)) (lf 3178789) (lf 7379508369780556333096)) (node (node (lf 67623924949019) (lf 134148203626504) (lf 67623924949019) (lf 67623924949019)) (lf 761889) (lf 3318163) (lf 7822338316140471222316))) (node (node (node (lf 10330573028833030774792) (lf 9298239987019668127816) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 179226167328839) (lf 111055640870926) (lf 179226167328839) (lf 179226167328839)) (lf 68727597867093) (lf 8043483061248158040088)) (node (node (lf 26940786663461) (lf 88521021374490) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436448785) (lf 90168141070372) (lf 5436448785) (lf 5436448785)) (lf 1153061708849987774) (lf 9298140883638609985564)) (node (node (lf 3959857203) (lf 141303753949302) (lf 3959857203) (lf 3959857203)) (node (lf 14832853195) (lf 1107978974740922410) (lf 14832853195) (lf 14832853195)) (lf 3391789) (lf 7600959370658021179432)) (node (node (lf 12685107381) (lf 765688905285615628) (lf 12685107381) (lf 12685107381)) (lf 23757471850) (lf 3309929) (lf 8855274920576303972398)))) (node (node (node (node (lf 42334217805837) (lf 7822338320538517733428) (lf 42334217805837) (lf 42334217805837)) (node (lf 17114325179) (lf 909804095509250060) (lf 17114325179) (lf 17114325179)) (lf 8255266891) (lf 3187075)) (node (node (lf 119859250954395) (lf 88521021014024) (lf 119859250954395) (lf 119859250954395)) (node (lf 1486237360290627659) (lf 6272631660065350516762) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 69826975031351) (lf 6641611576436974796824)) (node (node (lf 12483674283) (lf 93469293232166) (lf 12483674283) (lf 12483674283)) (node (lf 1531287651155116117) (lf 9002920925262728740900) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 3326217) (lf 7600959365160463040542)) (node (node (lf 65424633258023) (lf 765696601867108360) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832804045) (lf 135248118464562) (lf 14832804045) (lf 14832804045)) (lf 3178821) (lf 9371900844932887904296))) (node (node (node (lf 1216014782356914191) (lf 9150485880549023481910) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 2105535) (lf 84664945688590) (lf 2105535) (lf 2105535)) (lf 17114734823) (lf 7822104113566684741648)) (node (node (lf 999903581619609754) (lf 76969169657868) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 114912724082829) (lf 765696603746287642) (lf 114912724082829) (lf 114912724082829)) (lf 1153058410315284696) (lf 7600959361861928157208)) (node (node (lf 11879686309) (lf 882798990016725025) (lf 11879686309) (lf 11879686309)) (node (lf 1827031) (lf 107756837699622) (lf 1827031) (lf 1827031)) (lf 3424537) (lf 7600833269868454576168)) (node (node (lf 12416622761) (lf 111055640772616) (lf 12416622761) (lf 12416622761)) (node (lf 14967070927) (lf 1098989367941038154) (lf 14967070927) (lf 14967070927)) (lf 3293515) (lf 7527082324569524437036))) (node (node (node (lf 12080873624) (lf 9298140900131284402234) (lf 12080873624) (lf 12080873624)) (node (lf 178126521434181) (lf 4697931790) (lf 178126521434181) (lf 178126521434181)) (lf 1974449) (lf 8043618164838932889616)) (node (node (lf 125906229502117) (lf 17247551502) (lf 125906229502117) (lf 125906229502117)) (node (lf 43435743043599) (lf 1107970178647900186) (lf 43435743043599) (lf 43435743043599)) (lf 114248065300118170422165562) (lf 9150395794262824747036)) (node (node (lf 3288703017) (lf 107762944622660) (lf 3288703017) (lf 3288703017)) (node (lf 14564368585) (lf 93463186391082) (lf 14564368585) (lf 14564368585)) (lf 3326245) (lf 7896017203845363302440)) (node (node (lf 855787295844155546) (lf 1107993268392067080) (lf 855787295844155546) (lf 855787295844155546)) (lf 2105567) (lf 3473761) (lf 8043708252224643252268))) (node (node (node (lf 1269787) (lf 9150539936938691559502) (lf 1269787) (lf 1269787)) (node (lf 4899528773) (lf 107756837699598) (lf 4899528773) (lf 4899528773)) (lf 13724936103172250681428) (lf 6420223625954293252120)) (node (node (lf 2751782921) (lf 1107974029354909722) (lf 2751782921) (lf 2751782921)) (node (lf 16174948559) (lf 765702104794087460) (lf 16174948559) (lf 16174948559)) (lf 1056881) (lf 8043537107742221467678)) (node (node (lf 7718002739) (lf 76969169485832) (lf 7718002739) (lf 7718002739)) (node (lf 14967070875) (lf 1098971775754993706) (lf 14967070875) (lf 14967070875)) (lf 3359023) (lf 8855337967672552390696)) (node (node (lf 12685058221) (lf 76974001340428) (lf 12685058221) (lf 12685058221)) (lf 16242229476) (lf 3375473) (lf 7527172397661583638574))))) (node (node (node (node (node (lf 40133852274697) (lf 9371873826633658515502) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228341815) (lf 76969169698828) (lf 4228341815) (lf 4228341815)) (lf 16443547813) (lf 3539313)) (node (node (lf 6107144219) (lf 9372026966613175435342) (lf 6107144219) (lf 6107144219)) (node (lf 99135164195684672269221896) (lf 111055641034766) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 139104933028053) (lf 7600815246673852039192)) (node (node (lf 12349472937) (lf 141298250334244) (lf 12349472937) (lf 12349472937)) (node (lf 16174948497) (lf 1107975676205875236) (lf 16174948497) (lf 16174948497)) (lf 3187075) (lf 8043564129339985739806)) (node (node (lf 64325255864357) (lf 2550251528) (lf 64325255864357) (lf 64325255864357)) (node (lf 6241869901) (lf 1107993268392067122) (lf 6241869901) (lf 6241869901)) (lf 3391797) (lf 7822338313941447966760))) (node (node (node (lf 112711552868493) (lf 9150512901047276126260) (lf 112711552868493) (lf 112711552868493)) (node (lf 17114325167) (lf 7453367388276404027404) (lf 17114325167) (lf 17114325167)) (lf 16175112397) (lf 3391869)) (node (node (lf 10478164998020239958028) (lf 3355713544) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 13826097355) (lf 9002749782979330211866) (lf 13826097355) (lf 13826097355)) (lf 140204444672183) (lf 7600842268271616311320)) (node (node (lf 26941055082509) (lf 141300398063654) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832804037) (lf 93461844148262) (lf 14832804037) (lf 14832804037)) (lf 3326221) (lf 8043708244528061857822)) (node (node (lf 3825655861) (lf 84670582833160) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 9002920942854914785348) (lf 1826911) (lf 1826911)) (lf 3342661) (lf 9150566937645734903848))) (node (node (node (lf 82209907429036952849072140) (lf 9372062982216054931510) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1515697) (lf 765702099425329166) (lf 1515697) (lf 1515697)) (lf 16174932143) (lf 8043492064049366286352)) (node (node (lf 270353) (lf 88521021014030) (lf 270353) (lf 270353)) (node (lf 13758980237) (lf 909811792090644506) (lf 13758980237) (lf 13758980237)) (lf 69827377979499) (lf 6346391615862070296604)) (node (node (lf 6936768500368374268044) (lf 1157560355573907498) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973401625) (lf 111055641034790) (lf 5973401625) (lf 5973401625)) (lf 3391773) (lf 7527055300772736909352)) (node (node (lf 1531963) (lf 93463186325512) (lf 1531963) (lf 1531963)) (lf 14967038111) (lf 3457359) (lf 7600896322462261133356))) (node (node (node (lf 1302681) (lf 9372080998813587701818) (lf 1302681) (lf 1302681)) (node (lf 125358017413317) (lf 93461844148238) (lf 125358017413317) (lf 125358017413317)) (lf 8255365235) (lf 7822320286348798918672)) (node (node (lf 125356406571173) (lf 738678859909857306) (lf 125356406571173) (lf 125356406571173)) (node (lf 122059751022794) (lf 1107970178916728858) (lf 122059751022794) (lf 122059751022794)) (lf 14020102025499227422780) (lf 8043618171436002656284)) (node (node (lf 11879702673) (lf 135250735710278) (lf 11879702673) (lf 11879702673)) (node (lf 16711884953) (lf 882798990151155754) (lf 16711884953) (lf 16711884953)) (lf 3326247) (lf 9150404808059149271080)) (node (node (lf 4094124085) (lf 8187854856) (lf 4094124085) (lf 4094124085)) (lf 1810593) (lf 3195235) (lf 7379508373079091216430)))) (node (node (node (node (lf 1188989885655154697) (lf 7600896326860307644468) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 8523341879) (lf 76974001537036) (lf 8523341879) (lf 8523341879)) (lf 8121098281) (lf 3211639)) (node (node (lf 50031738740763) (lf 9150666044325327929434) (lf 50031738740763) (lf 50031738740763)) (node (lf 14497161412) (lf 1098989367538040846) (lf 14497161412) (lf 14497161412)) (lf 9298276040563618513108) (lf 6420241640352802766872)) (node (node (lf 1342130966965354539) (lf 90168610930724) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 14631485652) (lf 9002893903664964468772) (lf 14631485652) (lf 14631485652)) (lf 3482023) (lf 8043600158137004769310)) (node (node (lf 12416622757) (lf 4697735176) (lf 12416622757) (lf 12416622757)) (node (lf 8389369933) (lf 135247849635890) (lf 8389369933) (lf 8389369933)) (lf 3375425) (lf 9371864816135868874792))) (node (node (node (lf 112161730035853) (lf 9371900851529957670964) (lf 112161730035853) (lf 112161730035853)) (node (lf 1056825) (lf 1107962482066505740) (lf 1056825) (lf 1056825)) (lf 15369609389) (lf 3539325)) (node (node (lf 8117414157133615939724) (lf 141300398063624) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 42336231399437) (lf 84665751093274) (lf 42336231399437) (lf 42336231399437)) (lf 9372063017957968363734) (lf 7527082313574408159256)) (node (node (lf 97318390292621) (lf 141300800765990) (lf 97318390292621) (lf 97318390292621)) (node (lf 2007253) (lf 93466675986470) (lf 2007253) (lf 2007253)) (lf 3440913) (lf 9150566932148176764958)) (node (node (lf 3825639465) (lf 882795691481792520) (lf 3825639465) (lf 3825639465)) (node (lf 6376087583) (lf 1107993268660912196) (lf 6376087583) (lf 6376087583)) (lf 3260743) (lf 9298275998224501112872))) (node (node (node (lf 936845490254913676) (lf 9371846811632964010042) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 2105521) (lf 909817289648668686) (lf 2105521) (lf 2105521)) (lf 139654084739246) (lf 7600815242275805528080)) (node (node (lf 1319057) (lf 90168610816014) (lf 1319057) (lf 1319057)) (node (lf 13758931085) (lf 882790194058133530) (lf 13758931085) (lf 13758931085)) (lf 68727732002875) (lf 9371657643955939688476)) (node (node (lf 11879702699) (lf 17247551538) (lf 11879702699) (lf 11879702699)) (node (lf 8120901705) (lf 1098989367538040870) (lf 8120901705) (lf 8120901705)) (lf 3359007) (lf 8855220874082240544808)) (node (node (lf 67624193450011) (lf 107756703334408) (lf 67624193450011) (lf 67624193450011)) (lf 778329) (lf 3539285) (lf 7822320301741961707564))) (node (node (node (lf 117659959279768) (lf 8855401035659521736776) (lf 117659959279768) (lf 117659959279768)) (node (lf 1468220762757857351) (lf 93466675986446) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 2007283) (lf 9371873810140984098832)) (node (node (lf 161631833489447) (lf 1157518573057687578) (lf 161631833489447) (lf 161631833489447)) (node (lf 5436465169) (lf 909817289648685092) (lf 5436465169) (lf 5436465169)) (lf 2089087) (lf 8043708243428550230044)) (node (node (lf 16174686377) (lf 1157560357721391178) (lf 16174686377) (lf 16174686377)) (node (lf 67626341195851) (lf 882798993640816682) (lf 67626341195851) (lf 67626341195851)) (lf 3309867) (lf 8855274917277769089064)) (node (node (lf 4094074909) (lf 134148606820360) (lf 4094074909) (lf 4094074909)) (lf 2105553) (lf 3342691) (lf 9371756733043346669614)))) (node (node (node (node (lf 24740957921293) (lf 7822320306140008218676) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819325111) (lf 765688910654554124) (lf 12819325111) (lf 12819325111)) (lf 197920146980904) (lf 3342711)) (node (node (lf 102265185861787) (lf 88520082333708) (lf 102265185861787) (lf 102265185861787)) (node (lf 50033081294923) (lf 134148606820366) (lf 50033081294923) (lf 50033081294923)) (lf 69827109511255) (lf 7600833261072361553944)) (node (node (lf 102266259734699) (lf 909817295487451172) (lf 102266259734699) (lf 102266259734699)) (node (lf 1744981) (lf 1098968476817080356) (lf 1744981) (lf 1744981)) (lf 3211529) (lf 8043618172535514284062)) (node (node (lf 1098981675520925860) (lf 8187396104) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832853197) (lf 111058862293042) (lf 14832853197) (lf 14832853197)) (lf 3506497) (lf 9371873823335123632168))) (node (node (node (lf 43433863553039) (lf 9150422830154240180278) (lf 43433863553039) (lf 43433863553039)) (node (lf 1564857) (lf 1098955283080577036) (lf 1564857) (lf 1564857)) (lf 131956697825452) (lf 3539327)) (node (node (lf 86441664369572614550798350) (lf 134151224066056) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12249052440094493409292) (lf 1098962979258679322) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 8121147509) (lf 7600896311467144855576)) (node (node (lf 11611234469) (lf 17247977510) (lf 11611234469) (lf 11611234469)) (node (lf 1540295950055702615) (lf 134148203626534) (lf 1540295950055702615) (lf 1540295950055702615)) (lf 3522835) (lf 9372080983420424912926)) (node (node (lf 12416639157) (lf 3355754504) (lf 12416639157) (lf 12416639157)) (node (lf 8523604047) (lf 1108019656671526982) (lf 8523604047) (lf 8523604047)) (lf 3162443) (lf 7600842279266732589100))) (node (node (node (lf 12147990681) (lf 9150512904345811009594) (lf 12147990681) (lf 12147990681)) (node (lf 46734412161093) (lf 93461307244558) (lf 46734412161093) (lf 46734412161093)) (lf 1974385) (lf 7379508356586416799760)) (node (node (lf 160532187676709) (lf 10804936718) (lf 160532187676709) (lf 160532187676709)) (node (lf 44535523139655) (lf 882790197547794458) (lf 44535523139655) (lf 44535523139655)) (lf 69827243499579) (lf 8043537106642709839900)) (node (node (lf 3288719401) (lf 10805526578) (lf 3288719401) (lf 3288719401)) (node (lf 14564384969) (lf 134148606820390) (lf 14564384969) (lf 14564384969)) (lf 3195173) (lf 7527082322370501181480)) (node (node (lf 67623924883483) (lf 135247849472008) (lf 67623924883483) (lf 67623924883483)) (lf 106390194915959185433296928) (lf 3375457) (lf 8043699245025388494892))) (node (node (node (lf 1515673) (lf 9372026963314640552008) (lf 1515673) (lf 1515673)) (node (lf 1646665) (lf 134148203626510) (lf 1646665) (lf 1646665)) (lf 68727597867061) (lf 6198817661073102192664)) (node (node (lf 22542605918217) (lf 141297579507738) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965201) (lf 765702099962249252) (lf 7583965201) (lf 7583965201)) (lf 1056895) (lf 9371927859933582409756)) (node (node (lf 7717953587) (lf 76966753566728) (lf 7717953587) (lf 7717953587)) (node (lf 14832853147) (lf 93466676215850) (lf 14832853147) (lf 14832853147)) (lf 3457325) (lf 7822320299542938452008)) (node (node (lf 12685107373) (lf 76969169502220) (lf 12685107373) (lf 12685107373)) (lf 1892581) (lf 3342697) (lf 9150422825756193669166)))) (node (node (node (node (lf 1206988891270283277) (lf 8043699249423435006004) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 12819292335) (lf 1098955282677383180) (lf 12819292335) (lf 12819292335)) (lf 8255266859) (lf 3219847)) (node (node (lf 119859250970779) (lf 2550407176) (lf 119859250970779) (lf 119859250970779)) (node (lf 1486246156383649867) (lf 738675004639838234) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 13798732086666477846614) (lf 6715398552731947221016)) (node (node (lf 1417261) (lf 141298653020198) (lf 1417261) (lf 1417261)) (node (lf 12544308438262711230532) (lf 9076707901557701165092) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3178765) (lf 8043681222930297585694)) (node (node (lf 65425170161703) (lf 84665750994952) (lf 65425170161703) (lf 65425170161703)) (node (lf 16980353237) (lf 909834881834991684) (lf 16980353237) (lf 16980353237)) (lf 3195205) (lf 8855401018067335692328))) (node (node (node (lf 1216014783430656015) (lf 9150566945342316298294) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1548473) (lf 84667093172238) (lf 1548473) (lf 1548473)) (lf 16175128783) (lf 7379400270195359711248)) (node (node (lf 1318945) (lf 88520081686540) (lf 1318945) (lf 1318945)) (node (lf 121509793849541) (lf 9002776804577094483994) (lf 121509793849541) (lf 121509793849541)) (lf 1153058410315284664) (lf 7822320290746845429784)) (node (node (lf 11879686285) (lf 93463186325537) (lf 11879686285) (lf 11879686285)) (node (lf 2023639) (lf 909834881834975270) (lf 2023639) (lf 2023639)) (lf 3473689) (lf 7822194198753371848744)) (node (node (lf 12416622745) (lf 134148203528200) (lf 12416622745) (lf 12416622745)) (node (lf 17114587355) (lf 1107996567195795530) (lf 17114587355) (lf 17114587355)) (lf 3342667) (lf 7600869300864496861228))) (node (node (node (lf 14228357272) (lf 9371927876426256826426) (lf 14228357272) (lf 14228357272)) (node (lf 178126521466949) (lf 111055640772622) (lf 178126521466949) (lf 178126521466949)) (lf 1990771) (lf 9297996761853464100880)) (node (node (lf 98967590600869) (lf 141300800765966) (lf 98967590600869) (lf 98967590600869)) (node (lf 52232104534031) (lf 84670583193626) (lf 52232104534031) (lf 52232104534031)) (lf 114248139087094465260372026) (lf 6863008536317934354460)) (node (node (lf 3288702993) (lf 107760797139012) (lf 3288702993) (lf 3288702993)) (node (lf 16711885013) (lf 909820588183666730) (lf 16711885013) (lf 16711885013)) (lf 3162407) (lf 7379517376979811090472)) (node (node (lf 104466222637226) (lf 107760327360520) (lf 104466222637226) (lf 104466222637226)) (lf 1826977) (lf 3490145) (lf 9371873825534146887724))) (node (node (node (lf 2080612379) (lf 9298113889528636407886) (lf 2080612379) (lf 2080612379)) (node (lf 40136939708425) (lf 909834881834975246) (lf 40136939708425) (lf 40136939708425)) (lf 13724936103172250681396) (lf 6641584554839210524696)) (node (node (lf 2751766537) (lf 1157560354500165658) (lf 2751766537) (lf 2751766537)) (node (lf 14027448465) (lf 882795691481907236) (lf 14027448465) (lf 14027448465)) (lf 2105599) (lf 6862963501421172195358)) (node (node (lf 11289920815357227335731) (lf 1098955282677071880) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 122610245001371) (lf 1107978975009751082) (lf 122610245001371) (lf 122610245001371)) (lf 3195187) (lf 9150485872852442087464)) (node (node (lf 12685058205) (lf 738667308058443788) (lf 12685058205) (lf 12685058205)) (lf 2007269) (lf 3408241) (lf 7600959373956556062766))))) (node (node (node (node (node (lf 40134926016521) (lf 9150666020136072118318) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228341807) (lf 882782497342275596) (lf 4228341807) (lf 4228341807)) (lf 15369543845) (lf 3178869)) (node (node (lf 50031738724379) (lf 9298276019115222040654) (lf 50031738724379) (lf 50031738724379)) (node (lf 118761216090308) (lf 134148203790350) (lf 118761216090308) (lf 118761216090308)) (lf 139104933028021) (lf 7822176175558769311768)) (node (node (lf 1400875) (lf 765702099425329185) (lf 1400875) (lf 1400875)) (node (lf 14698602709) (lf 90168141168676) (lf 14698602709) (lf 14698602709)) (lf 3252619) (lf 6862999530218191224862)) (node (node (lf 64325524299813) (lf 93461307047944) (lf 64325524299813) (lf 64325524299813)) (node (lf 6241869853) (lf 107760327360562) (lf 6241869853) (lf 6241869853)) (lf 3473717) (lf 7896125290236420390952))) (node (node (node (lf 94568470151309) (lf 9298086853637220974644) (lf 94568470151309) (lf 94568470151309)) (node (lf 17114325151) (lf 882782500966400012) (lf 17114325151) (lf 17114325151)) (lf 16980517069) (lf 3416479)) (node (node (lf 10537361549) (lf 10804936712) (lf 10537361549) (lf 10537361549)) (node (lf 14631403723) (lf 9076536759274302636058) (lf 14631403723) (lf 14631403723)) (lf 136905775308983) (lf 7822203197156533583896)) (node (node (lf 11068316686594672508940) (lf 10805100582) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1810645) (lf 882798990016725030) (lf 1810645) (lf 1810645)) (lf 3211535) (lf 8043735266125826129950)) (node (node (lf 3825655849) (lf 90162503909384) (lf 3825655849) (lf 3825655849)) (node (lf 6376087639) (lf 909834885056249924) (lf 6376087639) (lf 6376087639)) (lf 3162439) (lf 9150666016837537234984))) (node (node (node (lf 82209907429036952849072136) (lf 9372080996614564446262) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1515681) (lf 90163309215758) (lf 1515681) (lf 1515681)) (lf 15503843503) (lf 6641584550441164013584)) (node (node (lf 1319071) (lf 141297579147278) (lf 1319071) (lf 1319071)) (node (lf 14027432133) (lf 1098962979258777626) (lf 14027432133) (lf 14027432133)) (lf 69827377979483) (lf 6862900449926877265948)) (node (node (lf 1433647) (lf 141298653675562) (lf 1433647) (lf 1433647)) (node (lf 5973385289) (lf 134148203790374) (lf 5973385289) (lf 5973385289)) (lf 3473693) (lf 7600842277067709333544)) (node (node (lf 67624059232299) (lf 909820588183601160) (lf 67624059232299) (lf 67624059232299)) (lf 14966972575) (lf 3391829) (lf 7822257251347178405932))) (node (node (node (lf 1761433) (lf 8855365006862502707272) (lf 1761433) (lf 1761433)) (node (lf 125358554284229) (lf 93463186325518) (lf 125358554284229) (lf 125358554284229)) (lf 7986896947) (lf 9150485859658302554128)) (node (node (lf 30239724216359) (lf 88521021112346) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465229) (lf 90163309232164) (lf 5436465229) (lf 5436465229)) (lf 16980549853) (lf 9371783744745506291740)) (node (node (lf 16174686383) (lf 141303753916486) (lf 16174686383) (lf 16174686383)) (node (lf 9150562459341049888920) (lf 7453367404769078444074) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3162411) (lf 9371765736944066543656)) (node (node (lf 4094124077) (lf 1098989367538040840) (lf 4094124077) (lf 4094124077)) (lf 1777873) (lf 3228003) (lf 7527082325669036064814)))) (node (node (node (node (lf 1188989886728896521) (lf 7822257255745224917044) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 4228243487) (lf 765688905822715916) (lf 4228243487) (lf 4228243487)) (lf 7583899689) (lf 3252619)) (node (node (lf 6107389979) (lf 9372081016405773746266) (lf 6107389979) (lf 6107389979)) (node (lf 14497218761) (lf 1107996566926999566) (lf 14497218761) (lf 14497218761)) (lf 9150688575524852891828) (lf 6641602569237720039448)) (node (node (lf 1342130966965370923) (lf 141298250432548) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 16242098388) (lf 9076680879959936892964) (lf 16242098388) (lf 16242098388)) (lf 3514795) (lf 9150404802561591132190)) (node (node (lf 16443187381) (lf 111055640576008) (lf 16443187381) (lf 16443187381)) (node (lf 6241755165) (lf 8187854898) (lf 6241755165) (lf 6241755165)) (lf 3408193) (lf 7896134297435675148328))) (node (node (node (lf 918828892453732493) (lf 9150548929844295155764) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1056817) (lf 76974001799180) (lf 1056817) (lf 1056817)) (lf 16980222125) (lf 3359103)) (node (node (lf 1302559) (lf 10805100552) (lf 1302559) (lf 1302559)) (node (lf 44535388872717) (lf 882790193923670042) (lf 44535388872717) (lf 44535388872717)) (lf 9150697582724241866934) (lf 7600869289869380583448)) (node (node (lf 11879686315) (lf 134151224066086) (lf 11879686315) (lf 11879686315)) (node (lf 14832804037) (lf 107756703334438) (lf 14832804037) (lf 14832804037)) (lf 3457297) (lf 9298140884738121613342)) (node (node (lf 3825639449) (lf 90164651393032) (lf 3825639449) (lf 3825639449)) (node (lf 6376054863) (lf 1098989367538040902) (lf 6376054863) (lf 6376054863)) (lf 3293511) (lf 6641611587432091074604))) (node (node (node (lf 114361021759633) (lf 8043699252721969889338) (lf 114361021759633) (lf 114361021759633)) (node (lf 2105505) (lf 1098968476816801806) (lf 2105505) (lf 2105505)) (lf 131956832059566) (lf 7379472327789397770256)) (node (node (lf 29140078370853) (lf 10804838414) (lf 29140078370853) (lf 29140078370853)) (node (lf 14832738445) (lf 7453367395972985421850) (lf 14832738445) (lf 14832738445)) (lf 68727731871803) (lf 7379454319987958022172)) (node (node (lf 12819226795) (lf 111061479538738) (lf 12819226795) (lf 12819226795)) (node (lf 5973286937) (lf 1107996566926999590) (lf 5973286937) (lf 5973286937)) (lf 3490079) (lf 9150368779262130241576)) (node (node (lf 32439015923739) (lf 4698030088) (lf 32439015923739) (lf 32439015923739)) (lf 761945) (lf 3424599) (lf 9371846803936382615596))) (node (node (node (lf 1253401) (lf 9150548940839411433544) (lf 1253401) (lf 1253401)) (node (lf 179225630408775) (lf 107756703334414) (lf 179225630408775) (lf 179225630408775)) (lf 2023667) (lf 9372080975723843518480)) (node (node (lf 161631833538599) (lf 88521021210650) (lf 161631833538599) (lf 161631833538599)) (node (lf 5436448841) (lf 1098968476816818212) (lf 5436448841) (lf 5436448841)) (lf 115457138711704186634616894) (lf 8855419025868775440412)) (node (node (lf 16174686353) (lf 134151224115316) (lf 16174686353) (lf 16174686353)) (node (lf 67626072629275) (lf 909820588183830570) (lf 67626072629275) (lf 67626072629275)) (lf 3326251) (lf 9150422822457658785832)) (node (node (lf 4094009373) (lf 738667307118739468) (lf 4094009373) (lf 4094009373)) (lf 1712289) (lf 3178857) (lf 7600896323561772761134)))) (node (node (node (node (lf 42333143965709) (lf 9371846808334429126708) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819325103) (lf 882782497342373900) (lf 12819325103) (lf 12819325103)) (lf 197919609782312) (lf 3449251)) (node (node (lf 119857371906203) (lf 88521021857818) (lf 119857371906203) (lf 119857371906203)) (node (lf 58829174317131) (lf 135248118464526) (lf 58829174317131) (lf 58829174317131)) (lf 69827109511223) (lf 7822194189957278826520)) (node (node (lf 11678351531) (lf 1107975676944629796) (lf 11678351531) (lf 11678351531)) (node (lf 64327403610181) (lf 1107975676206039076) (lf 64327403610181) (lf 64327403610181)) (lf 3227913) (lf 9297996769550045495326)) (node (node (lf 1499191) (lf 738675003700232200) (lf 1499191) (lf 1499191)) (node (lf 16980353243) (lf 1108019656671526962) (lf 16980353243) (lf 16980353243)) (lf 3522881) (lf 7896161319033439420456))) (node (node (node (lf 43433863667727) (lf 9371783759039157452854) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564849) (lf 1107962482335334412) (lf 1564849) (lf 1564849)) (lf 138554572898476) (lf 6641512492847125954576)) (node (node (lf 12819095707) (lf 725164211797442572) (lf 12819095707) (lf 12819095707)) (node (lf 114912724082885) (lf 1107970178647638042) (lf 114912724082885) (lf 114912724082885)) (lf 8121131065) (lf 9371783742546483036184)) (node (node (lf 12684992683) (lf 93469293297706) (lf 12684992683) (lf 12684992683)) (node (lf 16577667287) (lf 135247849472038) (lf 16577667287) (lf 16577667287)) (lf 3375385) (lf 7379472340983537303592)) (node (node (lf 12416639145) (lf 107756703236104) (lf 12416639145) (lf 12416639145)) (node (lf 6375989279) (lf 134148606820422) (lf 6375989279) (lf 6375989279)) (lf 3195211) (lf 7822203208151649861676))) (node (node (node (lf 14295474329) (lf 9150548933142830039098) (lf 14295474329) (lf 14295474329)) (node (lf 1459212463857270853) (lf 3355754510) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1657395039200477232) (lf 9150395787665754980368)) (node (node (lf 99517413531813) (lf 17247387662) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535523139599) (lf 909811792090808346) (lf 44535523139599) (lf 44535523139599)) (lf 67627146502203) (lf 7379472334386467536924)) (node (node (lf 3288719377) (lf 17247977522) (lf 3288719377) (lf 3288719377)) (node (lf 16711885015) (lf 135248118464550) (lf 16711885015) (lf 16711885015)) (lf 3260709) (lf 7600869298665473605672)) (node (node (lf 103916399583387) (lf 8187691016) (lf 103916399583387) (lf 103916399583387)) (lf 1827033) (lf 3408225) (lf 9371864818334892130348))) (node (node (node (lf 1777817) (lf 9372062992111659581512) (lf 1777817) (lf 1777817)) (node (lf 44535120453701) (lf 135247849472014) (lf 44535120453701) (lf 44535120453701)) (lf 66528305913909) (lf 8043492068447412797464)) (node (node (lf 2751782949) (lf 909815645750247450) (lf 2751782949) (lf 2751782949)) (node (lf 14027448525) (lf 765702101304426532) (lf 14027448525) (lf 14027448525)) (lf 1056893) (lf 9372062967922403770396)) (node (node (lf 3959873587) (lf 76968364179464) (lf 3959873587) (lf 3959873587)) (node (lf 121510733373595) (lf 9002920928561263624234) (lf 121510733373595) (lf 121510733373595)) (lf 3506477) (lf 7896107275837910876200)) (node (node (lf 12685107357) (lf 76970511679500) (lf 12685107357) (lf 12685107357)) (lf 1990885) (lf 3359083) (lf 9297996778346138517550)))) (node (node (node (node (lf 1207006483456327693) (lf 9371864822732938641460) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 12819292319) (lf 1107962482066341900) (lf 12819292319) (lf 12819292319)) (lf 7181262891) (lf 3244411)) (node (node (lf 1286173) (lf 10804838408) (lf 1286173) (lf 1286173)) (node (lf 1486246157188956235) (lf 7231862351899992031258) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 13798732086666477846582) (lf 6862972505321892069400)) (node (node (lf 26941055131685) (lf 10804936742) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564368581) (lf 909817292870205476) (lf 14564368581) (lf 14564368581)) (lf 3195149) (lf 9150485867354883948574)) (node (node (lf 11437512784544570728498) (lf 882790193923571720) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 16980353229) (lf 1098986069003124804) (lf 16980353229) (lf 16980353229)) (lf 3227973) (lf 9150548923247225389096))) (node (node (node (lf 1216014783430770703) (lf 9150666024534118629430) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1548465) (lf 1098962979258581006) (lf 1548465) (lf 1548465)) (lf 16175128751) (lf 7600761199080276983824)) (node (node (lf 270367) (lf 76974471397388) (lf 270367) (lf 270367)) (node (lf 13758980293) (lf 9076563780872066908186) (lf 13758980293) (lf 13758980293)) (lf 9445854497302812229816) (lf 9371846792941266337816)) (node (node (lf 103915460010125) (lf 93469293461546) (lf 103915460010125) (lf 103915460010125)) (node (lf 1777753) (lf 1098986069003108390) (lf 1777753) (lf 1777753)) (lf 3490073) (lf 7895981175048344272936)) (node (node (lf 16711622837) (lf 8187592712) (lf 16711622837) (lf 16711622837)) (node (lf 14967070879) (lf 1108019656939978868) (lf 14967070879) (lf 14967070879)) (lf 3391821) (lf 7822230229749414133804))) (node (node (node (lf 116560313417880) (lf 9150666026733141884986) (lf 116560313417880) (lf 116560313417880)) (node (lf 117111747322053) (lf 134148203528206) (lf 117111747322053) (lf 117111747322053)) (lf 7986913395) (lf 9371783738148436525072)) (node (node (lf 1026919682631073957) (lf 141303619682318) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12322848423588720623630) (lf 9002920919765170602010) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 2072701) (lf 9150404801462079504412)) (node (node (lf 7583703057) (lf 141300398080068) (lf 7583703057) (lf 7583703057)) (node (lf 14564368537) (lf 1098971775351799850) (lf 14564368537) (lf 14564368537)) (lf 3211559) (lf 7527091329569755938856)) (node (node (lf 104466222637210) (lf 111055641034760) (lf 104466222637210) (lf 104466222637210)) (lf 1810649) (lf 3514795) (lf 8043735273822407524396))) (node (node (node (lf 32437673631771) (lf 9298140911126400680014) (lf 32437673631771) (lf 32437673631771)) (node (lf 4899528713) (lf 1098986069003108366) (lf 4899528713) (lf 4899528713)) (lf 13724918087124272185396) (lf 6715371531134182948888)) (node (node (lf 101166882300068) (lf 88521021800474) (lf 101166882300068) (lf 101166882300068)) (node (lf 14027432137) (lf 90164651507748) (lf 14027432137) (lf 14027432137)) (lf 2105597) (lf 8043555122140730982430)) (node (node (lf 1482805) (lf 76974001324040) (lf 1482805) (lf 1482805)) (node (lf 14698504347) (lf 107756837699634) (lf 14698504347) (lf 14698504347)) (lf 3277107) (lf 9298059825442386935848)) (node (node (lf 16980091061) (lf 738667309400621068) (lf 16980091061) (lf 16980091061)) (lf 1876165) (lf 3457393) (lf 7822320302841473335342))))) (node (node (node (node (node (lf 40134926082057) (lf 9372080992216517935150) (lf 40134926082057) (lf 40134926082057)) (node (lf 8523341883) (lf 76970511876108) (lf 8523341883) (lf 8523341883)) (lf 2023655) (lf 3277173)) (node (node (lf 3959676955) (lf 9372062995410194464846) (lf 3959676955) (lf 3959676955)) (node (lf 118761216090308) (lf 135247849635854) (lf 118761216090308) (lf 118761216090308)) (lf 136905641074869) (lf 7895963151853741735960)) (node (node (lf 58827026571307) (lf 765702107411333156) (lf 58827026571307) (lf 58827026571307)) (node (lf 16309248213) (lf 882795691616272420) (lf 16309248213) (lf 16309248213)) (lf 3318163) (lf 8043591150937750011934)) (node (node (lf 11363716799950966136882) (lf 3355557896) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6241820749) (lf 111055641034802) (lf 6241820749) (lf 6241820749)) (lf 3359031) (lf 8043699242826365239336))) (node (node (node (lf 112160656195725) (lf 9371873829932193398836) (lf 112160656195725) (lf 112160656195725)) (node (lf 516153) (lf 909804095509413900) (lf 516153) (lf 516153)) (lf 16980517037) (lf 3441021)) (node (node (lf 12684861581) (lf 8657453064) (lf 12684861581) (lf 12684861581)) (node (lf 14631420107) (lf 738675009471676442) (lf 14631420107) (lf 14631420107)) (lf 140204310421719) (lf 9371729699350954491928)) (node (node (lf 11068316686594672459788) (lf 17247551526) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 16443416773) (lf 93463186325542) (lf 16443416773) (lf 16443416773)) (lf 3244303) (lf 8043744273325080887326)) (node (node (lf 3825655833) (lf 765702099425329160) (lf 3825655833) (lf 3825655833)) (node (lf 6376087631) (lf 9076897070334237114436) (lf 6376087631) (lf 6376087631)) (lf 3211591) (lf 9298239969427482083368))) (node (node (node (lf 82209907429036952849055752) (lf 8855337977568157040698) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 2105529) (lf 882795691481792526) (lf 2105529) (lf 2105529)) (lf 17114456239) (lf 7379454313390888255504)) (node (node (lf 1319069) (lf 90162369667086) (lf 1319069) (lf 1319069)) (node (lf 14027432077) (lf 1107970178647736346) (lf 14027432077) (lf 14027432077)) (lf 69827377979451) (lf 7600770212876601507868)) (node (node (lf 25841409253391) (lf 107762944606258) (lf 25841409253391) (lf 25841409253391)) (node (lf 8120901717) (lf 135247849635878) (lf 8120901717) (lf 8120901717)) (lf 3490077) (lf 7822203205952626606120)) (node (node (lf 34638576050203) (lf 1107978974740693000) (lf 34638576050203) (lf 34638576050203)) (lf 17114587295) (lf 3424597) (lf 7527172396562072010796))) (node (node (node (lf 1499295) (lf 9150512912042392404040) (lf 1499295) (lf 1499295)) (node (lf 125358554316997) (lf 909820588183601166) (lf 125358554316997) (lf 125358554316997)) (lf 8255332403) (lf 9371846788543219826704)) (node (node (lf 1324087980348211239) (lf 141297579245594) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5436465225) (lf 882795691481808932) (lf 5436465225) (lf 5436465225)) (lf 16980353213) (lf 7527172387765978988572)) (node (node (lf 11879686313) (lf 17247977542) (lf 11879686313) (lf 11879686313)) (node (lf 1794139) (lf 9002893906963499352106) (lf 1794139) (lf 1794139)) (lf 3195179) (lf 7379535391378320605224)) (node (node (lf 4094124061) (lf 1107996566926999560) (lf 4094124061) (lf 4094124061)) (lf 2105561) (lf 3260771) (lf 7600869301964008489006)))) (node (node (node (node (lf 1188989886728962057) (lf 7527172400960118521908) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8523341871) (lf 765688907164893196) (lf 8523341871) (lf 8523341871)) (lf 8120770601) (lf 3277175)) (node (node (lf 120407194837147) (lf 9298276037806919712880) (lf 120407194837147) (lf 120407194837147)) (node (lf 118761216090308) (lf 111058862293006) (lf 118761216090308) (lf 118761216090308)) (lf 9298262528114529304756) (lf 7379472332187444281368)) (node (node (lf 102816082665643) (lf 882795691481792545) (lf 102816082665643) (lf 102816082665643)) (node (lf 16242131156) (lf 882795695105933348) (lf 16242131156) (lf 16242131156)) (lf 3547567) (lf 7379535385880762466334)) (node (node (lf 12685058213) (lf 134148203331592) (lf 12685058213) (lf 12685058213)) (node (lf 8389369885) (lf 1098989367538040882) (lf 8389369885) (lf 8389369885)) (lf 3440961) (lf 8855364989270316662824))) (node (node (node (lf 25840603766799) (lf 9371909858729212428340) (lf 25840603766799) (lf 25840603766799)) (node (lf 96718788214909369626001440) (lf 9076707888363561631756) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 138554573095116) (lf 3383707)) (node (node (lf 10551960966121102983182) (lf 17247551496) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 51132458639373) (lf 84667093270554) (lf 51132458639373) (lf 51132458639373)) (lf 9372058511608756486326) (lf 7822230218754297856024)) (node (node (lf 103915460059301) (lf 141303619682342) (lf 103915460059301) (lf 103915460059301)) (node (lf 16443416773) (lf 4698030118) (lf 16443416773) (lf 16443416773)) (lf 3490065) (lf 9371927861033094037534)) (node (node (lf 3825541145) (lf 909817289648668680) (lf 3825541145) (lf 3825541145)) (node (lf 8523604055) (lf 1107996566926999622) (lf 8523604055) (lf 8523604055)) (lf 3342663) (lf 7379481350381815316524))) (node (node (node (lf 417819) (lf 8043708259921224646714) (lf 417819) (lf 417819)) (node (lf 9445588753034933305504) (lf 1107975676205760526) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 139654084542638) (lf 7379481334988652527632)) (node (node (lf 160531650773029) (lf 17247289358) (lf 160531650773029) (lf 160531650773029)) (node (lf 8117504253868195217548) (lf 9002893898167406329882) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 69827243630683) (lf 7527028272577902870556)) (node (node (lf 104465417232554) (lf 141300800766002) (lf 104465417232554) (lf 104465417232554)) (node (lf 8120901657) (lf 111058862293030) (lf 8120901657) (lf 8120901657)) (lf 3522847) (lf 9371729708147047514152)) (node (node (lf 67623924949035) (lf 111055640870920) (lf 67623924949035) (lf 67623924949035)) (lf 1056861) (lf 3539291) (lf 7600977387255553949740))) (node (node (node (lf 1261056277933719577) (lf 8855419050058031251528) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 179226167279687) (lf 4698030094) (lf 179226167279687) (lf 179226167279687)) (lf 2007157) (lf 6420169582758764707864)) (node (node (lf 1384489) (lf 141297579343898) (lf 1384489) (lf 1384489)) (node (lf 7583965261) (lf 1107975676205776932) (lf 7583965261) (lf 7583965261)) (lf 14093889002893308837950) (lf 9150566931048665137180)) (node (node (lf 3691421747) (lf 135250735743094) (lf 3691421747) (lf 3691421747)) (node (lf 12765696389844770185242) (lf 1098971775351963690) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3375405) (lf 7527172394363048755240)) (node (node (lf 8389107741) (lf 76968364195852) (lf 8389107741) (lf 8389107741)) (lf 9445732885817342951584) (lf 3211625) (lf 8043618181331607306286)))) (node (node (node (node (lf 42334217707533) (lf 7600977391653600460852) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819325087) (lf 76970511974412) (lf 12819325087) (lf 12819325087)) (lf 197920146653224) (lf 3506553)) (node (node (lf 981886983952629915) (lf 10804641800) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 58829979639883) (lf 738675003834531866) (lf 58829979639883) (lf 58829979639883)) (lf 66528440148023) (lf 9371720692151699734552)) (node (node (lf 12483657899) (lf 1157560355171254308) (lf 12483657899) (lf 12483657899)) (node (lf 64327672045637) (lf 90168141332516) (lf 64327672045637) (lf 64327672045637)) (lf 3293449) (lf 9371783745845017919518)) (node (node (lf 65424767508519) (lf 84664945688584) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832853149) (lf 134148606820402) (lf 14832853149) (lf 14832853149)) (lf 3547567) (lf 8043735271623384268840))) (node (node (node (lf 1215997190170869775) (lf 8855337975369133785142) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1564833) (lf 738675003700232206) (lf 1564833) (lf 1564833)) (lf 138553767592108) (lf 7379382255796850196496)) (node (node (lf 14966579355) (lf 765688905285771276) (lf 14966579355) (lf 14966579355)) (node (lf 14027432139) (lf 84670582931482) (lf 14027432139) (lf 14027432139)) (lf 113643749955258445950812216) (lf 7527172385566955733016)) (node (node (lf 11611234445) (lf 141298653085738) (lf 11611234445) (lf 11611234445)) (node (lf 1777879) (lf 8187691046) (lf 1777879) (lf 1777879)) (lf 3408153) (lf 7527046293573482151976)) (node (node (lf 16711622839) (lf 4697931784) (lf 16711622839) (lf 16711622839)) (node (lf 14967070935) (lf 135248118464582) (lf 14967070935) (lf 14967070935)) (lf 3244363) (lf 9371729710346070769708))) (node (node (node (lf 14295670941) (lf 9150566947541339553850) (lf 14295670941) (lf 14295670941)) (node (lf 178125984563269) (lf 107756703236110) (lf 178125984563269) (lf 178125984563269)) (lf 1974481) (lf 7600896307069098344464)) (node (node (lf 125905692598437) (lf 141300398063630) (lf 125905692598437) (lf 125905692598437)) (node (lf 52232104534087) (lf 1098962979258941466) (lf 52232104534087) (lf 52232104534087)) (lf 114248139091603013227069498) (lf 6862972507520915324956)) (node (node (lf 7583703087) (lf 107756837699617) (lf 7583703087) (lf 7583703087)) (node (lf 14564384921) (lf 882798990016790570) (lf 14564384921) (lf 14564384921)) (lf 3309861) (lf 7822230227550390878248)) (node (node (lf 105015911211163) (lf 909834881834975240) (lf 105015911211163) (lf 105015911211163)) (lf 1827025) (lf 3440993) (lf 7822347323339725979692))) (node (node (node (lf 14564139161) (lf 8043708269816829296716) (lf 14564139161) (lf 14564139161)) (node (lf 48933166964805) (lf 8187691022) (lf 48933166964805) (lf 48933166964805)) (lf 68727329169461) (lf 6346436649659320827928)) (node (node (lf 3288670247) (lf 1098966830100152346) (lf 3288670247) (lf 3288670247)) (node (lf 14027448521) (lf 7453250307880231714852) (lf 14027448521) (lf 14027448521)) (lf 1056889) (lf 7379454321087469649950)) (node (node (lf 7717969971) (lf 765688905285599240) (lf 7717969971) (lf 7717969971)) (node (lf 14967070923) (lf 9076707904856236048426) (lf 14967070923) (lf 14967070923)) (lf 3522861) (lf 8043681228427855724584)) (node (node (lf 16980091067) (lf 909804095508955148) (lf 16980091067) (lf 16980091067)) (lf 1990887) (lf 3285391) (lf 9371783754641110941742)))) (node (node (node (node (lf 1207006484530069517) (lf 7822347327737772490804) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 17114325175) (lf 76974001635340) (lf 17114325175) (lf 17114325175)) (lf 1630370142498668586) (lf 3277179)) (node (node (lf 10478164998020239958042) (lf 93461307203592) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1486246157188972619) (lf 738675005982015514) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 13798705064518622036022) (lf 7379481339386699038744)) (node (node (lf 33538124898341) (lf 17247387686) (lf 33538124898341) (lf 33538124898341)) (node (lf 16443449557) (lf 1098968477220110372) (lf 16443449557) (lf 16443449557)) (lf 3244301) (lf 7600977379558972555294)) (node (node (lf 135252682408119) (lf 84667093172232) (lf 135252682408119) (lf 135252682408119)) (node (lf 14832738461) (lf 1107993268392083524) (lf 14832738461) (lf 14832738461)) (lf 3260741) (lf 9371909852132142661672))) (node (node (node (lf 1187857) (lf 9372026953419035902006) (lf 1187857) (lf 1187857)) (node (lf 1548449) (lf 1107970178647539726) (lf 1548449) (lf 1548449)) (lf 17114734799) (lf 7379409277394614468624)) (node (node (lf 270365) (lf 1107962482805096460) (lf 270365) (lf 270365)) (node (lf 112713566560397) (lf 882790193923768346) (lf 112713566560397) (lf 112713566560397)) (lf 1153058410315055288) (lf 9371873814539030609944)) (node (node (lf 11611185293) (lf 93467145977898) (lf 11611185293) (lf 11611185293)) (node (lf 5973401673) (lf 1107993268392067110) (lf 5973401673) (lf 5973401673)) (lf 3522841) (lf 6715398561528040243240)) (node (node (lf 16711622825) (lf 93461844148232) (lf 16711622825) (lf 16711622825)) (lf 14967038159) (lf 3457357) (lf 9371756731943835041836))) (node (node (node (lf 14228553880) (lf 9298276008120105762874) (lf 14228553880) (lf 14228553880)) (node (lf 1026937276964864197) (lf 135247849373710) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 8255348851) (lf 7527172381168909221904)) (node (node (lf 125355869667493) (lf 141303753916430) (lf 125355869667493) (lf 125355869667493)) (node (lf 14027448523) (lf 9076707896060143026202) (lf 14027448523) (lf 14027448523)) (lf 68727732084797) (lf 7379535384781250838556)) (node (node (lf 11879702701) (lf 1107993268392067105) (lf 11879702701) (lf 11879702701)) (node (lf 16711885001) (lf 1107978974740758570) (lf 16711885001) (lf 16711885001)) (lf 3260711) (lf 7822239234749645635624)) (node (node (lf 103366643761306) (lf 134148203790344) (lf 103366643761306) (lf 103366643761306)) (lf 1810641) (lf 3539297) (lf 9371900847131911159852))) (node (node (node (lf 50029859676187) (lf 9371927887421373104206) (lf 50029859676187) (lf 50029859676187)) (node (lf 48933166948361) (lf 1107993268392067086) (lf 48933166948361) (lf 48933166948361)) (lf 13724936101522781667380) (lf 7379454317788934766616)) (node (node (lf 11812544676) (lf 141297579933722) (lf 11812544676) (lf 11812544676)) (node (lf 14027432081) (lf 909817289648783396) (lf 14027432081) (lf 14027432081)) (lf 2105593) (lf 6862972508620426952734)) (node (node (lf 33538661834789) (lf 84664140283912) (lf 33538661834789) (lf 33538661834789)) (node (lf 999920078253801626) (lf 909834881834975282) (lf 999920078253801626) (lf 999920078253801626)) (lf 3309875) (lf 9371846801737359360040)) (node (node (lf 16980091053) (lf 738667312890281996) (lf 16980091053) (lf 16980091053)) (lf 1876133) (lf 3482023) (lf 8855337970971087274030))))))
set_option maxRecDepth 524288 in
private def p17899 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e3a3cec2410472076a309c4ff0c261d9a3bbc0ef0ab91d3627f87768e972f2460244098e961ffc3a684090e811dde3d087758f4610243bb456d89fe15b43ba479b898e1eaa2b6c4ff0f3615b43ce47758f3621b4205877490d7034c42ec3f118561542423cbf101d920f65df859a907330b412d4837899e0fc230ec41906da0a7a282c4db0a0a18723d0c50109fe21bc445840f0f412016479894a8e97140427f874a8c27102c424451b880e238446a8467119e091c11c819f11be0664402850109f60fac1ec851b05c6236c2278419028a319228dc8d907ee0fac1f3876306fa0cc4152830f0a3603ac077825d0eb5146e2b185890c2615842e885ad11be09bc24f82790a362372402c8d5009e23123cdc5010f351e9e3d4850109fe1e9c263876710ba103c42347a78a0213fc27e87a69003301c138479b8f3615b443547ff88161034400474b900a1d2c20787fe8ec70fdc1be83108b43174413c85a104ad1d861f9850109fa13ec3fb87f5098a1fbc150842e8bcf179c1f8475b8a0213fc3ad883d106e102c41c451b8a36235a3adc50109fe1d843b184090eb5319e5f580ea8f1f1e3c3c884090ee12fde5fb80ec8f3b10243ce4c6597d603b2631c5eb07e1223e2f183f090e30cc413847a7911e1e9c207887098c3118c233895098bf0aa42834c5d84f2095a62dc03100661c0a5e7c3f1179e09b262bc3eb07b20b8c62b4c598e02198262bc50109f6092c11c814f089d0a2e181816d00990a2614483e50515315617e839307dd055e0ab8454891312241cd84e898a707bc2714c518a9614d22a7c3fd04c50ace12982ed0565143e1a2825305050dbe058836f0a1e153a624c34300dd028e0618015071a028a623c0bf03da004c0514c3d88d60cac18745cf87a6173c0374bf597ea03aa5f6c3fd04c924de61e825891bb237425988de90b70ffc5f646f38c0214be2ee852e80e30304038451b8802146a2a3c5dd0a8d1b961fd83f88d97216c37986e501161b2a42dcc470e2e01fc42d48eb91d631240e881d3126d31264a281cd12a923ae47588ff039e23ba623c08500fa1cba610c1d3021522be202826490eb13f428084308a3713fc27e851a8a73185429c458f8b1e08ba30bc501184114ae29c86150a55143606086170a1a311a2e4c50d0b91161e31785868a7b177429e47a9915e0f9c27d83eb050e21cc27f887504961ea2457c3fd07d60f9c14688ab8652099228dc32f0a3521ce45788aa8f53091c081850109f621cc20487a890e7140427d8c4910e5313e1e985cf8a7218542eb452d8626016a285c50b0a59143e28785ce92bb0fac1f3828c8a9718bc2a5451b88d6122a281c5b30a06146c01048ab92ba09f44554c4d87fa099a305c61b0c1522be14088ae8f53103c3d44c4b88060382624c40b0efd311e29e806e988b210c12b4c4384b6210e42180d08a63143c29845fb979e0fc22b8c5fb0ae13106201819101c52f161f88bc5053530fe12b8c3d9086033a2fec50b0bf922be4578279115516c62ff85b0987709bc61cc259186f2f4c2d246238c4a188a61acbc9021530ce44480ea9087155c41fc5d10b411d9627d8501107e13fc421840b0eca30c61258247020514fe287853e985f095c616c3f10b3230ae30c85e09853090411c81dc97bb0aac5ee4c2781d23096006855b0a2318642884bf58ac62fd41374c238a86028a610c4fb0895307e11c83d90171246e1e9891b0635174e1e984ef0b06174a60ec0c703ea084c1274c1b85ee0ee460e8c1b07de0a841ac8266983b0e441c982668b1b16341174bc787e22f1c0844c1b85ee0b8a38cc37f06151c0638c803300621c0238cc719005e1fea2eac50f0bbd150e1e985430c4a175239fc765041e1cfa60cc6250ae1246e2ea85c58c4a17122edc50d0bb60f4a316c3d505c517062ee85c08b17068c24c822f09de162c2c1c62f0c5906260c4822f0b0618942c6425d84ba0a3a48cc9191236093a5edcbdb021515761f8855d01d1305e29385a8982b101c1fc45278c1a149a277c4f309dd304e3128542982308bc2fe85ff0b21303e194830e981b16f42fdc6250bf5302e306861c80470fac126824b0046012a3b5c4fd09f6302c26584d109aa22323b3c50109fe1db43b384090ed512ae23684aa981713f427d8c099812216c264c4c910c5302626784c310b12fc65f8826c980f17442d64c05828e0432601c0e918030344444cbe10ab515b628084ff11111426284856c97ff107414f8bdb02192fee28084fd17f52ff65ec826c97f70fcc2184bf98a12158a5fbc56304e22fd628485ae8a4b186c2924bf392a2013c47d4bf18b5a17442b048f3809e23ca41ec50109fe1034207883c91131034207888897bf2f7c1f845b78c1a16da2acc5090ab12fa628084fd17d12fbe15f826697db140427e813308612fae1f8855d8aba186c2f14be9857a10ba5f3c0f501a12f9613c826c895713fc27d84aa97c72efc2bd4be18c321542283c50705392f165e285b68afb17dc2be4bdf8bd216e414f4bdd853a2f5412b4bdb8ad616e62e885b88a0f16e41f885070bd12f665e685b497af0a7412d8bd58b662f4e30c859889570cec2554bd188ba0fc25e7c5e3179b186c2d34bcb87e22f1c08645698c1a15a2282c5050bcb17941f84bc987e22f1e2b48bc58c1a17925e1c0ed1783159c5dfc61b0ab9) (ReplayFast.packedGroup 6 0x12cc20b447b896611ea3adc77701be046c5e345a78bca0fc42db8c070b4d1d36536827b130d1cc616c829a8e3b046c06f470d8372040a37ac18b01c1184e30985ba8b4f0b642d3826c8dbb17941f885b7107e0a74317c3670c5d1996198826e8c5f0c3c312c31304b50dbe1d5836e8c370ca41864619864e0c3230ac3f105b220022a1cc0704dd09fe13f85428c271424084460d83621112305c0f3019d181e25984108c0b153411745ff86ce0a7a2fbcbc10211066e0a380ec832f066c0cb84448af315e427d45f58bf609ba2f7c18101a517b6139831304c917ae2f281470ad204222f4c27904dd178e0a381088bc309f413745df8502267a2eec4b308f9176620280e28baf0bfc02645d58082007a2e8c17d0919173613d826e8b8f243c22245c381f6033a2dfc14508a6113224fc4b3111e182c24f45bd88a611222d6c40504cd169e14d82730552098a04cc0a50131166616c82708b2f0294030459588aa17f427d458b8416162a1b7c0bd06dd164e05f8c2282af13e40ab450f85da143a2c8c0c118910ace1c382b28b1313d462940a1817e028204fc0bf013d13b627984ec896f13dc25b40478186011a021c0c3008501be060806e89c313d427044e389ea138a22ac4f908a901462cb80508aef165c2bb45498b2e15222a6c5dd0a9916062c485808a47162429145198b121462290c5d10a41145e2e885168af317fc2e145738bfe16fa2b1c5ff0ae5154630a85cc8a6718542e345298c4a16f220fc62f083d147e2fb86068a37183428f45138c3617ba280c61b0a2513fe30c860489fb18642f6441f8bea107a1f8c5e907e10f4e2ef83d289f717641e944f18bae0f4a117c593045d13a62c8822e80a314cc02840af817a02ba058c0bd016102ce05e80b2808b030c022448989fa1222024c0cb00910136065804c8097032c02540ab818e02aa260c41d053912fe27f84c0897b13fc25f44bb89fe12f225cc4ff097512ae27f84b88173031405c449589f613c2249c4fd09d10a2e065828a8897114c168844c888b08bc1e985d50b29103e11785970b29103607a80ea881718bc2bc43eb979a154a1f3c85d019d0f862f083f087b30d9c5ef42bf826e045a126cc3704dd091e5ec829e848309e407ecc3904d9039661b825681af035c01184aa81af008c27d850108960394493893101ae0fac22483d905c60b441be82a50552090407e8932848309c4136833104f20c4449183f517d103f601185a50b4e186430d85990bc603f41fc887508d6043c497876b17a103f61fa83fd061e248c189827904a903961f584fb0046140422483d908960b8c06b8239048e067c0a284ff01ca25944b3894b03321d9407685630b1217ac1be8c3d12c212cc5e884cf107503961f584fb0046140422483d905c6035c1be8239048e067c16883e704960904198830b06520a1442d80fd10e60394207826c8483008c27d850108920b44138840b081d035e01184ab048e08e40cf80d712620934473891f09fe13f427d82410472077449981d108d624bc25988611066217c24c84c510aa0c2442b424d80460fe4473891f124e13fc27d83eb07ce090411c81dd12660ff40e88285124609e4418884b092a212206bc80517e6035c01184fb0a020fac22483d905c630a408b8239048e067c1268c1f07ce0f84125824108160cc422280ab02620afc07e840c888b30a427f84fd088a1d9424988330e1a210436e84c700fa23fa222cc2909fe13ec0cc8499092e23bc37a886100fa1cc215fc3f5057e2fbc18382a481af035c5f9440f804613ec280844b028a16b42e8856101d203d442d891681af008c1f583f91852045c11c8247033e0f9c2058331081e101406b840c881f0fac1f3824b048e03f41fe840d850a0392205c02309f61404225814508920b445fb8271033216b42e8856101d203d442d890c8813174429440e58aa21ea2011cc310046039412582390a36053c28084fb080e113c62b8943126225443ce814712e2073c3b040e58046315c3ce80e511d61d8c1be806901350396011851b09221e7411c8247033e092c0a784ff0f522574204875b0ece039424a87a7081a2122072c945028e24ca011c51b048208e407284450046249c48f895d08160b6449587a512660774473840f0f4d008e28d80e5080e1114011896512e225444ae840b17f60b64087896b0f4e1e9447d840f83a21d9c20686128047146c11c80e5080e091c0cf844509fe13f4126824112ba1ea4205875b092a06644aa894b05b2253c15187a503ba307c08b87a70046103c206879b0ed915b6259849e881f1c740188664881714043c7856d081e102c432456d8a0213fc440840d10cd15463d1856c81cb1e842a880e5080e24c2072c551023230a428084fb07d60f641238239080e113c4b28971033e0b441718c610f560df4198827112ba169c3d4875b0c3603942f188370e991ffe07c80ea8aa315443d047a586fa0a9a2a8c1190a0213ec1f583d9048208e422782d105c61e9449381dd0aa221c43b14551892208e448f8247033e045408d85a50c3215444ae875b02de1ffa3d5c24104721d8c0ee47a5892208e4123819f18520df44ae87a90a0213fc27e875b01ca066424a87ab0f4a1dd426289548c1f17dc30747ff90b6034c481461f8bee187a3d1c4990eb51e864ae840989fe10223c7c50109fe)) (q (ReplayFast.packedGroup 6 0x10b447184bb098e302426584d11119131e26a84cf0991072606280c7012e02cc47481c911ca101c0a288fd098e23d420c8bc711ee117c23684ef900a21c447144df977e05d407644c7822e0a94215894a898b032c063866910fe213c37584c70026005443e87d9085a21da25dc55d01e62262253c46d06760c420e4c0c5018e025c059811911d102ce06280c7012e02cc47e87f1039203140638097019623b40e787130cb200bc46141c9818a031c04b88550fdd02ce11f83e3187a124c05941c5880e2f1a059c0c5018e025c47e83db046e0324059865b092a101c47681cf038a129c40241c591da23dc12280cb047e238c0c981810ca102ce3f880c5018e025c47e83db046e02cc24a81c5118622541f48245097e215406280bb018e032437f869d0dae0eac01883850fda10fc36d41c5880e0314063809711ee091411f81c5100a238c461802f11da064c0e781810e09071606280c9094d02ce25d80c5018e025c47b889507d2091440384bf02aa031405d80c909be07240e284cd0d821ccc44883ab005e131405944df82aa031405d80c90e2e1ad44318861075600bc10680b309be13160d8860489770314063809711ee0fa412284eb09a60ea426286fd0e2a083c01780b30a9a18c4277849109761fca403c6fd099a201a3f9c4b310bd1fc661e80c5018e025c47e80c5018e025c47681cf11ee117c0a28842894f129c254806a8e13057422a46db8fe21fcc1a7859582ba0bcc2ca460d869e1832058c8f9048a0314063823711ca067c0cc8709106a05ec05886da84230b0c15240b187560e1410881eb0161196e32d80c5018e025c5ec88fc8cb70314063809711fa032c11f83e30cb630f4249466d864e1976235830e8cb7196c26684c50cb9196e32d84d30cd92f66065865910ab073c476472f88ca179206bc2d9028e035a364c6c9099a131c39746c990aa1c4a319c34900dd188e29e834d0d91121e1f480c5035e06b437c8707090e188a270c3e9048a0314319862b09da124425d846f09061382250c3e9048a128425e4bd1818a031c10182070e16128c365472b87d2091425e44a387d2091425184bc89c3138439646c9800601c22a8c0870d910cce278855106651bbe377807d0e5519d603e838f0e5919c606280c7019219d403e86709137031406384d3098e1bc22fac2790be90e5e07d80f51135023e047839701552f2615e82a4978f11a437242f5854a0bd415349718a26154a244c13f07fe24c41658433091210da4b5c40512cf0ca413342f7872622bc17e82f6924f0ffc493496584ae0a54136496186420cdc185495d86fa230a4aac37d11e125460798c3e929f101c4a5c46d07f124f649e827b11412516260841d17b502c6058809e928705f402e4933850209e4456492f850212cc12c892f082d24c609f80e28a5701c4295804482c306d40b08102925f20fc2f848c586aa12aa2a0c51100190c06180804c878f0b0c09f8028844b08941e380b8826304c408a8117118a15021acc3bb0929087e10f849485ef0edc127835306a222ba131c4050b5a0a94131835907720e4417b824e80470edc01149238556095a486c13307fe10da2a0c1310a82243449180e29257051408a4927822e045406f80e3123e07c4493492383e2248a493c215124705840f0491f81c606e406f49178502095a486c1310a8206e407149038082003247fc5190b4523ee13d825691bf237c20b456f87720efc188402386a6008a205c40b0add23ce0b381f303c123be154825a91d7076c049448983fa109424485ac91cf10c421981fd073b0e7424948e184f2105413688df980e17c246ec3bf049d147600f800d0a02147246dcbbf179a09bc24b80ea91b30d5425e48d7867611b41864623837e12fa050c38f0c46304c60c84e30142074c09246d5857a0a8a31dc63b002a0064326463b8daa005c31d416d82da012a11cc0f9082e08e407548d586c612fa467c2cb04c5231608a8215022d088e111844882d300ac01381690099008e0118c54909b008c60d43ef80463072127c02307dd0786011824e83bf077c11881e09087106c5e547f785521fd616882a28de31bc439646fd8fea1fdc26287ee8df7210c12c46e985a209b2361c6e90e4201f442640858d861bf404286fa8a8b142c2a2488b81f203a2444c2d117bd22060e9810c90eb073c5e5485988c60fc2378c85900fa1bc2439c41906da117c283487181ea1572437c2ab178921b627e83e090cf20fc12c4865814a00aa42dc37d0549215626287168a970cac18645418262037a058c5410a9602c2425c4ff07c10cbe19782649093073c086484181ea03a2309c45d07e10a6e09b82ce81af107406b424b81ea033c44480e884732fe42f940d78c260a6a011c0d70046092c11c814e90670df441982a4907709e45e7449b8966126a41bcc0704d920ce15482568adb11742b64831826e0452402c3ff07f120066168258893b127430785e68f5730cc06747a9911e144c20b47a797fa0a6a3d1c5190b5d1e8616182a287cf04841f345f78bee03a2072c27901c9185e61b826c81cb039413640238046185a3cec1b7097908a606184fb09e2142c29c8045045201c23cdc0ab03f6017a3c7c39106fd088611080b88eef12cc209475b828e1d6a3b6c03300891dae0cc80ea8ecf0cc43b2c31306191d8e0278aac8ec3) (ReplayFast.packedGroup 6 0xfd4186806500bd0f2e0278a54838f071c1e580f504f209642cd851302c110fe3d082d104810f2e54884a1030229d21c5c27b18750ac6079860b01d2095608d892a838f297c52e827904b2167c28f84a505b503de04b8a4d1492290452783f504f212cc07b8765066209bc2d284fd082e03e44c040f7949e12cc13c8a4101ee292c12c83f507e6166c41f8bcd0a260fc4137826d0822107419882d108a6290c22482bf038e0c4207bc279052210fc2d28bd309fa13fc12a8417082211e407b82ef08aa0e2c60682b0812f0f2c04b8a4914b2128c26344cd86b60c32263ca83150a299420e80f518c61564068818114dd128e4188145150a03d42698a6e8793013c51b409787960fd404b8a5d1516293407a82790792051441884a314d11316263840e879315740748561180e20fc4b240978796131426684d50792025a268c0d1024b11d420b410781ea06040684097820e103c20e80f504f213442508125126e06141048096820f299c07a827909a224dc12c8107185913561fa8a4b1486128e20e85f506621d9425144cd898a20c40a284cd07921342269c84103023002268c2791082133e41e8258899b292c13c84c907920962264c83f07e2106452844c786260c3419885f4898b0f2422044bb832a05ea252c18114a9128e20e840e890f106420e8a6a888f0514420444194b6298420c840f84f220021e5c3cb14de08441be804f14750f2e016840f079629a42208a92879b073c08543cb87ea111c3d0821105a20b7c17084870302128418983cb06e20f32250c0f504f21bea243ca6314ee106c41d447b8cca0c32223ca4314a2110620d83f1180e10fe3d082d117c9103e52a82c310b6102e0278a38879b093c19a830c87970324063805c87930c4c46b402d825600b2041c27b01e61bea016c2c3057e20c41088137010600b410a809103b907ce0a28450810708f40f981f5005b0a8c041802c825704ac0a58114812f054404b4359818218321a1c4f30b15056e061859480fb056c03e426384c60a8a197c45d08f50b6e22e85dc84bb11ac30c40bb82ba02ea059c48501650406200832e81ff040412180fe844f04cc493420587fe24c20e5c1c111a905b6181816c83930ff446741c784320d620b0c27902bf236c20b415586ce0cc4188414985020962092c27901d615845df8c07107e223c136829504a902ee17980430de61c22059c1fd037a124c1ee84be81630e5424940a382be053a050c1f70925025e0a4840b0249020e17d804c80fb005c0924015812e00540468015012e020c03e408580e20c6c2e2853680fb025c00a80c5018e02243624047989e01c200ac0c7002a1b8c04b80c50aa1005604b80c5097619c403e80a302aa028411381cb17a202c41a78015016619d42c486270a7201c404b84bb00fa031406586430ce2028c0aa80a1040a1c0c10181610e15005604b84bb0ce201f4051815501422f44058834f018a031c10386cb040a1c0c101870b038e032c32181e7017611040e482f3008e02142168721002a0e3412e86010a5e17042ed804305620b6c223872284bb032c0628643034f0bcc384404785e6004c09285750a5e011c0b0c00102c21be20aac0cb018a025c25d807d0c86031c27c84f503921cb421284270e4200b400a88928147032c0628097097601f4321815502ba1c0c0e484410196031404b84bb00fa190c0ae81c9018e056c04284290e42109c33a80b303ce1b242c486290a8e028a050c0c5012e12ec03e81e70ce202ec063823f07c602841e583cd06860d241a787270e4a02c425084870d96103c270889b0906124a050c0c5012e12ec03e8671018e02840d381b1035a1c2c058870709461b2c12e80b30cea226c2c486210b060f241d78727094a1caa1e4c4ed09221caa12ec23f07c6121424940a18196031404b84bb00fa190c0f3867107d202ec06383ed09d2103c2c6822f0bfa18ac60986230e36028426283c9088a0e341c486c304ba1c921e4c097097601f406280cb0c86079c1e484550392131c05984e30d9210fc2208c5b0e45131e06580c5012e12ec03e8643018e109c6238084898b02ec25d81e70b1a028427485fd0a16032c062809700fa190c06380430026005404286c308521c240e440a18196031404b84bb00fa190c0f380c705e20bcc36181c9084a10a405980850026028225dc097018a01ec38941c9818a031c376807d0e5102c604b80b110ad02ce04b80c5018e1bc2058c0c5018e1bba04bc0c5018e025c47280c5018e025c46183db046e072424a80c5018e025c05988e9057e22d447e83ed097623d405884c9098e23c417182d90989131e47a836906d622541f483db048a032c05d83ed019212f447882e305b2131c26987ed10a61acc32b843d069e165442844c7819602ec06488030cd61afc443843d069e165444140b1818a031c04b88fd097623d420c81c911f2118c05988e9098e132427788f911fa118c1ed8237092a091411f83e308d6124c476819f033203b42af857d0162134c26688448993051408c44c7818a031c04b88fd097623d420c81c911f2118c1ed8237092a131c0a2888908a1131e06280c7012e02cc47484c711c604cc08b44c7818a031c04b88fd097623d420c81c911f2118c43844bb818a031c04b81c911f223f423183db046e125405988e90232045c15281450266))) (q (q (ReplayFast.packedGroup 6 0x1f1a0aec15d00d512de21681dc828704cc0a1442d818a031c04a442b818e0324194805a88530ca446b43e3857a153a1dac92d07d2091412480c9097e22cc081827d01f219fc3bd834f0362143425b438f871e1194233896e871f118423388d7065625b21acc33b12c50a6e14d893312b1042620e810885e70b6446642a1896608e214dc93304fa22a2147c41d0bc6092e5e0819a841b0314063823f046e23aa0f7c14704950576182805a82870914063823f019213bc02d832b0325028e0ae80d70542028c09982a9041a050c0f787a5113107be1f6825107d20a1c08d81ef051e25420f7c0c5018e244446488e304f6024c08780348287050c0f7804f121107be0f780c7019203cc2968c42841b083444e428f84f62552106c11b124a23ec2d185591202034c0f7c17d09dd0576051825107da0f8c14d4143809e229206bc0c5018e025400a823f046e077206ac0070c71028e06b83e307da0944167823f018a031c11b80d51266028c1508015012a0762051c25107d20fb41478237014600d446680f9112d00d606580c50069035612480d70856091408183e307da0944167842d085203541f484bf051e08dc05189330196031406380c90ef219fc37b86cd0efa1dec323874109f205741c781ef05e608341ac83ab076a1dd4150877081ab092411f814301aa064407040d581aa13ba2d9c14701d1035e09f80d6806b1c042d9864f006a18fa2d9c0cb018a316206bc0d705520b0c39040d787c60fb41288291059e04dc09f811b0552035c391841d0e4e042c0e1801506ce13042d98bd30e491c9e2b5883f0e4b24cc12b40d79202241c46480d712211c8e122823f049208dc4508919127a2542390c11b1162244c494828112a101de03b805e8e3706fc0b3c16702051c5e1558bd686bb0d7403544cd897a2364266458586ae0d7418641fd83fa124a177c3f3085d06a620280de830f03d413c80e511c209b407e82ef0b4a16bc5f084fd17f2034420b80eb01d207a40d4847502de061c2c285fd02ad15460d985508e2b116447347138a2e20fc007825900da1c16189805e8de303cc601414d829a1bc20e3c1c70e091c2e1c982a106fd02ae1d080aa8e130e8441880aa85f7009c17d81688e0f0fdc152830f06220e64382c3510a991c0e0278b228047008c132429d85560a7210bc1db042e0252011c26700460c3a37fc191189516b6052802a812f004404b4343875e0d0a0adc4f902b50bde17b85ac8937117424d46fd88363082297c41b1101010e29780428df302b404946f3814a024a0ddc1bb03250dee1bd82a68de3052c0f046ef907a0522376c28101f6240a375c0f50f551b8e13c86050c1b301c41f860c8db7137408d843689eb09e407a8bf489af13cc27a84d68daf1b5c5d8841d16e51b5e20d841916d91b2e5fc8254826b04d40eac1d5022d1b2615484368d8b0aac090894486eb0b041ba82a48d87239c07146c18ac203aa098c969145e04c45bb45d1896217422fbc1911882038408d80ef0bed1afe5af846316c11ad653b845f14e5122e247848b037a2362359cb0308c62c1233aca7508c629da338cb3708c62cd2335cac7059b118c56442c7858e0b322e5c467169d15262a485ca84ab03d412a46658436053a32dc1d116e5190e1fe8642848f0b6412385988cb30cc42cc465787fa0ffc584465187f62cf2321c3fb159d18c627c84f7082518ae52e840114ad18a61ff83fb1631189e1ff83fd1539188e1fd83fd1615188631083e081b7040c06d462197a631722eec27b0bb9186615487f504d9185e13c85af0b46183613687f718b9181607a85570ac2095606782551081177630b88fa8baf11942338b208b8303e457244d181f613422cfc3fd1355165613d826c8b1b0c4c37d42cd859a093a2c5c41914c1157e052805a805700942eb802a83f7064c0fd805a899330b40a44487890e2a3c20d8a66888f03ec37d4441818e032c012404d83f607e42af823d03f607e40268024887f145c2ab426b83f207c408b4097812e05f421f826b0882292452c8a8301ea03442a98be1177e0f8420e844714c91106264826b07ea0c4c186833102fa110407a827901a20fac1374223844611322c4c1bb00b511061fa8313061a0cc4525844114a1132613583f506260c341988a5b14c2110620c85f484d70fd4189830d066205f4220826b14b22a2407a80d10aa62f845df83e11082106c0a2883114c909ae1fa8313061a0cc4220817d0f420b4413582710b4a2f845f3426b8f420b44530827904d62f34447841b005a294a220ca4914a217d420d802d148510fe04b817d087e292452c8441150603d40688be107c21064544444194b205f454480f501a22f841f0841b005a299221fc09702fa10fc26484a1088113265258279099209622c1c5fb0b99157e01582ff0049154610981e08a9b0a9c17a88dc8a8f0fd4187450b87ea0c32054c32501520182277c0c9018e0162276c1630099138e19d84ac89c3050409d81e0888f111c41843d986620f6418844d584f609621c8c4b108f9071e1c883990549025e04b81c7062601840528a3b009e29ba269c35b0955131e20e829e88f309645ea829e81ef06642b64097838e03dc04b8a59150e11e454244a5866e0c841864479931603cc49741c781ee025c0e3831308f1128e28c85f285730b7c15c82a288f3) (ReplayFast.packedGroup 6 0xfc420c8a328aa308e403f817302fa0e441fd8279015e09362fa83f1083227fa057c597062602bc04b423982de13bc1c883fb049a15342a88181047115462778b1913ca09ec5a585f501e61b02126c16f09de0e441fd855080ff05bc277839107f601fc1268551975a27742a88b42849b093403f816f09de0e441fd856b03022dd44f2827b0bea155c2b082b1169515ae1fa83f3100a15aa2fac3f5180e20fc2cec59d04dd15ae2778b19047326bc13d823915d5093603f817309de0e441fd854d049a15ac27783f504f22c7420d85ef87e217d441f859d86621d9412c456b87f613bc03f817302e206040908c3504b7106c5dc424d975a0604588407f82e60e44155807f049a096c20e85c084b7096c2a6862115e9096e1fa83f30832201457c424d80fe0e44155817107f60fd40c0825b06620934090856a849b09345b7456b85560fd420e86c502160d9c2b5830f107e189212dc2ab06220c341b383130d8a2f5c073c41916f101fe1c882ab02e605bc0be83fb07ea01fc0c085ef0662019402f80590626027412d859b0b3a2efc28d80210236033408a814501ce09345a245ef86220c341b3831304b62f5c2cd85a308322efc2ac8b53056227aa03fc2ab0bc6153420c82ab0c4226b45748a490502010407c807e8bc70fd41f98805162e2944072c2d901c917061fa86dc8b570d9c283459f824230d22c8c23d0486064a2c4c27b01e63112179c12b005501362cb80a5009a0bca2c2c28101f631121a7c2d1055203920adc5610ab6301c28b883f09fa09b4137800d001e095c12c8417082a0eb41a7838702b515ee4478621179a18622a8c28104731ffc11c856108ea219a2a6c3f507e6201226dc88f0aba14045e6827d09b609b21c8c3fd09de0e441fd8ba31736195c0c081b113ad0d065b2841b174906c607d827d01a2154c5e685010a2609bc007800d082a105c1a081b100de069c2fe853a89df0fd41be84ef06210e461fe8391083215341fd83ff161e2ea40c089db01f609f40688553179a09b42a7c2d9150113fe1f88c0707ea2f7c0aa827087230fec2a583ff07c2318c27f8bf90a9e188c57383910ffe167a1c8c3f507e606540cc816f161a0cec46b84ad06260e422a7cbe107f6153c0b78181081a2cf22a7c0d101ea03ec4da454d87f60ff45ce83ff08c22c1c0c0854d07c22f8406880f51671153620c8ba08a97119c2308ba88a8f118442e452d88ce11945d5452b86762eba126c279049a3172286c79b00b513e61f8827d0a8513be1fa837d038e0c3a270c0e909b700cc00642fb814a0bea0b1c163060107f605881fd040201820efc70903bd07760ee81df042a0452260ca6105b22d3a191c32304ce0c8c2a3422d86a60762115c1f702b908a6114822b045a14aa25bc1df03ba085441844b588d6152a24ac34504a6246a23cc5390b21110610c8494831303340c4442d855603921f1c0d104b205f438241e18daa0ff45e481e107c510ae18e83610b0a0fd413241f389b6043427581f287db03ec2e043e981ea26d413c89b687b726b413c89aa87830ed44e5827913990ed613e828116f90ec63ca83870f090e3e1e0845086b701d40ec435988322dea05dc14701750b760d6807085270b9414982dc85ef042c2b28be10bdd0bce2c4819285c70d6c02e401586520052163c27b05b211e214dc12101a50a1e04a81f503b50a160cc80ed17c605ea011c46b064e005618680150045053600a814c838f00540e34263802a1532127c0150e0d092e00a8550849300541634245802a1382113c015044d08fe00a82f6846f0054479420d802a098a0f0c0151099076600a824e82bb00540f0414f827205ac0d4414385561302064c4430865031e03d801a818b0b443d240a384e622ba03fcc2501d500d607980d0806311ac1864015847e08dc01884b7002900c60188949114a00d403f823f046e0df421581dd128e046408b827b028a028c15182d1018a0654423891c818b031406380c902b9032e13986e880ff00d4018807f117604dc220407f8062234c03f8031129a0d9c018894905b2032c2d4826d04fa2292065c03112920b642db8299055610ac4a3407f806210b4476894d07b60fb44a488d305c60b6403f8041114901fe06580c5018e18f4320807f0cd103662d5860f0ad900be01780330e3d035e1258c04806b083411f823703b200c449a8031129223b41f480c5018e0fb44a981d30856251c452828704f61c3c03d86de806300c44568925006a035c2bd8bbf0ffd035e0188925006a0e3c06280c7009e23c4277809302fa070c0bd403580620314064819503320d640354031818a031c06480d702ba0fb41f4842b050a0a6c01a83db05c6013c1228249020608dc0ca819f0922235c189832b076a00c445488b1112e02be16c80fc8063032c06280c901b2050c07c82390c8e19fc37b8bf5096a164401883b118a202ba0a1c2f31251036606580c90cc21ae40008770806b08dc11f80d706fa077401a8143022d00d606b80c5018e03240ae8249046e053c06b83ed07d210ac142829b06fa0f6c06580c709f200d4385802701b113e6027895c81b3091411b819f11ae0c4c248819508560a6c1f683e9050a0e3c11f82a305a209b44a785a50b562f3427f857d111e0cac27783b502fa064c23f817b01b2132c46080cb018e18ec373865f0026)) (q (ReplayFast.packedGroup 6 0xb94279820f01ab05440d680d48a2b13cc10783af088912fe39f820b04121d3a24ac2ed09030e1c24a442183d203342e343a1870e0d1427d857305650b8e573827915d103560f48444800b001406a8662800b001400086ba8397291c079898881671204059842108d2072c1d0823b04020b8c25f43a1839602cc249839b07420172210c42107f112062108515097212041fc4515884208ec1fc848109560f7424945058a0a0e0c1c387968a0b1e1c1c0878289330ebc279820b0932257c2e942b5856a07620c8c19118821bfc38d848c89ff029402c44e38122017216dc45d10960b6a265c401004502161a4808489870fd405fc2790b3900e619884c28017227c05f89390072250406080c304f6002c280859b0a2216944b2825904de0c4c198830d08b6223a261c313061500e605f89390182030c05e889f04f6002c28a852709860b4401c88d08987030405f8939018609ec00585010b360a8c15488fa8983071c18844bb8a16099205fc89f017e0fd4202890501f612ec198861a817f02fc45b83290596099a05fc89f018202fc06188ab04e6002c28a851b003a0aa44b344bb8182030c2f087a3001108761db837e8427084c10e8092878f0ffc161813f078e0a2c219449b87ca18b224bc3bd044111fe0ac81e9045d092e0fa8091015508de1c4801303da164a0f8c1f1049506d610980e301c206d411b43c585b209b219ac46d061e0c341b8833503b108c61e287a48367117425987a88213048408441938366067c118819288fb06643ff444785fa0a320b9c17702e6088a1c8c0f5065f223c1f08bbf17c211fc07542fb80be06cc0fd415b84f2056a179c5bd08210a3e2338874809b1534026416f81f21ffc17d841681ef09e42ef404d85e60134027832f152e2a7c13c85f50ac2182407b831302de1ffc4ca416f809e01341fd8aa308c206540b7819908fa0a3c55240f785e6013c0268a9f07f609e42fa861115460fd418688d7066203dc552432f87f60bcc027804d07ea0cbc13c85f50aae17c41c8830d066209bc2d28bd304b2111c07a84f508ff05bc0684447956613444cb439185e60cbc02783fb009a09e42fa856106260e4455981810362265a1c8c4a102de1032197c04f07f6013456b8aaf08c2060407a82c701a22b642a9855511ae2efc28f831301d611f417dc195051f12c4147424581e60912179c04d009e189c027804d0c8606041fe8acb036226720fdc1fb00bd0b1e07a82458332088a041c281015d01fe09083cc809b013403f84ef07220914041854d135e09e42fa855701a203d44dc4083848a020c19d8331009a01fc277839107f609ec16385f50c12184407283f10c520bcc197849b09860ffc58e42c78722091413d807f0bea155c126c0fb01a10916041804d00fe13bc1c883fb0a5613bc4ee8bad07ea0fcc12288051621091625982448107013403f84ef07220fd41868313010627741ff8281088e2c42041c3fb09de0134072839109c6020c4f4841b138a09e42fa83ff0aae15844d782551371020e1fd84ef009a03941fa830d062601fc1c8827b04b217d42cd85610afe18245e6826f049a020c1638bb9169e11f4258828f032a1ffa163c3fb09de013407283f5061a0c4c03f82c708fa11fc25884cb09760a3a041cb4d01060bce1ff8b1a849b0fec277804d01ca0fd4186831300fe093416d8bb8849b0934163c1b10c51093623e847f092e132c0bd40e588ce11845dc404d80fe0e441fa804d049a039419d88d706220c4c1b382f3058e119c27142c787220fec17d827b058e17d4549846107e10bee1fd89eb1326118416c84fe85e713bc120841905b20a5426089930b12178a126c465009a01fc1c883fb049a0bcc27f82d907fe025a179c41d08320bcc4e48b79165609ec05742f3814a04dc179424d85f613fc20c827904da16941ff8bd304ae0aac12681b112f90bee1fa82d904f217d430483f108320a5412b859b179a09bc198830d06260b6c54940e5809a0e441fd80e505520aac0ba82fb09c70fc413c85f485f7107420c8b7b146a04dc43240e5809a0e441fd817501ca10642e040e581ca2a520bac46708c22ef2026c07f07220fec054804d02ea153417d89fd01ea03445f083e1083228b217dc2ab0b82106458b858513c505d6026807f07220fd41f9880502e9091614080fb01a225c420b4175940e2ba41558585136d01361fa83f3100a0132057c199054102a623384611769013603f839107f602bc23083fb072201fc05780a902ea01fc1c883fb048a065403f839107f6066407a80d10aae155441f851f05f60c4c02642fb88fa12c4147814913c10a3e1fa83f309c505d60548175032a0fd41f98ae903322c5419d84af062213ac58b836708321412054c39107f60bec05480a50b2200ac5248ae9023604dc1478af485f701fc1c883fb047209164db804d050203ec2c6423981ea088e61980d0815f2c4c4ef8b45009a03cc18982810df501fe1c883fb07ea05f40b7807f047202bc2a6856b01520604052859700b20c4c5a2806506222ed41b3841917ae0aa4432811b0dd502a61fa83f3015202942cb805906260c84032807306222c5c1b3837908322f5c0ec82a905f6219422b8223048915ae4fe8181145102be1fa83f3100a02ba2a8c36717ad02be11c807f02e605f41c883fb0aa2060413c80af0bea) (q (ReplayFast.packedGroup 6 0x51c2ae4315849a0fac2f042b381f609f446f85e085270134501804d05260fec07a8a1b142e09e415985530b36034412c847511be130a16ec45f08360f82159cbbf01d205142898bcd07e609e4136844b08290a4e1fe804d14290a3e27581e2850b0c4c61d428386762872134c41b0832284212fc41b0e95094e20d8199039e035a125c25d0cda08be1988367048d08ae18a827704b108a62ab85610561031e09080410c16051c2a985570a4a1484063803681670d5c0594215842a08aa107c34d00dd082e1fd848f086e0c4c477420797d6066a0fec2811205078e259845d0939077e17081d883bb11842328bb28383156436541bf83ba045a0dbc37103b106be0c0824c82bf09f407c851302bd06b6079822283570e540fe419788ca0a120c2c45d093d060e20d828e80ef062c03b417586fa2f220b5c46502e9054e1ca80a08017002c49d4127880617da091c41d169d03761df838e81ab304422a40c1874e0a4c1c1857880071dc432580030d0502ce1c983b703b102161aa830c80e3062407a89b480db150c42c405d86f20762023c373064a0c2a021c46d062100ce13c857a803309f441b8858801f029401240078a222f845e9800f00da0f8a002c0fb07d1000605983f3080e0d8c241816b037e021422c843b084a109c21c843d04be03740008019018206bc1a680070066048c02187b90f7e1ef400287ba80870d8c2418047000e06bc1a680c109060d8c0e0805d00e214dc29d85390a7e14a42e285b100861f543ed87df04a60e1c287831b04d211bc46287e0808703540f1812702a61f043e182ed070e010a0a9c4f302a61f3c1768387056613c400883a904961f620a9c20105ce010c1c38381030a1f4a093c2010fa21f5c3e282ed00860e0c0c287dc824700cc1b18483008e001c0938007069a06bc24183630382048c40c882b103e0bb410783b309e6030402e8071040214f429c822f09e207941c1880d030a20a2091c007069a06bc060848306c6070409185370a7614e429f85290b8a16c402e820102a603540f28183102e202417380430702206c0c2c09103bd060e27982ed070e0acc02184f10022202c1d4824b1041054e40e882704a60e1c287831b04d211bc462882e8247001c1a6812280670d8c2418007069a06bc060803302a61fac3f487e50fce001627982ed0009054e0038127819a0f6a019c34d018200ca023c007069a03040ac815300671ed43d887b30f5a1edc01982ed070e14fc0214019838200640ac81530d15006624183630382049c35286990d4e1a8434586a3068a06ac27982ed04a60e1c1d98421008e0e84105820700321a6c34e866f036e0fba093c48306c607040c283970306033434881270d29060e35781830d5506160c4828107b5060e17682530312011c09380cd0d621ab427983b30742004400b804b0c69049e1c382ed068a1a3434b8693035613cc10783b3092a06142224047921e03d4490400182d60fcc2038363084e03740df8483084a097c21e8439087602140e083f709620002021c4f307660f4a019c34905b900161d98387008d000600288130d521f8c40a8811101e0d2406084f305ca0ecc1c383d30a62000414586528003054c000876c800b114c02181270066056400240338f9619343e687af0f921f1c1a4800100660b941d98387045100160f480cd031200144d684110be2301c23d4005818206ac002800103060d24333864f0cc2197c18b84f3041e0b941d98444831326ac07c8ae6824f05b4008818902b2049a0c4c0c103561f2c3e687c90f8e0d2427982e507660e1c2e74127835607a406681270aea158c29e81890c6621a20c4c0c109e613a410787fd0ff21fec1a4838705ca0ecc2ed40438d3e1a3c35e86b90d6e083c2798043051618da021c2e502a606ac0618033002e010c23f418383560004333864f0c9a13cc10781e90311048e0d7807081ab13cc107858e810b101c0e0848302d606fc242836307ee0fcc229843b084a109c21c843d04be0374042835506be03543cc87470eae1cec3ca815103d20d0c3af81b7099903560e0848306be134c1b184b101aa1d4c3a186810e6e1e2c3c281ad02a207a4279820f08f2163a06ac2ed070e060c091879f0e7a1d243ac878d09e6083c1d980d482470e1c1768197024609a439c87930e8a1d540f48151035a1452091c253160e2e7c59c895b082617cc2ac8bf90245065e1d683af0f25048e1c3825305da0e8427d80cf0b6203440f481230506065c3ff4183870e094c176867b0d0619dc34486790d0e0ecc0a881e909e6083c13484f1088a2c1c299818306350d7e06086830d0a1a04343825304d2255a042c1c10906134c1b184bd09561e740d0846f09ca07641af82ed010a0ec405e80c107a219cc33e86850d120f0c12984990d0d021627983cf0f321a24129808504fa256a1d8c2ed0746134c24083a3097e1e643a387570e7607a40a883b10889134e1a2834d0d090ec61c385050ebe0edc1a183b086bf0e8c25f87830ea61d0c34087810e6e1d743c5834501820b9c0a881e9068613cc2228785076e14120dfc35f051905ae0b581be890b1214212876e890b101c0e0867f09061dcc1a480c106c60e1c21d8427087210f428f44838906134a1b1c1bd090a12e20e0c363038212f20dfc1bf0205147e39a87710efe1d043a8867f0766) (ReplayFast.packedGroup 6 0x2e9c22f8baa88ef107420c8b6a88e7107420c8af888d311942338a94860304ec180445996ba117c5b044559602117c582441188ce1184549416b82d61042225caf108c62bba223cb830877118c5c24439839e167a21ac41d08322caa217c46b0dc9109e20e841916c1109620e89c88823104422f845d173110465ca8463172d1036232846116a10b96232846716a9030617280c08647106c42442bb85760c8a201cb8f08d22e420f9c41b03e50646201819086af119c35f42f7839e048417b40bb81f20a0444580bb06ad0cbe079817382e60cba200c88f09be2f2a158cbbf17c20ac2046cc07107e02342e643ef85a216521f5c04f13950236198876509a902261fe801480f701ec36380810e21021e0a3808d0a4a00f4043808917fd023620e85670b6a0234602407b810e01ec370408d811a131a1f1c27d01f2309a1edc5410b490f3e13e8356877f03e40fe43b784f6183205dc0bb00190e4e13d860d04510c6e079859504f613820b7c12103dd05865698467157d03de07b8407006203dc0b0816f07ee0fcc18d416f86760b340b7433b88322ada0b7c393155d058619d80f707ee0fcc0188015059a058457184190821058616680f502c22b4c55f841902dd058616680f507ee05840cc839108322b6c13c83bf0ece2fd2166c66b059a119c571433b953e2a9c552803101ee0fdc1f9833b08c610641f7416181ea2b1c560816104f2154c2cd888f04ae033c14a8186872b2a8c041899487270fdc1f8840f180e0c4c18683310bc2265a19dc01515390c6e00a8aac840f11940cc8206862b12cc07d841685e703f413683130b520b1e18785b70bfd0a86026894e844701341fc420185560a4a080c2d90b2903de10080f702022ab40188ab708320714559845f084908761658c4c835f21740d740f781ee0806214810081ef040401880f7153a2b4c236841901ea2afc2338c67032a235c19d8311040212ba0afc15f043a2b820afc45f08c22b2207bc101006211b45e383f9079e057c20c80f708be08762338ac482bf2b84564821d15b503de0af83f101ee17d210ec27907c5057e56b8ac10a8e0c52080c15f152e0b1c5578997156a08740808ab2843b00c455a8ab7063615640d78aaa830b01b4283833106ce0742080c031156e106408083eb04b9057e018815f15c61004552415f830a0874018815f044610644d1422382be0a844478bbf081a06644cd415f8542088c17984190332223c0af8ac085e70a8411184190145087610e82c6844703cc5648ae1033206041114185954e118c0188419058e2a6c0cc821d154612cc0c2888f03c60cc428984eb076e0ec41c9827305e50876193825d0cda0e5410e42c7858e2b445568ad308c600c420c8a9d01ea0f6a163c031058e2b8c5528ab508031064200841187222b1a200c467158d0b1e01882c7156e106421342c7885e00c4208840108322b6c5648199058e13d40c08331096a2b82217c031154e0c6c5fc8a9b08fa2652213c463084b223c5e68aaf04f20f1451c424d8502093407d842182fa1c4a208c45b0dca0a82200c88f177e10040b0c513158203d40b04401833210321f7c83b05b228da1f5c33104e601b20e3c1c702f50b3623282cc87d30aac36e43e38bea06042ab8be687b7319c0cc8abe862b2b5c0838ac08473060411c42a188ca1174562416f8332319a051c0f318cd00c601883e31342028c202838e81472ac4566803111ae0c4c56a827b08da09642cd8bbf0a2605bc60a403180620f8c051832912d60ec418a844680632b344d08adf1586028c558819905420f6c56e831300610c561ee83d50e310a8656a89a104fa0c5415043e381460f8c236830d06262b0c5508ad5096a0ca456e8acd0302128455843e395422b7c55889a1062a2b0c05184b515ba06040d6431583322b0a159c2b30ba20c5206cc4650b05028e1988ab107d22b0c06c8acd07d62a841f78add07c62b542b68611180e0ca4051826e87df0364566833115620fa456183eb1542008e202802287d72b5407a8bf504e60ca4026826481b30fa456a8ab1066209e427a8bf5154203bc37f8add01b20f8a1f4cab1158606641f1c33b15bd0f6e37787fe87a3052441e888a879f013454d43c385a20e021dfc0eb04f2133a1ddc1cf1869086e10d8450850f0a1c04d43b9846a08f40ed425f839e119c12f41c7819a319a021c46d061e071c021420187761e3a055c20101550cd6221843483ff11b419a8377061d077e16f81de816310cc21781ff01610ede194850b04cd0c8e1b8832287670a8c15282df036d0ec619484ba87270744194839307721c621d7c39307320c2a1d4c2ff09d907360e68b590cb62ae20e6c3a9039a074c5c643a99582073c56d41d186520c2a0e6c1d1039a2dca1cac40108d6122c1ca866c856b0aec15a43a78a92027a1d0c1330bb10e5e46b833b06261544021438f88da00520c4c37d049d01c603880fb03110e1e254821e8703222c2df8356836f0ddc0db436385820adc0ec435f96d202bc5b3435d96ae29b40a38b2c86af03e420a4355937e261c0a389b286a3051c445434d86a20d721a4c349103e208c238882486930d341a48878869b11d423b8884869311cc43d434587ea15ba149c04d05260fcc1fa880513f5036606c85e8868713f45f0828101f61344497431b88c61064631431781ea))))) (q (q (q (ReplayFast.packedGroup 6 0x39427a41f380e6017a049c04107b60f1202bc86d0829014e049809b00ae014c11f806a83cb0aa437e86db09b104a609481d702b9078e20d84a08393124421d40e781ce096a0c4c3570d7d061617286708183104435a4037806e03042178185149612fc0c483c8830b00dc52880c114920714527846308d610640c284c5148d061626580c1806e03045258a45149a29040f08a470542078a060c0370182290c5288a4d08be10645228185006e29045248a47111e0fc45df883f04f2248c4f68831012e05144a784e101d9061601b8a511492293422f83fd099e0ca44a782a917da293c13984190309030601b8a510392292c52281cf006e292420d8a4d08be232c46381e1148e0b7463185e717a6142430f822b04f220ec31085ef05a203041fb81f2839300dc5208a4914a2293422f81c905ba2f4c5238a4504f2248c4f68097129e078e52780831301072601b8a4d006e29241fe894f149e106c5208329002a133c5f68a4507ee0aa413981990f4e0c8c1688145051e1142057c3fd015d05660e482cb014a009c1808864815f0b24196826681170b645ef4037806e132c01b842901162ba401b8b1516260ff457e832904ca09cc05789ac81bb0b84153408b8116078401b40c584fa02ba045c03707fa253c04580c515d62c6c2658b1906522fb413980af135d031601b83fd129e022c0ac80c508322c840cc82d907fa0ca400a84cf17da0fdc15482c5059209cc1e288470b5205142db829906ce074406e822c82b300dc1fe894f0116175c2d3408b806e092c57f40378116056457e84e5006d0566045815905422bf20acc08b15d22bf458a8b1716220664231841918ce03e44d640bd86421432045c08b08da305402680bc818b2bc420c8aea817b081c045846d182a031414880bc818b022c2368c15038a11541ec804d15fd022e0ac808b15f62c3c20c81e2811705640458b211606106458d834f09a5022e062836f0332088c235808b02b20794176849d009e0d3c1ca436f840e0562111c08b018a05640f2820703320bb41b78223098e093a1b7c0bf17f211f219fcbf9017d0bb616c841904f20f1442385a5028a2f4c418892313fd081e5828419097d07965798483009e139454c41e39612013c2728a9c82b3056458680c515f6066428a807118cd05660ac80c50a2a081c0f181e484db0df44b041e388d60fdc25f8199111e2efc07681450066078c58c42078a2a143a0acc515040e2bec02783d9153a056458442078a2a13120f2c0331635078e41d81e305a2122a0acc18909de0fe2062caf108962b94062841915d6013c2728a96818b2b9c0628aeb02c62692062c50f15cd022e0458ae9162e051c0c18afc8117022c2368c15038a115428580bd809a12fa045c08b162a2c5c574825315f9022e0458105097e02f420d847315e22c3c59081470332013c13c8aa7018a211a05ec08b097e14541f083f109fa301c0ac8af115de0b8c05e818304da0fdc235814505a2113457684530c0d05660a3820703062c8205ecae705c617ba045c41d05b2145430a8bc50bca318c1f88bdf074a0e0c293856917f2301c1e282e305da0cfc0a3855d0bd63014076803d034a05640f28203017a022c222836f122a094c48545158bae1aca242c2d905e50d66242835916ed109628a8419084914564f4841b13890bce13c82f2849726a4582841905b2092c22a84aa817f168c2d780be88e711cc241841b1639143e16c883a8a1710741ec450588d617ba27dc2d910dd0b1e50d845f143d039e148841d01cd03f613d859501fa13442d4831308b60b1a1a7c7a5069e216a27acb8f08be2e4a1ecc2d907b2185202ec05d03a10fbe27a859b179a0fbc3d244f584f620ca0ffc46d09b5010e15c81ff008508be25a822f187913ce1fe85a6887f1bb421f85c2862b09f418a44a389461d8203fc41b00fd13c616c861c8377157c0dd8596898311ac260865c85ef106c17b44e586fa0a9c4b082e1097910e620d846708710d861b0828c806f013c54f401b806e139400d4285850a0c3a276cb8d08c62e2a240c481172212042338bba86af0d5c2328b7a887714b421d44eb985a245a247c427091e2d6a274c45311cd139604e86f889c30664527445588aa11842338b1e89bf0df4021416384f615ea014c2cb039204dc41881630051136e13d85ee89ab0aac310428586620a12269c04f154913462fd8594899f0ca462644bf95fa2bfc25f84cd885e093c25a8377066e12f225fc1e115f612fc580421184220afa25fc2790c1a17c425f8b0308da010c263c3770987129425e44bf84f21d841f689a8897b0d8c1d943c384fa0f0a108c7a1058620c41088137066b054c19a41ff836e0c840ff44bb81f2136a1e1c3c304d912c66028bc10b6512ae13e8bce815b02b401b44a981f60a042e18917001a105403e8571034d07be09081ef14ed035e0bc817701ad1286233839082170484085425b84b62dd224fc1470a5d127658d8b1915fe020c4d7447d96362bfc23e89ae8933118c5d441238836048a134c2691425125614082ab185d123e20e841b1725122e2758450890b107420d8bba890711cc57b40e781ce2dd2240c46308ca2e4a0d7c461035d11fe20d843888f70df461e400781f60a040034469809e2bfa0c8c46b06560642191cbc30645059e234867481c303840b380e288f3) (ReplayFast.packedGroup 6 0x301c5d484b50cb2005454040c5802a023a056c2e106f5027e0278aae811b106c0468c630332073c2848581038e0f3204bc1e3011b106c00f408785b617b40d940458996169c52e402594c210fc4de4021802a2c3a00fc01f0042009418b8a6e804b007c5c684631716117c0e28b888043007c0058afc803f007c235815f098a008422d801f004a30f425282b9036d009622d801f02be00940e2848101b6059a012c15b139d00860af803f003e008425a802503de30f41be832b08c6235c5638167018e274a012ca1f08c60a0a010cc3d06ce0cac2378021004a235c240402582422f7410d86c50e2e09dc1c481e701020e9c18c4021943e118c0e28a1c803f057c01f801f008a0fc42f283e10ad22f840438021130e0094082835513aa14bc4cd408782c6021c09085eb130d021e18b89f2808b007c0b58043007e0b1c0b780c0803f057c01f8087003e01145c98a710bca15a424f8025006101160af803f010e007c2f28c0b0ad20414005808d01ee01140628a77012e21cc1b681d303c902360af803f010e0f845f083f1003e00840128986807b04945f3401f803e286409085eb14e1007e01e801f13e500f64478bbf0bca15a41f885b90812301c0a385eb05b2022c1e28731180a066c2d98109023e047401e8383075609dc13a8203034a22f445c8444810f057c103822d02d6116c13d80fd011a0b442b085f1080e0e02022c2d9010d00fe0058036804b02942f2856907e210240a385eb180a046c0e180250de600fc056402181e609ec2108034803f0f845f085e50ad20fc42dc852102420f9c43782ab003e008414e810b0c16034c07882d3008a02041c281eb0a8a027a0afc01514da002c01b831701ae07240af412f88f204bc24c419f93a6118c4ea418f9722100c60a415f838a2e0a0adc485130d053e20c8a7681bb0ddc06e413d86fa0742099c3ff02660e8409cc1a911ce053c386412f88de04ba098c1390e2904be22e847882530af41064127937e119c4e440f988b60a1418840e588d6136a06dc2d901f9035e2a58b8508be2e02062c13d16b902f650f8419143102ce1ee80bc812709ec3648256811f11dc1a0400b87fe002a041c517077d01ae097812880a701ac03a83b3075e0762005c2270015004619c80b700d5002e005801500222d5c5c28a6d06ba106c093823d1701004600580150322014c008841b129e2a040418baa8023005400581910022262453c8a7d018a253c53f4011802a002c0c8801100a5020e1298ba113b603145d4405396c6270413e894f06bd00462a5875a801700440058053010607344e68b8d14de03e420d84b08107014c0c88011002a020c4c38a770e9a030453980f9083606cc26d846d14e9020e0c8814701061d6c20d80b313a9020e22d819f0459014e0c88011002a2d644df8a6304462d741da80f90976123c1e3894f141a2d7c25183be8023002c0c880930022020c04780528177253c5db40838126064400580bb0836013c57089a3129e020c57140bb83220044027875b12fe28f404184db08da28fa049c1910016013c4cc8abb0106253c55e408f8836013c56d4011809e057a005c1910022002c06d809906fa087404780d702d6030446b81470626024c1e889cc81270b64120408f8322002c06d809906fa004410e848f06ce088c0498b588023002c06d809906fa00440c8808f0176039405480d681cb002c00880db01320df404780bb083a064407280c108c2119c16c80fd13d5039600580db01af107406b40bb8016004406d809906fa023c0c882230176035e09f82168177039c212894f01060d62049c191111e022c2898985027e081427483ce811f064407281f3011e096c631888f0eb62fe45e68513131a092c26d408f832227145ba8083129e04c2005c19100f21394047848f043a002c11f81910126030426a89f28127064416c875b085a0b1a047c4e500f2023c049841d0176035c060898b092a27d205dc41d01ae0304631888f07e214645fc8513107e09e449180bb12e5024e00586d7090e109413c809304d1002e111800b031e0752047c0e503e6023c0ad825b890e02cc212415b84f2318c44780d70bde2fe45e6851304962632047c9c51422023c28b85110a3203e40ad85f10b4a02fc125c3f7078508fe5c48b8d14de08f622f875a845b274422f89d4843b123c1038b5b0eb629c2005c00b04462994507893f16e6270c15580410a0e2f1463183f106d20dac16a8523107e175400e892303da09fc04f41f396da2ec412f8a8281af035c3ad41d58446261427d8976831f09ec07e83f105b220fc49189f080d3118423389ea808f011c1cf80690129062e0c581f2825f04bc0ea4129829a04640948114827b2e5c539849f1589036e11e823b031e04f406d421b883a0aac281829c842f0264432836718bd026605282170131067e19f888a812703e40494143855618bc0a140b381f2056c1a8408f938a0efc533407784fa024a00ac21d09120052029c04f0eb628ea00ac21d080a0ca4457896b05fa0a3403b838f0166017c1a981d107ba143402d8091031e023c029819f045a0f5400a838709360fdc10d422d86520aec0ba80b30a19088e22c846708c22de210ec4cb0652133c10e82c517da02cc14681fb05f6016c4b083530476023c03540b386520d841d8826504c20fd40598c0e840f)) (q (ReplayFast.packedGroup 6 0xc8403a850c804b0094161801b00120124005806b08362d22035c00b164d01260248ab9009e01f2024c037017e106c5448a2d15b6031c5a44025817e0aa42ee82d1054e09ec12b859b179a09bc19883b70ac20adc0db802500920fdc2524049854e0ddc004801b056e1144224849702ca19940294025854e0adc0db80090036089401283f307ea108c026830d089a0d340a2819501da01ba012c377129e087c029401b805a002406e800d897a01d4059400989ca01ac004800d08e50026006848f003602fc079800902361eac006819905420d62006c0bf0036002408d8105026e009430582290aa6301c28b8bbf001a02f401089f7002a288c18d8a26801b002400d80bf004a03cc08d87ab020a012400a800c809302fc020814f004206641508a8c801b02fc00d802501e608a428b8105001a02fc1da8021005209f45cd4029850202fa012c06b006d006e0358037017e002408d811f024604dc09e801b0832282c01280d30aae14842ea82a90556133c5a0402583022d4c01284cb1681006e05f8123027a002409b811b141201040148145021e170c2a985570a4a148400d4029817e01ac08f8123027a002409b8a09008204b402481350232075c0ae807300522d2c0c081b102ad00a60918119017e063407f80fb01aa1912004c06b00521394004809108e6048c04780bf01e61b5c13d80c90626235c1ac8199048a03145fa40c9817e1b5c13d80f30df60e2c062c181066212d4073409184a2139400480c4805301ac0148037001202fc03780f300fa024420d8a770b6607842b083b71709024603e80bf002a0fbc5ab407d96b2106c5c6406f9646106c59b4029891e002603581490486002408a8037028a02fc07f83ed00520944037807d005a0a241da8735012208a452a80411405024605f883f076e095c00b8a1680fb041405f811f0de208a40748517107e156c5f084fd0c1607a4254406f84a202fc037811f0452145c140800c80df02fc016804905120ed43234029817e04540378229180e00a403e80c916f901f600a8059970a10645bf4029822a051405f8059184e01f4048802902be053e0a78a7082bf02fc02083c51431024653683c516fd01f608a80bf005a03245368041142901be08f80c91659016613e80be801304540a4824300d602fc004802d0092032404880ff051205fc02c8a0514ae2ce4020827d0c8d016603581150292002401680c90122090c0bf80bf051203fc024805914b2057c503405980d6045408b8149001200b40648243034201cc0bf80bf051203fc02480ad006e04141db827b0aae191c33f873501a207a40be80590ef2069c30086030a7a15dc037807d067a0d8c3b7417f817e01ac07d803682bf0104140864681930ff415e80c90da9024608a8145017e01ac08b8149006e1bc40be800906ea04d4039847b09260164026843080b3110c153809100b1002603581490486068408a8009083200dc0a28105017e057c1148517107e16b400a80bf00d600dc07980e90ab613f45f086f102fe12a453d8a2300820f8c5cd415f817e045c0a4806b048606840048419006e01cc5a181b101ab05f40c08b4b0656138c61e4009806e057c00485ad141604540a280bf027a2d3c02080d502ad002605f8105004208a4079841f151e145c29a85ad14620104004820f0019057e09a847b0f4a216c277815b873a04920a4c115026a0532035c00b017e01ac094822702922c941f78b26829301ac05f800b0252106c5a083ef169101ae0a4806b0016048a0a4c00b017e057c07781b9040a0524113815b030e10745008077164d061e102800b017e28240c38b3b050207f4280859b04b20c4c0c54187817e08140058a090082176408d8b4304fa1474154896a829304a40af81b9040a03bc005818b044e0c4c0a4816f964a106c5a04149817e05bc20d8a0b029229820b7ca0114a605260fe88ff0291057e1ff86f4824710d40918b2882b7294c20e8a5a82af2d2420c8b42827b162c52d40f1827a0cdc15a40d5817e0b6413e803b182e0f12065c20904ae105c20a8259055e0ab41a381570bf218042c385c9033a12cc18c40bf8196056c4e780f1001600dc06a804d002a275c4a789dd13ce06640e08239017e11ac4f2415b81e203540828419004227520a8cb37009e2ada078c0cb01e226e2065c0cb01ba12f44d9804f04da265a092c115088610c2065c00b01aa037401b8605180e12f409286e301960fac136899c81971b5406582bd063a0982092c0dd097a2734027826d133d047e59b8419166103c620c89bc81ab1094092811f113e03c400589a7138609e407a86170c1a15645fc85f117ce033c42080eb0c6210540d1818703d2054410482e901a9049608f80151381047e20d842513aa013c27289a2823b00c4084c04f091d03c64d8841b1379036e0f08b408177013c597403f8e062aa2010c03f00420a44005847308322dcc07a8279009a253c5bd819917ea08e419884b516f100fe01080bb009a00fc07880db08320aa414a894f021210cc22980f511c1042608d8137146a066437540f1807e0aac06dc5a10c0902ee010800b08322c5c4f180f30452145c41f804d017609143b5817f0ab62f8427e84a88043106401080151741008620c8021009a253c00a8baa80431064148800b033203140108419002a276c0d682290302) (ReplayFast.packedGroup 6 0x294007811b026e04fc0a080370132124c1bc8307060a0924013828b05de019c05a82130de60864257816b00b200ac2ac883f00e2033c002825880e300dc03880ce80cf04fc01b813b028204dc08d81db02ba1bcc039806709fe05f40de84ad02d600fa007c00f10ca16b41d48249046a20c41bc80b7050d018e2af80a501f2003c432806305fe02541bc837306b503e62cb81f90abe019425a813f037503ae2338b2a81d3137402240bb81762aba073c2d9018d03960658008803f09ec07c80c48003000400f40878002021a045c0010115036600084ea81ab000411740cb800213ca064c00105e5031e00080fc818b00040b140bf800212aa05ec00107b102e600084c88167000408540b180021c5a055c0010801029e00083e8814700040b940938002028a048c001072d023e000883a81130004398408380020a72040c00110dd0066000801880fb000461a407b80020e4203bc001036501d60008bca80df0004207406d8002135a035c001048d0186000872e80bf000441c40598002318a02bc0010bcd014e00083e08093000414f404580021362021c001021900ce0008033006200245998b4505b201344a7840d137601140218b3c806726ec0008b4516662d4c233803302c62cf2021c00109a100ce0ba8ab3009e2cca018c001008626e42358b4b166200c40d78aea80632d0c021845b00662cec235803102662ca2021cb310086022459d40439686172c001403183222d2c5988461169e073c000846f186a046c1ff8031167604e42ec403180622d0a01fc00110d500ce00089b904f600cc40083f10626301c1378331061a11b401f8b4c806700044dc803301ca2d2a018c001137209ec0188b4d007e00cc5a78b4b08c6141201fc9b9007e11ac02184651661010e00084da807f00044dc8b4b08ba0d0c1f04031838a2d2c000846d006100ce000846f137209ec5758b4f08be00cc5a6861300da136c4008c2f107e0cc41fa831305522cc418581ab0126243408d83bb165100ce000845f03fe26e2018c9b91662118426d402f80023192015c00107e100a61ff86c2804b000443687768047000402b4021800230ba00dc001111d005e00080328027004c0058a5c802729cc0008a5d006e0cbc4c7400994aa102c000800914c2004c52f846314b2005c01b812910b6295c1548620802f006c00b8a5c8037000452c801314be298423183e109fa0c544c14009879628e400d8a5702b200040048a5507ea27bc52d801b14ae004c52f8a6108c60084529847f006e0ca413388af05520b1414685ab12c100860008a551306005c52e8227035e00da004c9830036002452b401b8002296c52c801314be2984231801b09aa27ba00dc00100360fd452c801314be2984231801707e2301c1e58a39130609ec2e68c2f10020cc405282a906260c2c0b48027060602c200dc00114c2004c52f846314b2136c4c14017800229640098a5f002e12d452a833101b2260a00bc46b08de296452b862b064e008c12e8983006e0cc415940098002298452c84cb06522974186845f0011004e2148a5714c2004c2338a5480272964236800280130cc427c4003898a000600d8009000200ac005810901ed00060158001004a000c28080168007004c05f8025002a00ac00180f3000200842ab80d10346158407485f100360024018859b009e02f402c82810195005e00d80090062013c00a801b002e02fa010c01b001200c405f80150a2e013c00bc0bd00b20efc538401380360024012802b017e000c079800100620054075804f0ac202f402c808314e1000e004801b000200c4015800b08d10006015800b006e00ac05f80010236182c2ab883f005604140108025002a006c05e801300b1000601581050042009400082d10832005400d80bd00b210b45c64001802a0a2405f802b001603fc0798419004a005400083f30526000c211844d028a03a42b0883f00262e8403b8a80802700a44914003817e03cc20c801500060a543b780290a9e2e82001c0f30f021dc4100827d1741000605f802b001603fc0798025002a002401f8437086602ac0b684570002000c1d180130f021ce432586d10f221dc400b82f103da0e3427b834b0b25004e1d180bf01e6106414a82970c921dbc3c487370d9e1e1c17584f70696004c1de823713f2289401783d0800700fc2198457017e00940b6802b001603fc079801b0012010c0ec837f00ea000c14a82970f0d010e01f8025001210dc055802b017e139c1cd8115028a05343788073128500fe0158025002a006c05f803f059e0e7c1cc8115028a1bc40be8060807f006c00483df07ae115c1bf8431007e044c226844f080e110201fc025001202ac05f802b001603fc02480f30296088401f821500f60a5c36980810ed100fe11d8c3d073900ae00d803f0085009601282bf026e0024095802b014e12da012c02500a61074010842680a7002400d811c8093006c00480f68087006c004833b006100fe027811e804b002401f80090836054200dc00900360b0415b82c3004a01240db402580360b0c1608009054e01240ef401b803600940f083b3066e010c0b7800b05120c8425a805f06ca06f40fd404380ea0eca012c02507660cdc15182df05c2002403583c700860c8403a84b500be07ec0c982330172014a035c025054a0dc41d980090093))) (q (q (ReplayFast.packedGroup 6 0x3e01b8061001e001c07580051402009c592801b1361003e0078037002e0df4253801f05ca10e442d80a50072006200bc00f006e00240188017009200762ac8509053605c405940178012007407380db0031003e0078147006e028c0798993000a10e44b9400f802e00d400b800f000e049c002801512ee27040178199138e11b425380a706fa271201ac0ab02f205dc5e18042802f003c00389b10306007a007c017000e003c00280eb1402006c592802782ea0394018401b84f6019c0628030802f009c01b400f8306003a009cae9000a281c09085c2801f003c0218567177e007c076817700e9003e0e7801f02f202aa006c007001e2d62003c007001a004c06a8035002a012c00b80d700b9005e00b800b001a001c00d801305b200d414880c7009e01a407b8081000a25ea01ac015006a0034009801b000e03545c04035801a001c00982d901920034003806d0027006c0038013099611ac0328a6d038a059c001401b807a012c01585b900362f3400b800b001a0a4401d80f7006a001c00a804500a229dc08089d480a300ac2dc84f100b6261a022c01700160034148803b01ee00d40038b8509e229b201ec00d08de001c06082d9002a02dc06380d68077001401d803508de003401e816b01220b1a01ec005009600ec03c8035000e0034015883f0b7208ac02d88a313aa229c4bc80810106014416b82d306d20f4a01dc035009611bc00a803b025e016c4e5403b802a00d4003800d08da00ec05e8a6c807711bc06b40358096001c00684610302014c5f0803b006a11b405e804b01a2005c00a80ca806b012c2308181007a00ec00b801500a62f8401a89d8807b014c5f080570afa005c0cc80d3005e05ec08d81450386044201dc4610096011408d801700a62f840c08035000e0034148802b107e08ac0058115022e013c0268145038603dc0cb894f000e0514002800d132200ac2dc801b0a4a2f3416c808b0b320f14044803b01020e9413a8383018622fc1994007800e005c025803d0152014c5f08107007a277c0038017004e012a01ec007002e012c013832b007a235c4f0403d800e11940298be100362efc0258255002d001e025801516fa00f419588d709da014c00389cc807b005c00a804b01ea2e345c4845f007a2e2c1e08076807b00545be88d7062602e44e6402d802a2c1a006c017001600dc006802d002d003601e8017001a017c00a80d7072602da02fc1c500be00f400b800d00de0e4c0cf406f80de0054097406f899602ea02fc06f00ba017c0b584cb0a59017e02e806f00be005406b405f807a137c02e806f0996013c0b0403980362f343d2885b06fa0b4415482710072017a037c03d001a1b8c00b403d801a00f4265846b00ca2dfc001803d00ca2e4c1fd846f08c6063a032c0170096018607a80a2807b012c103805d002e012c103806100b2156400d8513001a2e3c07a8279007a01ba030c04b040e005402d89d680bb01ec00b400d801a27740068b87002e002c0138b1080b7016c00b400d89ca0032016c01b177e01642ac8254801b0374016800c80930b642d785bb00b21664024845b02a9016e02982b1003501060f881b4803b00144ba4019800a281200bc019010a005c00c8b2f009a013c557838f06522d1c4db826704ca002402082a905fa02bc00e842b00ca017200ec329165e016c04e801d0a36018200bc019136e006459780990066118459c8017006201c450382ab01b1026600c8b3900e2281c00b803108d6007c23380a680e30064038408580e2281a00cc0090032026400b803105b202fa00cc019006602b404280a0803302b4042846f0ca202b404c8085002e00c44a78b3f00120b6400c801e815b005c06d80308133021400b8099006102862308b2c8133002403189b4810b0214004408f80da02f2042c017013200c2036c2d908b6023a01fc1910065008655783b7132d005e01084cd002d00860f08021015a11ec3b14021803e119c015883f007e046c010811708d611ec0df81f704d6082a01fc04b003e119c02b861f007e01140be8033098210bc1fd836706ee01b41b181b705460be40b880e905dd01b6235831f010a1232025c227006d01160c0803e802f007c019845f015a005c597402183c2089c00f803308be02b408d804b0552017c01082c1022e03c402984fd01420b8c218804508a6033423a8412809703e41524045823603ec1fc846d08be015c30f8117038601b408a802b107e084406e84bd02960f741f2833d009602840928437054e1e941548367060e0c240df825700be011411d826b03ea11c425c83490caa1b6441683ad05ce08da07dc117022a093c0a9843d086103c61fa80f1098503e61518115066a045a078c377068a0a9a056c03303c2089c573801f08be01642ac8b2d0302013c0698aad0236013442d87a5026a056a052c0ad01e1007e00f8031169202945a080db80c6002200fc0db02a22d241be801f137902461558090811b118c04640cf87fe04c2065c00b039502ee2968446816f01a411640b5801600c2055c0ab0001029614880a50011018e19480cb08b60c34031830e814b00c45a4809985b2023c22d80c880e7046c03e402588a60092038c005017501ae005800115e5019e155802080c70cc41b3806a804f03cc051400f80022cba002c06306560c8419283290626) (ReplayFast.packedGroup 4 0x540028b2d00b200ac2ac824d13650036002800c8017088c000801f08be00ca002c00f0016002400880b5002e018c007800b0026001400b8011016a064401984610036013400f81cf003201cc48f401b800e2c94500827900cd0066007804d01c2002c00f8191006611840e780cf02061c7403e4017801e002c0c8803308c2001c593804d003e073c4a78b4700fa046c06f802901de0092008c013001e01341be800712c2216c17a801704c607641858231013602541dc804100aa004200bc37d008d004e007801300160134027800715522adc0c88467039e00cc03e811b01c6037c0be80ef002e2ab4001827908da01dc55a4017871e021c55a4013801e002c04f400f806e01344a7800f009e0b3407b801303c22ab4010802a8027003c02782cd00f5003e01b804d00260e3c0028017001e235c253831306560d9c1be801914422e7417b8ba0803300645038097145900660588bad05ee2ec2009c005002e003c009802d002a2e8421c8a20802700dc0028017001e004c5038a2b011a28b2009c017001e00742dd85a3002600642358c3d096a050c1be852b011a2ec2009c01f00fe15945f08013136d00660ee8058802f003c0038af5000a283c00a8b63164e2dcc233801716e2066404989c2802f001c46b84a706260d9c1be80b116d9)) (q (ReplayFast.packedGroup 2 0x4400a808f1659000e000800700d60054596800300230004003806b15ca007c22f803e801f09e4011400b800e00040358b228003001400a8007001600045ab800f08d611b45ae8b5f01ea09e403b400f80160014000800f002a001c0018b56801f001c0c481c50445002e0028007001e06140e2800a801f) (q (ReplayFast.packedGroup 1 0x54003806b0016007c5728b2d07fe004402c8509000611ac004803100722aac37e811b01be00a40778453001d0026000800700d60024000800700d6) (ReplayFast.packedGroup 0 0x680050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17899 : (runProg 6 (evenMask 217) (s17899,get4 s17899 0) p17899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h52 h67 h74 h75 h89 h105 h116 h118 h119 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u75 (R u67 (R u65 Z116 65) 67) 75)
  have u71 := (R u75 (R u67 (R u65 Z125 65) 67) 75)
  have u83 := (R u75 (R u67 (R u65 Z128 65) 67) 75)
  have u99 := (R u75 (R u67 (R u65 Z129 65) 67) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s17899 := ⟨⟨⟨⟨⟨⟨Z158,Z5548,Z158,Z158⟩,⟨(R u96 Z1561 96),(R Z6959 u83 83),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u113 Z2556 113),Z3831⟩,⟨⟨(R u9 Z624 9),Z5832,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u52 Z1834 52),(R (R Z7136 u71 71) u125 125),(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z2973,Z4943⟩,⟨⟨(R (R (R Z1039 u68 68) u83 83) u116 116),(R Z6350 u83 83),(R (R (R Z1039 u68 68) u83 83) u116 116),(R (R (R Z1039 u68 68) u83 83) u116 116)⟩,⟨(R u112 Z2074 112),(R Z7519 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u112 (R u96 Z3310 96) 112),Z5225⟩,⟨⟨Z1316,(R (R Z6734 u68 68) u71 71),Z1316,Z1316⟩,⟨(R u48 Z2349 48),(R Z7694 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3561,Z5382⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5627,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1606 96),(R Z6992 u99 99),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u118 Z2771 118),Z3873⟩,⟨⟨Z695,(R Z5982 u68 68),Z695,Z695⟩,⟨Z1899,Z7403,Z1899,Z1899⟩,Z3031,Z4970⟩,⟨⟨Z1101,(R Z6409 u83 83),Z1101,Z1101⟩,⟨(R u105 (R u74 Z2166 74) 105),(R Z7566 u125 125),(R u105 (R u74 Z2166 74) 105),(R u105 (R u74 Z2166 74) 105)⟩,Z3378,Z5280⟩,⟨⟨Z1413,(R Z6785 u68 68),Z1413,Z1413⟩,⟨(R u112 Z2390 112),(R (R Z7740 u99 99) u125 125),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3639,Z5408⟩⟩,⟨⟨⟨Z354,Z5705,Z354,Z354⟩,⟨(R u96 Z1651 96),(R (R Z7082 u71 71) u83 83),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u119 Z2822 119),Z4776⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6098 u125 125),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u118 Z1958 118),(R (R Z7435 u89 89) u99 99),(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R Z3104 u116 116),Z5056⟩,⟨⟨(R u118 Z1141 118),Z6461,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2248 48),(R (R Z7596 u83 83) u125 125),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3451,Z5330⟩,⟨⟨(R u96 Z1458 96),(R Z6819 u68 68),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2433 112),Z3677,Z5455⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5751,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R (R Z7106 u71 71) u83 83) u125 125),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u49 Z2902 49),Z4860⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R (R Z6168 u71 71) u125 125),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u119 Z2017 119),(R Z7487 u125 125),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z3181,Z5140⟩,⟨⟨(R u96 Z1232 96),(R Z6592 u99 99),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2286 112),(R (R Z7642 u89 89) u125 125),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3505,Z5359⟩,⟨⟨(R (R Z1518 u89 89) u125 125),(R (R Z6854 u68 68) u99 99),(R (R Z1518 u89 89) u125 125),(R (R Z1518 u89 89) u125 125)⟩,(R u112 Z2479 112),Z3765,Z5498⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5599,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u32 Z1577 32),(R Z6963 u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u52 Z2645 52),Z3848⟩,⟨⟨(R u9 Z631 9),Z5857,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R (R (R Z1867 u68 68) u99 99) u116 116),(R (R (R Z7144 u71 71) u99 99) u125 125),(R (R (R Z1867 u68 68) u99 99) u116 116),(R (R (R Z1867 u68 68) u99 99) u116 116)⟩,Z2991,Z4951⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z6358 u89 89),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u105 Z2121 105),Z7523,(R u105 Z2121 105),(R u105 Z2121 105)⟩,Z3328,Z5247⟩,⟨⟨(R Z1333 u10 10),(R (R Z6738 u68 68) u71 71),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2361 48),(R (R Z7702 u89 89) u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3613,Z5387⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5633,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1636 32),(R Z7006 u99 99),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u118 Z2776 118),Z3878⟩,⟨⟨(R u74 Z715 74),(R Z5990 u68 68),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1924,(R Z7411 u83 83),Z1924,Z1924⟩,Z3038,Z4981⟩,⟨⟨Z1122,(R Z6418 u83 83),Z1122,Z1122⟩,⟨(R u105 (R u74 Z2171 74) 105),(R Z7570 u83 83),(R u105 (R u74 Z2171 74) 105),(R u105 (R u74 Z2171 74) 105)⟩,Z3388,Z5303⟩,⟨⟨(R u32 Z1420 32),(R (R Z6795 u68 68) u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2404 48),(R Z7767 u125 125),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3645,Z5414⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z5714,(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨(R u96 Z1655 96),(R (R Z7086 u71 71) u99 99),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u119 (R Z2834 u117 117) 119),Z4790⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6114 u71 71),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u118 Z1967 118),(R (R Z7443 u89 89) u125 125),(R u118 Z1967 118),(R u118 Z1967 118)⟩,Z3113,Z5068⟩,⟨⟨(R Z1172 u55 55),(R (R Z6498 u89 89) u99 99),(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨(R u48 Z2255 48),(R (R (R Z7604 u83 83) u99 99) u125 125),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3458,Z5334⟩,⟨⟨Z1481,(R (R Z6828 u68 68) u125 125),Z1481,Z1481⟩,(R u48 Z2456 48),Z3713,Z5465⟩⟩,⟨⟨⟨(R u75 (R u67 Z556 67) 75),Z5773,(R u75 (R u67 Z556 67) 75),(R u75 (R u67 Z556 67) 75)⟩,⟨Z1770,(R Z7115 u71 71),Z1770,Z1770⟩,(R u113 Z2921 113),Z4878⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6302,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2038 48),(R (R Z7492 u83 83) u99 99),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3207 u125 125),Z5160⟩,⟨⟨(R u96 Z1241 96),Z6622,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2303,Z7650,Z2303,Z2303⟩,Z3521,Z5368⟩,⟨⟨(R u32 Z1530 32),(R (R Z6862 u68 68) u125 125),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2483 112),Z3773,Z5514⟩⟩⟩,⟨⟨⟨⟨Z247,Z5609,Z247,Z247⟩,⟨(R u32 Z1582 32),Z6974,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u52 (R (R Z2649 u50 50) u51 51) 52),Z3856⟩,⟨⟨Z654,Z5872,Z654,Z654⟩,⟨Z1871,(R Z7170 u71 71),Z1871,Z1871⟩,Z2999,Z4957⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R Z6366 u99 99),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u105 (R (R Z2135 u73 73) u97 97) 105),(R Z7531 u99 99),(R u105 (R (R Z2135 u73 73) u97 97) 105),(R u105 (R (R Z2135 u73 73) u97 97) 105)⟩,Z3351,Z5260⟩,⟨⟨(R u74 Z1353 74),(R (R Z6746 u68 68) u71 71),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2375 112),(R Z7710 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3617,Z5394⟩⟩,⟨⟨⟨Z309,Z5653,Z309,Z309⟩,⟨(R u96 Z1643 96),(R Z7015 u125 125),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u118 (R Z2782 u117 117) 118),Z3885⟩,⟨⟨(R Z747 u11 11),(R Z5998 u68 68),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R Z1948 u54 54),(R Z7415 u83 83),(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z3052,Z4990⟩,⟨⟨Z1127,(R Z6444 u83 83),Z1127,Z1127⟩,⟨Z2189,(R (R Z7580 u83 83) u89 89),Z2189,Z2189⟩,Z3399,Z5311⟩,⟨⟨(R u32 Z1432 32),(R (R Z6806 u68 68) u83 83),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2408 48),(R (R Z7775 u99 99) u125 125),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3656,Z5422⟩⟩,⟨⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u41 41),Z5728,(R (R (R (R u9 Z429 9) u10 10) u11 11) u41 41),(R (R (R (R u9 Z429 9) u10 10) u11 11) u41 41)⟩,⟨Z1712,(R (R Z7094 u71 71) u125 125),Z1712,Z1712⟩,(R u119 (R Z2839 u117 117) 119),Z4827⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6121 u71 71),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1977,Z7451,Z1977,Z1977⟩,Z3120,Z5080⟩,⟨⟨(R u32 Z1203 32),(R Z6528 u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2269 112),(R Z7630 u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3488,Z5342⟩,⟨⟨Z1485,(R (R Z6836 u68 68) u89 89),Z1485,Z1485⟩,(R u48 Z2464 48),Z3756,Z5474⟩⟩,⟨⟨⟨(R Z590 u11 11),Z5784,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7120 u71 71) u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2958,Z4916⟩,⟨⟨Z990,(R Z6314 u99 99),Z990,Z990⟩,⟨(R u48 Z2045 48),(R (R Z7500 u83 83) u125 125),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3260 u125 125),Z5185⟩,⟨⟨(R u9 Z1260 9),(R Z6712 u125 125),(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u105 Z2326 105),(R Z7658 u99 99),(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3528,Z5374⟩,⟨⟨(R u96 Z1546 96),(R Z6889 u71 71),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z3799,Z5538⟩⟩⟩,⟨⟨⟨⟨Z267,Z5618,Z267,Z267⟩,⟨(R u96 Z1602 96),(R Z6984 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u49 Z2698 49),Z3866⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z5970 u68 68),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1893 u5 5) u33 33),Z7399,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,Z3018,Z4966⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R Z6402 u83 83),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R (R Z2159 u10 10) u41 41),Z7543,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,Z3359,Z5269⟩,⟨⟨Z1375,(R Z6781 u68 68),Z1375,Z1375⟩,⟨(R u112 Z2385 112),(R (R Z7732 u89 89) u125 125),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3632,Z5402⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5669,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1647 96),(R (R Z7069 u71 71) u83 83),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u119 Z2818 119),Z4744⟩,⟨⟨(R Z774 u71 71),(R Z6057 u89 89),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1954,(R Z7425 u99 99),Z1954,Z1954⟩,(R Z3099 u116 116),Z5013⟩,⟨⟨(R u118 Z1134 118),Z6453,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u105 (R u75 Z2228 75) 105),(R (R Z7588 u83 83) u99 99),(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,Z3434,Z5319⟩,⟨⟨(R u96 Z1450 96),(R (R Z6810 u68 68) u83 83),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2429 112),(R Z7816 u125 125),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3668,Z5434⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5745,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z7098 u71 71) u83 83) u99 99),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u119 (R u118 Z2870 118) 119),Z4854⟩,⟨⟨Z927,(R (R Z6136 u71 71) u99 99),Z927,Z927⟩,⟨Z1990,(R Z7459 u99 99),Z1990,Z1990⟩,Z3130,Z5124⟩,⟨⟨(R u32 Z1212 32),(R Z6534 u99 99),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2279 112),(R (R Z7634 u89 89) u99 99),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3496,Z5346⟩,⟨⟨(R Z1513 u89 89),(R Z6846 u68 68),(R Z1513 u89 89),(R Z1513 u89 89)⟩,(R u112 Z2475 112),Z3761,Z5483⟩⟩,⟨⟨⟨Z618,Z5820,Z618,Z618⟩,⟨(R u52 Z1821 52),(R (R Z7128 u71 71) u99 99),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R Z2967 u50 50),Z4938⟩,⟨⟨(R u52 Z999 52),Z6342,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u112 Z2064 112),(R Z7511 u125 125),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u48 (R u32 Z3284 32) 48),Z5203⟩,⟨⟨(R u9 Z1273 9),(R (R Z6720 u68 68) u89 89),(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R u105 Z2334 105),(R Z7686 u125 125),(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3536,Z5378⟩,⟨⟨(R u96 Z1556 96),(R (R Z6900 u71 71) u125 125),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z3826,Z5542⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5565,Z159,Z159⟩,⟨(R u32 Z1573 32),(R (R Z6960 u83 83) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u113 Z2557 113),Z3832⟩,⟨⟨(R u9 Z625 9),Z5834,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1840,(R (R Z7137 u71 71) u99 99),Z1840,Z1840⟩,Z2984,Z4944⟩,⟨⟨(R (R (R Z1040 u68 68) u83 83) u116 116),(R Z6352 u83 83),(R (R (R Z1040 u68 68) u83 83) u116 116),(R (R (R Z1040 u68 68) u83 83) u116 116)⟩,⟨(R u112 Z2076 112),(R Z7520 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3318,Z5230⟩,⟨⟨Z1322,(R (R (R Z6735 u68 68) u71 71) u83 83),Z1322,Z1322⟩,⟨(R u48 Z2350 48),(R Z7695 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3564,Z5383⟩⟩,⟨⟨⟨Z289,Z5629,Z289,Z289⟩,⟨(R u96 Z1607 96),Z6993,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u118 Z2772 118),Z3874⟩,⟨⟨(R Z697 u10 10),(R (R Z5985 u68 68) u89 89),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z7408,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z3032,Z4971⟩,⟨⟨Z1107,(R Z6412 u83 83),Z1107,Z1107⟩,⟨(R u105 Z2167 105),(R (R Z7567 u83 83) u89 89),(R u105 Z2167 105),(R u105 Z2167 105)⟩,Z3380,Z5287⟩,⟨⟨(R u32 Z1414 32),(R (R Z6792 u68 68) u125 125),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2401,Z7745,Z2401,Z2401⟩,Z3641,Z5409⟩⟩,⟨⟨⟨Z377,Z5706,Z377,Z377⟩,⟨(R u96 Z1652 96),(R Z7083 u71 71),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u119 Z2823 119),Z4779⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6110 u71 71),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u118 Z1960 118),(R Z7436 u89 89),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3107,Z5058⟩,⟨⟨Z1142,Z6488,Z1142,Z1142⟩,⟨(R u48 Z2249 48),(R (R Z7597 u83 83) u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3452,Z5331⟩,⟨⟨Z1466,(R (R Z6820 u68 68) u99 99),Z1466,Z1466⟩,(R u112 Z2434 112),Z3684,Z5456⟩⟩,⟨⟨⟨(R u75 (R u67 Z543 67) 75),Z5752,(R u75 (R u67 Z543 67) 75),(R u75 (R u67 Z543 67) 75)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z7107 u71 71) u89 89),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u49 Z2904 49),Z4861⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6294,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z2025 u71 71) u99 99),(R Z7488 u125 125),(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,(R Z3182 u54 54),Z5143⟩,⟨⟨(R u96 Z1235 96),(R Z6594 u99 99),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2287 112),(R Z7643 u99 99),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3506,Z5360⟩,⟨⟨(R u32 Z1520 32),(R (R (R Z6855 u68 68) u99 99) u125 125),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2480 112),Z3767,Z5511⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5600,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1579 32),(R (R Z6970 u83 83) u125 125),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u52 Z2646 52),Z3852⟩,⟨⟨Z634,Z5863,Z634,Z634⟩,⟨(R (R (R Z1868 u68 68) u99 99) u116 116),(R Z7149 u71 71),(R (R (R Z1868 u68 68) u99 99) u116 116),(R (R (R Z1868 u68 68) u99 99) u116 116)⟩,Z2993,Z4952⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z6359 u89 89),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),Z7528,(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,Z3335,Z5253⟩,⟨⟨(R u74 Z1347 74),(R (R (R Z6739 u68 68) u71 71) u99 99),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2362 48),(R (R Z7703 u89 89) u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3614,Z5389⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5637,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1638 32),(R Z7007 u99 99),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u118 Z2779 118),Z3879⟩,⟨⟨Z721,(R Z5992 u68 68),Z721,Z721⟩,⟨Z1931,(R (R Z7412 u83 83) u89 89),Z1931,Z1931⟩,Z3046,Z4982⟩,⟨⟨Z1124,(R Z6420 u83 83),Z1124,Z1124⟩,⟨(R u105 (R u74 Z2172 74) 105),(R (R Z7577 u83 83) u125 125),(R u105 (R u74 Z2172 74) 105),(R u105 (R u74 Z2172 74) 105)⟩,Z3394,Z5304⟩,⟨⟨(R u32 Z1424 32),(R Z6796 u68 68),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2405 48),(R Z7768 u125 125),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3647,Z5415⟩⟩,⟨⟨⟨(R Z403 u71 71),Z5716,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u96 Z1656 96),(R Z7087 u71 71),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u119 (R Z2835 u117 117) 119),Z4791⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6115 u71 71),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u118 Z1969 118),(R Z7444 u99 99),(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3114,Z5072⟩,⟨⟨(R u119 Z1178 119),(R (R Z6500 u89 89) u99 99),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u48 Z2259 48),(R Z7609 u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3460,Z5336⟩,⟨⟨Z1482,(R (R Z6829 u68 68) u89 89),Z1482,Z1482⟩,(R u48 Z2457 48),Z3715,Z5466⟩⟩,⟨⟨⟨(R u75 (R Z561 u73 73) 75),Z5775,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7117 u71 71) u125 125),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u113 (R u105 Z2927 105) 113),Z4882⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6304,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2039 48),(R Z7493 u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3211,Z5167⟩,⟨⟨(R u96 Z1245 96),Z6624,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2309,(R Z7651 u125 125),Z2309,Z2309⟩,Z3524,Z5369⟩,⟨⟨(R u32 Z1531 32),(R (R Z6882 u68 68) u125 125),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2484 112),Z3774,Z5520⟩⟩⟩,⟨⟨⟨⟨Z261,Z5610,Z261,Z261⟩,⟨(R u96 Z1599 96),(R Z6981 u125 125),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u52 (R (R Z2650 u50 50) u51 51) 52),Z3857⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5879,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1873,(R (R Z7171 u71 71) u125 125),Z1873,Z1873⟩,Z3005,Z4958⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z6370,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z2136,(R Z7536 u99 99),Z2136,Z2136⟩,Z3352,Z5263⟩,⟨⟨(R Z1355 u89 89),(R (R (R Z6747 u68 68) u71 71) u125 125),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2376 112),(R (R Z7711 u89 89) u125 125),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3618,Z5396⟩⟩,⟨⟨⟨Z310,Z5660,Z310,Z310⟩,⟨(R u96 Z1644 96),(R Z7035 u125 125),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u118 (R Z2783 u117 117) 118),Z3886⟩,⟨⟨Z748,(R Z6018 u68 68),Z748,Z748⟩,⟨(R Z1950 u54 54),(R Z7420 u83 83),(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u52 Z3054 52),Z5004⟩,⟨⟨(R u118 Z1128 118),(R (R Z6448 u83 83) u125 125),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R (R Z2212 u11 11) u41 41),(R (R Z7585 u83 83) u89 89),(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,Z3410,Z5312⟩,⟨⟨(R u96 Z1440 96),(R (R (R Z6807 u68 68) u83 83) u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2409 48),(R Z7794 u99 99),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3661,Z5423⟩⟩,⟨⟨⟨(R u74 Z497 74),Z5729,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1723,(R (R Z7095 u71 71) u83 83),Z1723,Z1723⟩,Z2840,Z4828⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z6126 u71 71) u89 89),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1978,(R Z7452 u125 125),Z1978,Z1978⟩,Z3121,Z5083⟩,⟨⟨(R u32 Z1206 32),(R (R Z6530 u89 89) u125 125),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2273 112),(R (R Z7631 u83 83) u125 125),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3489,Z5343⟩,⟨⟨Z1486,(R (R Z6837 u68 68) u89 89),Z1486,Z1486⟩,(R u48 Z2471 48),Z3758,Z5476⟩⟩,⟨⟨⟨(R u75 (R u74 Z594 74) 75),Z5785,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨Z1818,(R (R Z7125 u71 71) u89 89),Z1818,Z1818⟩,Z2959,Z4921⟩,⟨⟨Z992,(R Z6316 u99 99),Z992,Z992⟩,⟨(R u48 Z2050 48),(R Z7501 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u48 (R u32 Z3274 32) 48),Z5186⟩,⟨⟨(R u9 Z1264 9),(R (R Z6713 u68 68) u71 71),(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u105 Z2328 105),(R (R Z7659 u99 99) u125 125),(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3531,Z5375⟩,⟨⟨(R u96 Z1547 96),(R (R Z6890 u71 71) u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2506 113),Z3800,Z5539⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5620,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1603 96),(R Z6989 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u49 Z2699 49),Z3868⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z5977 u68 68) u83 83),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7400 u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R Z3020 u51 51),Z4967⟩,⟨⟨Z1095,(R Z6404 u83 83),Z1095,Z1095⟩,⟨(R Z2162 u10 10),Z7544,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3372,Z5272⟩,⟨⟨Z1378,(R (R Z6782 u68 68) u89 89),Z1378,Z1378⟩,⟨(R u112 Z2386 112),(R Z7733 u99 99),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3633,Z5404⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5699,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1648 96),(R (R Z7073 u71 71) u99 99),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u119 Z2819 119),Z4758⟩,⟨⟨Z777,(R Z6058 u89 89),Z777,Z777⟩,⟨Z1955,Z7431,Z1955,Z1955⟩,(R Z3100 u116 116),Z5014⟩,⟨⟨(R u118 Z1137 118),(R Z6457 u99 99),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u105 (R u75 Z2231 75) 105),(R Z7589 u83 83),(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,Z3436,Z5320⟩,⟨⟨(R u96 Z1451 96),(R (R Z6815 u68 68) u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2430 112),(R Z7817 u125 125),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3670,Z5435⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5746,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7099 u71 71) u83 83),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2893,Z4857⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z6140 u71 71),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1992,(R (R Z7460 u99 99) u125 125),Z1992,Z1992⟩,Z3131,Z5127⟩,⟨⟨(R u32 Z1215 32),(R Z6535 u99 99),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2280 112),(R Z7635 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3498,Z5353⟩,⟨⟨(R (R Z1514 u89 89) u125 125),(R (R Z6847 u68 68) u125 125),(R (R Z1514 u89 89) u125 125),(R (R Z1514 u89 89) u125 125)⟩,(R u112 Z2476 112),Z3762,Z5487⟩⟩,⟨⟨⟨(R u9 Z619 9),Z5821,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1822,(R Z7129 u71 71),Z1822,Z1822⟩,(R Z2968 u50 50),Z4939⟩,⟨⟨(R u52 Z1005 52),Z6344,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u112 Z2065 112),(R Z7512 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u112 (R u96 Z3300 96) 112),Z5211⟩,⟨⟨(R Z1276 u17 17),(R Z6728 u68 68),(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z2336,(R Z7687 u125 125),Z2336,Z2336⟩,Z3555,Z5379⟩,⟨⟨(R u96 Z1557 96),(R Z6948 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u118 (R u113 Z2553 113) 118),Z3827,Z5543⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5581,Z160,Z160⟩,⟨(R u32 Z1574 32),(R Z6961 u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u113 Z2558 113),Z3842⟩,⟨⟨Z628,Z5835,Z628,Z628⟩,⟨(R (R Z1865 u99 99) u116 116),(R (R Z7142 u71 71) u99 99),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,Z2985,Z4945⟩,⟨⟨Z1042,Z6353,Z1042,Z1042⟩,⟨(R u105 Z2110 105),(R (R Z7521 u89 89) u125 125),(R u105 Z2110 105),(R u105 Z2110 105)⟩,Z3322,Z5236⟩,⟨⟨Z1325,(R (R Z6736 u68 68) u71 71),Z1325,Z1325⟩,⟨(R u48 Z2352 48),(R (R Z7696 u89 89) u125 125),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3568,Z5384⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5630,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1608 96),(R Z7000 u125 125),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u118 Z2774 118),Z3875⟩,⟨⟨(R u74 Z702 74),(R (R Z5986 u68 68) u89 89),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z7409,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z3035,Z4972⟩,⟨⟨(R Z1119 u54 54),(R (R Z6414 u83 83) u99 99),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u105 (R u74 Z2169 74) 105),(R Z7568 u83 83),(R u105 (R u74 Z2169 74) 105),(R u105 (R u74 Z2169 74) 105)⟩,Z3384,Z5293⟩,⟨⟨(R u32 Z1418 32),(R (R Z6793 u68 68) u83 83),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2402 48),(R Z7747 u125 125),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3642,Z5412⟩⟩,⟨⟨⟨Z378,Z5707,Z378,Z378⟩,⟨(R u96 Z1653 96),(R (R Z7084 u71 71) u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u119 Z2832 119),Z4786⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6112 u71 71),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u118 Z1962 118),(R Z7441 u89 89),(R u118 Z1962 118),(R u118 Z1962 118)⟩,Z3108,Z5062⟩,⟨⟨Z1148,(R Z6492 u125 125),Z1148,Z1148⟩,⟨(R u48 Z2253 48),(R (R Z7602 u83 83) u99 99),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3455,Z5332⟩,⟨⟨Z1475,(R Z6821 u68 68),Z1475,Z1475⟩,(R u112 Z2436 112),Z3708,Z5457⟩⟩,⟨⟨⟨(R u75 (R u67 Z547 67) 75),Z5764,(R u75 (R u67 Z547 67) 75),(R u75 (R u67 Z547 67) 75)⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z7109 u71 71) u99 99),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u49 Z2908 49),Z4865⟩,⟨⟨Z941,(R Z6298 u83 83),Z941,Z941⟩,⟨(R u48 Z2032 48),(R (R Z7490 u83 83) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u118 Z3201 118),Z5147⟩,⟨⟨(R u96 Z1236 96),(R Z6596 u99 99),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2292,Z7644,Z2292,Z2292⟩,Z3517,Z5362⟩,⟨⟨(R u32 Z1521 32),(R Z6860 u68 68),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2481 112),Z3769,Z5512⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5601,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1580 32),(R Z6971 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u52 Z2647 52),Z3854⟩,⟨⟨(R u9 Z637 9),Z5868,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R (R (R Z1869 u68 68) u99 99) u116 116),(R Z7150 u71 71),(R (R (R Z1869 u68 68) u99 99) u116 116),(R (R (R Z1869 u68 68) u99 99) u116 116)⟩,Z2996,Z4953⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z6360 u89 89),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u105 (R (R Z2133 u73 73) u97 97) 105),Z7529,(R u105 (R (R Z2133 u73 73) u97 97) 105),(R u105 (R (R Z2133 u73 73) u97 97) 105)⟩,Z3337,Z5255⟩,⟨⟨(R u74 Z1349 74),(R (R Z6740 u68 68) u71 71),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2363 48),(R (R (R Z7704 u89 89) u99 99) u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3615,Z5391⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5640,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1640 32),(R (R Z7008 u99 99) u125 125),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u118 Z2780 118),Z3880⟩,⟨⟨Z724,(R (R Z5994 u68 68) u99 99),Z724,Z724⟩,⟨Z1937,(R Z7413 u83 83),Z1937,Z1937⟩,Z3049,Z4983⟩,⟨⟨(R u118 Z1125 118),(R Z6438 u83 83),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u74 Z2180 74),(R (R Z7578 u83 83) u89 89),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3395,Z5305⟩,⟨⟨(R u32 Z1425 32),(R (R Z6797 u68 68) u99 99),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2406 48),(R Z7773 u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3649,Z5418⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z5720,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u96 Z1657 96),(R Z7092 u71 71),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u119 (R Z2836 u117 117) 119),Z4803⟩,⟨⟨Z894,(R (R Z6118 u71 71) u83 83),Z894,Z894⟩,⟨(R u118 Z1970 118),Z7445,(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z3115,Z5078⟩,⟨⟨(R u119 Z1189 119),(R Z6502 u89 89),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u48 Z2260 48),(R Z7610 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3465,Z5337⟩,⟨⟨Z1483,(R (R (R Z6830 u68 68) u89 89) u99 99),Z1483,Z1483⟩,(R u48 Z2461 48),Z3719,Z5472⟩⟩,⟨⟨⟨Z565,Z5776,Z565,Z565⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7118 u71 71) u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u113 (R u105 Z2933 105) 113),Z4903⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6306 u89 89),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2041 48),(R Z7498 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3234,Z5183⟩,⟨⟨(R u96 Z1247 96),(R Z6706 u125 125),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2315,(R Z7652 u99 99),Z2315,Z2315⟩,Z3525,Z5370⟩,⟨⟨(R u32 Z1533 32),(R Z6887 u71 71),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2485 112),Z3793,Z5534⟩⟩⟩,⟨⟨⟨⟨Z262,Z5616,Z262,Z262⟩,⟨(R u96 Z1600 96),(R Z6982 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u52 (R (R Z2651 u50 50) u51 51) 52),Z3861⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5895,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1874,(R (R Z7172 u71 71) u125 125),Z1874,Z1874⟩,Z3006,Z4959⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z6395,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨Z2150,(R Z7537 u99 99),Z2150,Z2150⟩,Z3353,Z5266⟩,⟨⟨Z1360,(R Z6779 u68 68),Z1360,Z1360⟩,⟨(R u112 Z2377 112),(R Z7730 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3619,Z5397⟩⟩,⟨⟨⟨Z320,Z5662,Z320,Z320⟩,⟨(R u96 Z1645 96),(R Z7036 u125 125),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u118 (R Z2784 u117 117) 118),Z4738⟩,⟨⟨(R u75 Z762 75),Z6042,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1951,(R Z7421 u83 83),Z1951,Z1951⟩,(R u52 Z3067 52),Z5011⟩,⟨⟨(R u118 Z1130 118),(R Z6450 u89 89),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u105 Z2218 105),(R (R Z7586 u83 83) u89 89),(R u105 Z2218 105),(R u105 Z2218 105)⟩,Z3432,Z5317⟩,⟨⟨(R u96 Z1444 96),(R (R Z6808 u68 68) u83 83),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2410 48),(R (R Z7795 u99 99) u125 125),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3663,Z5424⟩⟩,⟨⟨⟨(R u74 Z498 74),Z5740,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R (R Z7096 u71 71) u83 83) u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R (R Z2864 u54 54) u55 55),Z4835⟩,⟨⟨Z920,(R (R Z6128 u71 71) u89 89),Z920,Z920⟩,⟨Z1981,(R Z7453 u99 99),Z1981,Z1981⟩,Z3125,Z5092⟩,⟨⟨(R u32 Z1209 32),(R (R Z6532 u89 89) u125 125),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2274 112),(R (R Z7632 u83 83) u125 125),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3493,Z5344⟩,⟨⟨Z1500,(R (R (R Z6838 u68 68) u89 89) u125 125),Z1500,Z1500⟩,(R u112 Z2473 112),Z3759,Z5480⟩⟩,⟨⟨⟨(R u75 (R u74 Z595 74) 75),Z5787,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨Z1819,(R (R Z7126 u71 71) u89 89),Z1819,Z1819⟩,Z2962,Z4932⟩,⟨⟨(R u52 Z993 52),Z6318,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u112 Z2058 112),(R Z7503 u99 99),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u48 (R u32 Z3280 32) 48),Z5191⟩,⟨⟨(R u9 Z1266 9),(R (R Z6718 u68 68) u83 83),(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z2330,Z7664,Z2330,Z2330⟩,Z3533,Z5376⟩,⟨⟨(R u96 Z1548 96),(R (R Z6892 u71 71) u99 99),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u113 Z2508 113),Z3801,Z5540⟩⟩⟩,⟨⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5624,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1604 96),(R Z6990 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u49 Z2700 49),Z3869⟩,⟨⟨Z671,(R (R Z5978 u68 68) u83 83),Z671,Z671⟩,⟨(R (R Z1896 u5 5) u33 33),Z7401,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R Z3021 u51 51),Z4968⟩,⟨⟨Z1096,(R (R Z6406 u83 83) u89 89),Z1096,Z1096⟩,⟨(R u105 Z2164 105),(R Z7545 u125 125),(R u105 Z2164 105),(R u105 Z2164 105)⟩,Z3373,Z5274⟩,⟨⟨(R Z1383 u11 11),(R Z6783 u68 68),(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u112 Z2388 112),(R Z7738 u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3635,Z5405⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5702,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1649 96),(R Z7079 u71 71),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u119 Z2820 119),Z4760⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6059 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u118 Z1956 118),Z7432,(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z3101,Z5020⟩,⟨⟨Z1138,(R Z6458 u99 99),Z1138,Z1138⟩,⟨Z2242,(R Z7594 u83 83),Z2242,Z2242⟩,Z3437,Z5321⟩,⟨⟨(R u96 Z1452 96),(R (R (R Z6817 u68 68) u83 83) u125 125),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2431 112),(R Z7852 u125 125),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3672,Z5436⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),Z5747,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1749,(R (R Z7104 u71 71) u83 83),Z1749,Z1749⟩,(R u49 Z2895 49),Z4858⟩,⟨⟨(R Z931 u81 81),(R Z6160 u71 71),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z2001 u55 55),Z7465,(R Z2001 u55 55),(R Z2001 u55 55)⟩,Z3158,Z5135⟩,⟨⟨(R u32 Z1221 32),(R Z6536 u99 99),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2281 112),(R Z7640 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3500,Z5354⟩,⟨⟨(R (R Z1515 u89 89) u125 125),(R (R Z6848 u68 68) u99 99),(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,(R u112 Z2477 112),Z3763,Z5489⟩⟩,⟨⟨⟨Z621,Z5830,Z621,Z621⟩,⟨(R u52 Z1828 52),(R Z7134 u71 71),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R Z2970 u50 50),Z4940⟩,⟨⟨(R (R Z1037 u83 83) u116 116),(R Z6346 u125 125),(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R u112 Z2067 112),(R (R Z7513 u89 89) u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u112 (R u96 Z3306 96) 112),Z5217⟩,⟨⟨Z1307,(R (R Z6730 u68 68) u125 125),Z1307,Z1307⟩,⟨(R u105 Z2339 105),(R (R Z7688 u89 89) u99 99),(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3559,Z5380⟩,⟨⟨(R u96 Z1558 96),(R Z6950 u99 99),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u118 (R u113 Z2554 113) 118),Z3829,Z5544⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z5586,Z161,Z161⟩,⟨(R u32 Z1576 32),(R (R Z6962 u83 83) u99 99),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u119 (R u113 Z2612 113) 119),Z3847⟩,⟨⟨(R u9 Z630 9),Z5836,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R (R Z1866 u68 68) u99 99),(R (R Z7143 u71 71) u99 99),(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,Z2988,Z4946⟩,⟨⟨Z1046,Z6354,Z1046,Z1046⟩,⟨(R u105 Z2115 105),(R Z7522 u99 99),(R u105 Z2115 105),(R u105 Z2115 105)⟩,Z3326,Z5242⟩,⟨⟨(R Z1330 u10 10),(R (R (R Z6737 u68 68) u71 71) u89 89),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2359 48),(R (R Z7697 u89 89) u99 99),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3572,Z5385⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5631,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1628 32),(R Z7001 u99 99),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u118 Z2775 118),Z3876⟩,⟨⟨(R u74 Z714 74),(R (R Z5987 u68 68) u89 89),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z7410 u125 125),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z3037,Z4978⟩,⟨⟨(R Z1121 u54 54),(R (R Z6416 u83 83) u99 99),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u105 Z2170 105),(R (R Z7569 u83 83) u99 99),(R u105 Z2170 105),(R u105 Z2170 105)⟩,Z3385,Z5298⟩,⟨⟨(R u32 Z1419 32),(R Z6794 u68 68),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2403 48),Z7766,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3644,Z5413⟩⟩,⟨⟨⟨Z379,Z5713,Z379,Z379⟩,⟨(R u96 Z1654 96),(R Z7085 u71 71),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u119 Z2833 119),Z4789⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6113 u71 71),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u118 Z1966 118),(R Z7442 u89 89),(R u118 Z1966 118),(R u118 Z1966 118)⟩,Z3109,Z5065⟩,⟨⟨Z1160,(R Z6494 u89 89),Z1160,Z1160⟩,⟨(R u48 Z2254 48),(R (R Z7603 u83 83) u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3456,Z5333⟩,⟨⟨Z1480,(R Z6827 u68 68),Z1480,Z1480⟩,(R u112 Z2437 112),Z3710,Z5464⟩⟩,⟨⟨⟨(R u75 (R u67 Z555 67) 75),Z5765,(R u75 (R u67 Z555 67) 75),(R u75 (R u67 Z555 67) 75)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z7110 u71 71),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u49 Z2911 49),Z4867⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z6300 u83 83),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u48 Z2035 48),(R Z7491 u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u118 Z3204 118),Z5148⟩,⟨⟨(R u96 Z1238 96),(R (R Z6600 u99 99) u125 125),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2295,Z7649,Z2295,Z2295⟩,Z3519,Z5363⟩,⟨⟨(R u32 Z1522 32),(R Z6861 u68 68),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2482 112),Z3771,Z5513⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5608,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1581 32),(R Z6973 u99 99),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u52 Z2648 52),Z3855⟩,⟨⟨Z648,Z5869,Z648,Z648⟩,⟨(R (R Z1870 u68 68) u116 116),(R (R Z7151 u71 71) u125 125),(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,Z2997,Z4956⟩,⟨⟨Z1070,Z6361,Z1070,Z1070⟩,⟨(R u105 (R (R Z2134 u73 73) u97 97) 105),(R Z7530 u125 125),(R u105 (R (R Z2134 u73 73) u97 97) 105),(R u105 (R (R Z2134 u73 73) u97 97) 105)⟩,Z3339,Z5258⟩,⟨⟨(R u74 Z1350 74),(R (R Z6745 u68 68) u71 71),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2364 48),(R Z7709 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3616,Z5393⟩⟩,⟨⟨⟨Z308,Z5642,Z308,Z308⟩,⟨(R u32 Z1642 32),Z7014,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u118 (R Z2781 u117 117) 118),Z3881⟩,⟨⟨(R Z746 u11 11),(R (R Z5996 u68 68) u99 99),(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1942,(R (R Z7414 u83 83) u99 99),Z1942,Z1942⟩,Z3051,Z4984⟩,⟨⟨Z1126,(R Z6440 u83 83),Z1126,Z1126⟩,⟨(R u74 Z2182 74),(R (R (R Z7579 u83 83) u89 89) u99 99),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3397,Z5306⟩,⟨⟨(R u32 Z1430 32),(R Z6798 u68 68),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2407 48),(R Z7774 u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3651,Z5421⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),Z5727,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1658 96),(R Z7093 u71 71),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u119 (R Z2837 u117 117) 119),Z4816⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6120 u71 71) u83 83),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1972,Z7450,Z1972,Z1972⟩,Z3119,Z5079⟩,⟨⟨(R (R Z1195 u71 71) u83 83),(R Z6504 u89 89),(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,⟨(R u48 Z2261 48),(R (R Z7611 u83 83) u125 125),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3467,Z5339⟩,⟨⟨Z1484,(R (R Z6831 u68 68) u89 89),Z1484,Z1484⟩,(R u48 Z2463 48),Z3741,Z5473⟩⟩,⟨⟨⟨(R (R Z588 u10 10) u11 11),Z5779,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z7119 u71 71) u89 89) u99 99),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2946,Z4907⟩,⟨⟨Z989,(R Z6308 u89 89),Z989,Z989⟩,⟨(R u48 Z2044 48),(R Z7499 u83 83),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z3236 u55 55),Z5184⟩,⟨⟨(R u9 Z1257 9),(R Z6710 u125 125),(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R Z2318 u41 41),(R Z7657 u99 99),(R Z2318 u41 41),(R Z2318 u41 41)⟩,Z3527,Z5373⟩,⟨⟨(R u32 Z1535 32),(R (R Z6888 u71 71) u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2487 112),Z3794,Z5537⟩⟩⟩,⟨⟨⟨⟨Z263,Z5617,Z263,Z263⟩,⟨(R u96 Z1601 96),(R (R Z6983 u89 89) u99 99),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u52 (R (R Z2652 u50 50) u51 51) 52),Z3863⟩,⟨⟨(R Z667 u73 73),(R (R Z5958 u68 68) u71 71),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1885,(R Z7398 u83 83),Z1885,Z1885⟩,Z3009,Z4965⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z6396,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨Z2153,(R (R Z7538 u99 99) u125 125),Z2153,Z2153⟩,Z3357,Z5267⟩,⟨⟨Z1369,(R (R Z6780 u68 68) u83 83),Z1369,Z1369⟩,⟨(R u112 Z2378 112),(R (R Z7731 u89 89) u125 125),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3620,Z5398⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5668,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1646 96),(R Z7068 u71 71),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u118 (R Z2785 u117 117) 118),Z4741⟩,⟨⟨(R u75 Z763 75),Z6053,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u118 Z1953 118),(R (R Z7422 u83 83) u125 125),(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z3075,Z5012⟩,⟨⟨(R u118 Z1131 118),(R Z6452 u89 89),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u105 (R u75 Z2219 75) 105),(R (R (R Z7587 u83 83) u89 89) u125 125),(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,Z3433,Z5318⟩,⟨⟨(R u96 Z1446 96),(R (R (R Z6809 u68 68) u83 83) u99 99),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2428 112),(R (R Z7796 u99 99) u125 125),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3665,Z5430⟩⟩,⟨⟨⟨(R u74 Z504 74),Z5744,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7097 u71 71) u83 83),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u119 (R u118 Z2869 118) 119),Z4851⟩,⟨⟨Z922,(R Z6132 u71 71),Z922,Z922⟩,⟨Z1988,(R Z7458 u99 99),Z1988,Z1988⟩,Z3127,Z5104⟩,⟨⟨(R u32 Z1210 32),(R Z6533 u99 99),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2275 112),(R Z7633 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3495,Z5345⟩,⟨⟨Z1506,(R Z6840 u68 68),Z1506,Z1506⟩,(R u112 Z2474 112),Z3760,Z5481⟩⟩,⟨⟨⟨(R u74 Z607 74),Z5791,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨Z1820,(R (R (R Z7127 u71 71) u89 89) u125 125),Z1820,Z1820⟩,Z2965,Z4937⟩,⟨⟨(R u52 Z996 52),Z6338,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R u112 Z2061 112),Z7504,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u48 (R u32 Z3283 32) 48),Z5198⟩,⟨⟨(R u9 Z1270 9),(R Z6719 u68 68),(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u105 Z2332 105),Z7665,(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3534,Z5377⟩,⟨⟨(R u96 Z1549 96),(R Z6893 u71 71),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2512 113),Z3823,Z5541⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5625,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1605 96),(R (R Z6991 u89 89) u125 125),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R Z2705 u54 54) u55 55),Z3870⟩,⟨⟨(R Z694 u10 10),(R Z5981 u68 68),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7402 u99 99),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R Z3023 u51 51),Z4969⟩,⟨⟨Z1100,(R (R Z6408 u83 83) u89 89),Z1100,Z1100⟩,⟨(R u105 Z2165 105),(R Z7565 u125 125),(R u105 Z2165 105),(R u105 Z2165 105)⟩,Z3375,Z5277⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R (R Z6784 u68 68) u99 99),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u112 Z2389 112),(R Z7739 u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3637,Z5407⟩⟩,⟨⟨⟨Z353,Z5704,Z353,Z353⟩,⟨(R u96 Z1650 96),(R Z7080 u71 71),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u119 Z2821 119),Z4774⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6095,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1957,(R Z7434 u89 89),Z1957,Z1957⟩,(R Z3103 u116 116),Z5035⟩,⟨⟨(R u118 Z1140 118),(R Z6459 u99 99),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u48 Z2247 48),(R Z7595 u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3439,Z5328⟩,⟨⟨(R u96 Z1457 96),(R (R Z6818 u68 68) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2432 112),Z3675,Z5442⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5750,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R Z1759 u97 97),(R (R Z7105 u71 71) u83 83),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u49 Z2898 49),Z4859⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z6164 u71 71),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u119 Z2006 119),Z7466,(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3165,Z5138⟩,⟨⟨(R u96 Z1229 96),Z6561,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2285 112),(R Z7641 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3503,Z5356⟩,⟨⟨(R (R Z1517 u89 89) u125 125),(R (R Z6853 u68 68) u99 99),(R (R Z1517 u89 89) u125 125),(R (R Z1517 u89 89) u125 125)⟩,(R u112 Z2478 112),Z3764,Z5493⟩⟩,⟨⟨⟨Z622,Z5831,Z622,Z622⟩,⟨Z1833,(R Z7135 u71 71),Z1833,Z1833⟩,(R Z2971 u50 50),Z4942⟩,⟨⟨(R (R (R Z1038 u68 68) u83 83) u116 116),(R Z6348 u125 125),(R (R (R Z1038 u68 68) u83 83) u116 116),(R (R (R Z1038 u68 68) u83 83) u116 116)⟩,⟨(R u112 Z2071 112),(R Z7514 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u112 (R u96 Z3309 96) 112),Z5224⟩,⟨⟨Z1312,(R (R Z6733 u68 68) u71 71),Z1312,Z1312⟩,⟨(R Z2345 u125 125),(R Z7689 u89 89),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3560,Z5381⟩,⟨⟨(R u96 Z1560 96),(R Z6958 u125 125),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u118 (R u113 Z2555 113) 118),Z3830,Z5547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17899 ok17899)
