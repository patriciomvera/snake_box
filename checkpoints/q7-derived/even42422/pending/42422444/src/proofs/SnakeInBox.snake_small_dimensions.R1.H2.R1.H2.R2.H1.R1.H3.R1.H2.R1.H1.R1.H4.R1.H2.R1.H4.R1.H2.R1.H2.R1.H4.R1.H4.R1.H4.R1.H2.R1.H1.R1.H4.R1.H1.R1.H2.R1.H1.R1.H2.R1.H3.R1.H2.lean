import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s31177 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 57349) (lf 57349)) (node (lf 15503581353) (lf 8855364983772758523934) (lf 15503581353) (lf 15503581353)) (node (lf 981897982156300426) (lf 1157555956050935828) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 130307900154029) (lf 8560181040999756775438) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 774704907479523466) (lf 3506559) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3288703017) (lf 8855274920576303972398) (lf 3288703017) (lf 3288703017)) (node (lf 14027448525) (lf 108862456643654) (lf 14027448525) (lf 14027448525)) (node (lf 16980287669) (lf 1044917583901769750) (lf 16980287669) (lf 16980287669))) (node (node (lf 117110136316053) (lf 7896026202248525037592) (lf 117110136316053) (lf 117110136316053)) (node (lf 8254873651) (lf 7896134315027861192776) (lf 8254873651) (lf 8254873651)) (node (lf 12765696389844770185242) (lf 8707538817509052563464) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 2105473) (lf 1062939679932645412) (lf 2105473) (lf 2105473))) (node (node (lf 6862900449933387776138) (lf 7896107269240841109532) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1548449) (lf 1157554855733985288) (lf 1548449) (lf 1548449)) (node (lf 1827037) (lf 8559982881516640485388) (lf 1827037) (lf 1827037)) (lf 3359007))) (node (node (node (lf 4764803079) (lf 3473761) (lf 4764803079) (lf 4764803079)) (node (lf 11879653513) (lf 9371783751342576058408) (lf 11879653513) (lf 11879653513)) (node (lf 130305886871693) (lf 1125982378872750102) (lf 130305886871693) (lf 130305886871693)) (node (lf 1648379043718479918) (lf 9224443971639603740686) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 113811198713999) (lf 7526983229984559317008) (lf 113811198713999) (lf 113811198713999)) (node (lf 32439284441139) (lf 9371927869829187059758) (lf 32439284441139) (lf 32439284441139)) (node (lf 14363033746) (lf 1126027460996972648) (lf 14363033746) (lf 14363033746)) (node (lf 13872528070710259286072) (lf 1044917584841736214) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10256777044239291965446) (lf 9372080980121890029592) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094074925) (lf 9298140910026889052236) (lf 4094074925) (lf 4094074925)) (node (lf 8389369947) (lf 1071931485487251464) (lf 8389369947) (lf 8389369947)) (node (lf 3293443) (lf 1071984262045827122) (lf 3293443) (lf 3293443))) (node (node (lf 121506572230797) (lf 8855419025868775440412) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 738678858970333196) (lf 1630279) (lf 1630279)) (node (lf 1917158) (lf 8781541968785162420236) (lf 1917158) (lf 1917158)) (lf 3260715))) (node (node (node (lf 92919001391241) (lf 3309935) (lf 92919001391241) (lf 92919001391241)) (node (lf 7315234829) (lf 8855220876281263800364) (lf 7315234829) (lf 7315234829)) (node (lf 61028197523471) (lf 1157552658589745188) (lf 61028197523471) (lf 61028197523471)) (node (lf 9372026984762366017742) (lf 891794094777843732) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 82209907429036952849072140) (lf 8043618164838932889616) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 9371864823832450269238) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 5682227753418909384712) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204713140459) (lf 84670314594330) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 13745439023113) (lf 9371657643955939688476) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341807) (lf 9372026969911710318676) (lf 4228341807) (lf 4228341807)) (node (lf 14832738461) (lf 8781713103371979554824) (lf 14832738461) (lf 14832738461)) (node (lf 3326221) (lf 1044943973120802886) (lf 3326221) (lf 3326221))) (node (node (lf 86441664234464075638292494) (lf 7600842271570151194654) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1646665) (lf 725160913396727822) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 6051198666989325418510) (lf 132506789404873) (lf 132506789404873)) (lf 3522871))) (node (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 3288719375) (lf 9371864818334892130348) (lf 3288719375) (lf 3288719375)) (node (lf 8781650092566125297862) (lf 141303082745906) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107185) (lf 1044916485330108436) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 29139004497941) (lf 6862891440528599253016) (lf 29139004497941) (lf 29139004497941)) (node (lf 94300641405253634983526424) (lf 9371873833230728282170) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 5973286937) (lf 8559928836122088685576) (lf 5973286937) (lf 5973286937)) (node (lf 14020102025498287898684) (lf 9224443978236673507354) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1270046982769180699) (lf 9371729701549977747484) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 17114325167) (lf 725156514947497992) (lf 17114325167) (lf 17114325167)) (node (lf 14967070879) (lf 666609714020384780) (lf 14967070879) (lf 14967070879)) (node (lf 3375385) (lf 1126010965705277514) (lf 3375385) (lf 3375385))) (node (node (lf 1319071) (lf 8043618172535514284062) (lf 1319071) (lf 1319071)) (node (lf 8560262142083443769480) (lf 1157554856136638478) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846282987) (lf 8559982882616152113166) (lf 16846282987) (lf 16846282987)) (lf 3162439)))) (node (node (node (node (lf 872488965) (lf 3539285) (lf 872488965) (lf 872488965)) (node (lf 15436464296) (lf 8043744273325080887326) (lf 15436464296) (lf 15436464296)) (node (lf 1679437) (lf 738678859641421846) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 8560199055398266290190) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828892453732493) (lf 7600743184681767469072) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7583703081) (lf 8855337970971087274030) (lf 7583703081) (lf 7583703081)) (node (lf 14027432137) (lf 1157552661139882058) (lf 14027432137) (lf 14027432137)) (node (lf 16644735156) (lf 1125982378402398230) (lf 16644735156) (lf 16644735156))) (node (node (lf 954862087250813074) (lf 8855274908481676066840) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 138001394393243) (lf 9298122893429356281928) (lf 138001394393243) (lf 138001394393243)) (node (lf 16846135515) (lf 7305604282303086018568) (lf 16846135515) (lf 16846135515)) (node (lf 1056881) (lf 909835981346619442) (lf 1056881) (lf 1056881))) (node (node (lf 8043618171440365453450) (lf 8855355975473992138780) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2105529) (lf 88519813808136) (lf 2105529) (lf 2105529)) (node (lf 1826977) (lf 7453223273088327909388) (lf 1826977) (lf 1826977)) (lf 3178789))) (node (node (node (lf 1122313) (lf 3178857) (lf 1122313) (lf 1122313)) (node (lf 15637749897) (lf 9371846801737359360040) (lf 15637749897) (lf 15637749897)) (node (lf 990906280989769868) (lf 1157536165243994138) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203907735783) (lf 7305586274501646270484) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 783713206245908618) (lf 6862963493724590800912) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1482805) (lf 9298276001523035996206) (lf 1482805) (lf 1482805)) (node (lf 5973385237) (lf 141303082827884) (lf 5973385237) (lf 5973385237)) (node (lf 16712016057) (lf 9224434968838395494422) (lf 16712016057) (lf 16712016057))) (node (node (lf 100615985504407) (lf 6641539521041959993372) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107757) (lf 9298276018015710412876) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 8707754990291166740488) (lf 6241820701) (lf 6241820701)) (node (lf 3416479) (lf 129750291808306) (lf 3416479) (lf 3416479))) (node (node (lf 8117414157133615890572) (lf 9372026939125384740892) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1468216364308684806) (lf 1157533965281181708) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 16040911047) (lf 8707773006888699510796) (lf 16040911047) (lf 16040911047)) (lf 3391789))) (node (node (node (lf 92369178460297) (lf 3457393) (lf 92369178460297) (lf 92369178460297)) (node (lf 130304007577765) (lf 7527109346167288709164) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858300615) (lf 90170758971428) (lf 114912858300615) (lf 114912858300615)) (node (lf 9372026984762097385646) (lf 1071938082557018132) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 114908697059465) (lf 9150485859658302554128) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416639127) (lf 9371900852629469298742) (lf 12416639127) (lf 12416639127)) (node (lf 14967038151) (lf 7453115184498247565320) (lf 14967038151) (lf 14967038151)) (node (lf 138004481663163) (lf 8707755000186771390490) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 84122774184073) (lf 6862963500321660567580) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228309023) (lf 9298239996915272777818) (lf 4228309023) (lf 4228309023)) (node (lf 8523604059) (lf 9224443968341068857352) (lf 8523604059) (lf 8523604059)) (node (lf 3375377) (lf 9224434995226674561094) (lf 3375377) (lf 3375377))) (node (node (lf 87421577519247) (lf 6862999530218191224862) (lf 87421577519247) (lf 87421577519247)) (node (lf 4899528713) (lf 1157509776159227918) (lf 4899528713) (lf 4899528713)) (node (lf 136905372803273) (lf 666610818095415310) (lf 136905372803273) (lf 136905372803273)) (lf 3375425))) (node (node (node (lf 42334217805837) (lf 3375485) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468943) (lf 9298122878036193493036) (lf 7449468943) (lf 7449468943)) (node (lf 8781650092566125265038) (lf 8658010162) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818464107210014928) (lf 1125981278891327508) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 46732801187861) (lf 6641539518842936737816) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622839) (lf 9150566947541339553850) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 9224011622776840503304) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513899808129212) (lf 1044925280483164196) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 87421711769747) (lf 7896026204447548293148) (lf 87421711769747) (lf 87421711769747)) (node (lf 499769) (lf 725162012505718792) (lf 499769) (lf 499769)) (node (lf 17114587343) (lf 666609718583787532) (lf 17114587343) (lf 17114587343)) (node (lf 3490073) (lf 1071984262582747240) (lf 3490073) (lf 3490073))) (node (node (lf 1351717) (lf 9371783745845017919518) (lf 1351717) (lf 1351717)) (node (lf 181424653697099) (lf 88520216461326) (lf 181424653697099) (lf 181424653697099)) (node (lf 1941613) (lf 7453223274187839537166) (lf 1941613) (lf 1941613)) (lf 3342663)))) (node (node (node (node (lf 1409392645) (lf 3539291) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 9298140884738121613342) (lf 57727112224777) (lf 57727112224777)) (node (lf 5167996941) (lf 909815645481811990) (lf 5167996941) (lf 5167996941)) (node (lf 1135037413930401964) (lf 8707908115977032499214) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 25840603766799) (lf 6862891436130552741904) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702673) (lf 9371864819434403758126) (lf 11879702673) (lf 11879702673)) (node (lf 14027399313) (lf 1157555959674814538) (lf 14027399313) (lf 14027399313)) (node (lf 8121147447) (lf 891795197510860822) (lf 8121147447) (lf 8121147447))) (node (node (lf 17044108140551) (lf 7896107267041817853976) (lf 17044108140551) (lf 17044108140551)) (node (lf 1126004373065261210) (lf 9298276015816687157320) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14967070875) (lf 738665109035188232) (lf 14967070875) (lf 14967070875)) (node (lf 2105585) (lf 108859570569266) (lf 2105585) (lf 2105585))) (node (node (lf 33537051025429) (lf 8043708243428550230044) (lf 33537051025429) (lf 33537051025429)) (node (lf 9445588753034933305504) (lf 725157614727577612) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810593) (lf 891789696731332620) (lf 1810593) (lf 1810593)) (lf 3309861))) (node (node (node (lf 22541666230281) (lf 3178861) (lf 22541666230281) (lf 22541666230281)) (node (lf 8560118009301034107016) (lf 9298239969427482083368) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1062970472298815628) (lf 1157555956453589018) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 140203907735727) (lf 7305604288900155785236) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 927837191354310794) (lf 7379481334988652527632) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11363464596172608782372) (lf 8043618184630142189620) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14564368533) (lf 141303217045614) (lf 14564368533) (lf 14564368533)) (node (lf 69827377979483) (lf 738675004639838234) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 118208171532435) (lf 7526983236581629083676) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685107357) (lf 9371927887421373104206) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 8560199052099731406856) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 137447141720114) (lf 3547567) (lf 3547567))) (node (node (lf 52228882915351) (lf 6862963501421172195358) (lf 52228882915351) (lf 52228882915351)) (node (lf 127007486189767) (lf 1062938032141598732) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642313) (lf 1044912087283597324) (lf 66528037642313) (lf 66528037642313)) (lf 3506479))) (node (node (node (lf 900812294652559497) (lf 3424627) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 130304812884109) (lf 9371783753541599313964) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609439695047) (lf 108862456250418) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129722695761) (lf 8781541973183208931348) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7674638256168252833928) (lf 9371864802941729341456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825655833) (lf 9372062982216054931510) (lf 3825655833) (lf 3825655833)) (node (lf 1777753) (lf 9224002615577585745928) (lf 1777753) (lf 1777753)) (node (lf 9372081034554964132026) (lf 909811795043631130) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 7969822190145161576596) (lf 9297933718055750565916) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819325111) (lf 9372063014101892137072) (lf 12819325111) (lf 12819325111)) (node (lf 6376054815) (lf 639588116256112652) (lf 6376054815) (lf 6376054815)) (node (lf 3490065) (lf 8781695125257353756746) (lf 3490065) (lf 3490065))) (node (node (lf 8191210140627843104918) (lf 7600878300367170224158) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107132035271) (lf 1157533965415399438) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117024664621465800) (lf 7453160223793056235534) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3506497))) (node (node (node (lf 95117487743115) (lf 3473789) (lf 95117487743115) (lf 95117487743115)) (node (lf 12819226767) (lf 9372026947921477763116) (lf 12819226767) (lf 12819226767)) (node (lf 7583965263) (lf 909835987185123398) (lf 7583965263) (lf 7583965263)) (node (lf 9445818463007429755056) (lf 738672805616582678) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10182981059645553156100) (lf 8043492068447412797464) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12416524441) (lf 9372026955618059157562) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 7305577260705321746440) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634747998) (lf 1125990074983792676) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 120407060603019) (lf 7527109337371195686940) (lf 120407060603019) (lf 120407060603019)) (node (lf 96718788214909369626001440) (lf 88519813251080) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778321) (lf 675616913275142156) (lf 778321) (lf 778321)) (node (lf 3277083) (lf 9224444023316650246252) (lf 3277083) (lf 3277083))) (node (node (lf 1315079681179164676) (lf 7600977379558972555294) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 129206509478091) (lf 1157562552718147598) (lf 129206509478091) (lf 129206509478091)) (node (lf 68726792233005) (lf 891790796242960398) (lf 68726792233005) (lf 68726792233005)) (lf 3260747)))) (node (node (node (node (lf 172037) (lf 3342687) (lf 172037) (lf 172037)) (node (lf 11879653541) (lf 9372080983420424912926) (lf 11879653541) (lf 11879653541)) (node (lf 130306155323595) (lf 1157554856673509398) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826572574767) (lf 8781713106670514438158) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9961593097067841052678) (lf 9371648630159615164432) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 16174686381) (lf 9298086850338686091310) (lf 16174686381) (lf 16174686381)) (node (lf 14698586259) (lf 1157562556744679498) (lf 14698586259) (lf 14698586259)) (node (lf 7986667575) (lf 8781559988681230073878) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447049751) (lf 7896161310237346398232) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124085) (lf 8855365009061525962828) (lf 4094124085) (lf 4094124085)) (node (lf 138003407790235) (lf 891787497708077064) (lf 138003407790235) (lf 138003407790235)) (node (lf 3227907) (lf 1071967769371164722) (lf 3227907) (lf 3227907))) (node (node (lf 51129237020685) (lf 8043735265026314502172) (lf 51129237020685) (lf 51129237020685)) (node (lf 1459212463857270788) (lf 725162012774154252) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 2105553) (lf 1071933684510507020) (lf 2105553) (lf 2105553)) (lf 3522857))) (node (node (node (lf 79790579942186610048679940) (lf 3342701) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 19998916654) (lf 9372080988917983051816) (lf 19998916654) (lf 19998916654)) (node (lf 43435743043599) (lf 1157562553523453978) (lf 43435743043599) (lf 43435743043599)) (node (lf 131407411798191) (lf 8707601874500905631764) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 26939175854089) (lf 9371729694952907980816) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685058213) (lf 8043618185729653817398) (lf 12685058213) (lf 12685058213)) (node (lf 1761367) (lf 141304022384758) (lf 1761367) (lf 1761367)) (node (lf 68727731871803) (lf 909811792090644506) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 963857191877664914) (lf 8043492070646436053020) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12684992669) (lf 9298276019115222040654) (lf 12684992669) (lf 12684992669)) (node (lf 14832804045) (lf 8707908112678497615880) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 909835984299442246) (lf 3178765) (lf 3178765))) (node (node (lf 34636696838159) (lf 9297933719155262193694) (lf 34636696838159) (lf 34636696838159)) (node (lf 117661570236615) (lf 88520082243596) (lf 117661570236615) (lf 117661570236615)) (node (lf 1621361844068098120) (lf 1071933685047869452) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3309875))) (node (node (node (lf 10403045515) (lf 3408249) (lf 10403045515) (lf 10403045515)) (node (lf 1062952877965025420) (lf 7600977387255553949740) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 131405532717199) (lf 127550328553505) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991730552880) (lf 8707773011286746021908) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10403111059) (lf 9372080975723843518480) (lf 10403111059) (lf 10403111059)) (node (lf 8120639541) (lf 8855355991966666555450) (lf 8120639541) (lf 8120639541)) (node (lf 5973401625) (lf 6051171642093026263048) (lf 5973401625) (lf 5973401625)) (node (lf 14020102025499227553884) (lf 9224416956638909235226) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 32437673631771) (lf 7600842270470639566876) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292335) (lf 88520216551438) (lf 12819292335) (lf 12819292335)) (node (lf 105785658223678075989245982) (lf 639588120819515404) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326229) (lf 1062960570653573194) (lf 3326229) (lf 3326229))) (node (node (lf 270367) (lf 7379535385880762466334) (lf 270367) (lf 270367)) (node (lf 128106595147913) (lf 1044923633766301710) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621220008) (lf 675618017350172686) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3195205))) (node (node (node (lf 112711552835723) (lf 3383707) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450033) (lf 9371765740242601426990) (lf 1450033) (lf 1450033)) (node (lf 5436448785) (lf 1062958374515998790) (lf 5436448785) (lf 5436448785)) (node (lf 203417839386674) (lf 738672810179985430) (lf 203417839386674) (lf 203417839386674))) (node (node (lf 117108525670547) (lf 7895981166252251250712) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094124059) (lf 8855355999663247949896) (lf 4094124059) (lf 4094124059)) (node (lf 1794139) (lf 5682272789415183171592) (lf 1794139) (lf 1794139)) (node (lf 1153061709118554334) (lf 8707773020082839044132) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 102815008776331) (lf 8855274910680699322396) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564833) (lf 909815644542287880) (lf 1564833) (lf 1564833)) (node (lf 1056857) (lf 675616917838544908) (lf 1056857) (lf 1056857)) (lf 3391773)) (node (node (lf 11544101029) (lf 9298077834343338311710) (lf 11544101029) (lf 11544101029)) (node (lf 129206375243915) (lf 81372517908500) (lf 129206375243915) (lf 129206375243915)) (node (lf 1639378441399271468) (lf 1071934784022134798) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3359055))))) (node (node (node (node (node (lf 17314136068) (lf 3424597) (lf 17314136068) (lf 17314136068)) (node (lf 15503646889) (lf 9371873817837565493278) (lf 15503646889) (lf 15503646889)) (node (lf 1053955576194228362) (lf 88520619114516) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 139104396091597) (lf 8707754993589701623822) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 918820095555379338) (lf 3539327) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3288702993) (lf 9297996778346138517550) (lf 3288702993) (lf 3288702993)) (node (lf 14027448521) (lf 141300532691014) (lf 14027448521) (lf 14027448521)) (node (lf 16913465556) (lf 1062931982679687190) (lf 16913465556) (lf 16913465556))) (node (node (lf 117110136348821) (lf 9371765728147973521432) (lf 117110136348821) (lf 117110136348821)) (node (lf 67623924949019) (lf 8855365006862502707272) (lf 67623924949019) (lf 67623924949019)) (node (lf 104576584825608357357895706) (lf 675614718815289352) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056895) (lf 1071946879187402788) (lf 1056895) (lf 1056895))) (node (node (lf 8043492070650799079562) (lf 8043681221830785957916) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2105533) (lf 1071945231127920648) (lf 2105533) (lf 2105533)) (node (lf 1827033) (lf 693631316348059660) (lf 1827033) (lf 1827033)) (lf 3408159))) (node (node (node (lf 1543626759) (lf 3490145) (lf 1543626759) (lf 1543626759)) (node (lf 15637815465) (lf 7527172394363048755240) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323533) (lf 88521021210650) (lf 130306155323533) (lf 130306155323533)) (node (lf 1648386740299874350) (lf 1125977980356444174) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 96217938911371) (lf 8043492064049366286352) (lf 96217938911371) (lf 96217938911371)) (node (lf 3959857203) (lf 9150666020136072118318) (lf 3959857203) (lf 3959857203)) (node (lf 14631469202) (lf 1157562558757945448) (lf 14631469202) (lf 14631469202)) (node (lf 113643749955258445145505848) (lf 9224416954439885979670) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 87421443301523) (lf 6198817663272125448220) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094074909) (lf 9371927886321861476428) (lf 4094074909) (lf 4094074909)) (node (lf 6241869853) (lf 74774709944328) (lf 6241869853) (lf 6241869853)) (node (lf 3318163) (lf 127551268519986) (lf 3318163) (lf 3318163))) (node (node (lf 8117288054694580748428) (lf 9150566931048665137180) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 43435608825863) (lf 1157515273583230988) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040927463) (lf 891789699952721932) (lf 16040927463) (lf 16040927463)) (lf 3309867))) (node (node (node (lf 110511187435657) (lf 3342703) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403915789) (lf 9297942734051098345516) (lf 59926403915789) (lf 59926403915789)) (node (lf 61029271330831) (lf 1062939682818326564) (lf 61029271330831) (lf 61029271330831)) (node (lf 9372026984762366017710) (lf 909808493555761172) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 82209907429036952849072136) (lf 7527172381168909221904) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 31339772796951) (lf 7896134305132256542774) (lf 31339772796951) (lf 31339772796951)) (node (lf 12618104422856315822102) (lf 6051162634893771505672) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 139105067163867) (lf 1125984577425653786) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 84628054252200188107210772) (lf 6862945485923151052828) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228341791) (lf 9372081013107238862932) (lf 4228341791) (lf 4228341791)) (node (lf 16980353181) (lf 1062924286769856520) (lf 16980353181) (lf 16980353181)) (node (lf 3211535) (lf 9224416980828165046342) (lf 3211535) (lf 3211535))) (node (node (lf 86441664369572614550798358) (lf 8043564129339985739806) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5436416071) (lf 725162012908371982) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915977) (lf 666610813532012558) (lf 136904835915977) (lf 136904835915977)) (lf 3227961))) (node (node (node (lf 24740957921293) (lf 3539321) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449485359) (lf 8855364991469339918380) (lf 7449485359) (lf 7449485359)) (node (lf 8191291231262545068174) (lf 130852689133618) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192074449) (lf 9224416953340374351892) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46731190542357) (lf 7526974227183351070744) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639157) (lf 8043735281518988918842) (lf 12416639157) (lf 12416639157)) (node (lf 8120901657) (lf 8707502788712033533960) (lf 8120901657) (lf 8120901657)) (node (lf 16980599021) (lf 1125984577426210842) (lf 16980599021) (lf 16980599021))) (node (node (lf 1270064574955225115) (lf 6862999529118679597084) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 17114325151) (lf 1157502079175065608) (lf 17114325151) (lf 17114325151)) (node (lf 14967038159) (lf 7305577262904345001996) (lf 14967038159) (lf 14967038159)) (node (lf 3408153) (lf 8781713156148537688168) (lf 3408153) (lf 3408153))) (node (node (lf 1319069) (lf 8855274911780210950174) (lf 1319069) (lf 1319069)) (node (lf 1044953874766045320) (lf 1071945231530573838) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16040943819) (lf 693632415859687438) (lf 16040943819) (lf 16040943819)) (lf 3211591)))) (node (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (node (lf 15436529832) (lf 9298122870339612098590) (lf 15436529832) (lf 15436529832)) (node (lf 5436448843) (lf 88520752775190) (lf 5436448843) (lf 5436448843)) (node (lf 1135039063399416012) (lf 8707773007988211138574) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1171471) (lf 7895891089861657165840) (lf 1171471) (lf 1171471)) (node (lf 7583703057) (lf 7600977388355065577518) (lf 7583703057) (lf 7583703057)) (node (lf 16174948557) (lf 1062960573539254346) (lf 16174948557) (lf 16174948557)) (node (lf 16913170612) (lf 7453376400973216923670) (lf 16913170612) (lf 16913170612))) (node (node (lf 954862087519248530) (lf 9150422813661565763608) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 138001528610971) (lf 9150666034429723279432) (lf 138001528610971) (lf 138001528610971)) (node (lf 14832853147) (lf 8559982879317617229832) (lf 14832853147) (lf 14832853147)) (node (lf 2105599) (lf 1044943972181000242) (lf 2105599) (lf 2105599))) (node (node (lf 8043618172539877081226) (lf 9298077833243826683932) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1450145) (lf 74775448698888) (lf 1450145) (lf 1450145)) (node (lf 1810649) (lf 8707601870102859120652) (lf 1810649) (lf 1810649)) (lf 3195173))) (node (node (node (lf 13745036271623) (lf 3211625) (lf 13745036271623) (lf 13745036271623)) (node (lf 97318121808009) (lf 9371864816135868874792) (lf 97318121808009) (lf 97318121808009)) (node (lf 1062963875027697804) (lf 1157552657918656538) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507192058063) (lf 8559964871516177481748) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 927828394321764490) (lf 7527046280379342618640) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 31339638579237) (lf 9372080992216517935150) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241820693) (lf 1126029660020228204) (lf 6241820693) (lf 6241820693)) (node (lf 1153058409375531192) (lf 1071939182606008342) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 118208171548823) (lf 6715326497336932417564) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107741) (lf 9372062994310682837068) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 8781541966586139164680) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 1126029657402867762) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 9372080982320913285148) (lf 1302559) (lf 1302559)) (node (lf 1468220762355195910) (lf 909815644810723340) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1958119) (lf 8781559983183671934988) (lf 1958119) (lf 1958119)) (lf 3457325))) (node (node (node (lf 109961364504713) (lf 3482023) (lf 109961364504713) (lf 109961364504713)) (node (lf 103915460010125) (lf 7600896322462261133356) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300559) (lf 90168611487780) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372022478413690945710) (lf 81371779710996) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 114908697043081) (lf 7600977371862391160848) (lf 114908697043081) (lf 114908697043081)) (node (lf 12819292311) (lf 9371909859828724056118) (lf 12819292311) (lf 12819292311)) (node (lf 14967038103) (lf 8559919828922833928200) (lf 14967038103) (lf 14967038103)) (node (lf 1144052860663447770) (lf 8781541976481743814682) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 101715094462601) (lf 7527046286976412385308) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228243487) (lf 9372026973210245202010) (lf 4228243487) (lf 4228243487)) (node (lf 6376087583) (lf 1125974681821560840) (lf 6376087583) (lf 6376087583)) (node (lf 3408145) (lf 1071965570885075014) (lf 3408145) (lf 3408145))) (node (node (lf 105014032031887) (lf 7896017198347805163550) (lf 105014032031887) (lf 105014032031887)) (node (lf 57729259986953) (lf 738678859104550926) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803241) (lf 6051207674188580175886) (lf 136905372803241) (lf 136905372803241)) (lf 3408193))) (node (node (node (lf 9887652997286160605188) (lf 3391869) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11142328850567662002190) (lf 8855419034664868462636) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 8781650092016033906830) (lf 17247944754) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818464107210014896) (lf 693636809342795798) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10182836931263069331460) (lf 6862900447727854010392) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12416622761) (lf 9298140900131284402234) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 5534689829625983565832) (lf 14564384921) (lf 14564384921)) (node (lf 2089087) (lf 1062939679261081636) (lf 2089087) (lf 2089087))) (node (node (lf 102814874558611) (lf 8043600157037493141532) (lf 102814874558611) (lf 102814874558611)) (node (lf 499761) (lf 725164211529007112) (lf 499761) (lf 499761)) (node (lf 14966972575) (lf 9224038646573628030988) (lf 14966972575) (lf 14966972575)) (node (lf 3522841) (lf 9224444021117626990696) (lf 3522841) (lf 3522841))) (node (node (lf 29140078370853) (lf 7600959365160463040542) (lf 29140078370853) (lf 29140078370853)) (node (lf 181425459003467) (lf 78073983582222) (lf 181425459003467) (lf 181425459003467)) (node (lf 68727060930637) (lf 8560027918612425900046) (lf 68727060930637) (lf 68727060930637)) (lf 3162443)))) (node (node (node (node (lf 2483134469) (lf 3162463) (lf 2483134469) (lf 2483134469)) (node (lf 10920940892388331913224) (lf 9371927861033094037534) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 59928551710733) (lf 1044923634303172630) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399170220) (lf 8781695092272004923406) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 43432789811215) (lf 7600761199080276983824) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686383) (lf 8043708253324154880046) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 111061479899210) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511255) (lf 9224263832052555104278) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 30238650343447) (lf 8855355973274968883224) (lf 30238650343447) (lf 30238650343447)) (node (lf 1126004373065261210) (lf 9372062992111659581512) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16846119115) (lf 7453223270889304653832) (lf 16846119115) (lf 16846119115)) (node (lf 3162371) (lf 1126008766681628722) (lf 3162371) (lf 3162371))) (node (node (lf 51129237069845) (lf 8855364982673246896156) (lf 51129237069845) (lf 51129237069845)) (node (lf 5704884297) (lf 1157503178955145228) (lf 5704884297) (lf 5704884297)) (node (lf 1777873) (lf 909804095509250060) (lf 1777873) (lf 1777873)) (lf 3326245))) (node (node (node (lf 40133852274697) (lf 3195245) (lf 40133852274697) (lf 40133852274697)) (node (lf 3959808045) (lf 9372026945722454507560) (lf 3959808045) (lf 3959808045)) (node (lf 1695823) (lf 88521021767706) (lf 1695823) (lf 1695823)) (node (lf 132507191861423) (lf 693635714394570772) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1187857) (lf 7527055287578597376016) (lf 1187857) (lf 1187857)) (node (lf 11363464596172608667668) (lf 9371864822732938641460) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1810645) (lf 1126030759531855982) (lf 1810645) (lf 1810645)) (node (lf 69827377979451) (lf 738675009203240986) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 118209782145171) (lf 7600770212876601507868) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 9150666037728258162766) (lf 12685058221) (lf 12685058221)) (node (lf 14832853197) (lf 8781559980984648679432) (lf 14832853197) (lf 14832853197)) (node (lf 3383707) (lf 8560199086184591867974) (lf 3383707) (lf 3383707))) (node (node (lf 34636696870927) (lf 7527046288075924013086) (lf 34636696870927) (lf 34636696870927)) (node (lf 127008023060679) (lf 1157554856002420748) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642281) (lf 9224416948942327840780) (lf 66528037642281) (lf 66528037642281)) (lf 3522863))) (node (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 846773498580074636) (lf 9150485875051465343020) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405532717255) (lf 141300532297778) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722695729) (lf 891794097999233044) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10134659219) (lf 8855364976076177129488) (lf 10134659219) (lf 10134659219)) (node (lf 8120639543) (lf 9372080996614564446262) (lf 8120639543) (lf 8120639543)) (node (lf 5973401685) (lf 5460875831733246869512) (lf 5973401685) (lf 5973401685)) (node (lf 1135045110511911098) (lf 8707908122574102265882) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 7969822190145161576584) (lf 9371720694350722990108) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325103) (lf 9372081028500401651824) (lf 12819325103) (lf 12819325103)) (node (lf 8523604047) (lf 7305550241306580729868) (lf 8523604047) (lf 8523604047)) (node (lf 3522833) (lf 1044946172144058442) (lf 3522833) (lf 3522833))) (node (node (lf 8191210140627843104910) (lf 7896026205547059920926) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 114912455614601) (lf 909815644944941070) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117024664621465768) (lf 8559964868217642598414) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3522881))) (node (node (node (lf 112709673787531) (lf 3506557) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040583343) (lf 9298276000423524368428) (lf 16040583343) (lf 16040583343)) (node (lf 5436465169) (lf 1157536168196784198) (lf 5436465169) (lf 5436465169)) (node (lf 1007735) (lf 7453223278585886048278) (lf 1007735) (lf 1007735))) (node (node (lf 99516071190675) (lf 6862945483724127797272) (lf 99516071190675) (lf 99516071190675)) (node (lf 16711622825) (lf 9372062984415078187066) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 8707529810309797806088) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186634616894) (lf 7453376408669798318116) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 120409073885339) (lf 7822257242551085383708) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564861) (lf 74775448141832) (lf 1564861) (lf 1564861)) (node (lf 761945) (lf 7305586270103599759372) (lf 761945) (lf 761945)) (node (lf 3293467) (lf 1126029657402949740) (lf 3293467) (lf 3293467))) (node (node (lf 1315079681447600132) (lf 8043699237328807100446) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 113813212455051) (lf 725162013311025172) (lf 113813212455051) (lf 113813212455051)) (node (lf 1639378441600868428) (lf 909805195020877838) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3293515)))) (node (node (node (node (lf 303109) (lf 3375457) (lf 303109) (lf 303109)) (node (lf 12416524453) (lf 7896026211044618059816) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082829) (lf 1157555956185153558) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856700463) (lf 1062927585304739854) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9961593105863934074886) (lf 6346391609265000529936) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11879653521) (lf 9371873826633658515502) (lf 11879653521) (lf 11879653521)) (node (lf 14698602643) (lf 1157554862176436328) (lf 14698602643) (lf 14698602643)) (node (lf 13798732086666477617206) (lf 909809596020375574) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 10256632915856673923078) (lf 9298122867041077215256) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4094124077) (lf 9150512914241415659596) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029609626) (lf 909801896485994504) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3252619) (lf 111058593857586) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736280084) (lf 8043744272225569259548) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 178125984563204) (lf 1157507577001721868) (lf 178125984563204) (lf 178125984563204)) (node (lf 1712289) (lf 76973733199884) (lf 1712289) (lf 1712289)) (lf 3162411))) (node (node (node (lf 79791760533807327459983364) (lf 3211631) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 6862972516317008347180) (lf 1417261) (lf 1417261)) (node (lf 61029271330891) (lf 90170758414372) (lf 61029271330891) (lf 61029271330891)) (node (lf 140203773452495) (lf 8781388850795878055956) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 44531361898505) (lf 7600878292670588829712) (lf 44531361898505) (lf 44531361898505)) (node (lf 12685058197) (lf 9371783759039157452854) (lf 12685058197) (lf 12685058197)) (node (lf 48934106488855) (lf 5239505895649074839560) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523833403) (lf 1044919782925025306) (lf 8523833403) (lf 8523833403))) (node (node (lf 963870386017198226) (lf 8855148809891132719132) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16980091053) (lf 9372081009808703979598) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 8781695088973470040072) (lf 16980353237) (lf 16980353237)) (node (lf 3244301) (lf 9224281872839343685702) (lf 3244301) (lf 3244301))) (node (node (lf 52231030431767) (lf 9371720695450234617886) (lf 52231030431767) (lf 52231030431767)) (node (lf 126457663258823) (lf 141296640376844) (lf 126457663258823) (lf 126457663258823)) (node (lf 1621361844068098088) (lf 1125976880844816396) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3391797))) (node (node (node (lf 13624270987) (lf 3424633) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763625100) (lf 8043699245025388494892) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 131406606491847) (lf 127554154201138) (lf 131406606491847) (lf 131406606491847)) (node (lf 111225898279994892218925104) (lf 8781559987581718446100) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1237139) (lf 5829873772398985314328) (lf 1237139) (lf 1237139)) (node (lf 3825541145) (lf 9298077849736501100602) (lf 3825541145) (lf 3825541145)) (node (lf 8120901717) (lf 639585917232857096) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025499227553852) (lf 1062934182374506522) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 50029859676187) (lf 7895990175650529263644) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292319) (lf 88520619204628) (lf 12819292319) (lf 12819292319)) (node (lf 14967070935) (lf 5534689831825006821388) (lf 14967070935) (lf 14967070935)) (node (lf 3211543) (lf 9224434997425697816650) (lf 3211543) (lf 3211543))) (node (node (lf 270365) (lf 7527109338470707314718) (lf 270365) (lf 270365)) (node (lf 128107132035209) (lf 1044913187533422606) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 9224047654872394416142) (lf 16040960235) (lf 16040960235)) (lf 3227973))) (node (node (node (lf 95118293082253) (lf 3408255) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719405) (lf 7527109347266800336942) (lf 3288719405) (lf 3288719405)) (node (lf 7583965257) (lf 1157554859894734918) (lf 7583965257) (lf 7583965257)) (node (lf 16980582613) (lf 9224110709665224228886) (lf 16980582613) (lf 16980582613))) (node (node (lf 117110136283283) (lf 6715425574329711493144) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228341811) (lf 9150503904843137646664) (lf 4228341811) (lf 4228341811)) (node (lf 51133398212635) (lf 6051207670890045292552) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153061709118423230) (lf 909817292601770020) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 120407194820747) (lf 9150422815860589019164) (lf 120407194820747) (lf 120407194820747)) (node (lf 2105535) (lf 1044923633363648520) (lf 2105535) (lf 2105535)) (node (lf 729121) (lf 6051225687487578062860) (lf 729121) (lf 729121)) (lf 3440925)) (node (node (lf 12080971941) (lf 9371864810638310735902) (lf 12080971941) (lf 12080971941)) (node (lf 129207314800843) (lf 909815645347594260) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057873101) (lf 78073244827662) (lf 132507057873101) (lf 132507057873101)) (lf 3457359))))) (node (node (node (node (node (lf 1204363) (lf 3473749) (lf 1204363) (lf 1204363)) (node (lf 15503646895) (lf 7896161313535881281566) (lf 15503646895) (lf 15503646895)) (node (lf 1053962173263995018) (lf 1125988427461771284) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 139104396091565) (lf 8781541969884674048014) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 918828891648401546) (lf 6346364587667236257808) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7583703085) (lf 9371783754641110941742) (lf 7583703085) (lf 7583703085)) (node (lf 16174948559) (lf 1157562556476244038) (lf 16174948559) (lf 16174948559)) (node (lf 16913465524) (lf 1071939182068645910) (lf 16913465524) (lf 16913465524))) (node (node (lf 810733705035423890) (lf 7379535382582227583000) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8254873627) (lf 9371873840927309676616) (lf 8254873627) (lf 8254873627)) (node (lf 12765696388745191309338) (lf 9224047651573859532808) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1056893) (lf 9224443983734231646244) (lf 1056893) (lf 1056893))) (node (node (lf 8043618172539944263826) (lf 9150485866255372320796) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1515697) (lf 1157555955245629448) (lf 1515697) (lf 1515697)) (node (lf 1827025) (lf 9224065668171392303116) (lf 1827025) (lf 1827025)) (lf 3490079))) (node (node (node (lf 4764852231) (lf 3514795) (lf 4764852231) (lf 4764852231)) (node (lf 12416524425) (lf 7600959370658021179432) (lf 12416524425) (lf 12416524425)) (node (lf 130306960629901) (lf 141297579343898) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507192090831) (lf 6051207677487115059220) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 113810124955787) (lf 7379454313390888255504) (lf 113810124955787) (lf 113810124955787)) (node (lf 3959873587) (lf 9298239972726016966702) (lf 3959873587) (lf 3959873587)) (node (lf 14631485586) (lf 1071986464491683948) (lf 14631485586) (lf 14631485586)) (node (lf 13872528070709319761976) (lf 8781713111068560949270) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 100615582834835) (lf 6346391615862070296604) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107765) (lf 9150666036628746534988) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 1125974681821003784) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 1126027458379579442) (lf 3326211) (lf 3326211))) (node (node (lf 8117414157133615939732) (lf 9298140883638609985564) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 47833655336967) (lf 88520081686540) (lf 47833655336967) (lf 47833655336967)) (node (lf 15638257863) (lf 9224263826554996965388) (lf 15638257863) (lf 15638257863)) (lf 3326251))) (node (node (node (lf 110512261177481) (lf 3408241) (lf 110512261177481) (lf 110512261177481)) (node (lf 90673421238059478307602444) (lf 9371729710346070769708) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100948774286038799349235726) (lf 1157554857613033508) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8855513644349823500462) (lf 1044916484390141972) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82209907429036952849055752) (lf 7600959357463881646096) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 65424633258007) (lf 9371873831031705026614) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564384967) (lf 630578717978099720) (lf 14564384967) (lf 14564384967)) (node (lf 139105067163835) (lf 7453376403172240179226) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 84628054252200188107210760) (lf 7895963154052764991516) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341883) (lf 9372026971011221946454) (lf 8523341883) (lf 8523341883)) (node (lf 6376087639) (lf 9224434961141814099976) (lf 6376087639) (lf 6376087639)) (node (lf 3244303) (lf 8781713137456840015942) (lf 3244303) (lf 3244303))) (node (node (lf 86441664369572614550798350) (lf 8855220868584682405918) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 5973286983) (lf 1157507577135939598) (lf 5973286983) (lf 5973286983)) (node (lf 136904835915945) (lf 8559955861018387841038) (lf 136904835915945) (lf 136904835915945)) (lf 3359035))) (node (node (node (lf 42333143965709) (lf 3187075) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228243471) (lf 9371873825534146887724) (lf 4228243471) (lf 4228243471)) (node (lf 8781587041621250719886) (lf 141303216980018) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507057856721) (lf 1062930883839623188) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 29138736029701) (lf 7895909108658213191704) (lf 29138736029701) (lf 29138736029701)) (node (lf 12416639145) (lf 8855392020763685584954) (lf 12416639145) (lf 12416639145)) (node (lf 14564384981) (lf 8781289765007005958152) (lf 14564384981) (lf 14564384981)) (node (lf 16980599005) (lf 891802890870865956) (lf 16980599005) (lf 16980599005))) (node (node (lf 1270064576834273307) (lf 8043591149838238384156) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 516153) (lf 725157614459142152) (lf 516153) (lf 516153)) (node (lf 17114587351) (lf 8707529812508821061644) (lf 17114587351) (lf 17114587351)) (node (lf 3424537) (lf 1062977063327989864) (lf 3424537) (lf 3424537))) (node (node (lf 1319065) (lf 9150422816960100646942) (lf 1319065) (lf 1319065)) (node (lf 1663051) (lf 1157555955648282638) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 9224065669270903930894) (lf 16846250187) (lf 16846250187)) (lf 3227975)))) (node (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 15436529838) (lf 8855419026968287068190) (lf 15436529838) (lf 15436529838)) (node (lf 6241755211) (lf 141297310908438) (lf 6241755211) (lf 6241755211)) (node (lf 1135039063399415980) (lf 909805197973864462) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 25839664226311) (lf 5829873768000938803216) (lf 25839664226311) (lf 25839664226311)) (node (lf 11879702701) (lf 8855355985369596788782) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 1157554860163170378) (lf 14027432081) (lf 14027432081)) (node (lf 8523817079) (lf 8560181045397803286550) (lf 8523817079) (lf 8523817079))) (node (node (lf 954862087519273109) (lf 9371783742546483036184) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 104466222637210) (lf 9298239987019668127816) (lf 104466222637210) (lf 104466222637210)) (node (lf 14967070923) (lf 693629117324804104) (lf 14967070923) (lf 14967070923)) (node (lf 2105597) (lf 1062958370958917682) (lf 2105597) (lf 2105597))) (node (node (lf 1286173) (lf 9371864809538799108124) (lf 1286173) (lf 1286173)) (node (lf 2105521) (lf 1125988426656464904) (lf 2105521) (lf 2105521)) (node (lf 1810641) (lf 738667312621846540) (lf 1810641) (lf 1810641)) (lf 3227941))) (node (node (node (lf 40133315338247) (lf 3309929) (lf 40133315338247) (lf 40133315338247)) (node (lf 101716168319113) (lf 7896161319033439420456) (lf 101716168319113) (lf 101716168319113)) (node (lf 8707854109071898132620) (lf 1062938033081122842) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192058031) (lf 675621315885056020) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 927837190414786698) (lf 7600833256674315042832) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 33538661834789) (lf 7896026217641687826484) (lf 33538661834789) (lf 33538661834789)) (node (lf 1531274456747122708) (lf 1157562559026380908) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 2056315) (lf 9224443976037650251798) (lf 2056315) (lf 2056315))) (node (node (lf 118209782161559) (lf 6862900449926877265948) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107381) (lf 9372081008709192351820) (lf 12685107381) (lf 12685107381)) (node (lf 6241755165) (lf 891787500929466376) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 130849803452466) (lf 3482023) (lf 3482023))) (node (node (lf 17044242358287) (lf 6862945487022662680606) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468220762757849094) (lf 1157536164304470028) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1892551) (lf 909804098462236684) (lf 1892551) (lf 1892551)) (lf 3506477))) (node (node (node (lf 109962438246537) (lf 3506545) (lf 109962438246537) (lf 109962438246537)) (node (lf 130304812884133) (lf 8043618180232095678508) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967751) (lf 1125990077601628196) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974385) (lf 1125981278890770452) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252850316) (lf 8043699229632225706000) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 104465954168982) (lf 9371927874227233570870) (lf 104465954168982) (lf 104465954168982)) (node (lf 14430036119) (lf 8781280757807751200776) (lf 14430036119) (lf 14430036119)) (node (lf 1144052860663447738) (lf 891797396534116378) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 6789122479188201341064) (lf 7895981168451274506268) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8523341871) (lf 9372081016405773746266) (lf 8523341871) (lf 8523341871)) (node (lf 6376054863) (lf 5460875833932270125068) (lf 6376054863) (lf 6376054863)) (node (lf 3440913) (lf 1126008766682021958) (lf 3440913) (lf 3440913))) (node (node (lf 7010483411371519295630) (lf 8043591150937750011934) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 7047159881) (lf 88520215904270) (lf 7047159881) (lf 7047159881)) (node (lf 132506789159081) (lf 675618012786769934) (lf 132506789159081) (lf 132506789159081)) (lf 3440961))) (node (node (node (lf 9887797121270329483268) (lf 3416479) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879702671) (lf 9298140892434703007788) (lf 11879702671) (lf 11879702671)) (node (lf 5436465229) (lf 137449758998578) (lf 5436465229) (lf 5436465229)) (node (lf 9445818464107209818288) (lf 7305604289999667413014) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10182981046451145187332) (lf 7379409281792660979736) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12416622745) (lf 9371927876426256826426) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 6051198663690790535176) (lf 14564368585) (lf 14564368585)) (node (lf 69827243729007) (lf 1071946878650040356) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 120407060603027) (lf 9371765730346996776988) (lf 120407060603027) (lf 120407060603027)) (node (lf 466993) (lf 738678858701897736) (lf 466993) (lf 466993)) (node (lf 17114587295) (lf 5682272791614206427148) (lf 17114587295) (lf 17114587295)) (node (lf 3195163) (lf 1126027458379694184) (lf 3195163) (lf 3195163))) (node (node (lf 10773132750418941878276) (lf 7896107270340352737310) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 181425459019851) (lf 141296774594574) (lf 181425459019851) (lf 181425459019851)) (node (lf 68727060930605) (lf 738668412133474318) (lf 68727060930605) (lf 68727060930605)) (lf 3195211)))) (node (node (node (node (lf 106501) (lf 3293535) (lf 106501) (lf 106501)) (node (lf 10920940896786848227336) (lf 9298239963929923944478) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 7315496973) (lf 1044917585579933718) (lf 7315496973) (lf 7315496973)) (node (lf 1957999) (lf 1044913186795225102) (lf 1957999) (lf 1957999))) (node (node (lf 43433863553039) (lf 7822122127965194256400) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686313) (lf 8855364992568851546158) (lf 11879686313) (lf 11879686313)) (node (lf 14698602709) (lf 141300801126474) (lf 14698602709) (lf 14698602709)) (node (lf 69827109511223) (lf 8560199059796312801302) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47830836387863) (lf 9371864807339775852568) (lf 47830836387863) (lf 47830836387863)) (node (lf 137451571470490) (lf 9372081006510169096264) (lf 137451571470490) (lf 137451571470490)) (node (lf 14698504347) (lf 738665113598590984) (lf 14698504347) (lf 14698504347)) (node (lf 3195139) (lf 1044946171204288562) (lf 3195139) (lf 3195139))) (node (node (lf 33537051025421) (lf 9371873816738053865500) (lf 33537051025421) (lf 33537051025421)) (node (lf 5167980549) (lf 725160913262510092) (lf 5167980549) (lf 5167980549)) (node (lf 2105561) (lf 1044912086343630860) (lf 2105561) (lf 2105561)) (lf 3424553))) (node (node (node (lf 40134926016521) (lf 3244397) (lf 40134926016521) (lf 40134926016521)) (node (lf 19998818348) (lf 9298275998224501112872) (lf 19998818348) (lf 19998818348)) (node (lf 52232104534087) (lf 141297579900954) (lf 52232104534087) (lf 52232104534087)) (node (lf 140203773485263) (lf 738671706104954900) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9346855575561) (lf 7600842263873569800208) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622757) (lf 9372026952319524274228) (lf 12416622757) (lf 12416622757)) (node (lf 14832803989) (lf 1157562559160598638) (lf 14832803989) (lf 14832803989)) (node (lf 8389615707) (lf 9224110711864247484442) (lf 8389615707) (lf 8389615707))) (node (node (lf 118209782210711) (lf 7822131141761518780444) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058205) (lf 9298239990318203011150) (lf 12685058205) (lf 12685058205)) (node (lf 16980353243) (lf 909801899438981128) (lf 16980353243) (lf 16980353243)) (node (lf 3178761) (lf 8707773038774536716358) (lf 3178761) (lf 3178761))) (node (node (lf 52228882915343) (lf 8043555122140730982430) (lf 52228882915343) (lf 52228882915343)) (node (lf 127008023109831) (lf 1071945231396356108) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129453998121) (lf 8781713105571002810380) (lf 62129453998121) (lf 62129453998121)) (lf 3162419))) (node (node (node (lf 10403029131) (lf 3342711) (lf 10403029131) (lf 10403029131)) (node (lf 1062952877965025444) (lf 9298059827641410191404) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 113813078204559) (lf 111061479538738) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991999184944) (lf 9224263830953043476500) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10403094675) (lf 9298122862643030704144) (lf 10403094675) (lf 10403094675)) (node (lf 3825639465) (lf 8043681238323460374586) (lf 3825639465) (lf 3825639465)) (node (lf 5973401673) (lf 5534662808028219293704) (lf 5973401673) (lf 5973401673)) (node (lf 1144052309766652090) (lf 8781695098869074690074) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 7969822190145161560200) (lf 6862972507520915324956) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819325087) (lf 9372081032898448162936) (lf 12819325087) (lf 12819325087)) (node (lf 6375989279) (lf 8559928838321111941132) (lf 6375989279) (lf 6375989279)) (node (lf 3178773) (lf 9224416983027188301898) (lf 3178773) (lf 3178773))) (node (node (lf 8191210140627843072142) (lf 8043600158137004769310) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128107668906183) (lf 1157536164438687758) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992019110232232) (lf 8707538820807587446798) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3547567))) (node (node (node (lf 95118293049483) (lf 3539325) (lf 95118293049483) (lf 95118293049483)) (node (lf 16040452239) (lf 9372080991117006307372) (lf 16040452239) (lf 16040452239)) (node (lf 5436448841) (lf 1044943976006484038) (lf 5436448841) (lf 5436448841)) (node (lf 974899) (lf 8560027923010472411158) (lf 974899) (lf 974899))) (node (node (lf 117108257235091) (lf 7895963151853741735960) (lf 117108257235091) (lf 117108257235091)) (node (lf 1531963) (lf 9372080998813587701818) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 8781316786604770230280) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711704186097745982) (lf 891802894092255268) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 102815008776339) (lf 7896044218846057807900) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564857) (lf 891801246032773128) (lf 1564857) (lf 1564857)) (node (lf 761937) (lf 8707538819708075819020) (lf 761937) (lf 761937)) (node (lf 3326235) (lf 1126030756914577518) (lf 3326235) (lf 3326235))) (node (node (lf 99517413531813) (lf 8855355976573503766558) (lf 99517413531813) (lf 99517413531813)) (node (lf 129207314784459) (lf 81367216168980) (lf 129207314784459) (lf 129207314784459)) (node (lf 1639378441600868396) (lf 1044913185855258638) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3342667)))) (node (node (node (node (lf 1006706695) (lf 3408225) (lf 1006706695) (lf 1006706695)) (node (lf 11342749833) (lf 9371765736944066543656) (lf 11342749833) (lf 11342749833)) (node (lf 130306960629963) (lf 88520753332246) (lf 130306960629963) (lf 130306960629963)) (node (lf 69826438094895) (lf 9224434964440348983310) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9961593105864873598982) (lf 6862900443329807499280) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16174686377) (lf 7896161322331974303790) (lf 16174686377) (lf 16174686377)) (node (lf 14631485652) (lf 1157555961688080488) (lf 14631485652) (lf 14631485652)) (node (lf 2039929) (lf 9224281846451064619030) (lf 2039929) (lf 2039929))) (node (node (lf 10256777031044749778950) (lf 9371909843336049639448) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4094124061) (lf 9298086866831360507980) (lf 4094124061) (lf 4094124061)) (node (lf 6241869909) (lf 1044909887320375304) (lf 6241869909) (lf 6241869909)) (node (lf 3260675) (lf 1126010965704917042) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663781805736280076) (lf 9298122869240100470812) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 178126521434116) (lf 725164211797442572) (lf 178126521434116) (lf 178126521434116)) (node (lf 9445732885817342951584) (lf 1125976880844259340) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3195179))) (node (node (node (lf 79791760605864921497911300) (lf 3244399) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3020201997) (lf 7527055302971760164908) (lf 3020201997) (lf 3020201997)) (node (lf 61028197556239) (lf 891802896977936420) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773452463) (lf 738671710668357652) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 26939175837705) (lf 7896026197850478526480) (lf 26939175837705) (lf 26939175837705)) (node (lf 12148056213) (lf 7896107283534492270646) (lf 12148056213) (lf 12148056213)) (node (lf 52232641372183) (lf 5460866824533992112136) (lf 52232641372183) (lf 52232641372183)) (node (lf 69827243499579) (lf 1062934181702942746) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 963870386419851410) (lf 9150296715071022415900) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091037) (lf 9298122900026426048596) (lf 16980091037) (lf 16980091037)) (node (lf 14832803997) (lf 1044909888260341768) (lf 14832803997) (lf 14832803997)) (node (lf 3260685) (lf 8707908146763358076998) (lf 3260685) (lf 3260685))) (node (node (lf 52231030431759) (lf 6862972508620426952734) (lf 52231030431759) (lf 52231030431759)) (node (lf 126458200129735) (lf 1125988426924900364) (lf 126458200129735) (lf 126458200129735)) (node (lf 1621357445551554600) (lf 5534689832924518449166) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3424565))) (node (node (node (lf 13624369291) (lf 3449251) (lf 13624369291) (lf 13624369291)) (node (lf 8707709976289488437388) (lf 8855355984270085161004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609439662223) (lf 141302814277682) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192107241) (lf 909808496508747796) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269907) (lf 6346382606463792283672) (lf 1269907) (lf 1269907)) (node (lf 8120639529) (lf 9371864826031473524794) (lf 8120639529) (lf 8120639529)) (node (lf 5973385241) (lf 7305550239107557474312) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025499227422780) (lf 9224434971037418749978) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 50031738724379) (lf 8043564128240474112028) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325175) (lf 141303082745889) (lf 17114325175) (lf 17114325175)) (node (lf 14967070927) (lf 5682263784414951669772) (lf 14967070927) (lf 14967070927)) (node (lf 3227927) (lf 1071967769908330570) (lf 3227927) (lf 3227927))) (node (node (lf 270361) (lf 7600896314765679738910) (lf 270361) (lf 270361)) (node (lf 1044953874766045382) (lf 1157552657113350158) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16846266603) (lf 6051225688587089690638) (lf 16846266603) (lf 16846266603)) (lf 3293509))) (node (node (node (lf 112711552868493) (lf 3441023) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719377) (lf 7600896323561772761134) (lf 3288719377) (lf 3288719377)) (node (lf 5436416017) (lf 1071965573770756166) (lf 5436416017) (lf 5436416017)) (node (lf 16980582581) (lf 891795194289471510) (lf 16980582581) (lf 16980582581))) (node (node (lf 99516339658901) (lf 7896017195049270280216) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228341787) (lf 9298077857433082495048) (lf 4228341787) (lf 4228341787)) (node (lf 67626206978075) (lf 675614714251886600) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445881521099197104318) (lf 1044925281423130660) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 120409073868947) (lf 9297996768450533867548) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548473) (lf 1157552656710696968) (lf 1548473) (lf 1548473)) (node (lf 1056849) (lf 693631311784656908) (lf 1056849) (lf 1056849)) (lf 3490077)) (node (node (lf 12081004709) (lf 7896134291938117009438) (lf 12081004709) (lf 12081004709)) (node (lf 120410416439435) (lf 1157552657516003348) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507057873069) (lf 1125977980355887118) (lf 132507057873069) (lf 132507057873069)) (lf 3539279))))) (node (node (node (node (node (lf 1196170) (lf 3490133) (lf 1196170) (lf 1196170)) (node (lf 12215238824) (lf 8043735266125826129950) (lf 12215238824) (lf 12215238824)) (node (lf 1053962173398212746) (lf 1157509776696098838) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507057627309) (lf 891790799464349710) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918828892453707914) (lf 7526956208386795044880) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3288670225) (lf 7600959373956556062766) (lf 3288670225) (lf 3288670225)) (node (lf 14027448465) (lf 1044946175029739594) (lf 14027448465) (lf 14027448465)) (node (lf 138555109834932) (lf 82471291338774) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 954848893111279762) (lf 8043618169236979400728) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 94905178124558541550665754) (lf 7896161336625625464904) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853195) (lf 693629112761401352) (lf 14832853195) (lf 14832853195)) (node (lf 1056889) (lf 1125990074984349732) (lf 1056889) (lf 1056889))) (node (node (lf 8043618172539944263818) (lf 8043699236229295472668) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515681) (lf 74774709805064) (lf 1515681) (lf 1515681)) (node (lf 2105567) (lf 738667308058443788) (lf 2105567) (lf 2105567)) (lf 3522847))) (node (node (node (lf 4764917767) (lf 3539297) (lf 4764917767) (lf 4764917767)) (node (lf 15637881001) (lf 9298059825442386935848) (lf 15637881001) (lf 15637881001)) (node (lf 1062970472298815690) (lf 909815645750247450) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132507192090799) (lf 675621311321653268) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 113811198697611) (lf 6420241635954756255760) (lf 113811198697611) (lf 113811198697611)) (node (lf 1378133375436881971) (lf 9372026949020989390894) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1744981) (lf 1157555961956515948) (lf 1744981) (lf 1744981)) (node (lf 16712016089) (lf 1062931983351250966) (lf 16712016089) (lf 16712016089))) (node (node (lf 118207768879251) (lf 6420178592157042720796) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094009373) (lf 9372026965513663807564) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 7453376393276635529224) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 1071986461069115442) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939724) (lf 9371927859933582409756) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1468220762757857351) (lf 891801246301208588) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1908967) (lf 8560199054298754662412) (lf 1908967) (lf 1908967)) (lf 3375405))) (node (node (node (lf 110512261243017) (lf 3441009) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390243469) (lf 9371765739143089799212) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929432590) (lf 90167872618529) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9372026984762365821102) (lf 1062930883168059412) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 79724190736521) (lf 8043681215233716191248) (lf 79724190736521) (lf 79724190736521)) (node (lf 11437512784544570728470) (lf 7896161326730020814902) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 14564384919) (lf 7305541231908302716936) (lf 14564384919) (lf 14564384919)) (node (lf 140204578660539) (lf 8560181047596826542106) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 84628054252200188107194376) (lf 8043537106642709839900) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228309039) (lf 9372081014206750490710) (lf 4228309039) (lf 4228309039)) (node (lf 6376087631) (lf 1071931486024613896) (lf 6376087631) (lf 6376087631)) (node (lf 3293455) (lf 1062958371630317638) (lf 3293455) (lf 3293455))) (node (node (lf 86441664369572614550765582) (lf 6715425577628246376478) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 7047028807) (lf 725164211931660302) (lf 7047028807) (lf 7047028807)) (node (lf 128108608430249) (lf 8707529813608332689422) (lf 128108608430249) (lf 128108608430249)) (lf 3350935))) (node (node (node (lf 42334217707533) (lf 3219847) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449600047) (lf 7896161321232462676012) (lf 7449600047) (lf 7449600047)) (node (lf 8781650092566125297806) (lf 10805493810) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057856689) (lf 1071938083094380564) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 46732801155093) (lf 8043483061248158040088) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639129) (lf 8855419042361449857082) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 639585921796259848) (lf 14564384969) (lf 14564384969)) (node (lf 16980598973) (lf 909817289648783396) (lf 16980598973) (lf 16980598973))) (node (node (lf 1270064576834289691) (lf 6863008536317934354460) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 516145) (lf 725160912994074632) (lf 516145) (lf 516145)) (node (lf 14967038111) (lf 8781316788803793485836) (lf 14967038111) (lf 14967038111)) (node (lf 3473689) (lf 9224435013918372233320) (lf 3473689) (lf 3473689))) (node (node (lf 1319057) (lf 9297996769550045495326) (lf 1319057) (lf 1319057)) (node (lf 50033081294923) (lf 78073244688398) (lf 50033081294923) (lf 50033081294923)) (node (lf 1126030764565946570) (lf 738668407570071566) (lf 1126030764565946570) (lf 1126030764565946570)) (lf 3260743)))) (node (node (node (node (lf 73733) (lf 3359067) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 9150566932148176764958) (lf 1384489) (lf 1384489)) (node (lf 7315497035) (lf 891801246972297238) (lf 7315497035) (lf 7315497035)) (node (lf 1080994218401956012) (lf 9224281842053018107918) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 43431850270727) (lf 6420169578360718196752) (lf 43431850270727) (lf 43431850270727)) (node (lf 11879702697) (lf 9150503890549486485550) (lf 11879702697) (lf 11879702697)) (node (lf 16174948553) (lf 1071967772794011722) (lf 16174948553) (lf 16174948553)) (node (lf 8121147479) (lf 8707754997987748134934) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 7527172385566955733016) (lf 1237015) (lf 1237015)) (node (lf 137451705696443) (lf 9372026963314640552008) (lf 137451705696443) (lf 137451705696443)) (node (lf 16846151899) (lf 9224065665972369047560) (lf 16846151899) (lf 16846151899)) (node (lf 2105593) (lf 1071965570347876402) (lf 2105593) (lf 2105593))) (node (node (lf 15944730714125) (lf 7896134290838605381660) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105505) (lf 1157562552315494408) (lf 2105505) (lf 2105505)) (node (lf 2105565) (lf 9224110704167666089996) (lf 2105565) (lf 2105565)) (lf 3260709))) (node (node (node (lf 13745036271621) (lf 3342697) (lf 13745036271621) (lf 13745036271621)) (node (lf 128104447385737) (lf 9298122875837170237480) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062970472097464460) (lf 1157554856941944858) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203907735759) (lf 6051225691885624573972) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 927837191354318991) (lf 9371720687753653223440) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 29140480991253) (lf 9371765743541136310324) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777877) (lf 130852689199214) (lf 1777877) (lf 1777877)) (node (lf 8523849851) (lf 1125982378402955286) (lf 8523849851) (lf 8523849851))) (node (node (lf 100615985488019) (lf 7379409283991684235292) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685107373) (lf 7896161339924160348238) (lf 12685107373) (lf 12685107373)) (node (lf 8389369885) (lf 9224263824355973709832) (lf 8389369885) (lf 8389369885)) (node (lf 3514795) (lf 1126030756914511922) (lf 3514795) (lf 3514795))) (node (node (lf 34636696870935) (lf 8043537107742221467678) (lf 34636696870935) (lf 34636696870935)) (node (lf 118211393167559) (lf 1157552656979132428) (lf 118211393167559) (lf 118211393167559)) (node (lf 1908841) (lf 8707908114877520871436) (lf 1908841) (lf 1908841)) (lf 3359023))) (node (node (node (lf 109962438312073) (lf 3539313) (lf 109962438312073) (lf 109962438312073)) (node (lf 130303739076749) (lf 9297996777246626889772) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858267791) (lf 1157562554194542628) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856946281) (lf 7453376399873705295892) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7674638256168252850312) (lf 8855355968876922372112) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825655861) (lf 9372026953419035902006) (lf 3825655861) (lf 3825655861)) (node (lf 999917878962077846) (lf 630578722541502472) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1144052860663316666) (lf 9224263834251578359834) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 7969714099905612644488) (lf 8043555121041219354652) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8523341855) (lf 9298276037806919712880) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 6051171644292049518604) (lf 8523604055) (lf 8523604055)) (node (lf 3457297) (lf 8707908148962381332554) (lf 3457297) (lf 3457297))) (node (node (lf 8191075032088930599054) (lf 7379517371482252951582) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7047028745) (lf 891801246435426318) (lf 7047028745) (lf 7047028745)) (node (lf 136904835670185) (lf 7305586271203111387150) (lf 136904835670185) (lf 136904835670185)) (lf 3473729))) (node (node (node (lf 9887797121271134789636) (lf 3441021) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16040468655) (lf 9371927868729675431980) (lf 16040468655) (lf 16040468655)) (node (lf 5436465225) (lf 141304022384690) (lf 5436465225) (lf 5436465225)) (node (lf 9445818464106941382832) (lf 693636813906198550) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10182981059645284720644) (lf 7600770210677578252312) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16711622837) (lf 9298239979323086733370) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 666607514997129224) (lf 16711885013) (lf 16711885013)) (node (lf 69826975227999) (lf 90167872733220) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 102814874558603) (lf 7379535384781250838556) (lf 102814874558603) (lf 102814874558603)) (node (lf 1056825) (lf 74770146402312) (lf 1056825) (lf 1056825)) (node (lf 778333) (lf 6051207673089068548108) (lf 778333) (lf 778333)) (node (lf 3244315) (lf 1071986461606002796) (lf 3244315) (lf 3244315))) (node (node (lf 1315075283132653572) (lf 8043681222930297585694) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 120410416455883) (lf 1125988427059118094) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129722466349) (lf 9224110705267177717774) (lf 62129722466349) (lf 62129722466349)) (lf 3244363)))) (node (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (node (lf 89464347826477860678565896) (lf 9372026940224896368670) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 100344827939109294114947084) (lf 1157552657650221078) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826572574799) (lf 9224416950041839468558) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43433863667727) (lf 8043483056850111528976) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879686289) (lf 9150512897748741242926) (lf 11879686289) (lf 11879686289)) (node (lf 14430150803) (lf 1126010968322555978) (lf 14430150803) (lf 14430150803)) (node (lf 66528440148023) (lf 8707773012386257649686) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 47832447000599) (lf 7896134288639582126104) (lf 47832447000599) (lf 47832447000599)) (node (lf 137451705688218) (lf 8043708269816829296716) (lf 137451705688218) (lf 137451705688218)) (node (lf 16846119067) (lf 9224110701968642834440) (lf 16846119067) (lf 16846119067)) (node (lf 3219847) (lf 1062960569982206002) (lf 3219847) (lf 3219847))) (node (node (lf 51129237069837) (lf 7896161312436369653788) (lf 51129237069837) (lf 51129237069837)) (node (lf 178126521466952) (lf 1157506477490077708) (lf 178126521466952) (lf 178126521466952)) (node (lf 1777825) (lf 1062926485121548300) (lf 1777825) (lf 1777825)) (lf 3457321))) (node (node (node (lf 40134926082057) (lf 3309933) (lf 40134926082057) (lf 40134926082057)) (node (lf 19998916652) (lf 9372062974519473537064) (lf 19998916652) (lf 19998916652)) (node (lf 61028197556295) (lf 1125988427864424474) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203773485231) (lf 7453223277486374420500) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44531361898509) (lf 8855220860888101011472) (lf 44531361898509) (lf 44531361898509)) (node (lf 103915996881045) (lf 9372080995515052818484) (lf 103915996881045) (lf 103915996881045)) (node (lf 1745045) (lf 137449758998646) (lf 1745045) (lf 1745045)) (node (lf 8389615675) (lf 891797393312727066) (lf 8389615675) (lf 8389615675))) (node (node (lf 819742003801809042) (lf 7895918118056491204636) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16980091061) (lf 9372026966613175435342) (lf 16980091061) (lf 16980091061)) (node (lf 14832853149) (lf 9224281838754483224584) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 8781560015069509140550) (lf 3211529) (lf 3211529))) (node (node (lf 52231030431771) (lf 8855211861385427648542) (lf 52231030431771) (lf 52231030431771)) (node (lf 1035945575865450695) (lf 1157555955514064908) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 66527500509225) (lf 1062926485793112076) (lf 66527500509225) (lf 66527500509225)) (lf 3277107))) (node (node (node (lf 13624254603) (lf 3375481) (lf 13624254603) (lf 13624254603)) (node (lf 1062946280693858444) (lf 9371846803936382615596) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609439694991) (lf 141300800766002) (lf 122609439694991) (lf 122609439694991)) (node (lf 111225898279995991998988336) (lf 8560199058696801173524) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1220755) (lf 9372026932528314974224) (lf 1220755) (lf 1220755)) (node (lf 3825639449) (lf 8043699252721969889338) (lf 3825639449) (lf 3825639449)) (node (lf 8120901719) (lf 5682236760618164142088) (lf 8120901719) (lf 8120901719)) (node (lf 2072701) (lf 1044919783864991770) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 7527055294175667142684) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 88520082333708) (lf 17114325179) (lf 17114325179)) (node (lf 8523603999) (lf 8707502790911056789516) (lf 8523603999) (lf 8523603999)) (node (lf 3277077) (lf 8781713139655863271498) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 9371765731446508404766) (lf 1318945) (lf 1318945)) (node (lf 119310502125705) (lf 1044913185855119374) (lf 119310502125705) (lf 119310502125705)) (node (lf 1117020816129196200) (lf 8781325797102559870990) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3178821))) (node (node (node (lf 112710479093899) (lf 3359103) (lf 112710479093899) (lf 112710479093899)) (node (lf 1071961176731410574) (lf 7600878309163263246382) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965261) (lf 1157552660871446598) (lf 7583965261) (lf 7583965261)) (node (lf 1007667) (lf 8707601875600417259542) (lf 1007667) (lf 1007667))) (node (node (lf 99516339626131) (lf 7527046284777389129752) (lf 99516339626131) (lf 99516339626131)) (node (lf 33539064487963) (lf 7600977402648716738632) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711884953) (lf 666607519560531976) (lf 16711884953) (lf 16711884953)) (node (lf 140204578824383) (lf 9224263839749136498724) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 120407194820755) (lf 8043618171436002656284) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564849) (lf 1157533965012746248) (lf 1564849) (lf 1564849)) (node (lf 729169) (lf 8781325796003048243212) (lf 729169) (lf 729169)) (lf 3375389)) (node (node (lf 98967590600869) (lf 9150503881753393463326) (lf 98967590600869) (lf 98967590600869)) (node (lf 120410282221707) (lf 88520618557460) (lf 120410282221707) (lf 120410282221707)) (node (lf 1639371844329504812) (lf 1062927584633176078) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3391821)))) (node (node (node (node (lf 1543577607) (lf 3440993) (lf 1543577607) (lf 1543577607)) (node (lf 15637749925) (lf 8043618178033072422952) (lf 15637749925) (lf 15637749925)) (node (lf 121509793849485) (lf 141297311465494) (lf 121509793849485) (lf 121509793849485)) (node (lf 1648386740367253582) (lf 1071934784559497230) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 96216999387275) (lf 7379409277394614468624) (lf 96216999387275) (lf 96216999387275)) (node (lf 16174686353) (lf 8855419035764380090414) (lf 16174686353) (lf 16174686353)) (node (lf 119861130461330) (lf 141302814392424) (lf 119861130461330) (lf 119861130461330)) (node (lf 13872528070710259417176) (lf 8781695096670051434518) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 10256777044238889312262) (lf 9372026936926361485336) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8389107771) (lf 8855419052257054507084) (lf 8389107771) (lf 8389107771)) (node (lf 6241869901) (lf 1062924286098292744) (lf 6241869901) (lf 6241869901)) (node (lf 3285391) (lf 1062977062656868402) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736230924) (lf 9371909845535072895004) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 178126521466884) (lf 1157509776025010188) (lf 178126521466884) (lf 178126521466884)) (node (lf 1925351) (lf 7453376395475658784780) (lf 1925351) (lf 1925351)) (lf 3244331))) (node (node (node (lf 79791760605869319544422404) (lf 3285391) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7315234853) (lf 7600842279266732589100) (lf 7315234853) (lf 7315234853)) (node (lf 61029271330887) (lf 909817295487451172) (lf 61029271330887) (lf 61029271330887)) (node (lf 140203773255855) (lf 9224110708565712601108) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 44531361882121) (lf 9371765723749927010320) (lf 44531361882121) (lf 44531361882121)) (node (lf 846777897163456660) (lf 9371846809433940754486) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 65427317907479) (lf 5534653800828964536328) (lf 65427317907479) (lf 65427317907479)) (node (lf 8255135803) (lf 1071941381091901466) (lf 8255135803) (lf 8255135803))) (node (node (lf 1253401) (lf 9297870667660967264284) (lf 1253401) (lf 1253401)) (node (lf 4228341815) (lf 9371909876321398472788) (lf 4228341815) (lf 4228341815)) (node (lf 16980353229) (lf 9224416946743304585224) (lf 16980353229) (lf 16980353229)) (node (lf 3293453) (lf 8781695123058330501190) (lf 3293453) (lf 3293453))) (node (node (lf 86440483642843358226989070) (lf 7379481342685233922078) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 126458200178887) (lf 1157562552583929868) (lf 126458200178887) (lf 126458200178887)) (node (lf 136905372803303) (lf 5682263785514463297550) (lf 136905372803303) (lf 136905372803303)) (lf 3359031))) (node (node (node (lf 909811796654784651) (lf 3473785) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 1433647) (lf 9150503889449974857772) (lf 1433647) (lf 1433647)) (node (lf 131405532684431) (lf 129753177489458) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192107217) (lf 8781695095570539806740) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1220629) (lf 6715317487938654404632) (lf 1220629) (lf 1220629)) (node (lf 8120639513) (lf 8043708259921224646714) (lf 8120639513) (lf 8120639513)) (node (lf 8120901705) (lf 7453124191697502322696) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672121417788) (lf 1071941381629263898) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 50031738740763) (lf 8855220867485170778140) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819226783) (lf 137449759055994) (lf 12819226783) (lf 12819226783)) (node (lf 17114587355) (lf 6051198665889813790732) (lf 17114587355) (lf 17114587355)) (node (lf 3277079) (lf 9224444004624952574026) (lf 3277079) (lf 3277079))) (node (node (lf 270353) (lf 7822257243650597011486) (lf 270353) (lf 270353)) (node (lf 972891882211819656) (lf 1062938032275816462) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15906726091) (lf 693632411296284686) (lf 15906726091) (lf 15906726091)) (lf 3342661))) (node (node (node (lf 112711552966797) (lf 3473791) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703087) (lf 8043618181331607306286) (lf 7583703087) (lf 7583703087)) (node (lf 7583965201) (lf 1157555959406379078) (lf 7583965201) (lf 7583965201)) (node (lf 16711852213) (lf 909809593067388950) (lf 16711852213) (lf 16711852213))) (node (node (lf 117108525703317) (lf 7379517368183718068248) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959840795) (lf 9371864833728054919240) (lf 3959840795) (lf 3959840795)) (node (lf 67626072629275) (lf 7305586267904576503816) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153061708313116862) (lf 9224416962136467374116) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 120409073868939) (lf 9371783744745506291740) (lf 120409073868939) (lf 120409073868939)) (node (lf 1548465) (lf 1062938031873163272) (lf 1548465) (lf 1548465)) (node (lf 106390194915959185433296928) (lf 7305604284502109274124) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522845)) (node (node (lf 12282355881) (lf 8043708244528061857822) (lf 12282355881) (lf 12282355881)) (node (lf 1053962173398221003) (lf 1157554856539291668) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 139104127639725) (lf 7453376396575170412558) (lf 139104127639725) (lf 139104127639725)) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p31177 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cac5238ac10e9a10c403e88bf05162b3623f80c48f270a2c23f865a8aef0cac29786a50dc221641d9c86d10d50e5e1cb81e91f6d0e5e1cb80df0e161c445678793143a0a243878ad105ba2b342f487010b2a0e3c1c490870d4a15dc271865b1206211c0aa872b00521e5410b43978e161c3c5688793143a0b743868acd15a61c048408397210e0ecc35248458b320e3c1c6908487671c04386870b15a61c3c5688acd0f26287416e9081072e1c445678289108a17a42cc85950aee135c26f865b15962afc423872b0b421e541d9821700520f7a843c70b0e222b3c144870f15a20b7438688450c16183456685e90e0216641c7838d10b6217c395872d108e1e5c32d821708fe00a445f908580fa0342840c4db0a4e1a94256880110b10e5e3c987110e1a2114305860d04762b343858ac9072e12dc5fe507d80363f541cf43978e1e102438687110bb20f041cb905b85521a121cbc39700363f563ef8fcb03e51e4e388870d108a182c204860d04762b34387820f0d061a142d08fb3094e0aa40fa85a703db31045fe80170f2607b27dac7910fbb205c3ee47938f263f541cf4acd908a1c2c3878ad10e222b3c2cc85950b5e16c455f901307b929e642e886e8ed71cc43b548458e1e1c341c4838320fa3ed48408f8303d2177c2f4870b0e222b3c3868ad30e02163c030824f148e0a1419482450f521eac394872d108a21c437085750a5e148432b896d159a29e482d8f86a1033e0c83e85df0bd21c2c3878ad10e222b3c3868ad30e0216642c7838f070606a44b6852f06561b844358729108a1a0c8238613158207d423b8a1d051216cc32d507da10241f2841cc5d0602328a840c70f0e1a0af4342507d8e1e1c34840907d0d0942062ef87110e1a16642c7838d0706094c83fc4290c2541f6387870d0d0617742ef870d0e162b4c2c7858707060dec07d810312da412c189851b15762b3483dc15d0d7230e2622c52f033d19265d9823d1889191e324859f0c8d29e63858711159e16642c3838d06f6185413b846714f2186c56250798e221c342ed860aa0ef16a41df5075800600fc39a8712a0e7104411e80b511551cd64328734a0e319dc630506f899a0efa836c0dd20d701640035069996a19dc63250678a6e05c40d3417986aa05e40e94951a0ce0c7c18d8950a0cf2524194897ca0cb1c1c26b85450afd418e81987cca0c312241ef50398b0e1c2c81c505f86f6161c0e9505d8afe1bcc43b881aa0b70cd40f180f702da069282cc1a50352415e02a905581ba001a828c16b20a1414e0f1833106a20e42828c16f000d413e1468258a09b0354825c055000d061e0fa82be830b061c0028184a09318e42d046718e22123c33850478a7210a2822c5c70b41410e3888670a0831f2c1b8503f8c9e18824f5c24b03f926fe4f58095012626fa4f5c9eb01222a1a81ec4eb09e21282816d02d06e140ee0fa8230a073118c23485e30c8540de02a8080a06b1cc441350338e56216a818c57f0ef221b440e502f8bc61682400c86d1001208e39788230afd40b63e4887790f221da3b6c76d0eb7219c3ad502b89e61aaa814c351204f0d4c80350258cee361a3b7c8530edd408e2ee8610a0431774307501f97462e841c8501d852a0ccc0fa8252989b31346278390a03707940a98595072140660cf82b30ef6405e42e87bca02b12dc08350138b5a16820a6c1e5029940462ee85a0a01f01e400347e785e207ea3afc5ab1e311c7e3af871f0fce0eaa806c3510619402e10d81faa01317847fd50078b5a0832802c3e91f533ea411b50038bc240062d585a082a707940a941cd83c20d540e64fff813a3ff67fc87e49ff716a42d04ff990a61d127fbc4b709451c5e3f187170fda0fa23e2c8790f893fd62f085a09fe721b43bc4ff18e1219647f7c3711092212c3e74fed8e0a1c242fa4feb90da2112405c87910151fe643c87f89fd31e6c418c86510613f9e7d483ea9fcb0af40fe4fe3907e1d7a7f0c7110e1a1c2c59d861916693f7e2c3838f06f605dc06d81d095231c44386870b15562a9c2f58a909fbb3ec41f647198e32000a7edc0111fb33f0c0018fd79f5e1dba3d2c1ab02cd1c9e39387a49fab1c9c3ef47238f461c8600187230e413f4e1f68fd19f5208e27e7cf9f07511d0e43387428fdf214c3f74fcd803607ca3cfc01b0e371e7c0f7871b0f193f2e39387929f930c343664fc783e61e243cd4fc5831e00440374f8d80063e340f94fc3831e05927e0c0d3000d3efe33a8c1e9f7b32c421b8c829f770f1c1d440f1831e00440784fb98e221c3c2cc85950b4a0f7c2ec478990ca1e227dbc70f0e1a0e241c186851f660afa7dac2bf0d091ce643287389f671c3c38684b70d051ede41f87b69f63000c3f78faf90a61c627d6c0c700a602b2552c01b03dd290e388870d154a290a7d5cf9b07353ea63d18fa7902e1fca7d2c4371f470fb47d0c3ad1f3f3e043f64f9d87d60e7c7cdc7eb0faf21943eb4f9989321a0a7cbc4950d052a96388870d0bde17c45524f95992a19d462b4a43948617ac5204f9386f60e0c1864f9183e23e3e0018f8d8f1221943894f8b802e090c2098f89831e01ba7c3c053000d3e16207839e9f071c3c38686849f03219c3f14f7f90a61e7a7bec2410826296a7bdc4cd09492d262f785f116913de621b83ac9eef16642ca83af07b9) (ReplayFast.packedGroup 6 0x14c150898d010e14bc19581f515660b6415880df01c2291a158c1db20310a862cc838d071e033c045890300c207a43fb870b0e1a2cb43888b270e0216542c78389070601ec53082850bda0ca45ae8b81048a1e9c3d581fd0e661cb415e878110e205545ff81a50dc224540a081570ade30640e081c913f506e6481858f071e0e0c05981b903ea02240428055057a06920dcc70b03be240c03081e90e1e2cac3868b2d0b2a0e3c1c48ab3064a0b640b4891502aa037c15987bd0e561dec0dc8c45131906e6387870d01fe1a1a0b4c70f0e162cac16c870d165a0c9448181e90b1e0e3c1c4838306f606e406f80e1131a069402a81690e521eec1589051000e2b7406c82a115770b3407d41698e1e1c2c59582d90e1a2cb41928711164e0a2c0ef87010f960dc4828800715ba05a41a189fa83731c3c3858b2b09c60b643868b2d064a1c44593847f0516077c481806103d21c042c3838f06f60acc3dd87290e961d8c3e580c102860dc4045810f037207544fd49038fee0e341c182590e161c3c5958711164e240c2d88aff0b6628ac55788d10fee1c34596858f071e0e0c53085ed1766018c4c68fe503512abe2cc838f071a01140684903943a240a523c15512292876388870f0b4e087c2e949d78e1e1c3482d496d8ce61b72481c3830fee0e343858711164e1c345968c9b0bda096453048bf89ae1a923fbc70f0e162cac3888b270e1a0e0c1bd86130fee3e0c305859f0bba40742e98a2b061e16cc8418adc90db0e6c424cfb503dd1fde7c180610e1a1c44309824f0bd21c2c38783890706182c2ee85df0d061fdc4c68103057d21163bc886d0ec51fde385870d165a1c042c7858707060dec0ed852f06561b84439872f0efa06740ab83130a362b740ae8b228f331cb442445c7871a0e0c00385c703ea013403882588b8f0e341c182548877063411d85ed00c602245d9441796ee0f1c5be41ed8e621e6207dc1ed0e1e1c4407d83978b4e17420f6cacd094e1c2c3888acf0e1e2b4407d8abf0b62137c1cb870d15a616642c78c9b0bda17ac5238ac10862018403e807f117e25b420b82dd05be0b6450e8903155e07d408081ec81f71c3c38680fb0d0506ee30d8ca681f71c2c21d8ac1037600a42cc838f071a03ec0688abb117d03ee3fb81bb005216542cc83df0b8e03ea3fbc1bb005216542cc83df0e161c44567870d15a610ec56085eb072e0e3c1c48bff02aa240c0a08c1901b6133409d45c78e161c44567870d15a610ec56085eb037600a41cb8599071e0e34002805500a6417c61780cf17c2275c45f81ad0126306456283af027903ee0dd80290b2a16641f185af0e161c44567870d15a610ec56085eb01f510ee0dd80290e221c3c2cc859508760f8c7dc85d2897f015c003443b837600a42cc8595087616bc1f1447781b2001a21dc3970b32163c5668431072e10ec64d85c7037600a438585990b2a163c1c7838920c2109c02b80fb17fe055448181410b4230641f8906e81f71c2c3878ad10e1a2b4c3808477000e03ec07c8aaf12da0b642bb443b837600a41cb870b0e222b3c3868ad30b3216542c785ed201e291c42288bf084e10c41f1805700c201fc2d7896d08762b2420b8477837600a4385870f15a216541c7838909c6240c0aa80f5000d105e386870b15a60cac2978711159e11fc14581df0e1e2b44380838f082d10ee386870b15a60cac2978711159e11fc14581df0e1e2b44380838f09b6105e352885910b61ca439587790e9a207c0ce80c10afe055c0da808b20be275a0ddc5990b2a11dc2d783e30e161c44567870f15a211dc2d98a1d0b5e0e5c3868ad30e0242148438047008a240c45f81dd09c611fc0dd8ac10a5617ac55d8061018a1d2c3a6874f0ea21ca4395872d0e5e1fdc3b28821109a105c0a2857f0cae10ec5628f77159612fc6544abb8e161c44567870d15a617ac1cb838d07062ecc0338259148d06ee3858711159e1c3c56884770b66287402288bf008e240c8439085072e16642c781bb0861195602e800683771c2c3888acf08fe1c3c56884e303ba0e5c3868ad30e02163c1c7838300c203143a5874d0e9e1ca4395872d0ef221ac3b287cf1042051c0a280df037625b403f8077034a291c003816b0bda0ca46308abb06021b6a0ddc10f0e1a1c2c56987010b0e0e3c1bd852f065615fc0ce83710376055c0e889d688ef0e5c385870f15a21c44567870d15a616642c784770bda17ac5238ac1201e2b34213843100ae018403e807f117e25b40ef828b0a5e0cac32a874b0e521de40ce819f2102135c5658497000d403e3858711159e1c3456985eb158217b452383970e1e2b442ca838f071a0e241c182dd05be0b648438a1d12062abc0fa815502a60974069900e959b1c3c38686828cab018403e88bf03be2b3223bc70b0e1e2b441cb8b81210e326c1ec8711159e421423b88470e561e5432a84e31206011c10a8a1ca11b0eac845c39d21131f5c3f0508785ba0b7c50e8047120519561cb8b8119360f643858711159e421423b88470e56216c3878ad10e021a9223bc3970e161c4456787010b32163c2c3865b0caa11dc238847f0c2a2b0456288bf0862031c234508585120a2c50e8045117d42060ab83970e161c3c5688711159e1c3456987010b32163c1c7838301be06944b686a50aee063c42d85ed0bd6)) (q (ReplayFast.packedGroup 6 0x1c2c3888b530a5e076c03d870f16a21c042cc838f071a1a5c07d8129142e15442bf81c1011602dc06688d681e71c2c387871116a2049c0928b450d2e03ea03dc70d0e161c445a9870f16a20184079891f03ba138c16f807b156a04cc42b81330e161c440988a1701e6247c0ee858f071e0e0c7d981a502ae01548288639000e2bc4434816d06861ccc5a587810a96070a31cc70d0e161c445a9807b156a0c94380805520a2001c578816d1696148435c86dc82671c2c3888131142e03cc48f838906f6043c55d407b8e221c3c099807b0b4e174a140c84b0f2d01ee09987650e161c44519870f16a203cc48f82df09c601843868b530b3216541c6838907060dec1f183dd005201242d680c70416082414082bf03f201c403d8277000e26a4297832b11a2038c5a085a1092e18e41df48d183ba2aca140c38906f60a04166476581e6013c468428181be1c2c3888131142e1c3c5a880f3123e0b7c27181dd0e1a2d4c380838306f6043c0698143000e1d9402a872b061a1f34578831f06860dc4143828111ae01c453841339f6604ca55dc113157504ce1c48383057e07a450e821d03ea04ca481c2cd061a1ea606c904a82671c34385871116a629c41948131142e1c3c5a880f3123e0b7c27181dd00c21c042cc859507120dec1f18b0f082e16b41dd83bd120607fc553834b04f60dc43e587290f5209143fb8169059a2c9c099800692071c34385871116a60ca40988a170e1e2d44079891f05be138c0ee870101f6083408983491206235c141803317030dc40a287cd16bb21743b249038b320e3c1c680a1019d04c63df838906f604c4166812f000d04c607d87bf0262001a42bc9a90a5e0384565884502850b1e3e6837082631c2c387871116a2161c1c7837b058e1a5c5a2813101ba07423dfc38f00a6240a163c0dd0b0e0e3c1bd81d1021e1c2c387871116a203cc48f82df09c61c345a987010b1e0e3c1c1837b01a606944d486a10a5e0cac42b88590e661ca43df886b058e1b7419f8b5c96ef036c00348078b5e1a923e0c6a520c60dc23bbc7110e16166481c8646837b07740a380c501fb1d9442e874c81eb1cbc40340f381e603d408787110e161c3c5a887010246049c0928a17168a03ec26b869705a60d243508863058e1cc43e040f581e6043c03087110e160e3c1c1837b000e014c02a805701ea417c4d48a17037a03ec0968b450aa203f4386870b0e222d4c195852f03b61c041c1837b033a1ddc3be87330e5e1e0443981c30dba0d0c5aec6ad0d0f0c4c57841bd8e1a1c2c3888b53065614bc0ed87010b1e161c1a481bd033a1ddc3be87330e5e1e0443981c30dba152c356851b169506f6385871107060dec07ec159061a2bc2079c38d07120e0c1bd80f3203503d62c7838f070601547d981a481e703f4003838f071216540a8870d0e1e03d4079868681fb0e3c1c4859502a2037c38587110b0e0dec02981d5142e06f407e89a8837b076402a80610e1a1c2c3888b530e1e2d4438083830a5e0cac56587790e521f2c5ae8a71037a28cc16e828106e20d241a180fb201a2bc20dec70b0e1e1c445a8804700822c3c46b828303792d76386870b0e222d4c29781d900c22b2c3be872f10e61de4394874b065600a4380838d070601c403c88d702d211e406282871466087412a8b2b8bd21b820dec7110e161c345a9852f08fa1c0426f81db103a15fc2a88b450f961d2c1958595071203140608029006606f448f837102a60b4c09680fa964f1c34385871116a61c042cc858f0b0e0e3c591806100f201dc029805500e6015c53889a920be235c21383290a5e285c23e8b271696146c2ee860c964f076c0ad854b20620672591c7110e1616642c7838f071a0e0c21483f700b601741f98b4b019a069c82f8b3711ae26a450b809302b62f2257fc8250ed12b7602d800695a31c4438585ab04ea190a567cc77191210dc64e4acb8656067a530c0d7094128a6388870b145216c45304a298e221c2c5148b0e95930e341c4903a958b15fc060872d10412b062bf876510ba207a396c72d0e9d20463988810957f21e43c04a7994f2200a559c147108a067a4c6c21d03f5240e02a905e882f105c1e789028fef1c44386870b0fee26345a94a618b6e28ca514c5b3145103f6387870d01fe03f43434a478e1a1c2c3878b550e222d4c2cc859507c62c542d8803316f928ae387870d0e162d5434b8b4693f715fc3529033103d26362f78a74922b1c44386838d0706094c30947f78e221c2c3fb4903879231da468c7110e1e17643858b51123e28cc58785b7006e2df23fbc5eb0be229c207cc70f0e1a03e407b86868f771c4438785990b2a0f7c1cb416982d23eda3d3cfb503e11d4e388870f0b4e08a42e942b18e621d4a150c38d02d21c2c3fb870d165a1c44593838304ba29842f68648837306b45ee4169943a1c3c3858b2b0e222c9c0b48a2b0b66317433a8c9e82d3240c03081e90e161c3c595870d165a1c44593870102d22bfc23d85b103722984142c1f51f0506e614285ed0652091432d8feb0f5105a6481806103d21c2c3868b2d0e222c9c0dc8029008a23440ef828b08fe03143a587290f5205a455981f514c217b4194824482d31c2c0dc8047122a01140b488d08373240c03081e90e1e1c2c595870d165a16642ca838f071a0e240dc88d1019e) (ReplayFast.packedGroup 6 0x1c44386859920fe016c2cc858f085a05a43fb8c8d062310445d942a18b1e0e0c1c780bb034e1c443868599071a0dec066831100be03cc1fb83f307f20a8413b85510c1a15122a8c58f07060e3c0d3807b0e1a1c2c2a889ab0bda254a2a8c38f20be16641c680cd00f61c3438585510bda23645558b3b00c602545c9455180f61c2c5328a45137629bc30d815b186115161c6837b04ee16641c780cd0e162ecc5f08ca704d222e44b08063148903ce388870d02d2184c3fb80f28a073fbc32d44db80f61c3c3858af30b66288226bc15d02b2284a23bc7110e1e16942e982858b32163c2148285071a0e0c48a825c862302ec388870d0b3216541c6838306f6017c12c82530bbe182c1f982a104ee28742d683bb041208741f141298e1604a44b042d3860a08da150c7110e1605e62d4864082671ae465a41298e1a1c2c5558aa120f62a1207dc15d187102ee388870d0b32163c1c7838d07060dec0948059019a3ecc0d480bb02d203cc7c18613203a182c83c859f04ee0822079c70b071a0e0c5d9825901ab035444c8069115d0356032806712a502ee02e859901e502de2ee86d080f71c2c388838f00f6163c1c180b713523ecc0d440b780f61c2c3888599071e0e341c4838306f602dc08780bb01a2406c46b891f01aa05a40328b6302823ecc5cb40d58b3201ec06a80f38b1e10a205dc0d500f616642c780bb08520a8205dc1db0e1a1c2c3888b530a5e0cac0148133168202ec0bc819d00f60e341c1806914e2096403d870b0e22076c3868b530a5e0cac0148133168202ec0bc819d00d229c420480f3123e1c3c5a884e305be03ec0708ab5016e043c1c4837b122a182c0fa859f03830b3410541798efa1cbc43987790e5221643858711005204cc5a080f3123e1c345a9852f06561c3c5a884e305be1c044b686a0824b30a42098b9e81f7076c07d40f38176035405b810f0e1a1c2c3888b53065614bc0ed807b0e1e2d4438085990b2a163c1c7838d07120e0c0a8810101be2ad40cd877b0efa1cac39787bd10e603cc37081e90bd2097409240bb816e043c388870b0b2a161c1c7838906f6055c0e88a1702b62d2c0bc80ba8267035405b810f0e1a1c2c3888b53065614bc3878b510e0216542c78587071e0e241bd84db0266055c0e88a1702b62d2c28d86ad0dba21bc3958803095a037c07181c082671c2c387871116a21c345a980b7021e0cac2978595071e0e2405d84db03b60b7c07180fb828e21140cd40d582661c4438582d31696017405b8007021e1c443858595071e0e2406a8fdf02a2285c48f8113068e03ea169c0b7021e1c2c38885950b0e0e3c1bd82d30a8e152c2a28b37142e2d140ea8455099d0b4e386870b0e222d4c1698af10d720c42169c2d306cb0e0c1bd830e868f0e241bd82cc862304cc0ab83e50e1a1c2c3888b53065614bc3808503101e1ccc43486dc85a713e4386870b05a507060a8891e826702dc08787110e1a1c2c2c3838f06f6074450b81331696056c0e08c3905a7179436541c18e1a1c2c3888b5307060dec35686b90d0d04ce05b810f0e161c442ca838f071204cc05dc0bb123d04ce38587110e1e2d4427181330e1a2d4c195852f03b605e45a080e303361dec3958803095905e6385871106f6161c05b810f071e074450b8115092a2d12099c70b0e220dec2c380b7021e0e3c0e88a1702b22bc41c18513062104c61c1838d04a61c4438681690c261fdc324412b80d22eca05bc0b70e5221ac386870b0e222d4c195852f0e022cac03d85990b1e10c405b872902d221ac386870b0e222d4c195852f00f61c041c683830dc209643fb41298bd216642c7838d0706017412c8125885a1fdc0b4412380b211da079c2d9056502de385871103b601ec3878b510e0216642ca838f071a1d8c42c80b7123e138c16f81450052034446b8033161e201c1f140b7816e0e3c1c4859501773ecc0a840b790b201ec385870f0e222d443808599071e0e340958b4509ae02dc46b80d10262052402080431466176416e8baf17fa1a8c0c78124816f1c2c387871116a204ac5a284d713ae2ad442c881d0f061c345a9852f03b601ec380813301e60d9416e82d3146603ec09181290292285c2a8857f038e02ec05b8b6281e71c2c38889d7156a04ac5a287cb03b61c34385871116a60cac38088590e1e2d4426b813306e22074385870f0e222d4426b870102f2001c07986a082f31c2c387871116a2135c3868b530a5e076c03d870102f2285c2a8857f08f22c8c15041798e221c2c2c3838f025203ec19f834715e22a9c051817882470e3c1c4859502aa00a4385870f0e222d4426b881d0e961c345a9852f03b61c040238b0f08fa15fc83280c30aa22d2c0458a170246417c0bd800682671c44385838907060db41438283146629c40fa82bf0e161c3c3888b510e0205240e086a482571c2c38889d7156a21643e5870d16a60cac0ed807b0e1e2d443808599071e0e34095812d142e03ec169834906e204cc0a4810101a22d0446b84db050e0a0c3528a3314e207062d78ac882671c2c38889d7156a1e0c0ed807b0e1e2d442cc8595071e0e341c481550266070446b8041019a04c42ec808b17fa2ebc0c781be838301ec388870b050e0a0c519901d14e104ce388870b0086011c46b8287146504c602080431451049640e87830e1a))) (q (q (ReplayFast.packedGroup 6 0x2b9c4bb8aeb08762302092c125185d1dee1f2858f0b0e146c386884907ce1dea424ca4d0d6629b23c1cbbf082632b23aac59f0e1a201c385838306f61d5402a8fc9100e0f943a7837b0eaa01545e4858f0b0e0e0c3c1475587ca1d52403c59f0e1a1c2c1c1837b109201547e4884900a601545e4880707ca163c2c3838306f61e0e189851b17e21e0c18284ff15bd21367f3823690930f942cc858f0e221c342cf8847871a1f2e1c187ca81f703ec422c61d0c3601ea07dc7110252185c540895f0d7a03ea420cc3109fe32d2408cc31060a32d2403c3e50b3e1c4438685990b1e0e341c1874f00a61f2e12c84290c151efe45988cb012e22823aac5990b1e167c388870d0c1a10b42c38b9317aa2f842d585ad0826119c5f28bd1086e1d523dec2850f2f1bb464a4787812602544e1478397ca10dc2d68bd08f032efc2cf87110e1a16642c7860d085a32b420987548efb1c443858a03140218644e0477b89fe2e7c38685990b1e10a420881690ef31ac458e47698b3e1c3438586cd02fe1b2a3b2cb21163e17b452d475582d21c443868b190ea3185c52c85ed163901ce3df87110e1a2a545008b350122234c0398071163217c4531474f8b3e16642c3872f0b52118a3a2ca87160a18645814733937e2312398c1ad004602740018faf0e891cbe388870b0b561902395c1db01c60b6c0a34729852e0332380c62107d23e9c42046d18abe1bfa351c4890a66167232cc7090cb11a5e24880cc8353078c0d44639852e09622e3c32b0dbd14062b683630dfd13ae2ed864a89bf070c28088110f0d11ee0ef80650a5a067a1cbc1db064e018c0cf42dd80063f5c0b0428981ae3fda10bc4eb02a107162cc858f071a0e0c12c842d01e506e6424839c83330b7410b41878b46174a05dc0570105029e4268047904a1d42021c28b08fe0302020c0410ea63ecc1c785990b2a0e240aa8043008e0f7c05380db099a001c3df8138808f010c386870b0e1e2d541c783891f6616540aa892105be01042d7870109c61a9442d885d103e077403d858f070602ec0538047075e2cec2388683092a125c5a680070a8e01542bf81a50a4626aa023c70b0e1a0e3c1c48fb30b2a055402389208177010c2ca859907bd011e386870b0175010e38780410e220e5a020c3831f66163c1c790590e161c347d9870f16aa01ec1c785990b2a0e341c4804102aa0f8c4908b15148e16c420b88d917fa2df405380cf0282014c5bb8c1680831c2c38689d7156e26ac0ed8fb30e1e2d5403d85990b2a00a402082df09c6010c2d885b3162a28e41ee8045014e2364030828b08fe03143a4874f10f2212c3d78767028a011c00387bf143204540898b4715a63ddc0ff8b3b1556024c1a5861b04d5011e1c48383000a061c04040438e1a1c2c3878b550082138c16f80291356076c7d98701071e161c1bd8bfd0d4a038c4308b43104a1da40a2810f0086011c00380dd093207446158b4d02b62862023c70d0e161efc02a8053143206e461540438e1a1c2c3878b550082138c16f80291356076c38086a510c220943b48145021e216c42e881f1f662ff42cc85950b0e029c5d783dd18ee066458a83c30afe12f42678b46808300a4386870b1356076c7d9870f16aa01ec380838f0b3216541c4892102a201041ee8043008e029c46c8a3900c20a2c23f85b305ba03143a884cd104a2d1c43088be80830e3c1c48fb30b2a1c2c386892102a200a44eb8ab713561c3c5aa807b0e0216642c78b1508f616c426f8bfd0032036c34184a7008228e414482dd0d4a216c42f885d1096211c3cb865b042e17a42e38a750fee090c5968baf097e109a020cbfd0e161c344908ab70082001c46c86391856071402b87bf00a603bc6448a1917ba1d540ad809310ca1fac1f646398e1a1c2c02a8baf203a018c53a40bb868e02ec569455181ae001a2a2c23f1881136e2978acb09ae1b82150c4cd027102ee386870b14560a845a340a78176029c82a44d790e611de412877c87f316941f142a1822e307a05dcf9301750a1614289a712fe057c4a0428589ae27a40ad8aec838b2ebc615818f17f902ee05d80a70e1e1c343418499000d02ee05d870d0e161b3a05dc70b016e163c1c1838f034e02ec2ca858707120dec0e28fb3026605440e88c07121a2aec4f441c58e162bb42c3838f06f6056c4f481d10267036c7bd40b78a8a0c1405b40bb8e1a1c2c4d589a712fe1ae42a280b785fe31ba053c70b0b1e0e3c1c6838306f602ec0d382a100b63ecc1fc8259061a18e405b80a708ee04cc09480a3038a269c4bf894102be15120e2c383071a09641bd830d0c7202dc385855115da27a40ad8c2b050a136a099c38306f60c342c7838f034e01ec388870b04be191c099869715c2186c5db81c518611a5e2c78383071e069c1bd830d02661c44385825f0c8e01ec2a2815d1662186c5db81c5831e3002099c7110e16097c323807b0e1a26ac4ca89a712fe186c09940a787060dec186805b0c7202dc045870d0e1602940538129038a26ac4a089a712fe1ae4343c15f187102de386870b016d18e6386870b0b1e161c28d85dd0d9907161c1837b061a17a4386870b038a02dc2a841c583b61c34385870115ea2bb44f4852f06561b842a5834b02b621d40e285d98e621e1a2a8c70b09ae151661c830118490fe6150805b0b1e) (ReplayFast.packedGroup 6 0x32c2403c58f0b0e037428d47f38fc61f920bec17d0fc91f8e429883c8f9713fc1f64797802607ba0bec853107a188a039c1c50e16167c38686cb0d9a01cc1c1837b061a05f4003412b8e221c3c386812a8c371c3c385807b1452186c2da8b128f03009c260877d875a1da600187e310ce1c523a7c67518c91cbe0948ca28c371c3c3858a29146d16de3768622887713041628ac2871f219c41d41c5825205fe65c867518dd04ae5a78a310b6e2c32094c6730cee31aa07dc6bb0d6e010206ac6af15d501ce386859f0e1603ec365851301f61c2c2cf870d0d9a0bd41c680d501160dec2d5827700e61c44387812b192209a42d385ad04723224639879d004a11044338a95152e1f8c2d883a881f70e3406a808b06f616ac13b80730b3e1c4438685990b1e03ec02a805d175a04ac6488269025218342168c8d15220904343412981f601741c6859900aa167c388870d0b1e1f2a07dc0d5011616ac2cf87110e1a16642c3817f0c1a071407d85ad08d103ee2c78383071e015c0d3808b071a1664066837b0626417c13b87110e1a10ec1fb861b04d203ec0948687116a256453e884700c62efa30dc58f07060e3c0d38c31102204c44a489b102b6293221dc58f07060e3c0d3808b071a1664066837b0626417c13b87110e1a03cc30d82690d0e1cbc54a8a99116a10ec4ac472f8c2e22dc04989c48d0f290430b8a3e8c37163c1c1838f034e20445db81311492252403288a8838b167c388870d02fe18341c1837b06260e3406a808b0b5609dc0398c290256324464c805f191a09a430d8305148601dc53d417f81aa022c2cf87110e1a0e341c181c50256015c1f9817e838b1d3c1c1837b06260e3c06a808b20be0e342d582770e1a163c3b48057034e0714094872f01f61df454c8a930d0e29f2397c70d196a204439740fb82521c4407d8617153d07162d581c501a91da61c1837b06260e3406a808b0b5609dc0398c9100be01d430d474f8b3e1c44386858f0b0e0e341c1851b07ee015c0bfc60b04b101ce06a808b0b3e1c44386870b071a0dec1f287970e9e09dc03980550ed205fc3f9860d100e210409882690f022a6c54c86b115252106385884114c90716134906882ff0354045838d071e16640398055019a1da41bd83e50e9e09dc3cb859f0e221c341c1906702fe1fcc30681c5100e21040988781108e09a453e484784661acc54c48418b320f942c7842d0e2229645318a3f0c321dea403c3e501aa022c3a788068fe7163c1f2807300aa167c388870d0b32211a039c38d01aa022c1bd83e50e9e09dc3cb859f0e221c3c386870b00be1de436686cb05ea13e440383ed0fe6205c3d18237047208ec134860d194e01cc2f68cb100821a3459c4807887a10e42d68c7e8ef30e34045837b04ee0f942c7858707060c4c28d8779100e29f456f82691081201e1f2858f0b0e146c1c7808b20be10f442089e1012e29fa3bcc3e50b1e161c28d838f0116417c386870b102209a421e877d15362a6454986878d661a1a06ac0d5100e016c2cc85870ef1201e06a87970b3e1c44386870b071e16642c7838d07060dec5ea805700ba0fcc1fe80cd1726069c5e4860b0d9609645f08bf1062603cc120830510921ef63588a4e8f2f16642c383e50ef316ac2d684608eab090452e475188260904426412587ca049427f8782825716642c3874f08cd035609580d500b2167c386870b07060dec2d58fc900b6324402c8c290b1e0e0c1c78053034e1c2c2c3837b0626146c64c861b01461ef230dcc2919320c142c785870a361e5c30d472f94fe1ac4541461b8e1601ec094861b15c10356095859f0e221c34385838f0b32163c1c6838306f61cbc13b8be517aa015c02e80cd1726069c3aa860d17c2090406a87790d960fdc079875114b91de65e4870b07060dec5f88313060a28ec528861d14950356388870b01aa290c30e861914c51d5602e8bc9071e417c2c7838300ae069c2cf87110e1a1c2c1c6837b04b2182c1fb86cb17e20c4c14286ed17d906ee1e3839a8257167c388870d0e1616642c783e5100e18343aa805300b210b42d587790d9a1b2c17a84f9025605a41f587f3102e1e8c11b82390262187430c8b1882632edc1208ca68257163c1c1838f034e167c388870d0c1a1dec095825f1fa616b421b8ba9082631ea095c59f0e221c34306877b07ca06ec098812b1fa6290c30b8bb300d2257a095c7110c3a18647f089930be204aa098c59f0e221c3430685990b1e10b41c7838d038a04c406887f7843a07e20ddc711046e1e8c40b87f307da06ec30b861d14811dee5db8413194d06ee385807b0fee06ec52247798b56163c1c1838f00a601640d3859f0e221c34306859907ca10b42c3837b0626146c42b885f10821de407d809f01461dea3bcc59f0e221c34306859907ca163c21681690ef21e0242fc1690e222c7c56b8b170c2e204242bc3e50b1e161c28d8383071e069c388870b0f06049418284ff15be2b9c4bb8aed149a185c0348bb68ef70f942c78383071e069c0e28599085a1c342c3837b0626146c3bd885710b6217c35886bd15b5217e388870d163e261c590843b1199216e52486bd14b5215e1f2858f0b0e146c2cc842d177e30e46568f7d048229240af89b28ef70f942c785870a360e0c1c781a70b3210b4388870d0f061dec092830509fe)) (q (ReplayFast.packedGroup 6 0x21b2603c5db0b4128a651483e8980310241cd4a6594ca195a457cc9d078e31fa423c38306f622bc423830c97ff06b404e4bfd9faa0e6a435c70b0e1a07142ee886a825f04bc0e8479f8f3e08da5f6c599071a412c0664a8d8766204a3bcc77917e11a1e388870b0d0d29963cc887e94c708741044a458c2e2a32343ca630d0e2912531c8450e221c2c531861914c92f860108b9697ab0f1c1cd908907512f462ed8640979321cc37041a385d21aaa084c1a3034e0cd40844bb3852619b24c5c9f902b2262a5d7c277051e082a5d6c35f03a52ea628b80dd09452e5e3b483a896fb0a44068490d84be24325b1c43707d12d5610f8acb041607ec1718b5386b20b325a8cc1718260e425a7c6dd169b0ecc8204b4b881e0e7c1f58b45894e13e42514b438e4608da5a0c18f00de1cec38c4a91843e2a441054b3b845e0f6455d81f907760a6451f4b3981b63a1259bc4a70941254e00f8952966b168c2d04b318a2e037425249bb847626ea596c30d0da92cae38e877102c52c9e0e880b096470ccc1468390964316a41dd4b1f803e2a6a58ecaed04692c5e3918234962b000c3eb8f84962713c40a84b05853219b2565c5a715952bd61e48cda95e340cc3524aed847607e2570c3c91a152b4e24283ba9597087c1044ac9a05a1bd24a0c3cf12810ad615a81fa958709040364abb845e0f642ea4a2994521fd255bc72710852ad62d283ba953f133483783bd09062a7a559c39f1557129c2514aa7801e007c38c4aa184be08e254fc3bd094a0f545254a9b8e32291c3f788289533003c00c8cec952f128c25084c514952a567c781ee95270d6413b4a918582264a543c6d30d9a0d743684a85889a0f441dd4a83803238d2540c083051a0ce412a4a7d82be027253dc3d107aa292c25284a3099212cc2ce44df8a96137a53ac9d7073d12d606b84b5094520a61e0882894e313e4537c4b90949293e24784ed07b9292e284850f0b39089e2d38226948f275c1cd4227844e0b241054a41803e002c38e4a3f890a19b251dc6d70be928e632785bc946f060c0f181a10b391d1e3a387a294671d043ef4a31877e0ef421983c114573eac1f44a298e4e08d2510c269046928660068866942f10cc0d580b0940713e41f64a019f360fa24ebc7d70005274e11f81f293830af44c649bb841e07e24d5c2c1041e082a4d4c3cf1a11269e01284391f420fa24cac98d043a0ae4104820b06b20e424c9c1410016007c08f8fe30e3925fe0e480a88397083410481cb06170b94166430986120c2a4b6c2b520150c2e185839092c313dc084485990b2257e1d986dc84df16ac13782190411254e00587209283103c007839a924308fc48a491f804e0eaa414c82907752456108800d03dd2436160820c915312e421983be90f31fbc1f64867803e1c82432c73f0f45217e13a820890a70834105825f041e214a42ec25f0469214e38d823490a3007405a80090e321cec036484b8fb6207c2fc483f846a20d6107825f041120ae4118880905310cc1f44717804a10e438b83aa904f1c547c083aa90430094410482588260fa2410c4390759205e32b87991031137e0ec84de89b7076c26d45778e0a15da3eac0271151140638585008f8f017442f472b89ba1caa2e3c7050b8d1a9638386a48d3f1c1c34f419d83b606720cdc1db0335067e0ed819e8de71c0c37946f58e061bd2378c7030de11a8638386a08db71c1436d40c583be0312060c1df0181196e384865a828f07740a3414383ba050a0a2c1dd02891b7638286dc8dc31c1437046d98e0a1b6236fc7050dbd195e38486568f671f543d9477f8faa1dfa3c2c8250f091c963e387248eeb1f1c3ba47598f8e1d623a0c7c70e811f0e40b87c28ee7205c3b9473f902e1cfa3fdc84b0ff51eae42587aa8cf3217433c480d90ba2032401c85d1005203e43c880e8ee320fc3b84757907e1d5a40fc85310691cee429873a903b219c415473790ce1cda40dc865105119e642886788aff209c2bf4819904215fa40ac81f0afd204e40e857e8fa3206c2bf4559903215623e7c8130ab11f0e40a855886e31f441b847138f9e0dc2170c7c305c1000e38980028e4b1c9400147158e2a000a0e1c1d9038506fe0ec81be8187077c06141c783b2071a423c5e5108d1b4638586d091b31c3c815472983ce1ca234bc1e70d2d085e0f282168087077c02147938e121e4a3bbc0730eed235e276906091a7078c83348cd8912411a068c1e701a1033e0f380ce834b078c0d240cd83ce03320d1c1e30345069e0f181a683ab07840ea41d183c20742337c7110cdd19b6388866c8cd71c4433546698e2219a20aac1e502a9053e0f2814e82a307940a846ff8e161bfa355c70f0d55073e0f081ce83a707840e946fd8e161bf237dc70b0df51be638586f88dd31c3437447cd842a0dc43e6879590ba1e523e9c3710afe40d43e947c98f920dc2465c3710faa1f4a462c5a908be0efa45fc053018e0212235c0c701551196235858508c922e633a8c528f771d4c3dd47af90f21eba45bc0251f451c7638e8002916b422c1d448b380360e72457c70d0e161b32423c70d0e16211a3a3c8170e8d22a626083ac9133274c04988bc90d70e0c1bd86cd0d96145c186485f8a2a101a42bc01b073d211e28c86ca907b1c443868a950bda2a6241dc3ad10233e043ce474f8e9e) (ReplayFast.packedGroup 6 0xc3436740778b1e0e0c03b80f902de05c47d981a482d72114521816a82df1c34385838306f61b3c0b7830c82d71c444228a4481f301dc386870b02da1b3c003858f070605ac07c416d8b1e0e0c003816d01ae069207cc0f9034901de2c78383068e06940d3807700ea0d9203bc58f068e0e0c0d381a5025230e40928c290e1a0e2420b80f9000e014c03b8bf1035a26e42f789f8882f0e242c783470706069c0d281291872049461485eb0bda0d94029807717e206b44d943898b1e0d1c1c181a7034a04a461c812518521c44386855100a601dc5f881ad142a27d42f889b686cb03e40034347824a41540bfcc2902523e5443585990b1e0e341c1805500b2096421680cd0f062efc5f88175848226cc4558093012228a20b4c0c700950496087858706f607440ea805902520494003412b90d616642c78f8708590496087858706f607440bf870d0e1605dc0ba86ce81f716642c7886b1852109c020c04102d103ce388870d01e6296c53685eb14d503ce11d87110e1a2d243b240b7860a08e203fcf9500e61c4438585990b0e03ec2198461025603cc05b83470e1e1c44039807f0ba6083c2cc858701f6118c2198f9510d61d4c50e8b8f189e3e1c0068783117207ba079c0b7068e1c44039870f00fe17442e985990b0e03ec231886b071a0e0c50e8a5304aa3e1c835886b0b32163c21686ad1f2a1c342c3838306f60c4c28d81a701e6216c0928848816f0d1c387871100e601fc2e9820f0b32161c07d846308c20e341c4838306f61d4c50e8ad10bc202dc6428b8f189a008452a40b78b32161c07d846108c62b442f08365100e0e0c1c6886b00fe287412a83470e1a1c2c83680b7149a1ef4528434781f6105c2cc858708c2118c0398275041a036c1a3441780fe16642c380fb08c621ac50e8f870c9101fe07d807f0b32161c230846315a2178439740fb8f7603ec2a2886b00fe326c7ca87110b3216542c7838d0706109c1ee840f02d229645148b1915ee096412f8619115e105c7d687768a8b01fc63b8f950e221c2c56784390c8e09d45ee40fb80fe08ec2a287f70b3216541f0886b00fe326c7ca858f084e105c07d4a55801a2a52529cf87155d289e5758159134927a627f83051fa526164208b248ecb1c443868764919320c43f54311881e21ac18846878b32161c1c6837b08ce09dc34348b987d23e9c3c848418e1e1c3459485ed14bd20f600d839a8a8b21ac2a28c9a80f7207c2fb404180f617ac020474f84aa022238bc74701391bc635889e88ca717bc2f68ada8ca316641c6837b04ee161c233865104d220f2328c4090c8709a4514464190d60e341c18259108220f41208269176d04c61c6838310d6096421e81311156025451e461b887200942dacfcf07d101fe435807f184903ee20785b480ff03ec2d7886b0e221c342cc85950b1e01fc21383dd0b6a17bc2f88b0c8b6b1c443868af90bda2bf2095c5e10b6a097c321407f8b5e16642ca83dd00fe1c3c07d870d0d0a04ac30d8c8280ff03ec387870d0d0a04ac30d8f950e2216642c3807f0ca22c3435786410c2a10dc2308b028ca303ec387870d0d0a04ac435838d0706193c2d9865114aa307c51346518c361abc320c0730b422e8c65c407f90d61c44387870d071a0e0c5858a5316221944327865304b21abc2f5806115f601fc03e8985119214bc19586dd10d221c443b872d0de203042a787168c3721ac388870f0e1a16642c7868d16162c442f5842715f504ae435870b071a0e0c30d8c1f14ad03ee03987110e1616642c380fb177604ac2f0864115a2118a095c0fb025616642c384610e9e3e545518fbd086e22e2551c86b0e221c3c599864f184903ee07d8aa302fd2aa60398ff495472aa464a8c2902560f0443580730e221c3c2cc858f185e103c551842702d22c942d08619174717846584aa98cea315c1e08073185230bc1de8ba304192a8e388870f0e1a2aa455185eb0bda30642198a28985f01cc387870d0e16097c1de83bb086630bc11c82f51f2e1b3a617c7a31f4e30ae20783e8985321ac612cca90cea31825ddc0fb02fd2bce34686f294e7257c409412b94e60f0403983bb0b32161c5dd8af301f605fc53983c100e60eec22f8bbb04be10cc09584f90b621c3438586cf05ea3094648862110861c9c11c4c258e1a04ac27c870b0d9e0bd45dd8a73078201cc1dd845f04be10cc2d8886b04721e743d1838f1f4e18841f4840f194d2eee5398073041a0f041de8ba3899a0d1a579d04908cd1926324823f04822e8a577c58f0706014c02c81a6959b1a3465c4a738b6201ec3468a72825716c403d868d025629ce1e38c8292070874027412b8b6201ec3468c950b6201ec346812b01f60f0465c8acd183210cc1f687f50e4e01cc386870b07120e0c1bd8a730d9e0bd411b82390482097c5dd8903041929ce0398495077904ae4358ca881f704ac03d86af0e1a1c4409586ad07060dec07d830f15dd04ae09585b10d5a1c3c385838306f603ec357830f15e504ae2d8812b14e630a42f785990b1e21ac386870f184930a64359070984b109c5944a738e1a1c3c539886b071a0e0c3428c1f83ea09522dac70d0e1616d251acfd107d116d636586cd09f20bd47e9412b87821c3c386812b0b6a16c451a4c1980e60eea60bc70f0e1a125c3414c1387361f5c3cd486d8036)))) (q (q (q (ReplayFast.packedGroup 6 0x79c0f2804a91df07840f288ef022e27f2577c1e703c202aa56dc1e703c211540554ad78782012a568cc370ce630ca567c1e703c2078c04183ef01550a860f081e501b60a82566cbbd0cee2e92557c01b17f92aa65ae82c695470cac36e47358e6a000a54fc38106f20c3a54bc20b0b2e16242d684ce952b0384153407781c6038403b4a8f894e0aa40864a8b879e0f1c5ba4a7b844a0144536c2e70415028624380a094d70bac171820a94af093c0fe4a5587b20eea12dc049009e1244394425784ae0dfc12d4a53804a10e43be4a5185c607ea525c4411f752926145847f0cb103f616f84e3028a03f40614a458b060f72521c2df0d4128de2b681d4943b07341aa81d3099615842524a1589da13941de424d8b5a146c2ae84c9077d092e126824902d9091e123824b02d927e6207870093ef16641df49f58bbe1682323c5ad00a609c4054835b04190d761df86450c8e17841ae46718ce22b4c82149b98b5a1a1c1df84e707c5217e2d5885e90b7216c3378493009926de2d385d4936b0b2c10647598eb21f7a334c4850cd126c610e85a7159607ec3fb899584160d6417180409317262c17681fa9317012434b890293130f8c1de40cd819a26164c2843d08823c224c2cf1908723c3a495c3630ada074a46fc5350dd122e6374868a819b37e46f884371be5028614880a101991b1e2c084308abf157c36386fa82ff156c0bf48af8c9e17da455c411073522a6208887f94020e7a0d4c53d035121ae0fe82eb03f11dd63ba87f490cb02d401e485b891e19ba424c21d1081211e2d58275041921161e48f0a908307e419981fa900f087c2d3820a885f1204233442b885e163421547bd87920e6a3ddc141007d1e9e2e782308f07144c252477b845208223bccff90eb905fe273817e8eef10f41f647658a6610a23a9c35b026a159c0ea464b8ad615b4325472f852a0cbc0b64711843e169c2eb470f98122da4386c1e703ca0874024470b841e0f0402846c9861e0602351c1e703ca0122343c5ad0775194e2cf86110c1a122c3374651891e19a2324c567039d190627286278ac605ba307c513080906e600d81b88be3014c06388bf010617b619c81a48b8313a4355459d8bc22cd22bdc5730af215ec3598345169d0b3e19f82cf2081067629783b31fe61b7c182819c86bb15941ae4599815e02b42b3813506b601640e8435d86ba1bea2cac4f702a1163e2fe86270cd9161e821866d0dd217047fa454584822b0c432823488e3144c202800509450e462d1865d0c890e36299853909450a5e0438083052e033a1c1c65d0c1d0dee01187430eb602744548120808301045914365808229ea18bc041153d0c5602089948623010451b430980822a5a0e2c0411495069e020830882ff010435141758082414a0b7c0410b3905b6020839082570c541b98316824f049c10b412993ae0e72020c041038a179442340fb804a0ea203ec7f7043a01f402640f9881210cc20140a5944e284203fc15b12f901de3d3839c80e716f44dd85f6808307140948f95000e04ac029831100fe01cc0948007025601642d08aa9071a0e0c435805304b22bbc61480fb008201dc7ca871120de04cc05286c906ca2e7c618824101f22972095caa900fe01cc03b85990b0e119c83740fb8b32163c435842680ef04a403b8c291f2a2aa460d816f02da04ac07d8bc482df30a42078f9482db01dc09480071552306c7ca85990b0e0e341bd816d00a62f142338277087a09a4545416d985201042c3837b0252001c0b681d110d61c44387858f071a0e0c12c81a702fe26120b6c07718523e5443585990b1e161c1c6838306f6015402c842d173609640ea8bed178a104c0ba412981b601dc7df8c0c80ef3e54614840f00ed04961a786f480ef21ac2cc858f084e01da07dc43d0ca101de61480770e221c3c5928841071a0e0c43581c504b21c3459485ed00823e5438585990b0e2aa407c80fb16360fa480284670fde0bd402986cf02da020c0638aa7170903ee614804101f60d347ca80770e221c3c592870d165217b403f80f9021e04a41d0858706f6154c23886f510fe1fec223808b012e07544fb40fb9f2a30a403b87110e1e2c943868b290bda071403f8841071a0e0c4358259155201cc1bd8a8f145209dc2198053077e305c00340f98c2e186451440f38aae0d3c3e94077824a03ec387870d00ee03cc0b7800702623e6407c4417926e044c47243899256045446f416f82522b320b5c98713e6056456b40f98e1a1c2c1c1837b01f104c606e8517030503ce00280fb024a01dc0b780f302fe01645f6816b15520e341c1886b04b230a42cc858706f6119c13b813117262f941208686826321ac2cc858f085a30a47ca81310c8105ae1c6838310d609642cc858f085a30a47ca858706f6104c5c98aa908ce09dc320816b0ef505fe1c6838310d609642cc858f085a30a47ca8f9302fe0c441b2c7110e1a0d1c1b2865315b10d96388870d131617b44fa815913110d1e524894b02b226ca0bfc68d186903ce0bf8129177e21ac7ca87830b1e161c28d8c390b3210b4614838d07060dec12c831301e609040b8815f149105be0b78aa9038905c649289b502ba26c20b7c05300aa05bc2cc858708ce04a43bc8f9482df01fc039859900a6161c23383bf06f60154387870d0e160e0c341849501f3) (ReplayFast.packedGroup 6 0x9740f2890703c625dc0f388c103c2278406a81d706e2410457f83b30d22287c018872b05662b8a348c0e1134a20ac12e81e7118203545a7869108fe2b9a4d2c1e113c2078c1a781989057078c070897703c22784191832b156219f4513469183ca241c0f1897703c227840eb837120822bfc1d982b315c614a426e80e30fa606c40a1457995fe011c27089a2856719ec513852f0db909760f388c1050e0a2c50f8b4f15cd038606a81e703c2075c47882b302b20c7445180e10af215cc26e84e109c6281c4f78a0f04ba0a041cc88cb050e0a2c4d789a514190e660f082d70cfe2732140c1e110ea19ec554425d83c2078c1a2819988ee0a12070c1e1056605640f388a3063a23c406a81e301c226bc018828705b60e64142882b141a11fc23b8a0f0b6606640628af10e99066616d8287006207840f1838107160184031818f02e2051c12e876703d20a040cc45eb85b60a1c01883710d22011c2f5482b83ce078445181d70b360e2c336862f033e27fc05789c308e61e1c1a08b5916910e6647882db03ce07840ac88a3050e00c418e81d70b360e2c38183450d22232c1b8818f1106011c062857108fe1bd450686150cd903860f082b302b223c406a839901c20b7c16b8a0f139a2d3c506858f83c2078c0ac8477050a079c451847f063a165c1c381d70cfa1aac5c28a110d9e16bc65b86dd10e221cc3cc88230dde292223bc5970b120e1c1bc833f96361aaa070c2b302b207840708341067e270c0ff89d4833f166c1c586310cd9038615981590732079c0f088a301aa075c0f183810b3616441c580e1050609f41458171138628342c7866d134a1854319863113de27fc14286d508fa154c37486f5170a20aa070c2b302b2078407089cd11e2079c45181d707320c741638b5d06e2011c4d18477119621d45ad868108f6281a070c1d7056605641cc831d058e2d7447880e1033e051a23dc0e3028e11ec5ddc02b005e291a5adc2b3063a056406a81e1170a2aa636e8a10934b166c1c585cd2085268e019847d0f4f051c2f5c18f01890e660f087090e0e28345a78a0e833f0784159815903ce228c47883810b3616441c5803313de067c3848705141a161c508419f856607840ac88f103ce228c015802f0e4a1f7c01980e1063a075c0f1837108ee11ec0b5819f07310bde2f285a0833f166c2c88529033e018421842b391e20e1c0f381e103ae078c1c581e51272225c1a185eb134a0bdc33e867b12ca04344cc831905ae039c26e8b5b0d22251c5a789a105160b1c5ae9017028e0acc014803303d21e9c4c1469180620a1c554814685ef078c2f589a503c224e41a188f10b360e2c4d182df09c62eec82189a117ba1a4418d831905ee253c4b28bf1128e16cc62d4bf187020e2c60f469183c6079c44b828b09c60b7c38381d711961f2443187af0d4a290c2d9858906f21bfc30a81e3128e079c44b828b03c224e4348896b03fe2574048826a97bb078c0f388970716166c2f589a511e2268c16f84e31776410c4d0828b0e0e078449c834301aa075c142855705f2232c4418af29777078c4d187070b220e0437481e112720d0c0f3889703ae166c1c585af0b3a1a94336886313420a2c465831b0632253c4b287c10daa167c60f85d28f8316241bc8b1a8bd707840f189390686079c44b88f10b361b5c18f8bbb13460b7c2718bdd0d9e17ac2d787c1050609f4145894f12ba26843188b048f83138c16f870503ae1f022f5c6d705be138c5ee86cf0e0a078c0f388970b12075c2cd838b06f2410c4d0828b08fe232c2f58ff117db185437f45eb90ea1b5c36780d50db6078c1c5859b208626842d8898303c217ac0b585970b12166c2c883790dfe109c21883dd00ae114c5814bdd8e0a078c0f3889703c224e406a858903ae166c1c5837919561bec142855717ba16bc82189a10516193c5644bdd83c61c140f3889703ae2f744d0828b0f812f760f081e31272155c2cd838b0cda185437a8af110f92eee36b88f10b2e0e1c5dd86cf17ba1aaa5f2c67f13312f7606a81e303ce225c5e28b8d006600c44c185cf128d2f160f381e513fa173c0244bbf80a200c45c64bbb8dae16241bc86ff0df6178436940d58b120de435686fb01a9203640a880d09852e7e0eb8b9e976f079c0f0889d0516278a4bdc1e103c627940ad897a80ff07840f1807e974707840f181e511c2056c4754b9f904621843504b9b8086063c0a14b939196218c3504b8f934605645074b8582b214bc50848f183c2078c0f288f102b2239a5a7c59b0716172c82140d583c2078c06a82849693030c396871281ab16441c086ad0dd22ccc35880d4966707840f186bd0d660292358c1e103c61ac403fc07f13cd165606b80db0452169c105804f0bae0b9c2ca4b29803203a41cf4b2586c218f437f45ed8a6e17b2591c23d03dd2626241898880d7076c0ef806a8c4309a43104b1b8df6167437f4135826a159c0e8417fa0ee05fc5904483877a120c1df4b199f8e08da588c5dd0da91c5e38b8238961b101424084069617177437186d28f170f3c10889150b7a18ae40e878a890b18ac242866e8f7b003c3de43f9803a10f47ee43b98b0616141df83f907711906240838d094a19042514b038bc6101a57ec23d01e207cc3c7c7570f1d2bee10f85d495f3166c2c8842715ef079c0f1808293fb)) (q (ReplayFast.packedGroup 6 0x148418f86dd10e6208c26e84e3126a24f433f847712520a1416b857a808706c40f180e10332057c0f381e102ba22340cf893b08fe0a2c38481e511b6075c1c085910dd2010c33e8681127a24d42d082df09c614743608823050a0d1417c8370808716441c086e90362078c070819902be079c0f0815d111a067c49d828b0e12079446d80d503ae166c1c5837912520c6416b8349050a1b541a285e506e2232c02388830dea186449382770116010c030842d04b224c40338170836303840f181e10b120de42a482850dfe0664070815f02ba07840f18549050a151c1a58932833f03840cc815d02be07840f1859b071619b40cf85490a8e0a143178932833f03840cc815f02ba06c40cf81e103c6166c1c5866d208606dc49f831f0a421c1406a81d714e506c60f081e503c6236c27084e3125e06cc49e419f83320784070815f02ba078c2cd838b0cda410c0db893f063e1c1430a81e7111a079446d80d503ae15c4239847d126624bc0d8863303660a14493893d068a09f416f8ac88333038406a81e703c2075c0f183810b3616441c58ba3033e24b444e847b033225ec16f825d0ae211fc239847d13c627744ec866d036218cc2c38615050a26f403f834d04fa0cac564425d83c2067c0708ba303c624b40cc897b09c611ec29181d704ba0a142a486379046218431ac68d148509762c483790dfe11ec0708ba3033225ec27181e103c6067c496852303ae18d4411886105be166c1c5825d208616bc352425d83c2067c1a589dd0c2a11ec0708ba3033225ec27181e3125a148c0eb86350afe1dac15887d10ff20b7c0f3889d0b2e166c5db825d134618f44ec802907c20e842d48447012a26f431b85a08c7b1dac15887a68c6b03840f0819f0a8e27741a4834b8c6a18ec2d0425d8b5e067c0f080e1174606644bd84e305be078c496852301aa06dc03f832b0e5506c62cd838b0c5e19b20ccc47b03c2067c07081e304ba0d2c0d88549033111ee0f0819f03c6166c1c587090e06278c14287c120850d2e0f0819f01c22e8c2cb838709c227641a586ab03662edc0f0825d03ce22742d785cf135a00c416d80c50e9a1e5410a434b83c2079c44e81e3125a166c2c8806100ca10c44ed41b38b360e2c0d9425d83c2079c44e859b071611fc23e89e313b206ce2e49042836303840f081e3033e24b429181e7113a2e8c0eb859b0716208c409857f10e63fcc158876b0362278c8218b4f0b9226b44ec828705b6268a0d8c0e103c2078c0cf892d0a46079c44e8ba301aa0a2c0f081e7113a078c4968aa313ce19ec33e89df13920b5c19189a308f5067e0708ba303ce07840eb81e302b6152c448819f050a1c0c0d9897908fe06c412e897b0cf619f44b989630a3a1374073832590262004256425d8b220e040d886e9033e1b542f281e301c2056c2cd832503c603840ad81b312f207840cf82850d1a0972192c51f084e25c20d8c1b103ce078c070815b112206cc4bc847f03c2067c14287030a962e8c06a81d700fe1b3c2908cab1966193c650832512f60b7c27189fa864b079c0f18891178a2e34019803112de173c4a141b183ce078c070815b112206cc4bc847f03c2067c14287030362152c5d180d503ae0e042c886150dea220419f86e900fe148441184e3064a25ea19fc5e10da90c9643d83b31102075c0f185210dba208c19284dd12c619fc4b941b383c2078c0cf82850362079c070815b1122152c5d180d50b360e2c0f2866d208618542d781b70dea1b3c43e9033036625ec5a785c9177e250a0d9c2df09c61a920cfc1e703c603840ad889101aa07842cd838b036625e43369043033e18bc4aa80af012216745f741b3836203842cb8589070e0de40d9834906960cfc4bd434b8c2a079c0f1815b11222554048847f05161c242a58ba303ae138c1a588230f6209aa1a5c1e30b2e079c0f083810b361644290897d0dd206dc36085a10b5218ec0578bd90b620f744b743498b120de437f41b38b120de40d986fe84bb03845d184e305be079c0f1815b112211fc384854b173d06ce31b863d0b4106c60f381e301c2056c4488ba303c20d9c1a781b3035e0d2c1a4828512aa259c0cf847712f225ec23f80fd006207fc4a140e183c2078c07089e103622b9c12e834f06960a140cf8a7e84bb078c070897703c227842cd838b03622b9c3369043036e289c195852f0c2a0794483825d15d2138c16f869103ce230406a81d710560a142ab86f51102220c41188cb08e609f456f863314fd20ae2cd838b0cda079c46081e113c2075c0cf862f14fe2b7c13e855508e61f4a092c55702491cae42c86a4836f0e042c8859d0dd106c60f280e1120e097457484e305be1a440f1897703ce23040f089e103ae0e041c5828b08fe06c40a18323064e06440ca8ab1149a06f40188c1f143d06c60f2890703ce23040f089e1036606bc1a5834901fa29fc55c803103fe287a0a1c1b108fe0a2c3e983710326065c0238aff008606b40a141b1851606dc0da81b106e2011c57f8b9a84bb1a4407081e5120e078c0f388c103c2278406a882b04ba0b6c16b8a1f15622d3c23b8ae7050a11fc2ab81e5120e078c4bb81e113c2075c33f867d15c6289c29484dd14e51a4607081e113c203540f1859b07161c24381870516be2b9c1428a270d8219b4159c6290b41097607089a51056) (ReplayFast.packedGroup 6 0x15bc4bb831f0e0a01dc49c834303ca239c0f3889703ae11dc2bd82df0e260dc439687850186071c0148033022a260c4cd83af11ad051e0f18051014a0354293899903c211ec295816b0ade25dc18f870500ee24e41a181e511ce079c44b81d7012611dc2bd82df0e261cb43fd80c3018200a401980611306233446b83e50742111206ac0a501aa050e356858906f207840f1847b014a01444bb86b30df60a1206ac1e300a225dc18f870500ee078449c834303ca239c23d80430bd2075c36f887310ea232c16f82d70af6259423b82850aae208c26e8be480ef078c028897703c224e41a181e511ce079c44b847b008617a40eb838b0afa15d423c847f08e605ac2c389910c0e17ec30180a512a201dc36f887511960b6c16f89470af6172c376407788f616240f081e306f21ab435982850c5e1bf2028c47b028601dc06a82fd00a103560f381e108f6050c0ac88a30086078c38487050b0e2844301860513e602240328b5680ef079c0f0847b02860564451828b0b0e010c0f1828302e217f413e89c3067e1682028c1e108f6050c0ac831d11e2075c0f180510ae613742718a070af611dc1cc828511960a0433d8b3280a3078423d814302b223c40f1807705be0b5c2bd89cd08ee0a1433e86cf166601442c7858680ef079c0f0847b02860564451831d11e2010c2f4859703ae078c2cd8713119641041b887ab0f3221d47f98aff0af227bc0c885eb033a01dc3e98b850a5a064c0b581470c0600a42c383e30b5e140a03bc47b028605640f089af13de079c451831d008617a42cd838b0ade06f432b85870b9a19bc03b80a50dbe035431786310f0e27fa03bc1e703c211ec0a1815911460c7447880430bd2078c302817100c609141cb801b00ed06f604581e108f6050c0ac80430b12078c2cd83790c2a110c4ff8469075e0ec4504854f050a404437e419d83ae050c18e90410322232c43a87130f321cb40f381e108f6056445180430bd216240f1837909b603042b7806300ca05c40b586090c0e02942c386df04ba1ab406a86150df906460f381e108f6050c0ac88a3063a010c2f481e308f211fc0b585870c06181c052817100c606720a1c47b0086079c0f081d703c6166c1c581e513c2241c4608191037a0c8c2bd870709c62c2c0cf8285069e050c573836f0b5e19bc2ed864315be1bb624285a08c87075c23d81e113c2079c46081e5120e0c8c2bd870709c606f40c881e300862c2c0cf8285069e050c57385570bd211cc04984db0506293430280a50a5e208c5e444db8e261f4c396819701810dbe38385e90aee1a9457588630c0a232c1418a4c864711ec4d281bd0322079c46081e5120e07844f080430bd2075c0f18b0b033e0a14381832315ce0a2c0a188cb0ae6137443a8ae30dc219ec575432383c2078c23d80431616067c3218284837b06440f388c103ca241c0f089e108f6010c2f481d703c60dbc16f82d70af62ac423b82850aae19f433f80a515c614bc26e80e30dc2136c439806300ca208c526816b08fe181c573419188f6010c1b4836b064e06541918191065629345588aeb0c0a2b9c37681e7118211fc0f28907037a13742718ae30cfe15ea376ca4d008617fc55881e7118207944838387071600a40188033143e2b54360c1f5208a08c235cc6e108f22a32281c28b08fe140a316c1e303ce225c4bb847b00860a0c145894f0c0a161a0d8c6030d6102fe0f081e308f6010c58586b901ce056c0cf82850a921c0c0f3889d0a462e8c0eb81e50cf619f408689df1392137407182d7017d039e23d86b91746010c58585e903ce07840eb81e303ca2244496819f0a960a14381862d0cf619f4086897312c6147426e82d701ce02fe60284ff17f612b42ef81b1101220045ca876b102602fc0a3462d83c2078c496834f0a96079c4488ba30b2e0e1c0f2807f0d62148436c886910e221dc3cc86f50c2a1aac2d7879312f2172c2e4862d12851ae60218b0b08f617a42cb838703ce07840f181e502ba057c44688db033e0a1435e8549068a1ae449f831f0db621a443888770f321bd430a86ab0b5e1e4c49d85cb0b9218b449146b983c207940f188db0cf619f4086893512521a460738c048b0f07840f189a102b22832028c1e103c611ec2c483790df60a142cb83870d5623c402181e703ca19742e585c900a219b42c38031006e231a336c1e103c6251c0ac89ae8c87165c1c386ab03ce23040f28907008619742e585c9143e18b602880310b0f2e345c486ed170515ee23d857b15d1029623d81e103c602922bdc1e103c62e3a2b8c0570809138602185dd0daa16241bc90110b561bfa23dc043161607840f1818515a110b62ed8b3486971164581434987160de42d58276867f166c1c5862d0b4e19ba12ec28b0cad06de145847f102d06ce2ef81b180ae1084202419f8b120de437d4199845e07e2021c1e103c606140218c330cea308a070c43d0c85035606a86b90d66284a06ac6f113c1010e0f081e30702164406a80e10332057c0ae81b1008618540cf8285067e0d1437486f5127e21ec290831f12bd067e021858906f2400c37d40438b120de437f80430b3e078c070819902be07840ae819f1276035436a8cab1966193c2d38ca0808706c40f180e10332057c0f381e102ba22340cf893b08fe0a2c38481e511b603540eb8043127e))) (q (q (ReplayFast.packedGroup 6 0xa0c411893b02e211e4303893080ff01dc23d8051005e05740f081e503c6057c46d82df09c6079c4468707008617a40eb86bd0a920d1403f893f0a420c7c36f887310ea208c465847908fe0a0c498893b0c0e05c203fc02f068a01442a486bd00ee11ec0ae81e103ca078c0af88db05be079c4468707008617a42cb81d70b3601fc28f89310c06182449d817105160c6c28188cb0b5e16c4441892f0dea1bcc30b869307ba24cc1d7893680ff010c23d8051005e05740af8033068a152435e807703c207940f188db09c61c1c0eb87d110ee2bca019c1e303ce0784446847908fe24c4301893a805f01dc383805108f6010c2f481e703c2075c0f18ba309c60b7c585802f02b6148c44e819f050a152405e803308fa02e4052882306d60a0c43986e102e2181403f40bd80a207840f1847b00862c2c017815b033e0a142a481e7113a148c03b8ba309c61c1c0eb80bd08f218da05ec05108f600bc0ad81e113b2078c0218b0b033e0a142a4852300ee2e8c16f84e30e0e17a42cb859b0716276c05e80a50bf6180c03f85770b5e0f747fd866e814b07840f3889d03ae278c5db847f014902f60f081e717762272017c47b00a22e8c0f381e3112202f4019802f005602fc28f8a46817f014423d81e103c624b40f388911746010c585819f050a0d3c2a5807705be138c38381d7017e039443088631046232c23c847f12e225e4303860312a103962718634817f078c0f3889108f601445d180bd0062250c021828b050609f44bc894912aa17f407e40bd83c2078c23d80431616067c1428051125a152c0f3889100ee2e8c16f84e30e0e17a40eb80e501ce25e405e836b05062524303860512e21ae403f40bd83c6075c5d181e711220784496854b01ce25e41a780bd08f202fc0d8897081cf0a2c23f80bc81cb07840f1892d08f6010c585819f050a0d3c02881e711222e8c03b870703ae148428f851d09fa039c03f897112e625e4304868105120a2c4a48963180a0c84072839f037a1f7c088872481fb08042d040e783c6148428f807f0c0625c205ec0bd0afe035615880c2817f079c0f188910bd2075c2ba847912e2181c301895100fe232c43a86de817300cc23e80a58c7a15fa03bc0b900a211ec03b815b03c205744f28523008617a40f1859b07162c2c0cf80bf050a01fc2a486b106561b844348877014a0d9c5db86f50b96185433740a580ee11ec028815d02b607844f280bf00fe0cac29180430bd21b8443887990172079c44e8597070e1aac2d785cb014a196c4f140b980a211ec03b815b03c205744f281e511d6079c44e804303c626b40188b0b033e02fc14286b10d462e32052c47f08fa278c2e489d880ef014423d80e703c2078c4bd815f1279014623d8597070e079c0f1805112ee225c03b82870516251c2c380a50af6172c35540a58086014403b847b03c625dc0f388970516161c05c8287128e09f44ae836d03c224e40f288e709c602940a281130325029602880770c5a02940f181e7112e0a0c4a7804308f625dc14585870c0e261c295836b0bd21d8c1d981430dbd02f60d681b51582051205cc1e303ce225c143894704fa2574141894f03ca239c1c3859b071600a401980bd0172260c2e682310cde093c13a8b9080ef07840f180511272079447381e7112e25dc23d8043070e0e2c06a80fd035a04341b4831b0632253c4b285ff0cfa15ec2718077028a00a40188033128e1b044c140778086078c02880d501fa022c0f0893903ce225c048895d012626440b58977021a0c644b2867d0af611ec18d894f0c0a161c1428191036a01dc1a185e90ec21d9c43b8799033a196c2d9866c821b07840f1847b00a2035407e808b1272079c44b809112ba024c4c8816b050a1c0c0d689770686079447381d7021a06f42bd8147058e2d740a284dd0cf626620dec4e305be2e020b5c38b06f218fc13b410d8322078c02881e11272079c44b80fd0122257423d81b501aa25dc1a181e511ce010c2c481d70062251c086857b0e0e0b7c3e482c710ee40cc0b585dd033a0a1459285a0833b078c3798695032707fc4b5419183c601440f0847b032225da07ec1e300a225dc23d81e101fa0646356819f0d760a1207ec1e300a225dc23d82f903ca078c02888e701aa079c44b80fd0062251c0198983021a15ec16f870712ee078449c80290686010c2cb81d70b360b1c819816b0bba411480983e082d707940f1805111ce04342bd84e303c211ec0cf8a430d1a0a12086c1e503c601444738043161619f433d89651332043434840fd81aa01dc0f1805112ee078449c834303ce225c02181d70186011c07e857b028e19f4585896516be0c641b840fd83c6079c028889700ee078449c81e511ce0e1c1bc80fd021e044c166896a828f07940f1805111ce0b5c33e896481ab01dc0f1805103ce225c05280d50a56051c0c8816b018506460f281e311ce079c44b8033177505ae0a181e300a225dc052831f008617a40b5874a828f07840f180511272079c44b838b06f2022c048895d04ee01440f181e11272079c44b8093132202444ae847b028e0a140a1807712ee010c2f486150c660494532858682d70ecc36d414783c60784028893903ce225c2c48379028e26440b5809112ba18fc27086fc82d701440f181471322029406a85271332078423d852b02d6) (ReplayFast.packedGroup 6 0xf5c1d84967818e00147d680a908ba0742295c5e9081210542958d9292cb09a43984963879e1eea4afc6770cea3dca4aec6751cc9255633a8e1a8c5718ac51c495182de07144a7c4b309392526500883c928f084432b4935881e24d24a1c26904711dfe3bf8808889f1174227816e927f286410887910cad24ee259816e92731e4449ac7dd1f4e20a441e492f879a12a41ce48fb9f961c9c47d49299d6e249e33a8ecc9247008c39045678ace02aa483c3eb0eea059a295c005018e14ac32380a90dc23eb247ec23b10b923ee11f862c91d3090c47448f1803e3362474c019082a239e0c7872b073d235e702864f1c01231e03d839e918310f438048b7878221ec29648a3847e22760118269162d1666462845f04ea211c42f8599008a0eea44bc77102cd04d600288c504ea211c22f81350161224611f85c8910308fc00d802300061c643c48f7f0c5921f6011872490f7162c2c984270be1218e06b8e4290c3036c7384859803204a2427c0db1d0520ae06b8e468cd719ac328829f053a0132336c40f0cd9205e06d8e808ff7036c73f47f981ae39123e9c0dd01b639aa3e4c0db01ae389a3e0c439116d1ec606e8eb88f570bfc15341cd85fe11ec3c887b903e226ac153414387aa07340a186d48f4f417430f478d9f3606ea3c3c0d701b638923acc7f507d103c60788759073d1e1600d80151b111dae06b8e368ecf19d475946c1802a1b023b1c24100dd1d8612082368cfb06b433e472b946601ba389c2af16311bf6009823d1f191bd611e847b1f1a1e8c378c2a3046d1bb606d8d708dc315ac0e846df881206c236dc415048601ba360c0191abd1af620a8a748c4f11ec17f86268d73005400c8d5a842b005400c8d6a83db08540f6884e8d6710540dd46b18e86026234ac4ed09e205a2348c0251ffe0ea2346c01b150519f626081208cdb0f1c00c8a468cbf009c2208269035a1c5a32dc519080d195e00b82af03e1190e1578641847e0bfc58c403f8e6e00fa2bfc0210afd18fe0108a468c7b10245234637847e2c6230bc1b10a26185a31ac0191c7918c677486751df918be11f87910f4618b641f8aa48c4f1e8c11b46178812101c53a8433094e1df425c849c81f30f1c3f487df075203e405e460f895e1272302c4410ef9180e7fc809c8bff00943904573802e15ca2fec20d05ca08222fdc0c7009117ae01287248b97087442f45c985fe08da2e3c209041a0b94118458f8cea161e33b8f068aff009c67e45478042151a2becdf10af719d47034579879e08444364577809601241e0820f10d915d633a8e148ae70abc4e9456f8cee385a2afc54b0a9f19d433b8e228a9737f43398dfa8a9319dc6f7452d818e14b22a3c3c90751150612a84fc8a5b05a4060c0c1009914ae0638005150222fa291c5810b1a1182281c503009101ee03d87da8a43001429040e581ca007c4eb4521818e3eb4055851f86be074228ec20b041e28e2281c14d02a213d402644fd810202142a081a489c710940b744e18972056a26ec4cd0779088e1e3822289b7078c0f3808088f7009c39040f383b203ca222c1f30bf2207c3c64223804e209a0e0c377070a088c0e0417382e6111223cc35102d90cfe20d833e88ef114426483b886170834185820888e30f4c025444d861a4034813444586620692221c407161a189a112c2250415107e55689c7022a23ea1eac561039d0e661cc89cb022623f21d8c2e702a10e6608c811711d10e5e21b8e0a8723113432f82de820b07940f1810486df13141ea810c86db0cbc044436b8fbe0e7a0bfc453080e05fc20143698a6214e4202436781b6035c6de4363898e12821aec51303620d0e3208406867f107c0b74323903e1f6a043c18d0476021a079c70301e506f60ee81bc8643004457e431f8b4a2cea18bc5a5062d0c4602a8310863308744c542df8b520d72167c319059d02e614580b885af004c59142c785ca2942140c005159d09760128a4a83af14bc55141b78bb60e420d8c5e50c1d067e1208234833b179423841938b4a2aea0c8c5a9150905c629785c6826b0d6c09a416b80b62b6a0adc5ad077d051e2d28a5482870d8c51b410d8b5a0ef207ec70d1361039e1ab855e81cb003c1e7839c81830bc40a840bf867614ec37440bd878e20f205cc47f0182029c12e407f89820eaa03bc24f03f1014613f86588087380470984371c1100ce2c483790b461bfa017c1e103c611ec03f828500a200bc0af815d008601dc0198547126602e4808819e817316241bc80a58c761bfa03bc6ad033d00ce23d802f05fa07840f1847b00fe0a1403b8051005e05740f2815f11b6138c0f3888d0e0e010c2f4858906f2029442780b902e20c6c14180330aea148428f893f1262180c49d8bed0cad00ce43a85e903c2075c0f1857f0dbe00cc49f40b983c6079c0f0888d03ae02e42bf847908fe24c4303893a817307840f180bc814b01dc23d8051005e05740f081e503c6057c46d82df03ce2234383804303ae02e40b880a5017b148428f893f0c1224c2052c47b03c60784028802f02be075c03b870702ba079c44681e511b60b7c05c817100fe0a1427180430bd216241bc80a5127e181449d8bed036d02e618d82831195029603b847b00a200bc0ae81e103ca078c0af88db05be138c0f3888d0e0e010c2f481d7063e1b7c46588730516)) (q (ReplayFast.packedGroup 6 0x26547154135824e035c2f4876b026a003c482831f1362064c06b89c999de19d467b41938326168218fce3b063e33d2482c12700e61fe406b89bc826b1dac09380d701ba01cc2f480051392277c4828e37081e2a6c01181351b81277e2f48e3b1cb60c7c2078b1f19e9272672b8e5f081e2a6c01181351b891dae09380d700e617a430a876b001e272471a8e45063e33ba4e4c76b001e185409380d70bd2277c4e489b08ed7185409380d700e617a43b58e3510c6391418f840f163e33ba3b5c615024e035c2f489df0ed6103c54d801f134a272618f8b6713291dae09380730bd227243b549df824e035c03989bd8cea3982093c073024e277c4de902f13e527ee33a8eaa93e726f4039812713be0bdc34789df05ee27be33a86771ee9279e33a8f0293c319dc71049df8b52169479086751ed118963398f248327051c312819287f7103c1fd49959596087c0fd899503f11d563aa89db8cea19dc77141278b5a26f430a801900e617a417b81270a4227744ed87210f462b2c10f825f1639277679286731e45049e06e82f70256168430a80db0bd219d433b81271e0e12e47b68eaf063e2a446a549cd8cea3b5a4dec073139a26f24eaca6b008127362d6801901b617a400289cd13aa103c54d89dd120a3a024eec005003e241462d82c31a39276e06d89db003e266a4edc9db0ce6349418f8f2493b73c8c18f8d2293ab00144828f1493a73c743398f1a939b006406d85e9000a19d44e4840f1536273400f8ea1120b087c48249cd920a087c10e8d3c939319d40028905043e3d4a4dec073137a169431849bd803201cc4de8ee710c23ba42078a9b003e268468849bd8032036c03986751322103c54d8e79003e3bf468a89a187b216524bdc6cb12f30d5c37f47bb803e1eea16fc45f04ea0b7c4234963857207f249dc01f12c524160fd81f91082082c1048a6b051a09641ac8af9048d21ae345868310530bbc2e0481d8b821a220bfc5e302fd1fc63fa83ea8d8b007c0a083cf20e90fee414839a879b1b5c154868a81bf19d4733407381be01cc2d680d70b4217942dd83158cea19dc734414d9efe2a9a06fc5ad07f601cc2d085e30bca1a3c2d085e50bc6036c2f4864f0a42037c3398e8918da25b418a83cd1a49037e06e812b01b6037c2d78e8718ce3b04798830512da0c54691814d02820f3c484865112091486777851d8ce63bc21fdc0730b5a036c06e86770cea16842f185e502563c1c09384b91d5e3dd465b896d062a352c1e7851c824f0ef41df848308a20fec24e802f09da24ea039c12700e6218c06b8e350b5a14822ddce4d0ce6392a290c0d70f92103c4d68cef17ee0b0a039c1270a4216ec2d680d70cee19d4039864f1cce402473445f385fe06b44ed40738b42037406b840f0cee19d42d785e9000a01cc2648497098a38cc6018e6905fe25ec11d824103fa21ac0fc8d6905721aac27e868305361b94362867102de123456c4073881e0ef41df83c108660fa43f687eb103a20c403945bb8cea035c71e45218cea035c72e4127824e14842dd85ad01b603742d0840f00322a6c2f987f10bc225e44cdce870ce63a224bcc023026a152a3f8cb3918c626841618d208eab3b04350c6731d851a3e79686731e5d17ce00c840f1462125c2d7864f137a0f041dd843307d21fac41885f70be608ec36b886b0b821a0a2ddc5ad024e218429085a1021e103c00c85af0bd203747778a311536268433984c9004634447788de70bc23bb433587548a43049c77385ad0ff6315478d86731e3a402478c864f12da0c5468d83cd879e14744a9868f105a16e2093c5210b5a049a119c43d12c9049e09383cd0b4219dc33a80dd01b63b8c73785e104663b7a1e6c12701b6006420785a10cee19d41e68eaf183a1784755864f12f626f411d83cf10d60c5468143cd8032103c54d81570b4219dc33a89a1004608cc1e685e1026a388a1e6cd47195e0b0e4b683148467103c33b86750032193c4de83c1079a0eec21983e912d61c043f687eb0fe212ac40e88310f6e17cc2fb8329047608cc36e81fd03f221bc154820f20660a9c2dd82c30d41049e33a8127139514764a98993105a0b0428e43158fee298c1468314824f16b40ab86770cea00642d785a11ec2324c06d85e105fe3a6c7ae864f12da266c7068127077a0efc24188d908ba254425789c8824f037c2648497098a049c2e086830dca1b9c362844f02de0694343848f12f22b9407189089397037476849bd87361f643ed881d103e01ca290c6750a42037475945218cea26444de80190b5a103c4d0810f02ae19d454d80231462132468a85211bd9272624e86c30d0506f638381bc938f19d47534225859208924e1c6751d3526f606d8e789363035c4d247678ece3ac24d7c743013926b600789a0934b38d433a8e3c934719d468a4521826a19d4781864f12f614841208d8c8eab193c290842b1b0e095c3aa49a1879e007c523499b835a008c38e8fe30e421ee43d182ff04720b7412f820d05822a5408d49999dce264633a8efa9317129c1ce49879dca260e33a8ef492fb19d46f6497b8b92259e7f485f68a43031c29086470866259c12f870092ef0e3c38a4973835a0bfc38b44e38846138a4b8c9350c5d25be11f823481e31044078483f907e0b5a4b5cc2b1f363e121d8c0c70c8e259c0ff804d0092) (q (ReplayFast.packedGroup 6 0x1541fb85dd122b07940259045009123666388bd30b12166c231859707160de41ef8b79079218742ce8276913f0e2c1c08255085a16241fa88518bba219a300c01d1f1e24521fbc5890b22146c1fa43f3809208a41ee43138b4e0f82117c441075905361e089b6814b16240f081e30702166c2c8838b06f201e412c84290c0218240a683ef07e600bc117818306260bdc05286ca845f0374017838106f20c320a6c22f07020e2c03c82590c0216442cd8429047610240f381e107ee001420380ab01ba144c27c80d701b61ccc4288b65178e2fbc5e1814d05a5214644f8851171a2dac5b48b7106021e1a44fcba517322e7417f878687ef01e42c8859b08520e041bc80070caa0fdc573461d83ce078444f422f80f20e041c5825904a618241c381e703ca012c02481f5045e23643424607803200545ca43f5953e00ba140c2bd020901e603c8607049e2be41fa8add050200bc1c0837920da0c321fac61d0c0e093c03c8af907ea0d242d0461d8c0e01e41278af907ea404c3038079049e2be41fa861c8e8b2a2c5bd83c918e91cce007801916cd0fd61c0837907ea1794187802e8c3b166c303824f0c3a4004554461d8b36165c38683df0b120de48008469116216842d386ff15ca18745ec8b7b18ea11041e487328c3b166c2cb83df1516193c3a28a890c3a2c3a458c59b0b1211a42cb83df03ce078463e8b8317c60f2444fc9bf0e6622c404b889e8e67079c0f0873295cb166c2c484690b2e0f7c5ef8b7f18f232941e484410e89181e575840907020e2c12a84210c02181c5724aeb8b3616441f284270852093c300807915d52bbe2c481e703c2166c05480ab04ea1182575d01307ca165c2c483870b360e2c2d085a70b560f7423089fd15de08c41a48007070e0de410380db05990c462cb858903c20e042cd8379005e0c441864ae99f620fa2572c23b187e15dc61f901315c92b9e186802e95cb2de42cb859b07be31c41e4886d041e08444db8c868aef079c0f2857695c70a3c106835f02d92b7e1e3908c95b710447ce4ad9a07a054256ac4f905112b4e02d80b08b831aac2e084ef09412b462208622851f082c147820c950f17745434acf844209b4104444389e2110a564c1f50d152b0618283011d6128fe272853b02dd1ff62ee85e1147d1ece02a80570a3504ee1ad813b039d111e223826b0f661ff255dc59f0c152ae61bb82cc956316b4161476d8eda058a259c4b30945259e008871488f30b8c23c427384e626d24b0c9670469107e25b84a30942156c4b084ce87330e6420f4443820205421b4c36908852ab629983ef0a352aa63038b0495470e3c2db4a9585da04da548c4b90f811b8605486e10159124e249866e951b0d64149816c880b050400580ee8687167c1a18404888713942214a8587962f8205cc437017125864b08688950710441f545d187a22b4c2e84a818b4a168253fc05700ba35ea535c2bd03f503c600880f08d67005435941c18b4e0702050c5ad01411eee00587ba94cb27bc347435d8bca0d7218cc3850631196e02e865a94ab031c0264a5185ea06ac0c549c1997627046a643918b5a0b7c42f83910ce30a74338433b8bba404a14ac29506760962197c32f0619293637186ca90cb0f3c1088864949700d40364a4388a641da51bc3d90bad28ce24784e707bd28c62d382f6944f169c114820a8143051c1ec82290141287e22a83be94271b8c81147f3a07e1fcc1d44a11878e3c7a507c60b0c521b2a506c6e30c1927fe20a89fe8cb7179432d4a09847e189a503cc811dea26547a049ff8c9e231a4f9c1fb03fa086c12349df8b4e3db24edc0150e49272e13a81b6932b169c4ca49b18b4e2d524d0c2c1041e081a4bdc6e30c1523162c685f08b3316642ee85df1e39166679585e51e2d028610480a10099033e14d80ce8723117c462884704ea16641dd84e707220f8a368c6e316161b3432983770da124ee24883e2926b19742ea4905803224ea440c3570619219e371897b1615214e371868a86f706b41bd484d803e050408f47b1843e07e2295c00f10cd0f36372868a8763104411e884c863f10446ba40738b5a0ec4039801b0b42178c2f283cd01ba036c347823f063e19cc7438ec1060a228c11b8b191bf61e8c154885308aa28641dd83bf1a46139c24b89a103461a2218fc07307620f342d085e50bc61a3c06d801b000a3a244518dfd08aa23ec1dd83bf0fbe0c7a1e6c3b10b421794039801b01ba035c4ed864306290ec62d683cd01ae036c06e8073003607a449a8e430f621fec11f8881120a214c3178df31a360ec439f852b1f12364a49ac3cd01ae01cc00d8675126a190c72e49358cea272c1e6c5ad081e01cc00d823f126a28c43c88837092e0f3218fc3c109360c7c1cd490592a618ba1fdc7df0fea0fea44bc0d701b638b2441c023035a0486090871c8f0f008c0d688970e391dae5d985d2879b07cc1e685f88d7b005439041219fc60482319c5e5080d0b0e38682c28bb31764441431f881210020c9c0150d7904d60a383d9045204d410486330ba904d61ec82290412175402684931765049e27f83ea817f1a2405f868480e701cc06b8127026a169473086750ff104d606d81350326049c5aa80d71c6a0bdc33b8e3e832704d417b812701ae01cc3fc86771cc504d609380d701b601cc09a878717e6) (ReplayFast.packedGroup 6 0xa04442406583ce07840f189b3124a019444d4115812607840f2823711ee26cc08a87a28503078c0f288dd00ca23da0ffc26903031c8c11c416b804606b4595411582221c8205dc38106f20c3c01784f9012616240f081e30b22045405d818103fe0c4c3d98acd002a0a0462a816b17990a06049802f09f219dc64b8bef02d7104443e87f081770fdc0b5828103ce078c33b80bb17790a061fb8ba500ae01e20b5c3f7022a0e041bc830f005e13e404983f518da308c00a83050f0e2f340b58c51004e1c847ec87a317ee0b4c140823d1875094e17f865e822b094c56680d707020de4187802f0936037404981e103c607941fa8bf718da308c0c7830502290fd633b8675196d0456470892d022a25d21f0c23d046907fe0f081e303fd0c46018903683ff145402e81828253079c48a40938126256206ccb710cea2e2201ec7350079024e04980d901b604a41888ba48253036c06c802f07020de4094830d03c2078c1f041298b22166c0948061085207fc018809303ce315461d8bcd20e6104411e83f483ff04a401881f9043e04a401881f901b60364017809303c20e041bc81e5026e0c3462d812303fe2f34386878b16e104a606c802f03c2078c1c08379061a04a446c40b78e4602da019c1e703c2078c01987bf087628f403189568877024404a89f087e7006439242a1803607c206cc4f9012607840f283f301b2145462a8313179a0a8409c43f58aee2dc2150c4b901260a843e08c5080f3079c0f184db00f2020a1f9c38106f20c340498c230b1216441f983f50062146c62a8ba503c2078c2cd8591085210441a382411426317a1fac0930a2631b4049867318cd0fce1f9803100f2015c57b43f381260a8462880db09f207840f284db00ae014c09c8c5515222f321f1c38106f2144c017830d02521b22189c0590d91081601880888403165c0f3859b03ca0fcc1ef412987020de402e830c820b169c2d04097886e16d2049c6750126036c04b86770cea041425184a109f212e45c48cb70a26145c6498c330e1a1f046248be91f0e2ee417f83b0820b036c25b84a7012e19d40f381e103ca2e24601813700320b0409c870d092a312401782af05ea0a9c3dc87b50fba1e241ce870b03e1025e33a80db0126008400783c9012e129c0944097894212e4413409385423202019c1e703c200cc049810500d2226c04b88a6820b079c0f081e3111e025c446409383c2078c033809300ca2492019c03300ca22c2019c1e703c622b403488928063041401883f700b223ba018c10500661c340f4858903ce07841c0859b07160de40f283f5000a016402983e3061a09641a490110bba118437f85a706261b340578609040a080409b8a970e8a10ec3878b9900621044608443b83c2079421d88ff11da0464488443b88762af408a89ce8877045c08989ec87eb0414019838707020de43648aef061a16b415083e3005e168416684990d862b24105403183ce0794511890f0062230a1f1c381071616b47c3889e87c301640c143498b56301a082c10516ee0414477838707160de41668349200e402413b434986f20414477838b07c209dc1a48ff487c3165c2c4859b08c60de41c382cd00661c34565820d07c216ac1f188990b2e1624267859b08c60de41c382cd17a62f0c5e68be917c62a2421d43e38b12166c2318379070e0b346288bcf1902303c63e8933058a09a453b410580661c340f4838707020e2c1bc810507ea2b2c30e870f059a2f0c5a8900707c6303a30ec03307ea2b2c444870d0b12166c15084630b2e166c1f087450c3a19d45f448998e8a18721fac34907160de41fa827691130414002823b03c2079462a8c0b179a04e425c888904be08d43ce8f81054220846284889979a041460580330e1a2dc45658c5b0f170f8c1508c5087c7165c2c4859b07420f2c23183e10c390416019870d0b2e16241c3859b06f2043c16683e318aa2dc45e68c67020a2b2c8038c5b08c6133c62883e1079610e42608b00820b1c345b880050476097c1a4823504161e8c0fa8953020a2fda1f1c0330e1a0f8c33a800500661c3411d8b89190216b4803820b04be08d40fa87a3020a254c60143e3821e165c2c481e703c2166c1d08463099e22f41f1843919260b14260889887c7165c08785890742133c0f381e507c61e2c21d8b89186601545dc80b51112044c45d48bd8b2e043c2c483a1099e00140f381e516ca2fa416284c1120222f44c980311782286c0fa810492b3302c33a8c1c87eb0fd42d04933926631c45448c7c926710e42208c8e87eb16241c085910716301c2f082590f660fd2477c6c907ed236606c8182916307840f18959012224ca3b4c76901f522962d48c068d9307840f1838106f2037409886c8913f404412c478b835a0f8e0f088ef13a10c4e2cb859b20260c4a129c1e703c600140414033814a0e2c1c0825300c2095411d859703ce078c2cd81e50106015402983f70bba168401983e3009616b41ee43e3869217a42cb8589070e079c2cd838b04620f8c44f874508c618745e58b6517a62f645e7878b0422229405c8a24913f166c1c585a90cde1b8c55d403387160e0412980a503ce078c041805304aa01541fb85dd0b420d2411d89bf085a227c01984f90dc61b3417a85a511b222c45448fa907d92a2621b843d179d26fe0f381e30106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26d4165835f026d182630483c715c118264d48ec689af0524027804909220f72222c4150486111218fc40f063d06260c184d7031105e632284e302f1181e2538ba882131f7408445d989722cdc1ce459b89f22aca2cbc40f0c351646219840917a9162674d84cd1e71158625b8ba882133e9c5a541078212041a0e8c513094505ee1ad856102f607420f6c1ed0f2515de2c984e9021a11a22a9c37306fe09da2a1d04f051a0dcc13b44f1887a008c7ee44e386c21bea053ca49014e0da226dc4b714c10b662a9846f1045051616c86a48227044c168814489af0d540ea436d8a721224098433186620db21b4c47f06d1116e1968353025100be104820b03f607e41ac802e877319745e8419183220dbc09884c908b60ee224dc2110c56248223cc00f002a330a231c5a3126911861e38d18889f0f3c422443b85fe33ba0e1c2fb0aae0bfc18081c30bb21bca213c2ff06023b8a20bc4b709410fee11e8013162d074e1d9874a827704ec0e943f79c7209046af43f589ae066a1f1c4151b250e2e3d1877302c90e1e2088f1687030e046ce82ff1b090e0618283011af90de601a80c486d30a2c06143658fbe3f2c3ed8f7f047a20fa057c139027a13c405740d381a6052409c433d8a860cf40d2435d8e3608da017c02f13a90d2e0178a3e868700bc546433f805e0da218bc02f06850c4e0178478862300bc5714309805e27ca173c02f09c5092e0178994848f00bc4a84205805e113a100c02f06b9079e017833e82ff00bc0bf41e5805e091a0f1c02f04950786017872e808300bc02041c5805e0d920d3c02f062d0666017830882df00bc0e2416d805e069a098c02f02dd04a6017816c822b0f1c08a8001073a3e6c1f64115878e0ea443c87e48223005456f40d980b60d2a05dc0250ed102be1738154814b105c4b440938bca1e0c2898005080d024621c83e880cf177408240658b4a4042019c4370f9500be019802f0bbe404c032402f806600bc052859b0b22019a032c033005e02942cd859100ca019e218805709b5019601780a500ce01940fc4079828229043ab80ea80cb019c0178065012610243868b75135a087c63a406780ca30f40498033005e1084033820f174e0054204823d0d462dd400f8aa7148e1cec5254067974e024c017840903ce079416b823d0f2221b429583c100962dd2032c033005e108404980a503ce0794013806700f21c943f487df00ca066456b8093004e00bc204883d00fe3122032c033005e1084033807900ca0f2406c4079805e029400d8015001e2e840cc8b6080cf00cc0178421014a019c00d80150c0e3f945d040678126009c0178409148e1d142cd859707ba27f2032c093004e18f4017403380660fdc03284a70b36164401784270bba02942cb83870dc6168434182810c19019604880650e6616442cd802f085201e4029806700d1024601785910b3610a40f181e500f2001480a4069881229d2033c313012501962c8859b005e10a403c80550b2e079c0f2804b084e0fdc2ee812906760f72019c02f03ce078c2cd8591062210a2018c06902c900be017801b002a00cc0328607174200c47f2406583ce078c102403387c602ea017c0bb07c6079c0f18201005e00cc1028b9c806700bc0f381e3006202245d5809303ce078c04480bb03c204c45d48059094e2e445098023162a2ec2017c0bb005e104420a8c8b0062284a017c2010176024c0f381e1005e00c4019806502221c9438c87f51efe019c61383e9142610cc6168379015d019e0f081e300b204c2032c06700c900ce0f181e50702238a017c0bb022a00c450980310126008c38c8f7f00061ce40178c8b048208d4561809100c900be018809300461c943fa83e907d610cc27c8033005e097c17a818086f3090442e411586f22f4c0498031022a007c5b2870d07022f2c088823d00c90e060f381e511ee018c44341158e4a1fd41f58a1309f22f7c017824105ea04521bcc09303c2078c0f2893111c60444001873900de08ec509824117bd019e0f381e103c6019c49880631141019e0f381e103c601a4033888c850316fc355420184020a0405d803114260de47f289db0fea0e0456a8a828703078c0f28c8b187e064c54786fc86f300c40f1837917f6322c0c784150482252a1bcc9db0fea055c1c08379150613e457342818402079c0f18281006202245d587191efe08e412f87250fea079c0f18089017607841c58b91015e10cc6158a1317610e2e049823320062ed2140c1e703c60bfc01880891749080605d809303ce078c013801f00620224140820107162e9c5b0870d06760fd21c5c2f503c2078c20883470126007c013823d04820e2c5ba833b16fd0e2e3868c3d0676310a140c1e703c600c40448093003e07945d58b790e1a30fc11e806502220a02100c1e703c602ec1fd80310112024c00f80270b360e2c10087b10e1a2d845ba8411022a0e44120866f20422dfa100c1e703c600c40448093003e08045b08b6d082208f408a420187f6079c0f081e500960f04100843b07ea10441cd87db1efe1fbc1f48433154202ba1fac5ad03ce078c0188089070e0e041c5837917620fd480f443b867602ea1fdc0930046009c05d8bcf07f60cec5ef43fb8126008c00f8b650e1a2f2c0138bcf0b5a2f4c1fac8fb07f50c4e00f802316c90c3e27f87868503) (ReplayFast.packedGroup 6 0x2582333c26912860dec3ce466188821f52328c413031e00443b14649886e1f521dbc3c108660eda31fc027078e2e5a31dc457026118c633a8eb08c53169c31845c5860a21122e1c1ad02821d2c52045bf8e8e026a2b5c02317fd073e32481cf0ad60efa178c2f114d915de10685fd1572171a29ec2690a79159e33a8ed08abb19d476d423186ea08c22abc6510cd20eea29ec02312e514ce11f87bc8a3310f43de41f183e228643c84355800a031c4088355015113de5208757080913ce00283bf0ace02aa275c5070261139e253803683471a1434584ef034504be1ad812e89a3076c29487d0892710444d641f1842200340f84491804e19f220fc0d7083d121600e886486ff007c1bf447981ba14f2121c013048511be012870a88c313cc2bb445b801e18fa222c015088910a600486b087ef0f3c23043f586a60cba1f7c01511510d3e2d38afa838f0d3c0e3402d88fa00b21b1c0d706c50e5e00d84788717006449741a781b6069a1c4c45f16410db6276836c84e7169c3bd40e58b5609ca067c00f01c901162488045019d0dfe00c81410e890de6002827501610d360a087370eb61eec4d5811e865b157406e8aac86530bfc1c58238864f25546fb40a787920f1c05342db888210e47ab42d9872e3862168c2ff03010aee09b84ce856710542a241c78aae071a14fc4e7092204c214cc6e304f10a0633a8ce683bb0a7c24940f588722e5a079c3f7047a08fc6b240a58656075c29783f4806f1b8c2ee8683006e029414c80f30b4216fc24240f3806e029442983330dc61a0c1778299025203cc1ab85dd04f2077407a40f38bba1b8c36686f701e509e61b083530d9907762d584ea82e7339c33a8cda81eb00dc05288530dc61a0c17782990bba03ce2d085bf0cde164c35540a58dc61a0c05280f501e505c62b28978824b0d5419740f58bba17142d040f3814a1b8c34185dd01e6170c2d040f3936e0292020c3530081029637185dd0c16214c34182ef0d5620a4052809301e5029637188530d0620a417786ab0bba182c05286d307de03ce429803706661b8c34182ef01e6093c53082be814b0294371868310a60bbc355858306ae1bfc31d8c06814b1b8c341885305de1aac2c9858b1052177430580370f66029407a83ef085103d642986e30d060bbc01b85dd0c1620a435580a5012603ca052ca61014903ce2c585930851039e2c28428814b0ccc12782be80c702941c48119022e236a01bd0110bba1b8c30686830b7e00dc36980e70d9900de01b84b914c2284c42986e30d0617743068661065a16fc17782bf0b5614cc245866f053a01dc21485190c5100de2ee86e30c1a1a0c42982ef006e0a04808403794261774371860d09161a0c42986a7006e0dfc196866f05661b3201bc8530dc61a0c2ee860d0576198480886e30d0613a427984f70d4e134450985330bba1834245885305de17a435680e70d9a05cc01b8129090a0c4c22d866f06aa18540318b3d167e299c54e8b071232265c5978ac7140a0cac13d852f01e5018e09280f500c626744cf898111ca25344ad898f12d224dc194827b01e711bc16880f280c7076c0718911123a246c48b87030db20b64439403784f20a74149829f02e204940ee8b0914d2246c51788d5133a0b6c01b8063064e038c46841dd8e0a1b64437887110ea200c39684ad06f223944a6894512b6077419482db11960d344cf437981c6244447c888b11ea018c23e837882e32cf43da8b3f14ce28b454e8919132e1c1419482db069a2d340b8466185de17743d98b0b06ae0cb409486670cc21aac2c18866857721e450985dd0dc618342458683057614cc09884e914c104962948527133903d625687ff01ea21dc43986d9141604945a346298cde0ddc18640e78bba1b8c30680e70c521b4215dc85305761774371860d0d060bbc3d98b0b06ae04a433086fe90f3160c2ee86e30c1a1a0c42982ef05021682352c5270d4921762f2851307fd212e21e8a7d0eed21164a1826915461e72221c2ed088520fe0b7849c904700841e48437172d207603a80069023014c06386e08fe70f1c51c4079801601e23f8c5ad041114f628a805d0802114422484a3094a0624272853d026105260a4804a8a3f06c42f285130812101c2198bd4815702ac28f80ac8f7f25ac11f840f162a0e8c55747bd84d2288455b903e8f6b077c0ed8894811b36a411f8d88805b00b413e808d01851e2e0dd90890f151ece2ee8a4c8773168c1dc4793878e209a3c5c3c7123d01fe013807e84871054121884b073d17b621b8114810b016c1004083810617b40424423849e108c50942e785ce284a3b4c44b08051d2e7f1811c8bb317641d547458e6a00ea29cc53902610ce619c88d28e1b1c3439780050e661bea03ac0051fca0af425b807502151cce1258417857a25b425b881d082d1cbe00d800f1346344238dc64909491c3e20789068e1b154437d470b88821fca37dc019001e2722379c019002a003c65e46b1803a02d435887148d931294298c4a1077e120c2ae8531142a04c231fc3c90c7d1a9636e8a7909590d461b086fe86270cb418942e580ae08020f0c35103fa07ec17281e08bf310444a444b1882a09042fc436389620d8a351ca210882204407d4645882a1ef231ec43d08220fa2315c5ad041518762f290128c373b1402b8d7e86bf)) (q (ReplayFast.packedGroup 6 0x102443f40ef82d2295409f820f01de1e3c150455b847a156c1f041498cea36b2064c4b506c61bf406483db029101a62ee80370dc6129c034860a838b169443381c5077505c636581710da5252e43383ba92931c943fa841115062d1453a4195832a1a924a2c1b711fa0e0a49ccf871b2524de2668b308e0317745098a0d0812193438048cd8bba00dc37188cd0c1524d628b8b3112672c2c0b887b29263193431042998bba0a62497c6751ca524b61e4800d0e4a209c3ef84b9166e1c42494c4371161249633a8dd88e1719d46f944db85121c2c26d40af815e12821b5c41106d5247e3f28f7f144117862f08a80923b19d479c491b8cea3d1a48ccf190cea3d7248bcd1b0cea34d248acdf3122319d4706490f803218a22b1c01514fd0ed62b183b508d118a62f280050a3e18a2483c0150f25240617b805708a123fe11e889c91f319d473c48f7802a353a47ac0151b1923be204857081a712e40d580d291db10245098f008c5318a42d048e58e4a03e230bc5e50c2d1d1e3a38db091c719d46ac485d8a3e00143c181d10972129c3be8a750866102442e48e1894e00dc78f48dd8cea368a46dc6751d211146289860f0bca101c58683b508a2091a307c4c50c1d20fe50e86d48a7314e4267883e91b316ac76f48d58b5a3b32469c5ab1da9232e25b80368ecf232c4694509919618c429a85090ecd230e06d8f868dfb036c37e450991a6235400d850901b616ac43a8437118618fc7374509878e006c2d58875086e22c42fc80250a1123562d6892890ef19d4737450990ee19d428448d3939a3aea468c4a7022922e614488b909b5232e2d386309187036c33a87811cd522f633a8d0c91770f2445848b9897213e47d2465d8cba1832247c02719f10e262078a3485bf0e2416f848f10bd02f605e87db0fde2d8a458c8b50752129c3f284a30fde280a453c437110d227e7c08546910f1df45388fdc8f1710dc31f43ed94e20fb2318c6310f162212439c25f0aed1e2e31886a08a37132428d4471819611c2318c8730a6a18c47598ed720223b6c20788a71d9a02f43ee862e8a13360c7c38de2896b142425a4631a02221cc29a86310036227c4588887081e19d475d8e6b1d6e13043c548b1910e036c00d8109821218ba450c4370f0121ce43988a1110922b61148a36914321cc3504879803a19f2439c8a10ece14d480888731db63b3420788790fea1bc476048738b3a21cc29a90110cea3af475b840f086e0fa4454cfa70c5d22863b3853506762284453c9711db5228619d8535113f19d44b88ebc913704c41e883ba9133005c23d4895817a224e37887de911f3af43278ebe911b19dc6f246f1847e3f2c39386f11f99222e76e86771d79222676786771d6d221e33a8ebc910b3b8c33b8ec08123103c04846a18cea1a821ddc3bb077921e62ce8b631dbd21de6ef8f871af904ce266813290eb3b7c439c6751d7d118e11483d908c5138621984e08e230f2445945678b4e087c2e98a330e21146e43584a3006e146a020c21d0fee01041034531894e4232099c0db02650eee38d83ba826714c409945358ace3ae228dc5350a3505f67bc843702f9219e28484b290cb3ad43398eb290a7006431f483d847a004c58c40c18182012a29cc4810a7120ee26680db093d010e021883b1ea210e479f483b888210f479948298cee3db2401c23d00262d0a3ffc67719d11c6e2628204855b1c1c1568b9287ab0f5438d47d5896e041a09dc23f047a365a09cc13b02711f46250813b015d0cfe251833f09491e5e20982410f2e004c3c8835d0e7e3e9c037815d07d51ef63de830105fe3b723decf2b060a3af231dc7b30ad221420a7d03d029d112e225863a88f3017428a8401026611e23dacd310282395a27ac0db015d0bbe19986ab06fa0bbc45c43338d120ccc3414337866e0bfc1828f12866f3adc1808ece86670cdc3744259866609621c6c4f5020d079e24483dc81a3016c27581310802079c1c680dd01a1143606e850c88f3115423c479f80b602ac14f83ba8eff08fc1ae432f86ae0cba2adc7a30e7e3e22068c0ab01a22df41bb8b2687ff156c2b183fe8ed3016c3b4477b84be09ca0cdc77f03351bf6098816f09961292338cb631f3e3de21a9c7f506a517362d686c88a1b017428a8316891f17343384453802a105437e441d882a01ee03d839a82ff09042e44179891e114c0bf8b210b0a402422985a90bc605e20bfc41d02fe128a275c50d09d510760bf850d0a0e1dea20cc41d08311dee09884c50941106620c8130891f114c2d485e30776290c264849506da0ffa0bcc48f02f11d8e0c7872b802a1cac1cd46fd9826067a0bfc00502fd1a5e15786fc8433086410d81288613086410d8309057204a2316c23d1f961c9c3164089831a022201ac23d08220f8400987a30f361cfc3ee878900da20f401a81ee8a5f076c2978a72835308fc3cf4103820606a2148c4b90f0503d601280f4813f19d46db404f809e012404f82910d2d1d2e01284411076250a3a3c6751b291d1602e80dd04011c2e25c84f90f81135e1b184d683b307640ed816289ef007c204801b1f1a13dc03c823b072606341bf86f78166022236cc41112720b5a368c20f04be1fc2358c23d046d19f638c87250fde0d4e3ef8b4a861b0d4c2a9830c8707176c1c1466f887a09a47e946698482) (ReplayFast.packedGroup 6 0x12dc14482bd0672042a318c00f002a333a2e2c0350b8a16dc00d8e708b8b00d4318863d07ca006c7768ef11dde10f400a8d8720ae1714284463d806a18c41f2801b0cee3c1421e80151b1e415c29e85088c6300d4318801b0a4118c601a83e5003600541a485e120ae14240d682ff0cea3c1c78084ff0e1d178633b8d8e8b5f3b5c3278eda8b4b0b74753442d8ce639ea1bdc2dd1e3d0996108890483130cec6cb40358b5a0624099803506f64044132842d1bea37346fb82c3081e26b466d442d84ca16b4099842d058615d433a8dd919ce136620789ac885b16b4808895484cb099426c85ad02660b0c21682dc89b316b409990111d06008c54d84112012365c793905704663af2132d0090b5a04cc26c82c304ca0b7226cc5ad202204cc4e380230e4a1fd433a8f6f0c7a08cc6db90571db50dee0c4833b06f613646f386651bed13661bd833b12aa19d43328dec86f716b419d813306f6402426c85a50cca39c22d2c02305b913662d6813307ca3a0c7938023153610446cb823320ae18c21bdc5ad067604cc804867506f63a9c3328e7886f7008c16e80230e4a1fd449187910e2a16b419d867507ca3dbc78084f10c7a13e46db82891cca195c107820b0412415c160825f06f61422226c2dd1edd0ede33a8f648313157c0c483b70899119e099899a889b16b4099802313350fe62c18466876f062401183318b5a0bee09985b683131c943fa85ad02660b740c481c1069229943bb895b03fe1d5435f905709b106262d682dd02662a6c33a8677082206246dd8eaf20ae08cc77141c19e5619cc79441a79e5a301c79441898b5a19dc7ba8c071ee500d61258034821b1fd43ef83e9076e0e6a02ac40f145500d62d7803500ca04d40d3810d00aa06240e08dcb19f6218443c41c1821a01540c48065026a19ec16e418980ca3baa02ac10d00aa199403281a71d050156332810d00ca37dc0868065026a0f940d385a50b5e008c38e8a9b0eae104402a87670466178479340559752145c06e8b31094e132468f8d97209a0154723818902820634076410d80ca04d40d3810d0382372c67d8e77003a0b720e0c10d00ca069c33281350d5a16946808dd5003a1c6454d859d1ff2103475281ff04d210f41fc82ff05f6137c04e410d80ca04d42d2810d0cea1b6c780410d87ca069c2d285af0cca07043b381cf021a01944aa410d85fe01942d28023046606b408687870e322a6c22683e71ff2102420880990b3a02cc1988db48f7f08fc3c887a303de20d44b741c1966212e406e8065026a07046718e1b003e0b144a489931aae41346e341c1834e07045d484a700ca1694011887d0e421f7c3c888b307821a1c2d085610ffa26dc107865712b91b6e207807306a62a6c43e88f08acf03f42b3452f865614ba0f6c28b03d900e600f80388d83005436d46658b5a25c220ec0150839121600a84848b8700742e144618b06118216fc5ad05bd184e00d86c0826b169c09a4103866a040a1a6c01f0699173e00d87be8adf003c41144b389661b242a7c4c510fd152627f8fdc89b33cbc31e8d9c87b325f46f3430f803e0b76039867c855b169445642ab8ce63a1a132c0230c2509860c88dee8343068477841918ce637b201ac50b006a0f940c8876704c2099477f8deb10e639d2132c2650cee3a8a132c56f05fe008c18782330e423dac3d1834911223d9a130c2610cca152417f830f034109862d681cf04c2099433b8dda84cb16b433b89711d52099400e8d0507b208a451382730bae0ba45a9426585fe07fc1a48eac84c304ac2a7810d85fe008c39081ad0e2a0b443dc82dd0eb6097c13282610cea076c3f890070582220c3d5811b09721364155810d055a173c4f24191806a06442c7467b804623c2332c6771cf5068633a8f06832300d40c881a10ba319dc33a8f6c8343185423181a10ba2184e33a8d03003a37622e8c023003e1ffa2dbc6770cea3aba0d0c36f0c2a03742d683e50e421e4454084b30bce1734264813107a217443328ab5136e10cc217820f1fba13e4251867b0c2608ec5524191832216b433b8f6b12e20d247b34191896629942d681a1032112ce06e84b2806b00d4285c0db099b13342e64035806a3ba46f38e711de2008c4398eb11dde142c776843d04d225dc2db450b81ba16940d081910967142c259403587ca00d43b389590a96256e21e8269046627a474449598a9616b44ac88731e5e25c41a48f2a92b316b4742897106923a0a439c305061d00d601a861512b210b4231887292b30374825854b04d2256433983fb1b3525661fd8d9c8c4b34943398d22806b16b401a842d0c4a0684439ce81004637d2216c42d19b6008c67e442d803a007c6e640358b5a00d421686259e42118e0e08a27152609ca216c9dd0343118c09a403594ca16b40d0842d006a3472216c7210f221e8c216813b046a1b440f741a1834218940c88f228c4b29940c88624806b365443980348343015406e85810342142c0c44957833e39da462c00b1a2121ee41b88ae83cf21ec29681e7118a0f72370c2ff0a1113f6063850306ea0df437088fd09f900e60a0803892a73e1c6c849379cfe24dc78447a58f4a02c24a8cf871b2925367c38d9a8d2b1a54296489b81b639f243fc5a50992226a3c7c23d082241f2369cf0f00ca3c9a305c41115350a862088d9682d3))) (q (q (ReplayFast.packedGroup 6 0x1162db899a806b032c2d6803508ce032c2d682fb006b032c14a81cf110a0114558803502f2073c3868023020e01cc1888f6f04623ca2083c045156200d406582950e1a092c2d684bf020e08341de898902b613b4219849f09f205aa083c5ad020e0ef44c4858b09da0e32083c70d10fa1f7c2d6810f0972131412a81530866041a0e7c295019600d40bc8045156211dc37c824b0b5a0bc41c08361077a26240ad84830782162c2308433039e0c441e841cf821e2ac437d85ad039e04ac0d6825510fa1cc43ef825f200e17f41668373034a0a5c0b584f9050a1a4c4f2815d12790a5e0028c01052d0f46039888a87030d842e6416b835a1e1c0b583810852063c21d436181960a54350820d8972011455882f1006a05e406585ad0df6092c12a887d110610cc3ef82c10d0e26e410683c10b1a154c2d085df0dd2262c43542f18e660112083c68713720f042c6898b020d0a5601a811f81ba047a0a9c2f102a5032e01a8513120217940bc80450b421144002878303a224cc0b8868103f60a540fe4035819600d470680cb006a1c2a1a8c1931b55032e022824b01950d2e82b853483ab16847f28a6b096e0a243618ac88197075401a80cb0695075680480cb03aa00d41a5cf610cee3c6a0eac0cb0b5a011401a83a103aa0b0c2c48d351ea63c6c7ae8023001e08c406783318c0e14d2065c3312012032a0eac5ad058616b40ea815a81970cc428580350196011435680350cea3c6478a85ad0586404c68d8599079e01cc13484530b9a105c6c984b91c86415c2e18534866300d433986751e390aae1828942851f00546c7413388920f443434045808a16a40998035008a05e41478ee71cfe00d40bc8df300460aaa194c59d1e290aae0bc801b0b521c8431788a51e2d0a3e0228179006a244433b828f008a00d480481790b5204cc74e428f808a0a3c01a817913210a3e02280350036008c0bc85a90cea1c8431788a51eb1066633b8f5e823f11e428a85cd2026128c26483f106da1a1a022c199008a047c2908a65006a0a3c1558073062237da155c2ab065201cc188884e8653008c00d80dd04d219cc05b8ec0855701cc2cc9012851f195425f80070abe16b414783290556137483783c107fa19cc41d8d9b094e0d9445943298b5a04cc744428f80460a3c134801b016e1d52147cd9d003623fa08fc11f008a0cc208fc0450abe01140cc86770046047c06b80dd051e3c1475a8e3f003208c2147c28f00e63dc4188c5df20250a3e06e8023003601cc80985df0f7a07fa118c2ff03fd047e2d68655097e08c47828f07023e3ad2118c2310cea3dd2118c01b0cea23fc6dd4199808a0662110c30103fd066601a813f93a603fe33b86751ec1023633b8e0e81133a7433b8e7e808b187402280350112037406d85090f0a404c2ee813f03320884011889d04d2023416883fb1dcd022601a8915000e173402280350742017c04485890cea24da044cba9094e16b4022803500460cec0448d8903263be2044c78500461c84044862f1ead022613480230f0a22741fd808c808b240404480dd0a12036c06b8005006a404c2ee813f0332088407f8044844301cc7054045808a13844b2419980e63d5a09fc0731d2d01162d6888304aa0b04219828f0c56083434380450aa61502044c089120200d482b813f122a14242e684c9098a12e42d68133006a0e841188221110609541608433041a2ebc343830d06c20f440cc4255910624343984231897216b401a83a10aee088444182c1051e18ac1188bae827f240482b85090b5a04cc2e68089006a0e8411089150b9a132426284b920ae16b40d6802311061c54160875b041a04741868351027e11c40ccc19902de0d2c36742218b12032e33a8e7e811313342e684c509921c340658088842f0bc410b40cb896e219c09883d301960302044c0351202415c284870d0b9a132425c8199094613e419d8088823f0bfc1628666811316b41fc846307a6032c238868714f6013409f8433085e0884188811f041a097c2a9825501120ca208fc2c1059a047c1b9818d0e9d0fe600d8de8823f047c74b8e991d2a14cc739411f800206b43b6811e867310b473c41d589060fe44c4404b809633bc0068e348097005c4624035806a1cbc02581d515621a320eac72f156200d4025867502db006c31a40ff803600644d2404b809603fc085c10b1fc903fe31e804b806a05b424080d70e5e0ce480484b507ca16b42e6813309721314264813107a61a1c21984870096013453d813f0442075407f83110a11120600d8de68623000400d8eed1ce206b4134811d0ef215aa0b6c0d70e5e0ce425a803507ca16b42e68133098a132409883d30d0e121c240804b009a29ec09f822103aa03fc284816d003625f20b6c0d70b9a12e400d88f90d0e10cc00081ad023a1d747fc809d04be401c166902905fe17cc1ca89d881ff2ea428b816d01fe06120eac1d50ea60dcc188453d887a14f2397c0350df61cbc399c0d70e651cbe39780348ecf006c54c470f803600646e043398a160ce236dc01b001e344219cc3390abd1afe00c80151a99042e06b810b000d171600d88f68673171455883388cf700546cd4339867200d433d800f1a4919ee19c80350ce6195e0078d228673171401a833900320c5431ec0d710390ce633b80350cea00546dd410b81ae) (ReplayFast.packedGroup 6 0x3de7d3882481030014063824f14ae22fc0408425066a03dc0d2411b8c9e19a2086c40f04ae10ac52e4107802a22aa029c053006d00ae285802a81e7063c03c40ed89fe0c143a840d1906e17da065c55102d902de0db84e3077102a600a894881070064208823d11cd01ce2e08a5e80cb005456d4053892a24ca027c933094900e614e8652806b08ac0fc402b806a013c015845f13960b7a015c04f005601940398f191d0a16b401a83a10072020c75f8d210e1a007c55382dd0ede1fbc3698f2f060a13fc05b87cb1506059c12f84331b3206ac02980b080cb00ac4fd804f00e600ac01a80830e1a19d46a38f5d003e19dc22680651ee9020e1568273144e1aa4050404f8b5a00d4041805b08aa287c08f868709921e7c283804f0801020e01a83910056020c78c8f21005600d40548f2706762992054ce85081e19944d68eed01523482041c035072200ac4fd8035072200ac0418a64815316b410e8a6304160b1c050c2710599020e01a83910b5a0cec04181d515621bec33a8f5d1a8e007c2264083867600d41c886751eba3dbc3328f0280e70dbc2d6803508aa287c09981470992034201cc0dd096600d2015c073007200ac3aa4039807200ac04180731cd5020e01c802b10ee01ce8368034807300ac04180390c2a00d4836861d0b5a00d429a8ebb20223af44478073081e3e1c6be8015048201ec1e0894a807300ac01c80838c3a00d404180dd0389020e4d88508807300ac33a803520da18742d680350a1214d476b90111db616bc039840f1f0e26b46c18d0d0482298c12f89608057020c0158039008900ae0418039006a028473f802b00ca3a0c03981c480573a0430a85ad006a0cec741855700e6193c332840f0d92219c73884c509920eec098829f03aa0f041e98489119e1bec10b8a47005633f2050c035014201940e2867500e63a9a050c6150b5a00d419d85570cea3a6c7508ea700e61994207864f0d92219c73c84c509920eec098829f03aa0f4c24488cf0df6169410b8d03005700ac489408382ae16b401a805b08aa287c34384c509921e7c2c6850701a210040a3804f86da14fc43540398b5a00d402780390106028478d8f3109fe2ac432b8d23003e02dc7ee825f08662b2c803815b0d0e27dc262893a814319dc2d682c30e1a352c00f852b0e2a0b443d1873704be172456587f104763db410789051fca39a2041c673006a013c01c85ad0cea185478e85a11562179c692870d01e6007c7c380770e2a035c4d8820f0e6e39344828f248073013c01a80a1000a035c01c816d01063bbc78d8f3109fe0c141d88d9b0152348c00f8aa7016e3f743b7825f08661e92054c1570b5a031c27986470866204412f89e88107035c0b685870cee0bfc06b800502ae16b401a8e69026a05e415780c7163213cc11d810d010214dc1264039809e19d428e804f014219d433980d70d1a00140ab85ad006a393478e81070106349400f852b1482050438a8a9b0f463f8c39b84f7023606ac0658239046e097c0f580a9016600e2065ca410eae050400f815702be05647ee80ed08660e4c06584f28237046c34c811c8107035c00285ad006a031c279810d065a020a086c0d7006a183c2968205075e253a050c04f006a02840868eef1e363cc427f8305076225320bccf611a9639a400f82af09ee2a6a086c0351f0e04340b6858702d719dc09ac2ff1b7639a411e8712821b00d47c3858705fe19dc7b08dbb15aa0ec2050c04f0cea0282083c68d1de216b47268d9d08221b64368855a814316b401a8f8701421c344e980f38ce634946ce801f0c15028601a8f87014214740ab89d30ce6199400d85ad1e563674208862d06ca0e7c08684a70a35032e059837e809f055c2d680cb01e64044027800513622ac409a86fb00e6350c7ac8e651eca007c1e78493019e26b438a834d06fe041c6db4135956226c400285ad2022055c37d80730cea347c78b882b1e3e007c1e78493019e26b438a834d06fe0624083c4a7081212e405980830939013e2d680f32022032c01a8f870d92085c02786f3020e04d478d8d23061e3ca209ac0350b5a1b2426481c510ce1c6c1dd829f078204d400f82d104be27dc80341359a8634f409a8cce820f1bcc01a81c510ce0eec1e0867502d6007c55387250fde1f7c08389ad06f63c52083c10707c63c5a0b5cd1f198a347409ac2410c9e1072027ca63043a013c00340f3819603cc80985dd02ae16b409a876700e605ac7808f591e52350c732801f055e1a5c54d84f71b6d05ae0398767202617742d680350cea347c78b882b1dd6007c38a8a9b0e6e10440c484f7055209941bd836f02d60efc241845d048d05ae01a8497079a153a0a9c2af0c6d04d680985dd0b5a00d409a8153077e0ef4241845d07ae091a0a9c0350992125c43586e50e360eec14f84f2820f2d2c15040f3806a16b436484c9098a032c0ab81c50676219c38d83bb02620a7c1e980ab0aee1d9c029825f01e6041c00f8d151a6a19946a141078e320b447bf8eef07c2366a079c035038a0cec2d6886707761b2426284c902620f4c2bb825f02ae1c6c14f80ab00a6032c3b380f3003e19d468f8d1b0cca3442079c6750e321cec7bf8235027603cc6c38eeb0ca23b9a065c1570b5a00d406b84b51f0e1b241dd84c5099204c41e981530fa900d601a80cb0abd)) (q (ReplayFast.packedGroup 6 0xafc78b802b1e1208fc0988f15078e0d8478c885f041e21b47c383e286c308fc327841d127104c611f83611a363e1c13982291b26097c20a8453026225821b0c02b1e120c5e010892c852b0f240108294857f02b40a986751eb219d400d802b1e7208fc15f850905fe1904178862706ba0abc0108e9b041e397448b80c909ad0afe33a85611752397425382af20fa10540d2cf871b590566056899902a700ac2f285130e8a021402d81b101b20a243198b0d01b6115c29c84af093a05c427486e70d120afc1ba86ff165902b6056813f01b3036456e40ad82b2054c09f85a70b3e006c015805b0a1a02b406d81a5040a19cc177cf111e46073c743420580363c947898e89039f009c47241a581b6006c01586750cee16dc3aa820514123dca056c50d00b6167c00d83170a0e069425384b7095e112c2758403039e10242468857015a1d543ed825f02d63dfc09d823482d719d40b541a5834a12820a9c13f02b2006c56e85a102a6036c00d802b05dd054e06e80d70eaa19d433b831505fe054c7b942ef86c219cc7888f2905de3a1a1b0c01b0b323c4c74482ef804e072a0d2c1a505dd0566015816d02b10d3600b88a0868b10dc542433f886618fa19dc0211a0105a601b8a13094e05a219cc62d08221d6219ac02700261bd2199c01b0c5a0daa196c8af11922d8a07bc01301ed0c4617a820f04be0c3e543820685f722a461541cb8e421efa0bbc5ab04ea05da0e4cf0b089e126a0bbc1c9039504be25387108243009c0904087800a0c14169808702c9036613a85ab108e036422c85e315a605dc325812e85e31c8c2e442e9882a116a16fc415148d04862608781142e048216ec0c70a050b1e01080271a090a6e42f85ab04ea01642e38577053625fa156c23f11220b4c79842a18e3e213214fc3c900fd081678886771e99062e513822904e6081417483db0ed5060e1e383c91a6105d60c5817503050a76304839a852f250420787db0fde0faa147c01d03fd0986015898284ab05b4015898684a713fc54187751f85062600f8188849b009c3924247878e1762106c18f08221caa0e7c41b0ed1071628a833e834b13a419941918d8e11a20bec4150ec505b60698261038a035c0b688610d1a009c31487251dce1fa43248eee82db035c356817d004e064433a8c4b188e05b431386290e4a08ec77d87f502c223b45b1419181ba035c284890f1c5d05f606d88f882c310dc33a80270c4e0b44392877d1fba2e5c57482671086135425e84fb08ea17bc3d341578cea032a069c0d31dda279c069c0d3048e06440b0824d034a055c134843707ca094c00a817d1b0e415c28481ad0ad61a443a18395041905f613483e503aa073c25285090972415c3a589a702fa0bd420786eb1622362a0abc3e51ce2055c0e7850884a70694453424d834a229c45c870e848f034c0b0810f03220f941ec802502ae142412381cf11721a320e7c1d505fe073a123c0d3004a229a0abc269004a1ab421b8157166212e43a58fa50ce23de40be8345081a1f9426f860283ab0f9427c85170dc219ba0c8c161032200942af419181a6058445388b900321a3471f83010499058606981d502c2091c7c3825300020642129c8a7004e35bc2088b630fd61fd43eb8727037639d413985a72022097c4ab42479f0e091c14780152049091e12380270671091e4a485e11b0d05860b088a704573e1c1cb421780420f2449441d581a607541308f87042e361c00a841116c61fac3fa87d70e4e06ec77482730b4e097c808819f1dd5085e7c3812307ca1424045843705fe19d447a821708222d8c51a87eb04be1f5c13981bb1df90756069870d03aa19d42b78d1483ab10dc0ad8d10832322e4309415b8042221a069c99901a6056c56e801503220b9410085630b8a361c1298d6e83232b7432a819106720754560865f10c9075675a82531de106466f786770901056e0698add02b606940ea8191052e1e0c25c81eb104e379c6ee83c705a21dec6f541d58a2a075453781ea83ab017412a41cf845612920adc0d315ba06940e7815b048e1e0c25c81eb03aa209a123c677052d064656081ff0321073e0d2805d0a2a080425284a30972129c0e78221879242320d0c3c9026b129414284a281a704d4000800f0032068468987851c6e1ea47c385091bd2034c17f8ee681a709a422080d283432b7400a8655097e17146c38d7b05fe3634123874b05220a3a09ac1351dce264409ac1a1026a0a741108296853b1e0c25c81eb07b10a5e7788eb51bde00941184135897e01747e0805d0402145409a82218ce63bbc6f68025044104d66c78def1c7e0094220826912ce06043a18134852b2cc45d48285897214c2130c58f0a4109561008260849b38f46e08247888221120d0c1a10ce619dc77741a1810a0682115c4b90e95085e6c68f871bd908363f68b62840b289c17485a70452175a0f5c0250c09034e38b80d30e9507561e48cd8839f345c66c82211a21056e6888de70792056a0e2c9e71dd906ae7fe809a834b00940138dca83131d84004872282f3110405d41618042009c67d415f888218820adc441172d056677b86731de9053601083cb104d051e253819c81ef03dc3df413594a20272099c4090e321dbc7fc81ad0f0e05841f3818d0dee0262098c64d0299047e20880e0823b093c03b822b0ca5) (ReplayFast.packedGroup 6 0x130411140ef8c922d8c2078f2881a72ce4427840f01ed0326006800502ae016402d800d200605b402583e501ba1424064806701b6035c015867501a63aac7338027066a00dc03482af1b72129c52780ee81a7036c06b843701a6009c3be8b971fba12e41e084f9093a1a5433a83350c7e36c2069c6751c5a05a417f82af04762c62064c05900b60034801816d00960f9406e850901b6035c33a80ad08f61e4406480d701b619d4056847b0f46009c21b877d172e3f7425c83c109f2127434a867511220cd46db40a18b4e09cc513818b0141032673385731edd02b675386431c59012e02d800d2006016406d80d7015a15fc02587151f0203246918d210c9233f2064c56f1e5a0a7c59c40ad80b60034801816d00b20f9406e850901b6035c3b380ad00ce19d40648d3d1a061e2c6a340c980421c5439b856f1d56399c1328f68815b1d9c0b6867502b63dbc2b78d42801b016c8018059005602b40648ee500b60f944a9906d0a12003478680371196129c0418e40801b00ac05680c9001a254c02c8d191f0e10441f2906d0a123b9411e80130bd20d4c3cb825708561d04393862d041e1b0432886b107c2169c0c6815d1c820bd412f834714b6001c26b817b040d0036064802b015a3c3c772805b00b20f940068f0d00ce24d401b88cb1e16113c28484a7095e390402782110372020c287823b05ce3642006c02b001a07241a985a711f5032602d900301923e1c056805b00b20f94069906d0a12006c0ac81a51b323c9c11e80671e42232c1e3820d1c9106967c3801b02b210dc0d28d9700ce00dc6ca8115894e013c27c8114834b3e1c00d8159086e069420883ef017a23820d2c5a706710566207802b01ee36643cb8353041e1d04126862d1f163a142d384d71c9103de11f8029086e2d8c8028a290fd60bf417c825f04c61e24418827303de07cc4578fed05aa31643e640c980b6400c02c80ad00b6034c11580f70192019c0ac8061009e13e40d384370349069e18b8d20834b2544468803682d7008422783a882b305646908d991e42104411e857882b3056410b816b1a3903de11580591f0e103c07b8d9902b3085c66240f781ee116c69040f7886e2d8c07b87eb0b4e1f5c35982171a39032679382171a3d02b602d805907ca00ac05686751dea3e1c6d180c905460bfc3c786070a1103260158675107a0ec415784f90512394a056c05b2006016c02c80d3015a01641f2805b20da142400d8f870cea03240338675006e129c02784f915b636e42f68db081933e1c06481771ede36dc0b58f6481930bfc0158273144e097c16082390f421c9c3db87ab05520abc0ac80c9083d05661a98e64815b034c33a83e520da1424115815902ee02b401b84a7009e13e418b8d470bda34f20bbc8910e4e0d4a0adc23f0c820bc4157802119ed056603385a705fe3e1c0ac40ad9ede02b46a1415982b2083c104825f030200846678d471a8610dc07b415986ba1dfc11e8db6815b10dc006815a80b7016c015815300b6148402c83e5015a037428480db01ae05dc30a82750b56211c42f830b041e0d6c1bc843300360694339830502b1069679887811d1105de5328177006619cc3fa8e4b1d0e005c12641779e623cbc726834d1d1102b602d802b015a054e78986731e2102b602d852100b20f940a98f8702ea299442f906d0692083c28481770ce619ec05641779b3a1e5c795417582ea19cc791816b1b3505d67928d9d02d7104405e41598efe069a0a9c05b0a4201642d381531f0e09cc13a8a65086e056433983391b35056619c8d9c82a7169c02d852100b20f940a9885f0692083c836850902b219cc1828d231e5200343bf41599a4a3cac00680210395054e02d805914ca08ac0a98673042e348a0a9c2171a4902b6182813b06b9016e02c83e500b6037428480db01ae00142c7802b015a19d433b83150b6e17447a68017055e009c44c81f102d63e443d18d4b041e13f2056c0db01ae00ac2d386750cee0c542db8f4d002e0abc0e6405b8b1e016c42f820f0cea19dc1a48f7320da109c0d4405b8b1e016401586750cee27bc7a68437015a17441e385f900b503663788352815b19d433b802b1e9a27bc21b85a70672016e7c38dba80b300ac056805b01b2019c02c8f091e363b9c78a81530ff6218c01384c1002e1e4a0a9c0ad00b6036403380591dce3c540158f09069200dc37184a7078e22cc3ed87df1efe3f2c7c38d93047a1ac416b8311046901660a980ad01b2019c02d802b00b2035c06e80db0a1219d479c8f531cba3a6c17f8037002e0abc01381f1066a12640c08d351b5a2c2c12f835480b302b402d80d902a601642848675119600dc72e84a7055e0c840d24059815a0364033851700b224d413a85ab108e05dc14d85fd159e05d20a9c0ad00b6264206cc0ad027e016e02d80d902a6144c31d863282a7054c56e82050056006c06d85df00b627d42d382ef0056016c2ef80db02b1081656e815300b6073e2ef85a101b6177c0158675019619dc4ef8eaf039e3d320acc6730409054e06c82548263260c0b68ee4815b00ac0568153026200148018159057e3c2478b8f1b0ff6218c00b8027047e000c44c87890f4607bc11a820f04be081c1608120857f00ac05681532006056406e850901ae19d47ac8e5d002e190a0acc16d1de504c6056815302b2)))) (q (q (q (ReplayFast.packedGroup 6 0x1fd43f4811f021204341e480f502b10436490810d06523c6208fc0251a3610e45748fdd1856102427c8d1f14262c2c19787b28173004c01980b9023e04c62f587e9026204240e083490d1d04c62ff87a30f22009411f892105a63c942d381ca823f17ac3f4802514620e84227816b104e10cc25c8092817317fc3d185eb0fd2009408f8d2505a608fc05c8d1e823f0e842f28a311a3a0fdc47283ab000a0a42086c43907920152078cf17018e3caa05cc5ff0f46177c012823b047a331402b81b3084223942898d1d1a4a0e0c1558d208157009422082690b7e2882047c1d1050a1e0a01ec0f91e4100ce00d8013074203c40198509111a335c51885131bc20a246df89471f6a051a019c0f1002602ac04782ff0e4a1c647bf8891006600f4046810d069215bc4f0403d905e1fa41d08911100600f480180b900ce010c2a340b98ade3862019c7250fea337c671834905e2339411d8b63006610245098ce8807b0f2c1088a85007a02e42de40ab81e2004c09880ab002604c438c8f7f0ffe055c08f892c82af224408641318a260a2409880270042335466980db055e074417284a7064232ea098c5130e4a1c643ef8f7f1122055c22d81310e21055e6718cd303661a5c65d40ab8cee02aa086c6771c3903c60098025021a142439285ff0fea1e8c3dc82311122055c21c8fdd018e0bc427c823b0512056c078834902d23522078ccf3055e03c20adc7e90a8d055e2ff87a31122009411887250fbe05640ab823103310566801812e82af0d2433b8f5a825f3d5c699812f006d0436009810d004a0e8439280030fd21f7c3c481470cee343c0848ee10bc60d240828edd12423b620a3ca310c120a7445981318812051a086c013004a1c942ff87df0462043438884a701de116c204819d004a1e8c4488677125a3dc408fc005039d046e289863b1266024a086c5ff004a08c408640e19a82177c070410d8f4622443dc80f1055e03bc67a8d41119619dc6a441098882151a078c0f104be0b42078c7ab13423e42077c5ab205d038607c81051a75032e0108cd4818f10e43e540ab804a0084674408f80420a02009c02b011e004c0a940178cee005a047c6770056004c00bc6751e99004e00b801300563b9200bc013005637c400d80170b4e28c478480671e1a02ac0844017a00600ac0098df11e16023c78480c7002e3c32063c01b047e14640558f0f06a616ac47d4017802e3c3a047c013005637c40478f0d0a2606cc6c88349047a006c787889d1136013a047c01b01560744172808f094e364478784150b560d941cf40ab9136400c4518f0e811f08fc78582690c9e258425f84151b21020e20a80ca80e708fc51040138056004c4c140178bba10f4134870104762884070879d08120e3c498897a802700ac2bd80ab0056004c06e90030a120bfc00b90030cea3d2c06d853d1d21005e79b80d701b6250c7278e8b0f46005c49140138026415c01580ab00e6019c28486751e72006c0bb8f4680e7400c0099057005602ac00980730a120bfc0418f3f00860754134853d146a1294746840f0996214479e408385fe020c0698269087a19bc38084f904a22c2c44087b28107020c7a288910e4e006c1a94083887a14cc48d4073815600ac48e4013810602ac0158013011e019c2ce8072811f169c11e801b00ce095c2158f35082a16742328f3714b209a40e5808f0a89004e01580ab00260d2401b86e3018e24d4154850905fe20f2009d0030036095c215801300e708f4039811f1e8901ce20980e101a5004e11e8f351e66004c20a80cb1e6e16ac0e5862d00461f7c41c8e8b073617dc11285b100e5032e134811a815700ac4c185e501de001401585a101e219d406580d701ba144c72988d503660abc05540f181de400c2f280050056144c0d88633161a18ec0c840ef8056260c01582e505ee16ac289874503a21e0c14484a7126619d446a8f471b4623a472940c78d0a068c27786ab05e6081c1ba838504ed004e0098d271e66007439a84848143008c00f8cdc810700ac46e405b8cee3a4a02ccd930bbe365a025c677058d0036015805907ca016c00680d701ba400c284804b0262031c44d80a100ce3c2c0778d190056177406b8e412006001401b86e3094e126436580830c7621442b6846b1b2103be0158e41002e007c38a873704c90286015805b001a400c06b804b0262031c720801700b23c3c44d83e501ba036c78680ef1a3202843358f0b0c9e08fc086840f116e01ea077c0170056286400f80030fae250478585a70c5d031e015805b001a400c06b804b0262031c00b892e81a719d47a540c780b60034801804b0056031c06b813101a601641f280dd0a1219d472982af01ae00ac72985dd000a00dc37184a709321b2c078863b10a215b42358da281a700ac00680d70096016c8018131018e019c06986751a5a3d0449f8e52818f016c006900301ae012c02c83e501ba031c28440d381b6032601588da818f00ac098892f055e19d4055c6411e8d012e02d900302da006c02d800d20060324025816d00b2034c03380ab049a1fa40ab8027086e19245cb83c71e4502ae06d80dd01ae00141f2802b1672205c05e841108121bb42f880c70b02148c05540d38192012c02d800d200605b402c83e501ba142406d80a101a609343f487f501de055e7968f2101ef) (ReplayFast.packedGroup 6 0x358208ac0150032358a086c6390a0503b60768d728217356456e8dac81ff1b54280818481f700ac0a940f98056005a06cc0d9021503c60fc88410c72012206cc0d9057a0a240788a5711bd03c625b82bd0d15038600788ba81b30adc4f540c7802a0b7a04bc3c7012d03063ee8fa7017102f62b2892b057502e600a84110b362a0a03dc01500f501a62208068816b07940fc40b386021d82056c9c1002502ae382852e8143009c05040998632004a006c00d002502460ef8ac480f7276c0144073833e3fa42584069804a151c05a81aa80bb1c940144059804a08ba019c585099d006e11d81328027006c01980130a4100f61e388b08067006c2c780138026006c801816c80531f7c3f482468037006c01980290abd00ce801802900b2004c6fd80331be60e846fc80cd007a169c6fa80bd081e37dc02e8115006d00f602c8029002600cc6f982fb202237da019c5e5200217942898df905ee169c6fa83c700d237dc019803d1b9901a611f864f083a01ec4778d5080bb036c3c08dcc80b3400c02c811f002600a402c8ba9094e1d1482b805d0b4e15d41e388b311260c9a02ec9110666238a02cc02900260164284805d0b4e01a4488807301b619d470f8e15006e10dc08a40738cea387c6ec878b1c2901a6356891100d2036c0bb832680d301a47098bd717b638440b08dd280d301a470c878b1ba901a6207889480bb4044356805d01ae036c33a83271c3e38345f58be702c202b202ec675064e036470640598052144c2f282f700b200140d88407161a10241da849d0c76129c1cf87db0cea0c9c7bf88911bc501662f2851303a21e0c25f84a702e21b5c33a8d590dc6090c193403d804e2172019c51301b6013a014c03d0692004c019803d00ba00a4046811f20ae03742f483a1019a01a42d38229144e09cc1ac8277052617541e08059020901a682b806880b3009407d88b50fd2129c25084a3097213e43e0862d00b101a65328175027d00a601e834900ba00f4009802500660e8401480cd0a121c943fa80690452289c139806706b209dc14989b7078205e479780c71e3101a601287150e861c943fa80bb078e3c840488f148053009401487250fd201a42ef810c80d300942f4851300ce06cc42e8f2100e6365202ec03d069202ac01e8013004a00cc33b805d08723f7452980f50e2a13e425c83c10e86129424e80dd01ae036c2ca8509078e12bc06080b303ba026403481ad1d45017633b867500263d7402e806701fd017601287250fd207ac12e84b900ba2cc47aa40ab815616ac603803c815700f42ef8013004a1c9405586750b42169c4f78f690a2603e4002804e8157177c01287250fd2097433a85a10b4e14341188ed680e708f451080ab0d461e743cd83c7071e1e240af8fcd154a0b540f6403d81c2004c0128033007a1c9438a87f50e8601cc78b843915d20e1c6cb90570a1203c404890031e4d0246134884b03fd01ce01287250fea17fc3d18091047e072c510875e807b00f403980ef1e4d01ce2ff87a3004a1c943f484411442097405d813b1e3e0f042ca84be807b009401e85ab039500f6012803d00ae185c098403d804a17fc39287a30fd204c42f280b9025e169c002807301f200f43308816826317fc3d1823f14422992086c10d04ba2992097c0250f06074425c84a703d6064c6cc410d821a0414791410d8ce6041479240e18066004c33a80e1021a00947ac843901ea221c1e083c70b2a3d92086c0e1002619dc33a8f73004a19d43a280ef1ede08c476d40e18cee19d400980e1004a1c943fa80911ec217fc08685ab0c5d043601287250fea02442ff87a31122142482b8b31175212e425381eb06a1038600985ff0f46038431786750a1a0ab43aa40e18e8a17fc3d18675017208fc4488a2111b102e62ff862e80e701cc796408d81ba195202ec0250a1208c47a8403380ba00cc82b839680bb004c046805d19b600cc14a855e80bb004c02e810d006501760708349006603840098025011a0e8402e83c90172261445a84a71752274a05cc5df01721f1c3ec8433113d017601980dd1a3601742ef81c481c3004c019810d011a04bc0778d1b1e2e04fc2ce80e11e2904be0468013006604bc098813f01ba009428a84a50972051c1e483aa828f1f843eb80b8826303740128d1b1a3e348428a8441094a12e411f891f075904be14a83a1025e346c68f8d21146214cc68e412f8866196c4c240e1847e1802046c08d01c200cc009855f17521584253811f025e00844eb8710825f334c67182af0b9d047e1a48934811b00cc0708013023e337c14a808c823f037402e82010a2a128c25284a709721ffc010822081c300cc009810d0066004c07080dd025e009433b811e825f17fc3c880250e4a1f7c0708b311752158425c84a703d604bc2ce8183116504be09785731cb5038606e851501de0a2425284b900ba009439285ff03d61f7c3c880b919ea15cc070411f925a34da086c439004a037444340b98a2a03745558710806700cc36d80b88213191419184b0817300cc05c8ddf002600942848d070e4a1fa408480ef1d7d02e601980130172336c0868df308b615bc2078df9069237da086c0330172004c66d80210e4a1f7c57a88b308b6129c204819d0a9502e60198013017217ac3fa810d0262346c0638d24821b17fc3c885eb0fbe)) (q (ReplayFast.packedGroup 6 0xac4c1802b023a04b40998675140d04ce0158675022234b2096c24b01ba00ac7648d091d8e037401580810cea222446a82f709b214d208ec0dd0056249c3fb823b058616ac06b802b0102043c00285c90f3619d433b8831140e3d1c7a58f4d12da22bc03184090032103c04c81b1113a3832088c0190102007c36289bb05e1042e32783c70fae206c418839d0fe616e4253820f0d3a07e4341823b1475036e120817c8103036c096800d01020474088824b021604cc68182c30fee16ac11d88971d423aac06b83c702f208346ec80991af104ce1e4802108b61c8438e8725172e209c205840d105a1dc43ef843507ce0e740ec84d3101a1c2438385b91829015621b80548217042c74d40818cea0202088c02b11b6020207ac78d16c502063e48019021639fc088800d04963a041e380f51b9a020459c85ab180e172c741857f0cd90206088800d04963a040858e7f0f9200641e380f51b9a035c01584370ade28ac67e8411010235c2086c1e90019018e42487f7043a043200ec01d00c5042e085812d8fa6037443b410b82160324088c02b1cf9042e085800d0222009406b812d0132015a088c57f0cea044204cc98d043a026416e412d801a092c002812d0f92205c2bf86ed078e1fdc0c7823b13361b7c395412d801a092c00286751d420f1c08887f7047616dc44b8d790362063c204872a82230084681410b821619d4088811d8032225a088c6750cee0bfc3928b430fbe08ec0888ea10f620032088c71d0ee200141e381bb104e2e5c1ce840908da10cc2a684d30806100426185e509f2202c61084d102c9042e00287c9001a006412588170a3e266a081c01f0f76002c39a401d81160094050801d19fd03fe125800c8013054c00440d18c221834245876481973a047918d1d1c8a3c5400588a0817b34847908e491d0a3cb400581a2816b19d4734405d804e017204cc2ed05d617ea01ac01304961b8c08e8035043a263404c83770532062c18740af82da00d2056c64d069d01f611d87b080bf130416282a080af00e42af403d803219f201cc013200600e42f285130e8a0bdc01e80db03a21e0c272817100ae087410d820300be0a240aa405f81b600ac05e883f026d015e34081fa807b00e42f28a310a26400c01e802b00c608743fb898d0082015c2b88b0d0c6601f452284688083026412d81510886035c0e84039807208743fb898d008202b404c825b02a2110c2a88ba900bd02b601e804100721fdc11d80fd043a400c03b802b0afa009c6e98dd51ba2375c207832c808300e43fb823b0586167c4c680fd043a400c01580db000e010482b807700e20124026903d02960f041ee81e50b0a0b2c103825f04f22eb436b813d097208d4015879d0f461e6c7c080cb10620e9c16c8043019a17d433a864f1c3d010606d8007043a026412d805f17522cc428b8103025a010407f4039a00600f4015806301b600e405680b50bba24d401b86e31196013c24a80af0a02287436640b5805600f403180db016a354c6ff8e030196104446b824101a102d60108ce11976337c6728ce30822090419640ad807200f4015806301b6400c00080670b4e087c5658807044e29ac12f85530a860d0c05681f70ba61e8c33f80cb1752008466b8cbb19be334c0998ce2807300f4015806301b6001c03a802b007a018c82b810b0496036c801896d007202d40aa835f059604442cf80bd026e287436a84f9026a00840b941359c06337470082971bfd044606d81390949042e06d858306c6131c81e87d081973e9c3ee803d000200ac7018b4b1bfd02b605680211c06067c6a940ad99c6067c65d40638142032c6e7403d801e00ac2be400fa006003c015891500c637e46fd80cd002622e46e180190f02373406d88bb007a336c07e8df480c7003c48a8013200619d470f84371172372400c88a7172e036c4d883c71c29003e077802b001e15f2029c64f0482105400a88c6801f28c4029806305ca074425387830972144c0078d55009e064c708400f878e044409a8859001e02b2031ca310a26001406d8367036218cc6e980190b21014e01585e50e8a144c009810f0286042c26082f700a6001406b81b1161a18cc204843308d20ed42b483ad093a1b2c36a87e1067a1f5c4b686810cea2c4c0f083991b862ca40314053821e00ac2f2851305ca07443c184e502e2133c29d858507fe014c218410b821610cc0d2410b9462385428983e5012618cc25c800500ae241c08541a594623854289828910a637220d1c4c10299066e01590031e75039613780e502520b240cd418d859206320cdc5ab01ca0864105419985da1f9a0c8c2e3152902d64b6830901690546281825b02a21ca20c6c2cb03c5062e189804080d309a403441878b3e283a05fc0bf03f906163ee86b282f710dc1e480210b6904e6287813882ef066c25641758bb6197447e81b682db1ecc1ab8b0a806b056c01a416b8ce63c4a0b4c73306290476371811d202100e62ee86e3202201dc12780390c19020682b80811186079a0aec4390fd21fd41f68820806b078c4b1803482b708b415a401180222d020acc6771b49055e0e189ae810302047c341538016004466341518b260542004ccf10012358a0a3c6b70ec104ee008847a82670d4c3a08650806b04a40f180348263168c0c385d70cc60f7a097c0150032) (ReplayFast.packedGroup 6 0x12c01e8675001a3a6c10e80b114d61ae2025c03d0cee19d401f804b01223a6a025c0391bb500fe01282690bd6110438a81ff1086055c311403d8192003401e867507ca340c004856f1d5500f633a821d01fa001c16187f70b563a84755896d14d60f1c21b8503020e01c46bc402f8496002401782b906fa024c8018349017d0026004811d001a00f42d58349200600fc161870d0112022c02580d681170b0c04580270675022e161870d0e4a00a408c40898afe1c9406b80291e3d00f680180ed00560d242d582c30112390473e8f0d007a3462044c0ed0b560b0c1a4867700563a4c72a8f491a5e00f600f803c807f00ac01f806300f214442b386a7099d00fe10f85ab058600ac25781310cfe07ea004c00d019e0024076808b0b96217c80186fb041e087c0448183004e00143da8715007e34c2045c00d0012033c04580e481db036425b82bd14d6167434482f3012503962e5885f2006021c107821f01b21bcc0728d5d198236043628d6c81cb104402f845b091d022e00480cf001a0d242e5885f2006021c10f80d90de6022c18f845b19fa33ac6828103197d022e013824d01ae00a408c8f1e80130394067808b001a185401583490b9609d48018087159603640048e6d1a1235fc2498ec68013002474780ed1d2500260908305001104867a18d2f09263692004c0090242007c6788253198d048627f81810e3a1c642a48b430ee21fbc13d8167024e15540d7846d088d0396067800d005614d4745819b0692172c1828f35010e349c0c48d9e819f003401580df019e04b429a8dff1d16066c2d59003035a0c14161812b01b2349c07281211c9d04b606780df001a00ac1a485ab20060b0c00e8057058603640158135066e04ac44480e5005604cc096413580563a3c37d80d6826700ac0d688eb028200f4694412d9c52395437d88728243050447540cf801a015c067811da00604fa067c02509b616ac16186fb019d046633b8f66822f00ac6f840cf8872033a088c31303c1042e3c683e8820f1044500810682070c0c129405d8972129c03c4005800a017207bc005034103ce0028190807b001401e40c1800a0302073c00502b9038600280e08173001405c407b800a01ea014c0050051023e002808e81cb00140a7404f800a013a06fc00507a9037600288a681af001433e40cf800a221a05bc00510cd02d600283528163001425f4085800a0212057c00503a102a600282e48133001456c4095800a40f2049c0050b8102460028adc810f00147c34081800a1e0a03cc0050941018e00284a2800f0014003405f800a02a201dc015056500be072800c801f00ac26b400b87ca1c8457487a3086605d44a280b70a7e039a002c081021a0444007800d049601e4002800b005e0064313823b0cea1fdc69e402f801a0f2401d400b80160f1c006824b0102009c06e810f005e0b0c4c6821d0fee16ac154823b05fe17243ce87a30f423e043b987b707560a9c25c82c10232045c1038167051a0fd427c885b093a110c33f88f3121216cc485402f810219d40138b871716006433b8859104e2e5c6a584a7097210cc80180370126351c6a18161122d002e1e5803b0019001603c810d022200340078081004e0374048802f012a018c45e800b0796017c46c8081004e037400287550a3e021a031c0dd001a024401785ab03f208ec06b80810eaa21d44b680af00c600640964095801a092c4e64091801a092c06e89cd001a0874107808101ba22f41e58102810f0d1429a407980f2035c06e8e330cea003a03cc00d0496003c06b89bd021a0444007807905fe020433a865f01ae015c18a800d01ae020404380af006e33dc25380ce810f0f1c006896d0102009c06b800500c61bec5cb851f010e10dc72c40638102043c10e82dd00c5021e04080270216000a03cc00f0cee035c03c9003016901e606b80de8077002c04086271376040a007c10d0222035c00786fb010e0034125808101ae00ec5fa8bf90ff2053454284bd0976033c4d6852508da0c9201dc087001a092c06e802b089e02040a080270e2a1cdc38e87570e4a1fa438c8f7f001a01fc081803b041e0a1c0fc81fb04760aa411a840500f214a41d58b971d8231a425e84bb08e602540798090810f003c006824b0102009c06b80dd005633bc5b98d071a3a2dbc04c87190e4a1dbc7bf87e90fbe0fdc03f83ab172e0e6c1c584b9097a11b42048859094e12ac24e881509f219e418280871fb6331204cc0d70df5003e006824b01ae02c472587f901ee020400682c301ae092c3fc85ab1c921fdc11d8027021e04bc1e380990d46003c2dd40f781ee0202058c00d0fee08ec16185ab043a26341258081004e0374087800500321c6438e8f7f1fc608d412f820705820b8c166835b023a015c09080b1067e3c8a08ec081113a3afc2488f2c822300ac0888ee5005604740998d191e2219cc78980af806e12640574133823a00ac1258f0b010203ec27380ce823b00ac06e8eb704963c2c786811d0b56400c07782c31e263c2468c84ff052d04760158f0f1e2200ac78680d71c82092c7858081021e19cc789896d003204744d68d19043a1fdc03182dd047604b644e8056823b00ac0028409081e06c4784411181ae00ac497802b0cea19dc7a68675023a003406e802b202223545038037093204440578d2c823b))) (q (q (ReplayFast.packedGroup 6 0x3f478f4013800a004a00fc01d002a0014014801f002728c45088012803f00a400680051e2e0e1c06087a3046e08ec01787f7003e3c9a014c6750035007e0bd8d1e803b002c002895f1e55006e00f87a30036007400a80050bfe00e406080851eb1007e00d8015000a007c11d823d1e0203fc7b2802300421fdc6a1401f8b923ca200dc01b0482105400f800d01fa087400780290f4605fc7918e4b078e036a014c0150e7e1f747e281bb1cc1007e1748415003a0054002801f0f461f7406081bb006628c469a401f82fe348a00ec00b000a3dcc20a801d08b6352a00ec00b000a3dcc120800d1e6203f42e48f6d030a1e8a00dc01b0006002c00a8005001a3a2479580270d7a008c41b80311e49006e0018e87002a001401386bd0e4a008c3d187df00363d94518805f1eb1006e00a819301ae067c32284a704be02bc7a982731a69004e042808f004a00e2005c015060a002c12084150ec21e743d1879b0e861cfc3ee883100d601b40378fc50d6619141cd839f1fda17dc23e8529078a0a2c2568809100a2004158879910260da432c843f036a0094134809c80171ab400286770381002639680c2800b0024002802b1e22002c0b54009800a002c07c4005800a00340058009003205a2004c00b0cee0d2407f867500063db44f7810f0096015c01180210026352a002c00b000a0d245324005801a006c3fb823b043a01dc00380fd0016277406c83c7025e1a8c02b8009000a011200dc00b0c4a003400d800b0496277200dc70d0042008a009c013000d002e006800b0692006a009c21d0011002e01b84af001a002c0178013009e108c0b740139196004c0018037094e0034015802f009e13e4125801d1b220194784401d80061bec05e857f0046032a009c037095e1b8c05b88cb0bba003437e85850846004c017804f092a034427a85dd023e140409286cc8037001c10e8077006a002401e4013806e12bc37190110a2610640c3804e801307e442081fb031a081c02d80a301e5000e33a800d0496000c043805700120034001801b0e1a004c013801d01de02a44f785d1078e05e200ec72501ce008c7a940038006003433b86750c62087401e8a6b0429002e1a4811a8007004c00480270e321fbc00187d708f620dc00e800d003e002c0148031017219d47ac40298016007c0048013004e008c23d87a3003a017c7a780b302fe064c1988f548017007c00e800b0cea0024009802700461c643f78f5308222d8c7b490031051002e0338009001a03f400f8013004e007433b86751ec2352c208856f00163dd200fc0130012009c23d8837003a003400f8029146219dc01880410bbe0412020c0090026009c38a8f811a8a0f2403f8f728063090420a80c70bee0f040564029803a007c0048013004e008c23d87a3005600a40188d390166031c0bf8d3f0e8a1822018c0090026009c00187d70c8a0f2401187190ede0e7422d84a70812018c0ce84f90a2a1ef47698031168500ce7b286451a7900a6004801d003e004c0138023069219d469e8f6900d2024402b401f8012004c01380230e2a3e04006821d01fa0244024808d05fe0c046f08ed9015e020425384b90326016476988d3202100760098009004e000c3eb801d0792209c02e839c803b00240098027004619dc006801f0039008e3928028803f03f4668859d1462333406e8cc8803b19dc004800d0026009c6658db3043a012417f8d810e8a047c6d380d71b5d0026015801f001200cc00e808502b10076015801f006600241f2801d0026354c0118041043a001c046861b05fe0124535811480932bb45a140418056007c019800900821d140ac4041803e00ac0198cc70e1a00ac00f80331afe0bfc004828f01de3682019c009015203e200dc21d000e03f4015898d0fee01c402680490332026404a810107ba00cc03c4009803e00ac46e8009003a007c009802b010e006c10e80fd000e415c03b866b01be010479b8dff1e66186c79a82690c9e0bfc0d689c5061a278a020c08700ae0074015821d00ee415c00380130082006403080751ca10186015853d00ea38c2020c02300561c9405a8f4504663b2200dc01d010e0024009802b0e1a028438c87ef0082415c02b806100f63b2c00d807d05e101ee009802b09e210f411981ff09f230ac19b804f1d91018669582331a11006e7658f3f05fe0bc400d89ac808300ac0508f371bfe08c41a5401f801a007c0fd81f900c2010412c83771082413c4b682cd040d007e020806101f200f4009802b003e021405780a1094e19d40c98f46803f010410f806101f200f4801801300f6129c33a801e80f70104015821f00c203e401e806309f219d479c8f411e8e0a5c696401f805601ec02f801f1a5901ee00a8f351e663cdc12089fe80b709b41388128808303e4801804f0dc61774030851301a20924033896d0126078c342829903ea081c0888a86807b400c10e80fd0fee056c53581510132140c042890301e20774466401d821a0982009c03d1386010449280c900261c340158041003a012c2f58677005203bc7568a311d3d012e33a803e8083021402240138056236c01e8013001a01042d582c280833a6407e80b101223a7c6bb8dd7004a01ea009c03d0056012c74580130122087405886771d26263402087f6802700f4015804b1d16004c042805a8097) (ReplayFast.packedGroup 5 0x2e004800d078e07a4002800b1b2e3c9c0438df7004a1a8c134825d08821f947fc8f7f0fc6026c4a1815f15a20a0c18d847f0d76091479587ad0152011c78b80e10189002e004800500160044043809e8023000c08780050cea015c01f8f6e8017000c00680050e1a006410e800f12b9002600680110016002400a80051e3e3af479380130a1a14541618d1f004203da009c015070e03d478b40118016002400a80050cee00441e3855d00160014001801500261d14091803905b602ea009c00b000a257a008c00500263b4c7b38b3109720042009c00501fe3d8a008c003000a07ac07f8e1102463b4a005c415002a0904005801100de1cfc41b84b10dae129c03c80ff10d5004600584a7082a002400a81db0a5200440848073096220cc41b8839103e0e3c39f87dd0e4e2b0c359839b0ec209f41e283c3063a0d0400980e901c604ec22285ff0e42030c1d183a50e921d34023872d157e1ebc3e290330f2a06fc135821300c613e400d861f0e061aec1b88819060e1bbc152869f05c1006e38486190f862062008c5290482105400a8011014a075c254887108b61cb400d839b083a031c3ed80250e760da4561401b83ae21c43cc872d10d2203c55f841508b6090400a83c3078e02ac00d803b15861cec39f87390e321e8c41b87eb004a009c1d183a50ec217dc412834100a214140df86190f9d006e120801b0f461e6c2ff883106d217da00dc241033e09f401680c30e42288441b8a490bed00461208415002a006c56180110bee20e4393814680371cfc3d1814680230cac382852903b6105400a828b08fe0044322839b078a1adc3b0879d0f463dfc393838f002604ec38c85ff07460e9406180a70e921cb435a86af157e2064311855904ce06fa009c52902ed00463ed8f7f028d002e1208415002a0e7c46387db0fbe1cec7bf881f158601bc3b084b1051611fc35b81d710e21cb42f5845b0185002600a800b0026090420a82e900220e7c46387db0fbe1cec40f8ac300de12c4145847f03ae17ac00488708023006c00982e9082a09040058015094e018c03c84f909720044229872b0736107413f87d90fb63e0439d881f07560e9c56184b1004a11cc06181d303ad00461748415048200541e283c3078e007441c8855096217dc7f68527003e1cf439f87570ee21e8c0cf876104fe0bf417c86a50dba063c008886910de0ecc0b181d9004a009c55f903316ba071c014869b028a06f40754029859e044c075401f9f8a0654037401d84821d043938ac31f8a01bc0cf827d032e12b42f580d51011004e00a8005001a007400f82ff00263c5c1c3802f1e4e05ec21b8d1f0216)) (q (ReplayFast.packedGroup 3 0xac7a08f470106193c6d180a91e72103c4604007800200ac069400381f200060018001001600ac00380870162415c02180570cea3da47a98ed704d20bfc1c44007801a000c00080871bea009405880071e2a039c1f980751c89000e00080090e8d000600a83c70016002400080031b32004c0088d510122364a001c00900160054000800d078e000c011870d003208740078d6700261afc0088091029100061e38001004a006c00e81490cea02446ac401d878e103c5158675086e36e200dc025000236646a8809100aa364a00ac0b1010e015c1e3800b0b2e2464009c26908dd004620780968017001400583b71e3d) (q (ReplayFast.packedGroup 2 0x1e0008003000e045c002802b1e1a364478780831e15001e0018001000a00ac7868d911e1e3c2c120841500a622bc25388371072018c06087271e121d840428515066d000e000802b002e000433a8003000a00ac04280071e823d1c79c8087081e368c12080c110f5000e00080030072001c33a8269000a) (ReplayFast.packedGroup 1 0x3400080ef005d000607f80010056000c0038f0b00563c3c0028f0d0c9e021c08b826901f602a478480cd13f1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31177 : (runProg 6 (evenMask 217) (s31177,get4 s31177 0) p31177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 58] [15] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 58] [63] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 51] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 60] [63] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 58] [63] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h21 h34 h50 h57 h66 h67 h83 h85 h89 h105 h114 h122 h123
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u41 := (R u105 Z2083 105)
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
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s31177 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u83 Z969 83),Z5288,(R u83 Z969 83),(R u83 Z969 83)⟩,⟨(R Z1919 u97 97),Z6220,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2770,Z7139,Z2770,Z2770⟩⟩,⟨⟨(R Z294 u66 66),Z3885,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1212 32),Z5538,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2058 112),(R Z6594 u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 Z2991 122),(R Z7347 u89 89),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z501,Z4996,Z501,Z501⟩,⟨(R u21 Z1484 21),Z5762,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R Z2318 u41 41),Z6774,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3264,(R Z7559 u123 123),Z3264,Z3264⟩⟩,⟨⟨Z665,Z5151,Z665,Z665⟩,⟨(R u96 Z1650 96),Z6012,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2472 112),Z6940,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u83 Z1021 83),Z5372,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1960,Z6291,Z1960,Z1960⟩,⟨(R (R Z2810 u51 51) u53 53),Z7169,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z336,Z4775,Z336,Z336⟩,⟨Z1255,Z5580,Z1255,Z1255⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),Z6670,(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨(R Z3075 u58 58),(R Z7386 u123 123),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R Z538 u9 9),Z5056,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1530 32),Z5809,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2351 48),(R Z6835 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3325,(R Z7719 u89 89),Z3325,Z3325⟩⟩,⟨⟨Z706,Z5183,Z706,Z706⟩,⟨Z1765,Z6046,Z1765,Z1765⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z7005,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩,Z3522⟩⟩,⟨⟨⟨Z184,Z3824,Z184,Z184⟩,⟨(R u21 Z1105 21),Z5427,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1996,Z6380,Z1996,Z1996⟩,⟨Z2834,(R Z7239 u89 89),Z2834,Z2834⟩⟩,⟨⟨Z377,Z4854,Z377,Z377⟩,⟨Z1360,Z5679,Z1360,Z1360⟩,⟨Z2209,Z6716,Z2209,Z2209⟩,⟨Z3133,(R (R Z7442 u89 89) u123 123),Z3133,Z3133⟩⟩,⟨⟨Z567,Z5072,Z567,Z567⟩,⟨(R u32 Z1574 32),Z5849,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2389 112),Z6874,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3380,(R Z7785 u123 123),Z3380,Z3380⟩⟩,⟨⟨Z746,Z5227,Z746,Z746⟩,⟨Z1818,Z6102,Z1818,Z1818⟩,⟨Z2660,Z7039,Z2660,Z2660⟩,Z3579⟩⟩,⟨⟨⟨Z247,Z3863,Z247,Z247⟩,⟨(R u21 Z1151 21),Z5480,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2024,(R Z6516 u89 89),Z2024,Z2024⟩,⟨Z2870,(R Z7281 u123 123),Z2870,Z2870⟩⟩,⟨⟨Z471,Z4910,Z471,Z471⟩,⟨Z1437,Z5731,Z1437,Z1437⟩,⟨(R u48 Z2260 48),Z6742,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3184 u58 58),Z7485,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5114,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1607 96),Z5954,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2431 112),(R Z6906 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3432,(R Z7817 u123 123),Z3432,Z3432⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5263,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1869,Z6152,Z1869,Z1869⟩,⟨(R u113 Z2718 113),Z7076,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3715,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u83 (R (R Z985 u67 67) u81 81) 83),Z5298,(R u83 (R (R Z985 u67 67) u81 81) 83),(R u83 (R (R Z985 u67 67) u81 81) 83)⟩,⟨Z1924,Z6238,Z1924,Z1924⟩,⟨Z2780,Z7146,Z2780,Z2780⟩⟩,⟨⟨(R Z299 u66 66),Z4743,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1219 32),Z5547,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2067 112),Z6608,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),(R Z7352 u89 89),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨(R Z509 u66 66),Z5008,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1502,Z5777,Z1502,Z1502⟩,⟨(R u105 Z2327 105),Z6784,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7697 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z669,Z5161,Z669,Z669⟩,⟨(R u96 Z1654 96),(R Z6022 u123 123),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2476 112),Z6951,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3488⟩⟩,⟨⟨⟨Z141,Z3793,Z141,Z141⟩,⟨(R u83 Z1025 83),Z5381,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨(R Z1972 u98 98),Z6320,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2818,Z7179,Z2818,Z2818⟩⟩,⟨⟨(R Z347 u67 67),Z4802,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1307,Z5584,Z1307,Z1307⟩,⟨(R u34 Z2151 34),(R Z6684 u123 123),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u122 Z3093 122),Z7391,(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z544,Z5060,Z544,Z544⟩,⟨(R u32 Z1534 32),Z5814,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2361 48),Z6851,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3331,(R (R Z7725 u89 89) u123 123),Z3331,Z3331⟩⟩,⟨⟨Z723,Z5189,Z723,Z723⟩,⟨(R (R Z1788 u33 33) u51 51),Z6068,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u113 Z2613 113),Z7011,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3528⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3829,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1134,Z5455,Z1134,Z1134⟩,⟨Z2004,(R Z6394 u123 123),Z2004,Z2004⟩,⟨Z2838,(R Z7244 u89 89),Z2838,Z2838⟩⟩,⟨⟨Z386,Z4865,Z386,Z386⟩,⟨(R u83 Z1394 83),Z5692,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u105 Z2226 105),Z6723,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3151,Z7456,Z3151,Z3151⟩⟩,⟨⟨Z593,Z5091,Z593,Z593⟩,⟨(R u32 Z1578 32),Z5864,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2404 48),Z6880,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3392,Z7790,Z3392,Z3392⟩⟩,⟨⟨Z761,Z5236,Z761,Z761⟩,⟨(R u34 Z1822 34),Z6112,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2671,(R Z7051 u123 123),Z2671,Z2671⟩,Z3614⟩⟩,⟨⟨⟨Z267,Z3873,Z267,Z267⟩,⟨(R u21 Z1164 21),Z5497,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2028,(R (R Z6527 u89 89) u123 123),Z2028,Z2028⟩,⟨Z2887,(R Z7292 u123 123),Z2887,Z2887⟩⟩,⟨⟨Z478,Z4924,Z478,Z478⟩,⟨(R u96 Z1446 96),Z5744,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2274 112),Z6747,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3208,(R Z7516 u89 89),Z3208,Z3208⟩⟩,⟨⟨Z645,Z5132,Z645,Z645⟩,⟨(R u32 Z1632 32),Z5966,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2435 112),(R Z6915 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3437,(R Z7838 u123 123),Z3437,Z3437⟩⟩,⟨⟨Z883,Z5267,Z883,Z883⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6162 u123 123),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2734,Z7087,Z2734,Z2734⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3741,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1005,Z5305,Z1005,Z1005⟩,⟨(R u34 Z1931 34),Z6262,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R Z2785 u114 114),Z7158,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z308,Z4757,Z308,Z308⟩,⟨(R u96 Z1235 96),Z5558,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2074 112),Z6616,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u57 Z3003 57),(R Z7368 u123 123),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z517,Z5015,Z517,Z517⟩,⟨(R Z1515 u89 89),Z5786,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u105 Z2334 105),(R Z6795 u89 89),(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7703 u89 89) u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z677,Z5167,Z677,Z677⟩,⟨(R u96 Z1658 96),Z6030,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2480 112),(R Z6983 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3495⟩⟩,⟨⟨⟨Z158,Z3810,Z158,Z158⟩,⟨Z1041,Z5413,Z1041,Z1041⟩,⟨(R Z1976 u98 98),Z6336,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2822,Z7193,Z2822,Z2822⟩⟩,⟨⟨(R Z352 u67 67),Z4816,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R Z1329 u58 58),Z5603,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u105 Z2166 105),(R Z6696 u123 123),(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨Z3108,(R Z7400 u89 89),Z3108,Z3108⟩⟩,⟨⟨Z551,Z5064,Z551,Z551⟩,⟨(R u96 Z1548 96),Z5831,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2375 112),Z6857,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3339,(R (R Z7732 u89 89) u123 123),Z3339,Z3339⟩⟩,⟨⟨Z737,Z5211,Z737,Z737⟩,⟨Z1797,Z6082,Z1797,Z1797⟩,⟨Z2645,(R Z7025 u123 123),Z2645,Z2645⟩,Z3542⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3837,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1141,Z5463,Z1141,Z1141⟩,⟨Z2014,(R Z6498 u89 89),Z2014,Z2014⟩,⟨Z2852,Z7261,Z2852,Z2852⟩⟩,⟨⟨Z405,Z4875,Z405,Z405⟩,⟨(R u32 Z1419 32),Z5706,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2242,Z6730,Z2242,Z2242⟩,⟨Z3155,(R Z7466 u123 123),Z3155,Z3155⟩⟩,⟨⟨Z614,Z5100,Z614,Z614⟩,⟨(R u96 Z1599 96),Z5870,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2408 48),(R Z6890 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3397,Z7804,Z3397,Z3397⟩⟩,⟨⟨Z773,Z5250,Z773,Z773⟩,⟨Z1850,Z6136,Z1850,Z1850⟩,⟨(R Z2675 u114 114),Z7060,(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3618⟩⟩,⟨⟨⟨Z276,Z3877,Z276,Z276⟩,⟨(R u83 Z1191 83),Z5505,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u48 Z2038 48),Z6570,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2892,(R Z7309 u89 89),Z2892,Z2892⟩⟩,⟨⟨(R Z484 u9 9),Z4932,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1456 96),Z5749,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2281 112),Z6755,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3232,(R Z7521 u89 89),Z3232,Z3232⟩⟩,⟨⟨Z653,Z5139,Z653,Z653⟩,⟨(R u32 Z1642 32),(R Z5986 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2458 48),(R Z6921 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3446,Z7845,Z3446,Z3446⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5277,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1900,Z6168,Z1900,Z1900⟩,⟨Z2754,(R Z7119 u89 89),Z2754,Z2754⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3757,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u83 Z1016 83),Z5312,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1953,Z6276,Z1953,Z1953⟩,⟨Z2796,Z7163,Z2796,Z2796⟩⟩,⟨⟨(R Z322 u5 5),Z4767,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u96 Z1242 96),Z5564,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u105 Z2116 105),Z6628,(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨(R u57 Z3015 57),Z7373,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z531,Z5036,Z531,Z531⟩,⟨(R u32 Z1520 32),Z5792,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2341,(R Z6830 u89 89),Z2341,Z2341⟩,⟨Z3321,(R Z7708 u89 89),Z3321,Z3321⟩⟩,⟨⟨Z689,Z5173,Z689,Z689⟩,⟨(R u34 (R Z1734 u33 33) 34),Z6038,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u112 Z2484 112),(R Z6988 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3515⟩⟩,⟨⟨⟨Z162,Z3817,Z162,Z162⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5417,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1990,Z6348,Z1990,Z1990⟩,⟨Z2829,Z7210,Z2829,Z2829⟩⟩,⟨⟨Z359,Z4825,Z359,Z359⟩,⟨(R u122 Z1351 122),Z5658,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2189,(R Z6712 u123 123),Z2189,Z2189⟩,⟨Z3115,(R Z7436 u89 89),Z3115,Z3115⟩⟩,⟨⟨(R Z560 u67 67),Z5068,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1559 96),Z5835,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2385 112),Z6869,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3372,(R Z7774 u123 123),Z3372,Z3372⟩⟩,⟨⟨Z741,Z5220,Z741,Z741⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6094 u123 123),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7032 u123 123),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3859,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1145 u85 85),Z5473,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2019,(R Z6509 u89 89),Z2019,Z2019⟩,⟨Z2865,Z7267,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z443 65),Z4903,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1426 32),Z5721,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2249 48),Z6734,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3179 u58 58),Z7478,(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨Z621,Z5107,Z621,Z621⟩,⟨(R u96 Z1603 96),Z5883,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2427,(R Z6899 u123 123),Z2427,Z2427⟩,⟨Z3420,(R Z7810 u123 123),Z3420,Z3420⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5258,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1854,Z6146,Z1854,Z1854⟩,⟨(R Z2680 u114 114),(R Z7066 u123 123),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3633⟩⟩,⟨⟨⟨Z283,Z3881,Z283,Z283⟩,⟨Z1201,Z5531,Z1201,Z1201⟩,⟨(R u48 Z2045 48),Z6582,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R u57 (R Z2916 u41 41) 57) u58 58),(R Z7318 u123 123),(R (R u57 (R Z2916 u41 41) 57) u58 58),(R (R u57 (R Z2916 u41 41) 57) u58 58)⟩⟩,⟨⟨Z492,Z4960,Z492,Z492⟩,⟨(R u21 Z1474 21),Z5757,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2295,Z6764,Z2295,Z2295⟩,⟨(R Z3258 u123 123),Z7541,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z658,Z5144,Z658,Z658⟩,⟨(R u96 Z1646 96),Z5998,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2466 48),(R Z6930 u123 123),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3452⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5283,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1907,(R Z6191 u89 89),Z1907,Z1907⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7124 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3710,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u83 Z971 83),Z5291,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨(R Z1920 u97 97),(R Z6226 u123 123),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2774,Z7140,Z2774,Z2774⟩⟩,⟨⟨(R Z295 u66 66),Z3886,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1215 32),Z5540,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2061 112),(R Z6596 u123 123),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),(R Z7348 u89 89),(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z504,Z5001,Z504,Z504⟩,⟨Z1485,Z5764,Z1485,Z1485⟩,⟨Z2319,(R Z6777 u123 123),Z2319,Z2319⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7562 u123 123),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z666,Z5152,Z666,Z666⟩,⟨(R u96 Z1651 96),Z6014,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2473 112),(R Z6944 u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3762,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u83 Z1022 83),Z5373,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z1966,(R Z6306 u89 89),Z1966,Z1966⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7172 u123 123),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z340,Z4779,Z340,Z340⟩,⟨(R u57 Z1261 57),Z5581,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),Z6672,(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨Z3077,Z7387,Z3077,Z3077⟩⟩,⟨⟨Z539,Z5057,Z539,Z539⟩,⟨(R u32 Z1531 32),Z5810,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2352 48),(R (R Z6837 u89 89) u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3326,(R (R Z7721 u89 89) u123 123),Z3326,Z3326⟩⟩,⟨⟨Z719,Z5184,Z719,Z719⟩,⟨Z1772,Z6048,Z1772,Z1772⟩,⟨(R u113 Z2602 113),(R Z7007 u123 123),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3524⟩⟩,⟨⟨⟨Z185,Z3825,Z185,Z185⟩,⟨Z1114,Z5429,Z1114,Z1114⟩,⟨Z1997,Z6382,Z1997,Z1997⟩,⟨Z2835,(R Z7240 u89 89),Z2835,Z2835⟩⟩,⟨⟨Z378,Z4859,Z378,Z378⟩,⟨Z1363,Z5681,Z1363,Z1363⟩,⟨(R Z2212 u41 41),Z6717,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3139,(R Z7443 u89 89),Z3139,Z3139⟩⟩,⟨⟨Z588,Z5077,Z588,Z588⟩,⟨(R u32 Z1575 32),Z5852,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2390 112),(R Z6876 u123 123),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3384,Z7786,Z3384,Z3384⟩⟩,⟨⟨Z747,Z5230,Z747,Z747⟩,⟨(R u34 Z1819 34),Z6106,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2662,(R Z7042 u89 89),Z2662,Z2662⟩,Z3583⟩⟩,⟨⟨⟨Z261,Z3864,Z261,Z261⟩,⟨(R u21 Z1152 21),Z5484,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2025,(R Z6518 u89 89),Z2025,Z2025⟩,⟨Z2872,Z7282,Z2872,Z2872⟩⟩,⟨⟨Z472,Z4912,Z472,Z472⟩,⟨(R u96 Z1440 96),Z5733,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2261 48),Z6743,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u122 Z3189 122),(R Z7488 u123 123),(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5116,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1608 96),Z5956,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2432 112),Z6908,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3433,Z7833,Z3433,Z3433⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5264,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1870 u98 98),Z6154,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2719 113),(R Z7080 u123 123),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u83 (R (R Z986 u67 67) u81 81) 83),Z5301,(R u83 (R (R Z986 u67 67) u81 81) 83),(R u83 (R (R Z986 u67 67) u81 81) 83)⟩,⟨(R u34 Z1925 34),(R Z6250 u89 89),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R Z2781 u114 114),Z7147,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z300,Z4745,Z300,Z300⟩,⟨(R u32 Z1221 32),Z5551,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2070 112),Z6610,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),Z7362,(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨(R Z510 u66 66),Z5009,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1508,Z5783,Z1508,Z1508⟩,⟨(R u105 Z2328 105),Z6787,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7699 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z670,Z5163,Z670,Z670⟩,⟨(R u96 Z1655 96),(R Z6023 u123 123),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2477 112),Z6954,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3489⟩⟩,⟨⟨⟨Z146,Z3794,Z146,Z146⟩,⟨Z1027,Z5389,Z1027,Z1027⟩,⟨(R Z1973 u98 98),Z6328,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2819,Z7182,Z2819,Z2819⟩⟩,⟨⟨(R Z348 u67 67),Z4804,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1309,Z5586,Z1309,Z1309⟩,⟨(R u34 Z2154 34),Z6686,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R Z3103 u123 123),(R Z7393 u123 123),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z545,Z5061,Z545,Z545⟩,⟨(R u32 Z1535 32),Z5815,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2362 48),Z6852,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3333,(R Z7726 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z724,Z5192,Z724,Z724⟩,⟨(R (R Z1789 u33 33) u51 51),Z6070,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u113 (R u83 Z2614 83) 113),Z7012,(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,Z3531⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3830,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1138,Z5456,Z1138,Z1138⟩,⟨Z2007,(R Z6395 u123 123),Z2007,Z2007⟩,⟨Z2839,(R (R Z7246 u89 89) u123 123),Z2839,Z2839⟩⟩,⟨⟨Z392,Z4868,Z392,Z392⟩,⟨(R u83 Z1403 83),Z5697,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u105 Z2228 105),Z6725,(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨(R Z3152 u121 121),Z7457,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z599,Z5093,Z599,Z599⟩,⟨(R u32 Z1580 32),Z5865,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2405 48),(R Z6883 u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3393,(R Z7792 u123 123),Z3393,Z3393⟩⟩,⟨⟨Z764,Z5241,Z764,Z764⟩,⟨Z1828,Z6114,Z1828,Z1828⟩,⟨Z2672,Z7054,Z2672,Z2672⟩,Z3615⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3874,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R Z1173 u19 19),Z5499,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z2029,(R (R Z6528 u89 89) u123 123),Z2029,Z2029⟩,⟨Z2888,(R Z7296 u89 89),Z2888,Z2888⟩⟩,⟨⟨(R Z480 u9 9),Z4926,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u96 Z1450 96),Z5745,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2275 112),Z6748,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3211,(R Z7517 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z650,Z5133,Z650,Z650⟩,⟨(R u32 Z1633 32),Z5970,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2436 112),Z6916,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3439,Z7839,Z3439,Z3439⟩⟩,⟨⟨Z894,Z5269,Z894,Z894⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6163 u123 123),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2748,Z7089,Z2748,Z2748⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3750,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1012 u19 19),Z5306,(R Z1012 u19 19),(R Z1012 u19 19)⟩,⟨Z1934,Z6270,Z1934,Z1934⟩,⟨(R Z2786 u114 114),Z7159,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z309,Z4760,Z309,Z309⟩,⟨(R u96 Z1236 96),Z5561,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2076 112),(R Z6622 u123 123),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3005,Z7369,Z3005,Z3005⟩⟩,⟨⟨Z518,Z5025,Z518,Z518⟩,⟨(R Z1516 u85 85),Z5787,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u105 Z2338 105),Z6798,(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3317,(R Z7704 u89 89),Z3317,Z3317⟩⟩,⟨⟨Z678,Z5168,Z678,Z678⟩,⟨(R u34 Z1723 34),Z6032,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2481 112),(R Z6984 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3496⟩⟩,⟨⟨⟨Z159,Z3811,Z159,Z159⟩,⟨(R u21 Z1044 21),Z5414,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1977,(R Z6342 u123 123),Z1977,Z1977⟩,⟨Z2823,(R Z7200 u123 123),Z2823,Z2823⟩⟩,⟨⟨Z353,Z4817,Z353,Z353⟩,⟨(R Z1333 u58 58),Z5624,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u122 (R u105 Z2168 105) 122),Z6698,(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,⟨Z3109,(R Z7409 u123 123),Z3109,Z3109⟩⟩,⟨⟨Z554,Z5065,Z554,Z554⟩,⟨(R u96 Z1556 96),Z5832,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2376 112),Z6859,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3341,Z7770,Z3341,Z3341⟩⟩,⟨⟨Z738,Z5213,Z738,Z738⟩,⟨Z1799,Z6084,Z1799,Z1799⟩,⟨Z2646,Z7026,Z2646,Z2646⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1142 u85 85),Z5470,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2015,(R Z6500 u89 89),Z2015,Z2015⟩,⟨Z2853,(R Z7263 u123 123),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z434 65),Z4879,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1420 32),Z5707,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2243 48),Z6731,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3156 u121 121),Z7474,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z616,Z5101,Z616,Z616⟩,⟨(R u96 Z1600 96),Z5871,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2409 48),Z6892,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3399,(R Z7806 u123 123),Z3399,Z3399⟩⟩,⟨⟨Z774,Z5252,Z774,Z774⟩,⟨Z1851,Z6138,Z1851,Z1851⟩,⟨(R Z2676 u114 114),Z7062,(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3619⟩⟩,⟨⟨⟨Z277,Z3878,Z277,Z277⟩,⟨(R u83 Z1192 83),Z5506,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u48 Z2039 48),Z6572,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 (R u49 Z2904 49) 57),Z7312,(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z488,Z4941,Z488,Z488⟩,⟨(R u96 Z1457 96),Z5751,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2285 112),Z6759,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3234,Z7531,Z3234,Z3234⟩⟩,⟨⟨Z654,Z5141,Z654,Z654⟩,⟨(R u96 Z1643 96),(R Z5987 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2461 48),Z6923,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3447,(R Z7848 u123 123),Z3447,Z3447⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5280,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1901,Z6170,Z1901,Z1901⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7120 u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3758,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u83 Z1017 83),Z5357,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1954,Z6280,Z1954,Z1954⟩,⟨Z2797,(R Z7165 u123 123),Z2797,Z2797⟩⟩,⟨⟨(R Z323 u5 5),Z4769,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u96 Z1244 96),Z5565,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u105 Z2122 105),Z6656,(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨(R Z3024 u51 51),(R Z7375 u123 123),(R Z3024 u51 51),(R Z3024 u51 51)⟩⟩,⟨⟨(R Z533 u9 9),Z5045,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1521 32),Z5793,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2345,(R Z6831 u89 89),Z2345,Z2345⟩,⟨Z3322,(R (R Z7710 u89 89) u123 123),Z3322,Z3322⟩⟩,⟨⟨Z694,Z5178,Z694,Z694⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u50 50),Z6040,(R (R u34 (R Z1735 u33 33) 34) u50 50),(R (R u34 (R Z1735 u33 33) 34) u50 50)⟩,⟨(R u112 Z2485 112),(R (R Z6990 u89 89) u123 123),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3517⟩⟩,⟨⟨⟨Z163,Z3820,Z163,Z163⟩,⟨Z1095,Z5420,Z1095,Z1095⟩,⟨Z1991,(R Z6358 u89 89),Z1991,Z1991⟩,⟨Z2830,Z7211,Z2830,Z2830⟩⟩,⟨⟨Z360,Z4841,Z360,Z360⟩,⟨(R u122 Z1352 122),Z5662,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨Z2198,Z6713,Z2198,Z2198⟩,⟨(R u57 Z3118 57),(R Z7438 u89 89),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z562 u67 67),Z5069,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1560 96),Z5837,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2386 112),Z6870,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3375,Z7775,Z3375,Z3375⟩⟩,⟨⟨Z743,Z5221,Z743,Z743⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z6096 u123 123),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7036 u123 123),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3860,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1146 u85 85),Z5476,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2020,(R Z6510 u89 89),Z2020,Z2020⟩,⟨Z2866,Z7268,Z2866,Z2866⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4904,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨(R u32 Z1430 32),Z5723,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2254 48),(R Z6737 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3180 u58 58),(R Z7481 u123 123),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z622,Z5109,Z622,Z622⟩,⟨(R u96 Z1604 96),Z5887,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2428 112),Z6901,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3424,Z7811,Z3424,Z3424⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5259,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1863,Z6147,Z1863,Z1863⟩,⟨(R u113 Z2708 113),Z7067,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3635⟩⟩,⟨⟨⟨Z287,Z3882,Z287,Z287⟩,⟨(R u32 Z1203 32),Z5533,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2047 48),Z6584,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u122 Z2984 122),Z7319,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z495,Z4979,Z495,Z495⟩,⟨(R u21 Z1477 21),Z5758,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2304,Z6765,Z2304,Z2304⟩,⟨(R Z3260 u123 123),(R Z7544 u123 123),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z659,Z5145,Z659,Z659⟩,⟨(R u96 Z1647 96),Z6006,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2467 48),Z6932,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3454⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5284,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1911,Z6202,Z1911,Z1911⟩,⟨Z2763,(R (R Z7126 u89 89) u123 123),Z2763,Z2763⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3712,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u83 Z980 83),Z5292,(R u83 Z980 83),(R u83 Z980 83)⟩,⟨(R Z1922 u97 97),Z6230,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2775,Z7141,Z2775,Z2775⟩⟩,⟨⟨(R Z296 u66 66),Z4736,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1216 32),Z5541,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2064 112),Z6600,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),(R Z7349 u89 89),(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨(R Z506 u66 66),Z5002,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u21 Z1486 21),Z5767,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R Z2320 u41 41),Z6778,(R Z2320 u41 41),(R Z2320 u41 41)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7563,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z667,Z5154,Z667,Z667⟩,⟨(R u96 Z1652 96),Z6016,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2474 112),Z6945,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u83 Z1023 83),Z5374,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1970,(R Z6308 u89 89),Z1970,Z1970⟩,⟨Z2816,Z7174,Z2816,Z2816⟩⟩,⟨⟨Z341,Z4789,Z341,Z341⟩,⟨(R u57 Z1267 57),Z5582,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),Z6674,(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨(R Z3078 u58 58),Z7388,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z541,Z5058,Z541,Z541⟩,⟨(R u32 Z1532 32),Z5811,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2359 48),(R Z6838 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3327,(R Z7722 u89 89),Z3327,Z3327⟩⟩,⟨⟨Z720,Z5185,Z720,Z720⟩,⟨Z1774,(R Z6058 u89 89),Z1774,Z1774⟩,⟨(R u113 Z2604 113),Z7008,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3525⟩⟩,⟨⟨⟨Z186,Z3827,Z186,Z186⟩,⟨Z1121,Z5430,Z1121,Z1121⟩,⟨Z1999,Z6384,Z1999,Z1999⟩,⟨Z2836,(R Z7242 u89 89),Z2836,Z2836⟩⟩,⟨⟨Z379,Z4860,Z379,Z379⟩,⟨Z1376,Z5686,Z1376,Z1376⟩,⟨(R u105 Z2217 105),(R Z6720 u89 89),(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3140,Z7453,Z3140,Z3140⟩⟩,⟨⟨Z590,Z5082,Z590,Z590⟩,⟨(R u32 Z1576 32),Z5859,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2402 48),Z6877,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3385,Z7787,Z3385,Z3385⟩⟩,⟨⟨Z748,Z5231,Z748,Z748⟩,⟨(R u34 Z1820 34),Z6108,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2663,Z7047,Z2663,Z2663⟩,Z3589⟩⟩,⟨⟨⟨Z262,Z3866,Z262,Z262⟩,⟨(R u21 Z1162 21),Z5487,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2026,(R Z6520 u89 89),Z2026,Z2026⟩,⟨Z2878,(R Z7285 u123 123),Z2878,Z2878⟩⟩,⟨⟨Z473,Z4915,Z473,Z473⟩,⟨(R u96 Z1444 96),Z5734,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2269 112),Z6744,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u122 Z3190 122),(R Z7513 u89 89),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5122,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1628 32),Z5958,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2433 112),Z6912,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3434,(R Z7835 u123 123),Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5265,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1871,Z6156,Z1871,Z1871⟩,⟨(R u113 Z2724 113),Z7081,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u83 (R (R Z988 u67 67) u81 81) 83),Z5303,(R u83 (R (R Z988 u67 67) u81 81) 83),(R u83 (R (R Z988 u67 67) u81 81) 83)⟩,⟨(R u34 Z1929 34),(R Z6252 u89 89),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R Z2782 u114 114),(R Z7150 u123 123),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z306,Z4751,Z306,Z306⟩,⟨(R u96 Z1229 96),Z5555,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2071 112),Z6612,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z3000 57),Z7364,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z511 u66 66),Z5011,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5784,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u105 Z2332 105),(R Z6791 u123 123),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7700 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z671,Z5164,Z671,Z671⟩,⟨(R u96 Z1656 96),Z6026,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2478 112),(R Z6957 u123 123),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3491⟩⟩,⟨⟨⟨Z148,Z3799,Z148,Z148⟩,⟨Z1029,Z5397,Z1029,Z1029⟩,⟨Z1974,Z6330,Z1974,Z1974⟩,⟨Z2820,(R Z7186 u123 123),Z2820,Z2820⟩⟩,⟨⟨(R Z349 u67 67),Z4805,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1312,Z5592,Z1312,Z1312⟩,⟨(R (R Z2159 u41 41) u58 58),Z6688,(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨Z3105,Z7394,Z3105,Z3105⟩⟩,⟨⟨Z548,Z5062,Z548,Z548⟩,⟨(R u96 Z1546 96),Z5816,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2363 48),(R Z6854 u123 123),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3335,(R (R Z7728 u89 89) u123 123),Z3335,Z3335⟩⟩,⟨⟨Z735,Z5197,Z735,Z735⟩,⟨(R (R Z1791 u33 33) u51 51),Z6072,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 (R u83 Z2617 83) 113),(R Z7014 u123 123),(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,Z3533⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3831,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1139,Z5459,Z1139,Z1139⟩,⟨Z2009,Z6398,Z2009,Z2009⟩,⟨Z2840,(R Z7247 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z403,Z4871,Z403,Z403⟩,⟨(R (R Z1409 u89 89) u123 123),Z5701,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u105 Z2230 105),Z6727,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨(R Z3153 u121 121),(R Z7459 u123 123),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z612,Z5096,Z612,Z612⟩,⟨(R u32 Z1581 32),Z5868,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2406 48),Z6884,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3394,(R Z7796 u123 123),Z3394,Z3394⟩⟩,⟨⟨Z771,Z5242,Z771,Z771⟩,⟨(R u34 Z1832 34),(R Z6126 u89 89),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2673,(R Z7057 u89 89),Z2673,Z2673⟩,Z3616⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3875,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u83 Z1180 83),Z5501,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u48 Z2032 48),(R Z6530 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2890,Z7298,Z2890,Z2890⟩⟩,⟨⟨(R Z481 u9 9),Z4927,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u96 Z1451 96),Z5746,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2279 112),Z6750,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3222,(R Z7518 u89 89),Z3222,Z3222⟩⟩,⟨⟨Z651,Z5137,Z651,Z651⟩,⟨(R u32 Z1636 32),Z5974,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2437 112),Z6917,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3443,(R Z7842 u123 123),Z3443,Z3443⟩⟩,⟨⟨(R Z904 u17 17),Z5271,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6164 u123 123),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2749,(R Z7093 u123 123),Z2749,Z2749⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3755,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z1014 u19 19),Z5308,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨(R u34 Z1943 34),Z6271,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2787,(R Z7161 u123 123),Z2787,Z2787⟩⟩,⟨⟨Z310,Z4761,Z310,Z310⟩,⟨(R u96 Z1238 96),Z5562,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u105 Z2110 105),(R Z6624 u123 123),(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z3006,Z7371,Z3006,Z3006⟩⟩,⟨⟨Z519,Z5028,Z519,Z519⟩,⟨(R (R Z1517 u85 85) u89 89),Z5788,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u105 Z2339 105),(R Z6804 u123 123),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3319,(R Z7706 u89 89),Z3319,Z3319⟩⟩,⟨⟨Z679,Z5171,Z679,Z679⟩,⟨(R u34 Z1725 34),Z6034,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u112 Z2482 112),(R Z6986 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3510⟩⟩,⟨⟨⟨Z160,Z3813,Z160,Z160⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5415,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1988,(R Z6344 u123 123),Z1988,Z1988⟩,⟨Z2827,(R Z7204 u89 89),Z2827,Z2827⟩⟩,⟨⟨Z354,Z4818,Z354,Z354⟩,⟨(R u122 Z1348 122),Z5649,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u105 Z2169 105),Z6700,(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨(R u57 Z3111 57),Z7410,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z557,Z5066,Z557,Z557⟩,⟨(R u96 Z1557 96),Z5833,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2377 112),(R Z6861 u123 123),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3351,Z7771,Z3351,Z3351⟩⟩,⟨⟨Z739,Z5217,Z739,Z739⟩,⟨Z1808,Z6086,Z1808,Z1808⟩,⟨Z2647,Z7027,Z2647,Z2647⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3857,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1143 u85 85),Z5471,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2016,(R Z6502 u89 89),Z2016,Z2016⟩,⟨Z2862,Z7264,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z437 65),Z4892,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1424 32),Z5712,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2247 48),Z6732,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3157 u121 121),Z7475,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z617,Z5104,Z617,Z617⟩,⟨(R u96 Z1601 96),Z5872,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2410 48),Z6895,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3412,Z7807,Z3412,Z3412⟩⟩,⟨⟨Z775,Z5253,Z775,Z775⟩,⟨Z1852,Z6140,Z1852,Z1852⟩,⟨(R Z2677 u114 114),Z7063,(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3620⟩⟩,⟨⟨⟨Z281,Z3879,Z281,Z281⟩,⟨(R u83 Z1193 83),Z5508,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R u48 Z2041 48),Z6578,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 (R u49 Z2908 49) 57),Z7314,(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨Z489,Z4946,Z489,Z489⟩,⟨Z1466,Z5752,Z1466,Z1466⟩,⟨(R u112 Z2286 112),Z6760,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3235,(R Z7537 u123 123),Z3235,Z3235⟩⟩,⟨⟨Z656,Z5142,Z656,Z656⟩,⟨(R u96 Z1644 96),Z5994,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2462 48),Z6927,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3449,(R Z7851 u123 123),Z3449,Z3449⟩⟩,⟨⟨Z920,Z5281,Z920,Z920⟩,⟨Z1905,(R Z6189 u89 89),Z1905,Z1905⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7122 u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3759,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u83 Z1018 83),Z5362,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1958,(R Z6286 u123 123),Z1958,Z1958⟩,⟨Z2807,Z7166,Z2807,Z2807⟩⟩,⟨⟨(R Z326 u5 5),Z4773,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u96 Z1245 96),Z5566,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z6660,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨Z3052,Z7376,Z3052,Z3052⟩⟩,⟨⟨(R Z534 u9 9),Z5046,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1522 32),Z5794,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2349 48),(R Z6833 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3323,(R Z7711 u89 89),Z3323,Z3323⟩⟩,⟨⟨Z695,Z5181,Z695,Z695⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u50 50),Z6042,(R (R u34 (R Z1736 u33 33) 34) u50 50),(R (R u34 (R Z1736 u33 33) 34) u50 50)⟩,⟨(R u112 Z2487 112),(R Z6991 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3519⟩⟩,⟨⟨⟨Z164,Z3821,Z164,Z164⟩,⟨(R u21 Z1101 21),Z5422,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1993,Z6366,Z1993,Z1993⟩,⟨Z2831,(R Z7213 u123 123),Z2831,Z2831⟩⟩,⟨⟨Z365,Z4843,Z365,Z365⟩,⟨(R u122 Z1353 122),Z5666,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2207,Z6714,Z2207,Z2207⟩,⟨Z3121,(R Z7439 u89 89),Z3121,Z3121⟩⟩,⟨⟨(R Z564 u67 67),Z5070,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1561 96),Z5841,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2387 112),(R Z6872 u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3376,Z7782,Z3376,Z3376⟩⟩,⟨⟨Z744,Z5224,Z744,Z744⟩,⟨(R (R Z1815 u67 67) u97 97),Z6098,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7037,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3861,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1147,Z5477,Z1147,Z1147⟩,⟨Z2021,(R Z6512 u89 89),Z2021,Z2021⟩,⟨Z2867,(R Z7270 u123 123),Z2867,Z2867⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4906,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨(R u32 Z1431 32),Z5724,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2255 48),Z6739,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3181 u58 58),Z7482,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z628,Z5110,Z628,Z628⟩,⟨(R u96 Z1605 96),Z5934,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2429 112),Z6902,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3425,(R Z7813 u123 123),Z3425,Z3425⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5260,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1865 u98 98),Z6148,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2712 113),Z7068,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3639⟩⟩,⟨⟨⟨Z289,Z3883,Z289,Z289⟩,⟨(R u32 Z1209 32),Z5534,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2048 48),Z6586,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u122 Z2985 122),(R Z7344 u89 89),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z497,Z4985,Z497,Z497⟩,⟨(R u21 Z1480 21),Z5759,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2305,(R Z6768 u89 89),Z2305,Z2305⟩,⟨Z3261,(R Z7555 u123 123),Z3261,Z3261⟩⟩,⟨⟨Z663,Z5146,Z663,Z663⟩,⟨(R u96 Z1648 96),Z6008,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2468 48),(R Z6935 u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3456⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5286,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1912,Z6212,Z1912,Z1912⟩,⟨Z2764,(R Z7127 u89 89),Z2764,Z2764⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3713,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R u83 (R (R Z983 u67 67) u81 81) 83),Z5293,(R u83 (R (R Z983 u67 67) u81 81) 83),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,⟨(R Z1923 u97 97),Z6236,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2776,(R Z7143 u123 123),Z2776,Z2776⟩⟩,⟨⟨(R Z298 u66 66),Z4742,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1218 32),Z5543,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2065 112),Z6606,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R (R Z7351 u89 89) u123 123),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨(R Z507 u66 66),Z5007,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1489,Z5768,Z1489,Z1489⟩,⟨(R u105 Z2326 105),(R Z6782 u89 89),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7566 u123 123),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z668,Z5160,Z668,Z668⟩,⟨(R u96 Z1653 96),(R Z6021 u123 123),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2475 112),(R Z6948 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3764,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u83 Z1024 83),Z5380,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R Z1971 u98 98),Z6318,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2817,(R Z7177 u89 89),Z2817,Z2817⟩⟩,⟨⟨Z342,Z4799,Z342,Z342⟩,⟨(R (R Z1275 u9 9) u17 17),Z5583,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2136,Z6676,Z2136,Z2136⟩,⟨(R u122 Z3092 122),(R Z7390 u123 123),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z542,Z5059,Z542,Z542⟩,⟨(R u32 Z1533 32),Z5813,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2360 48),Z6848,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3328,(R Z7723 u89 89),Z3328,Z3328⟩⟩,⟨⟨Z721,Z5186,Z721,Z721⟩,⟨(R (R Z1786 u33 33) u51 51),Z6066,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 (R u83 Z2605 83) 113),Z7010,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,Z3527⟩⟩,⟨⟨⟨Z187,Z3828,Z187,Z187⟩,⟨Z1133,Z5453,Z1133,Z1133⟩,⟨Z2002,(R Z6393 u123 123),Z2002,Z2002⟩,⟨Z2837,(R Z7243 u89 89),Z2837,Z2837⟩⟩,⟨⟨Z380,Z4863,Z380,Z380⟩,⟨(R Z1385 u19 19),Z5687,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨(R u105 Z2219 105),Z6722,(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨Z3147,Z7455,Z3147,Z3147⟩⟩,⟨⟨Z591,Z5083,Z591,Z591⟩,⟨(R u32 Z1577 32),Z5862,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2403 48),(R Z6879 u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3388,(R Z7789 u123 123),Z3388,Z3388⟩⟩,⟨⟨Z749,Z5235,Z749,Z749⟩,⟨(R u34 Z1821 34),Z6110,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2664,Z7048,Z2664,Z2664⟩,Z3613⟩⟩,⟨⟨⟨Z263,Z3868,Z263,Z263⟩,⟨(R u21 Z1163 21),Z5488,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2027,(R (R Z6526 u89 89) u123 123),Z2027,Z2027⟩,⟨Z2879,(R Z7288 u123 123),Z2879,Z2879⟩⟩,⟨⟨Z475,Z4916,Z475,Z475⟩,⟨(R u96 Z1445 96),Z5743,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2273 112),(R Z6746 u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u122 Z3191 122),(R Z7514 u89 89),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5127,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1629 32),Z5962,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2434 112),Z6913,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3436,Z7836,Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5266,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1873,(R Z6161 u123 123),Z1873,Z1873⟩,⟨(R Z2731 u85 85),(R Z7084 u89 89),(R Z2731 u85 85),(R Z2731 u85 85)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3733,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z989,Z5304,Z989,Z989⟩,⟨(R u34 Z1930 34),Z6258,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R Z2783 u114 114),Z7151,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z307,Z4754,Z307,Z307⟩,⟨(R u96 Z1232 96),Z5556,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2073 112),Z6614,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z3002 57),Z7365,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z512,Z5012,Z512,Z512⟩,⟨(R (R Z1514 u85 85) u89 89),Z5785,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u105 Z2333 105),Z6792,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7701 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z676,Z5166,Z676,Z676⟩,⟨(R u96 Z1657 96),Z6028,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2479 112),Z6958,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3493⟩⟩,⟨⟨⟨Z152,Z3800,Z152,Z152⟩,⟨Z1031,Z5406,Z1031,Z1031⟩,⟨(R Z1975 u98 98),Z6332,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2821,Z7188,Z2821,Z2821⟩⟩,⟨⟨(R Z351 u67 67),Z4812,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1315,Z5597,Z1315,Z1315⟩,⟨(R u122 (R u105 Z2165 105) 122),(R Z6694 u123 123),(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,⟨(R u57 Z3106 57),(R Z7397 u123 123),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z550,Z5063,Z550,Z550⟩,⟨(R u96 Z1547 96),Z5817,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2364 48),Z6855,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3337,(R Z7729 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z736,Z5203,Z736,Z736⟩,⟨Z1796,Z6080,Z1796,Z1796⟩,⟨Z2628,Z7022,Z2628,Z2628⟩,Z3536⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3832,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1140,Z5462,Z1140,Z1140⟩,⟨Z2010,Z6400,Z2010,Z2010⟩,⟨Z2841,Z7257,Z2841,Z2841⟩⟩,⟨⟨Z404,Z4872,Z404,Z404⟩,⟨(R u32 Z1414 32),Z5704,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2240 u123 123),(R Z6729 u123 123),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R Z3154 u121 121),Z7460,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z613,Z5097,Z613,Z613⟩,⟨(R u32 Z1582 32),Z5869,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2407 48),Z6887,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3395,Z7803,Z3395,Z3395⟩⟩,⟨⟨Z772,Z5248,Z772,Z772⟩,⟨(R u34 Z1834 34),Z6134,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2674,Z7059,Z2674,Z2674⟩,Z3617⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3876,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u83 Z1181 83),Z5502,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R u48 Z2035 48),(R Z6532 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2891,(R Z7305 u123 123),Z2891,Z2891⟩⟩,⟨⟨(R Z483 u9 9),Z4929,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1452 96),Z5748,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2280 112),(R Z6753 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3228,(R (R Z7520 u89 89) u123 123),Z3228,Z3228⟩⟩,⟨⟨Z652,Z5138,Z652,Z652⟩,⟨(R u32 Z1638 32),(R Z5985 u89 89),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2456 48),Z6918,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3445,(R Z7844 u123 123),Z3445,Z3445⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5272,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1899,Z6166,Z1899,Z1899⟩,⟨Z2750,Z7094,Z2750,Z2750⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3756,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1015,Z5309,Z1015,Z1015⟩,⟨Z1948,Z6272,Z1948,Z1948⟩,⟨Z2795,Z7162,Z2795,Z2795⟩⟩,⟨⟨Z320,Z4763,Z320,Z320⟩,⟨(R u96 Z1241 96),Z5563,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u105 Z2113 105),Z6626,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨Z3009,Z7372,Z3009,Z3009⟩⟩,⟨⟨Z522,Z5030,Z522,Z522⟩,⟨(R (R Z1518 u85 85) u89 89),Z5791,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u105 Z2340 105),Z6805,(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3320,(R Z7707 u89 89),Z3320,Z3320⟩⟩,⟨⟨Z680,Z5172,Z680,Z680⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z6036,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u112 Z2483 112),(R Z6987 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3512⟩⟩,⟨⟨⟨Z161,Z3816,Z161,Z161⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5416,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1989,Z6346,Z1989,Z1989⟩,⟨Z2828,Z7207,Z2828,Z2828⟩⟩,⟨⟨Z357,Z4822,Z357,Z357⟩,⟨Z1350,Z5652,Z1350,Z1350⟩,⟨(R u122 (R u105 Z2172 105) 122),(R Z6710 u123 123),(R u122 (R u105 Z2172 105) 122),(R u122 (R u105 Z2172 105) 122)⟩,⟨(R u57 Z3112 57),(R Z7435 u89 89),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z559 u67 67),Z5067,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1558 96),Z5834,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2378 112),Z6862,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3352,Z7772,Z3352,Z3352⟩⟩,⟨⟨Z740,Z5218,Z740,Z740⟩,⟨(R Z1812 u97 97),Z6088,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2648,(R Z7029 u123 123),Z2648,Z2648⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3858,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1144 u85 85),Z5472,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2018,(R Z6504 u89 89),Z2018,Z2018⟩,⟨Z2864,Z7266,Z2864,Z2864⟩⟩,⟨⟨(R u105 (R u65 Z441 65) 105),Z4900,(R u105 (R u65 Z441 65) 105),(R u105 (R u65 Z441 65) 105)⟩,⟨(R u32 Z1425 32),Z5720,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2248 48),Z6733,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3158,(R Z7477 u123 123),Z3158,Z3158⟩⟩,⟨⟨Z618,Z5106,Z618,Z618⟩,⟨(R u96 Z1602 96),Z5879,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2411 48),Z6896,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3417,Z7808,Z3417,Z3417⟩⟩,⟨⟨Z777,Z5257,Z777,Z777⟩,⟨Z1853,Z6145,Z1853,Z1853⟩,⟨(R Z2678 u114 114),Z7064,(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3632⟩⟩,⟨⟨⟨Z282,Z3880,Z282,Z282⟩,⟨(R Z1198 u85 85),Z5524,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2044 48),Z6580,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 (R u49 Z2911 49) 57),Z7315,(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z491,Z4957,Z491,Z491⟩,⟨Z1472,Z5753,Z1472,Z1472⟩,⟨(R u112 Z2287 112),(R Z6762 u123 123),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3252,Z7538,Z3252,Z3252⟩⟩,⟨⟨Z657,Z5143,Z657,Z657⟩,⟨(R u96 Z1645 96),Z5996,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2465 48),Z6928,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3451⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5282,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1906,(R Z6190 u89 89),Z1906,Z1906⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7123 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3760,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u83 Z1019 83),Z5368,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1959,(R Z6288 u123 123),Z1959,Z1959⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7168 u123 123),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z329,Z4774,Z329,Z329⟩,⟨(R u96 Z1247 96),Z5577,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u105 (R Z2131 u97 97) 105),(R Z6668 u123 123),(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨(R Z3073 u58 58),Z7384,(R Z3073 u58 58),(R Z3073 u58 58)⟩⟩,⟨⟨(R Z536 u9 9),Z5053,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1523 32),Z5807,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2350 48),(R Z6834 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3324,(R Z7718 u89 89),Z3324,Z3324⟩⟩,⟨⟨Z697,Z5182,Z697,Z697⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u50 50),Z6044,(R (R u34 (R Z1737 u33 33) 34) u50 50),(R (R u34 (R Z1737 u33 33) 34) u50 50)⟩,⟨(R u113 Z2511 113),Z7001,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3521⟩⟩,⟨⟨⟨Z165,Z3823,Z165,Z165⟩,⟨(R u21 Z1102 21),Z5423,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1994,Z6370,Z1994,Z1994⟩,⟨Z2833,Z7214,Z2833,Z2833⟩⟩,⟨⟨Z366,Z4848,Z366,Z366⟩,⟨(R Z1354 u89 89),Z5671,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2208,Z6715,Z2208,Z2208⟩,⟨(R u57 Z3124 57),(R Z7440 u89 89),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z565,Z5071,Z565,Z565⟩,⟨(R u32 Z1573 32),Z5842,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2388 112),Z6873,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3378,Z7783,Z3378,Z3378⟩⟩,⟨⟨Z745,Z5225,Z745,Z745⟩,⟨(R (R Z1817 u67 67) u97 97),Z6100,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2659,Z7038,Z2659,Z2659⟩,Z3572⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3862,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1148,Z5478,Z1148,Z1148⟩,⟨Z2022,(R Z6514 u89 89),Z2022,Z2022⟩,⟨Z2869,Z7279,Z2869,Z2869⟩⟩,⟨⟨Z459,Z4909,Z459,Z459⟩,⟨(R u32 Z1432 32),Z5727,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2259 48),Z6740,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3182,(R Z7484 u123 123),Z3182,Z3182⟩⟩,⟨⟨Z634,Z5111,Z634,Z634⟩,⟨(R u96 Z1606 96),Z5951,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2430 112),Z6903,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3427,Z7814,Z3427,Z3427⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5261,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1866 u98 98),Z6150,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2713 113),(R Z7071 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3641⟩⟩,⟨⟨⟨Z293,Z3884,Z293,Z293⟩,⟨(R u32 Z1210 32),Z5537,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2050 48),Z6588,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 Z2988 122),(R Z7345 u89 89),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z498,Z4992,Z498,Z498⟩,⟨(R u21 Z1483 21),Z5760,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2315,Z6770,Z2315,Z2315⟩,⟨(R Z3262 u123 123),Z7556,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z664,Z5147,Z664,Z664⟩,⟨(R u96 Z1649 96),Z6010,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2471 48),Z6937,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3458⟩,⟨⟨(R u83 Z967 83),Z5287,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R Z1918 u97 97),Z6216,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2769,Z7137,Z2769,Z2769⟩,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31177 ok31177)
