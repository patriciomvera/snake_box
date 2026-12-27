import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s13672 : Store4 := (node (node (node (node (node (lf 1138821) (lf 8412670170696942895236) (lf 115457138711704186097745982) (lf 693631310845132812)) (node (lf 679957) (lf 6107603027) (lf 3293515) (lf 882796790993436692)) (node (lf 57727112224777) (lf 6376087583) (lf 756694358065217564) (lf 13556596772)) (node (lf 12416622745) (lf 1144046262788145326) (lf 1144052854756982908) (lf 1071967769371164722))) (node (node (lf 110511187435657) (lf 99135164195684672269221896) (lf 3178765) (lf 135249326424076)) (node (lf 12215107736) (lf 16443416787) (lf 3309923) (lf 134148203626516)) (node (lf 34637770711055) (lf 1908841) (lf 1134996726899245086) (lf 9224317884044176670758)) (node (lf 4094124061) (lf 7718199347) (lf 7896017206044386557996) (lf 9224281871739832057924))) (node (node (lf 42334217805837) (lf 8634004080183119200394) (lf 3178789) (lf 9529868302)) (node (lf 981886983818403978) (lf 8120901657) (lf 3342709) (lf 1126010965704917012)) (node (lf 16174686381) (lf 1925227) (lf 1135001675037114412) (lf 115462009143366)) (node (lf 4228341791) (lf 140204444672183) (lf 78074452492296) (lf 4228341791))) (node (node (lf 113811198697611) (lf 61028197523471) (lf 3547567) (lf 909811792090447892)) (node (lf 270353) (lf 120410684874907) (lf 3506559) (lf 9224119719063502241818)) (node (lf 16376103093) (lf 8389533741) (lf 1135009371618508858) (lf 137454926381166)) (node (lf 104466222612656) (lf 69827243499579) (lf 909801896485994504) (lf 104466222612656)))) (node (node (node (lf 106663500660868) (lf 1468220762757857351) (lf 140204511707326) (lf 9224065668171392303116)) (node (lf 1234031381231910932) (lf 7718264915) (lf 3391835) (lf 13556596756)) (node (lf 128105521160359) (lf 12987084340326780502048) (lf 837759151358033948) (lf 115454224252964)) (node (lf 16711622809) (lf 111225898279995991730552880) (lf 7822194189957278826520) (lf 1044950569250865202))) (node (node (lf 900803498022609028) (lf 110514274869385) (lf 3457297) (lf 7748515293456293724172)) (node (lf 10330573015638421438472) (lf 65426781003847) (lf 3309929) (lf 909834881834975252)) (node (lf 105015105872015) (lf 1621357445551554600) (lf 954855490918711336) (lf 14093533234)) (node (lf 12685107381) (lf 13724918087124272185396) (lf 9297969755648862617644) (lf 8781596046065551425610))) (node (node (lf 112709673787525) (lf 5167996997) (lf 3309861) (lf 130851414065166)) (node (lf 10478020867438799962124) (lf 67626072694859) (lf 3408249) (lf 1108000964973576212)) (node (lf 3691421747) (lf 8255299691) (lf 918833290969448500) (lf 127556905664586)) (node (lf 12819325087) (lf 136356019486902) (lf 74770146295816) (lf 12819325087))) (node (node (lf 927837190414786698) (lf 131405532717199) (lf 3293509) (lf 1098962979258581012)) (node (lf 160532187676709) (lf 1794253) (lf 837759150552727568) (lf 115459056353306)) (node (lf 65424633258023) (lf 1639371844128178220) (lf 1080976071694614604) (lf 909834881834975282)) (node (lf 1728707) (lf 140204713140459) (lf 1098953083654127624) (lf 1728707)))) (node (node (node (lf 107761535877253) (lf 113263121064130) (lf 1056881) (lf 9395650572)) (node (lf 5704491029) (lf 119860996235458) (lf 3440993) (lf 16375513108)) (node (lf 1417261) (lf 1876163) (lf 1116982328255512604) (lf 1126010965704917028)) (node (lf 138001394393243) (lf 8255348851) (lf 7527046288075924013086) (lf 1126015363751493682))) (node (node (lf 10403029131) (lf 50033081294923) (lf 3375389) (lf 693632409685622798)) (node (lf 12349284488) (lf 16577650899) (lf 3244399) (lf 1107993268392067092)) (node (lf 3288703017) (lf 136905372803273) (lf 837764099630121004) (lf 16509747250)) (node (lf 12685058221) (lf 136905641074869) (lf 9150485879449511854132) (lf 9076897078030818508882))) (node (node (lf 7527046286980775231620) (lf 13758980293) (lf 3227943) (lf 1098956382189010958)) (node (lf 10551960982613844549658) (lf 12765696389844702937114) (lf 3244411) (lf 1126034055449444372)) (node (lf 29140480991253) (lf 16040943819) (lf 1116991674574110772) (lf 127557442535506)) (node (lf 17114325151) (lf 136905775554793) (lf 107761266884616) (lf 17114325151))) (node (node (lf 82209907429036952849055752) (lf 5436465229) (lf 3227975) (lf 3355738132)) (node (lf 161631833538599) (lf 2072789) (lf 756694357796782104) (lf 1125984577425653786)) (node (lf 1515577) (lf 13503584176538449985582) (lf 981901277938794580) (lf 1098986069003108402)) (node (lf 178126521434181) (lf 2072701) (lf 78074720927756) (lf 178126521434181)))) (node (node (node (lf 92918464454789) (lf 57729259987013) (lf 3482023) (lf 115458116829196)) (node (lf 12282224793) (lf 46734814781461) (lf 3162467) (lf 108856349179924)) (node (lf 11812577420) (lf 16443580645) (lf 837759151492251678) (lf 111061815083046)) (node (lf 137451571470490) (lf 7986896979) (lf 7379508371979579588652) (lf 1108019656671526962))) (node (node (lf 13624369291) (lf 1486246157188972619) (lf 3490077) (lf 882783596853755918)) (node (lf 50031738724379) (lf 5973385289) (lf 3178869) (lf 945866977925742612)) (node (lf 11879702697) (lf 1117024664621449416) (lf 954857689941966892) (lf 127556503011396)) (node (lf 16980091053) (lf 1135041811574325428) (lf 1056818) (lf 9224480053213180903534))) (node (node (lf 1216014783430656015) (lf 1695823) (lf 3350935) (lf 747682203089190932)) (node (lf 104464276209806) (lf 16846119115) (lf 3441021) (lf 1125984577425539098)) (node (lf 64324987297813) (lf 8389484621) (lf 954865386523361338) (lf 137453047332946)) (node (lf 1564849) (lf 2056315) (lf 127552476479496) (lf 1564849))) (node (node (lf 96766755192968) (lf 7583965257) (lf 3490121) (lf 115454224138260)) (node (lf 100067236438178) (lf 2072733) (lf 918823944382414872) (lf 9224317877447106904090)) (node (lf 12416639145) (lf 140203907735727) (lf 1135026963804553306) (lf 1044943972181000242)) (node (lf 125908377215173) (lf 16980598973) (lf 882782497342128140) (lf 125908377215173))))) (node (node (node (node (lf 1335429) (lf 8412670172895966150788) (lf 115457138711701987074490430) (lf 84671790792716)) (node (lf 417819) (lf 7718215763) (lf 3342667) (lf 409620)) (node (lf 97318121824393) (lf 6376054863) (lf 774708756574732316) (lf 14093533220)) (node (lf 16711622837) (lf 1144045712696787118) (lf 6641602564839673528336) (lf 1098989367538040882))) (node (node (lf 110512261177481) (lf 99135754527527676485877768) (lf 3293453) (lf 137448349712396)) (node (lf 14362591384) (lf 134704470319301) (lf 3342691) (lf 135247849472020)) (node (lf 61026049777679) (lf 66528037642313) (lf 810740302842593320) (lf 13153894450)) (node (lf 4094009373) (lf 2007157) (lf 8043591158634331406380) (lf 9224317900536851087428))) (node (node (lf 1207006484530069517) (lf 8634058123378647646346) (lf 3195173) (lf 107761669537806)) (node (lf 981886983952621706) (lf 1794139) (lf 3211639) (lf 1044950569250865172)) (node (lf 11879653521) (lf 909419) (lf 918829992434565166) (lf 127556637229126)) (node (lf 8523341883) (lf 140204310192311) (lf 693629111150739464) (lf 8523341883))) (node (node (lf 113811198828687) (lf 100949364644900102929432590) (lf 3178821) (lf 945840589646282772)) (node (lf 1368227) (lf 138003407855771) (lf 734170311808974864) (lf 10335174682)) (node (lf 1499191) (lf 7583932461) (lf 1144016570873266234) (lf 137455329034356)) (node (lf 1614019) (lf 114248139091603013227069530) (lf 945830694041829384) (lf 1614019)))) (node (node (node (lf 9463472261) (lf 179225630408775) (lf 1056895) (lf 9395535884)) (node (lf 1946361877) (lf 120410953392339) (lf 3318163) (lf 14093533204)) (node (lf 128104447402121) (lf 942187) (lf 918823944650850332) (lf 945863679390810148)) (node (lf 1531963) (lf 16175186096) (lf 6641602571436743295004) (lf 1071972167417741362))) (node (node (lf 900812294115631236) (lf 128106595131529) (lf 3358995) (lf 9224254819355742208012)) (node (lf 10330573028833030774804) (lf 12618104422856315822162) (lf 3178861) (lf 945863679390810132)) (node (lf 131403384938639) (lf 136905372803301) (lf 981877088682983464) (lf 15570108466)) (node (lf 12685107373) (lf 13724936101522781667380) (lf 9371756731943835041836) (lf 9224444004624952574026))) (node (node (lf 6346382602072256233604) (lf 42336231399437) (lf 3326245) (lf 891790796242960398)) (node (lf 10478020867438799912972) (lf 50033349713947) (lf 3449251) (lf 1126015363751493652)) (node (lf 7717953587) (lf 7449960523) (lf 954862087988478004) (lf 130855440597066)) (node (lf 17114325175) (lf 139654554370230) (lf 882780298318872584) (lf 17114325175))) (node (node (lf 927837191354310794) (lf 131405532684431) (lf 3342661) (lf 1107970178647539732)) (node (lf 1368103) (lf 2072795) (lf 918823943845543952) (lf 134150754304026)) (node (lf 12416639143) (lf 1639378441197944876) (lf 1117004868713644108) (lf 945863679390810162)) (node (lf 1613893) (lf 1144052860663447770) (lf 1107960283043086344) (lf 1613893)))) (node (node (node (lf 1122313) (lf 117661167575234) (lf 3252619) (lf 107761535320076)) (node (lf 29139004497941) (lf 119861130453186) (lf 3490145) (lf 16509747220)) (node (lf 3288703013) (lf 1876131) (lf 1134996726765027356) (lf 1098993765584617508)) (node (lf 138001528610971) (lf 7852679251) (lf 6641602578033813061672) (lf 1099009158747635762))) (node (node (lf 13624254603) (lf 12175328519692063703115) (lf 3391773) (lf 78067741655054)) (node (lf 1269787) (lf 16577650887) (lf 3285391) (lf 909835981346619412)) (node (lf 3288670225) (lf 136905372803241) (lf 900814494413422636) (lf 16778215474)) (node (lf 12685058205) (lf 1135043461982748884) (lf 9150548929844295155764) (lf 9224471030620763357266))) (node (node (lf 7527046286980976582788) (lf 112713566560397) (lf 3309863) (lf 9076897040647423164430)) (node (lf 86441664369572614550798350) (lf 14698569931) (lf 3375485) (lf 10335059994)) (node (lf 64324987412517) (lf 16846250187) (lf 1135006073083625524) (lf 130855977467986)) (node (lf 96718788214909369626001440) (lf 136905708437688) (lf 108860778528776) (lf 96718788214909369626001440))) (node (node (lf 79724190736521) (lf 5436465225) (lf 3293511) (lf 107756703219732)) (node (lf 100617059377319) (lf 1745053) (lf 774708756306296856) (lf 7453367395972985421850)) (node (lf 3825541145) (lf 140203907735787) (lf 1135023665269669972) (lf 1126007667169984562)) (node (lf 178126521466949) (lf 8389615733) (lf 693631310173995020) (lf 178126521466949)))) (node (node (node (lf 110510650499205) (lf 40136939708425) (lf 3514795) (lf 127552744914956)) (node (lf 14429708441) (lf 64327135158293) (lf 3195235) (lf 111055640870932)) (node (lf 12617883788) (lf 15638241477) (lf 878304192522305566) (lf 115459861659686)) (node (lf 137451705688218) (lf 7986896947) (lf 7527082324569524437036) (lf 1126034055449444402))) (node (node (lf 1155085) (lf 120410282221707) (lf 3522845) (lf 1098956382188765198)) (node (lf 6107389979) (lf 8120901717) (lf 3195253) (lf 1044946171204288532)) (node (lf 11879702673) (lf 1117024664621449384) (lf 963864889196724268) (lf 134153572876356)) (node (lf 16980091037) (lf 2023543) (lf 5682227753418909384712) (lf 9224480056511715786868))) (node (node (lf 96216999387275) (lf 61028197556295) (lf 3375425) (lf 10334978068)) (node (lf 270367) (lf 14698504347) (lf 3506557) (lf 91269800181786)) (node (lf 12617973941) (lf 8389484589) (lf 963872585778118714) (lf 134155988795496)) (node (lf 1548473) (lf 69827377979483) (lf 137448081276936) (lf 1548473))) (node (node (lf 96766755176584) (lf 7583965201) (lf 3162443) (lf 127550328438804)) (node (lf 1384489) (lf 1135026967093543068) (lf 954852741401444376) (lf 409636)) (node (lf 12416639129) (lf 140203773255855) (lf 1144034163059310682) (lf 1071965570347876402)) (node (lf 125907840311429) (lf 16980549821) (lf 909804095509004300) (lf 125907840311429))))) (node (node (node (node (lf 1335435) (lf 1630279) (lf 140204578889967) (lf 7453178237092054122508)) (node (lf 679963) (lf 6107619411) (lf 3359055) (lf 13153894420)) (node (lf 128104984289447) (lf 6376054815) (lf 810737553593761820) (lf 16375513124)) (node (lf 12416524441) (lf 1974385) (lf 9297933711458680799248) (lf 1107996566926999602))) (node (node (lf 110512261243017) (lf 99135754527527676485861384) (lf 3326221) (lf 945832893065084940)) (node (lf 14362787992) (lf 16443416773) (lf 3178857) (lf 137447141163028)) (node (lf 11142328850567662002190) (lf 62129453998121) (lf 837761900606865448) (lf 13288128562)) (node (lf 8389107757) (lf 68727597867093) (lf 8855247897879028072492) (lf 9224480030123436720196))) (node (node (lf 1207006484530167821) (lf 8634058124478159274122) (lf 3227941) (lf 111060204470286)) (node (lf 15944730714125) (lf 67626341195859) (lf 3252619) (lf 1071972167417741332)) (node (lf 16174686377) (lf 1007723) (lf 837768497676632116) (lf 130855172161606)) (node (lf 12819325111) (lf 139654621749462) (lf 74769206771720) (lf 12819325111))) (node (node (lf 783713206245908618) (lf 131405532717255) (lf 3195205) (lf 1044919782924828692)) (node (lf 160531650773029) (lf 138003407790235) (lf 756694357259911184) (lf 107762474844186)) (node (lf 31339772796967) (lf 8389238829) (lf 954875282128011340) (lf 137455463252086)) (node (lf 1630403) (lf 114248139091603013227069498) (lf 1044909887320375304) (lf 1630403)))) (node (node (node (lf 13221568645) (lf 179226167279687) (lf 1056893) (lf 76969169682444)) (node (lf 3556974613) (lf 981902380739748034) (lf 3375457) (lf 15570108436)) (node (lf 828759099802173576) (lf 23757471850) (lf 954852741669879836) (lf 1098986069003108388)) (node (lf 67624193450035) (lf 16175136944) (lf 7527046286976412385308) (lf 1098993765584617522))) (node (node (lf 900812294652502148) (lf 110514207752328) (lf 3408153) (lf 7748542315054057996300)) (node (lf 10330573028833030774792) (lf 135804116164807) (lf 3244397) (lf 1044942872669356052)) (node (lf 1071961176731410574) (lf 132506789388489) (lf 810742501865848876) (lf 15972810802)) (node (lf 12685107357) (lf 139104933028021) (lf 7600878308063751618604) (lf 9224480033421971603530))) (node (node (lf 7526974222789667537028) (lf 5167996941) (lf 3162407) (lf 909805195020877838)) (node (lf 103914386186381) (lf 67626072694811) (lf 3187075) (lf 1108013059601661972)) (node (lf 7717969971) (lf 8255266891) (lf 981883685752750132) (lf 135253487173706)) (node (lf 12819226783) (lf 66528440393833) (lf 945830694041583624) (lf 12819226783))) (node (node (lf 1187857) (lf 130855776895174) (lf 3162439) (lf 1125984577425457172)) (node (lf 161631296618535) (lf 1794205) (lf 954852740864573456) (lf 137449289236506)) (node (lf 12819292327) (lf 1957999) (lf 1135019267223158860) (lf 1044942872669356082)) (node (lf 46734412161093) (lf 1144052860663447738) (lf 1125974681821003784) (lf 46734412161093)))) (node (node (node (lf 22541666230281) (lf 117661570228418) (lf 3318163) (lf 108861046964236)) (node (lf 46731190542357) (lf 1744981) (lf 3514795) (lf 16778215444)) (node (lf 3020201997) (lf 1925283) (lf 1144003926019784732) (lf 1126015363751493668)) (node (lf 104466222637210) (lf 7852679219) (lf 6641611587432091074604) (lf 1108016358136594482))) (node (node (lf 10403045515) (lf 1486246156383649867) (lf 3440925) (lf 9529622542)) (node (lf 32437673631771) (lf 135254360342726) (lf 3309935) (lf 945864778902454292)) (node (lf 7583703081) (lf 132506789159081) (lf 918828892922937388) (lf 111063828348996)) (node (lf 16980091061) (lf 1135043461982748852) (lf 76974471151628) (lf 9224480037820018114642))) (node (node (lf 1171471) (lf 13758980237) (lf 3326247) (lf 9224470993237368012814)) (node (lf 10671579279) (lf 16846119123) (lf 3391869) (lf 909811792090529818)) (node (lf 64324987412501) (lf 137454927306954) (lf 918834390481076278) (lf 134154512400466)) (node (lf 1564861) (lf 136905708339384) (lf 111059801817096) (lf 1564861))) (node (node (lf 792713258540826760) (lf 5436448841) (lf 3342663) (lf 108856349065236)) (node (lf 95668787273890) (lf 2072781) (lf 837759151089598488) (lf 7748515301152875118618)) (node (lf 8120639513) (lf 132507192090831) (lf 981902377450422358) (lf 909835981346619442)) (node (lf 125907840344261) (lf 14020102025499227619388) (lf 76968230027276) (lf 125907840344261)))) (node (node (node (lf 92919001325701) (lf 57729259986953) (lf 3547567) (lf 130851279847436)) (node (lf 14429905049) (lf 64327135043605) (lf 3228003) (lf 115454224252948)) (node (lf 1433647) (lf 16443547845) (lf 918823944785068062) (lf 7748542329347709157414)) (node (lf 1548349) (lf 8255332435) (lf 7600869300864496861228) (lf 1126035154961088562))) (node (node (lf 24740957921293) (lf 8634058124478226456770) (lf 3359007) (lf 84671925010446)) (node (lf 837756402579759242) (lf 5973385241) (lf 3277173) (lf 1098989367538040852)) (node (lf 16174686383) (lf 1080992018976014504) (lf 981879287706239020) (lf 137452107808836)) (node (lf 1564735) (lf 13798705064518622036022) (lf 76974940848136) (lf 1564735))) (node (node (lf 113809185431691) (lf 43435743043599) (lf 3440961) (lf 882790193923571732)) (node (lf 270365) (lf 16846119067) (lf 3383707) (lf 7453232287984164061210)) (node (lf 134153036562613) (lf 7181279277) (lf 981886984287633466) (lf 137454523727976)) (node (lf 1548465) (lf 69827377979451) (lf 882780298319118344) (lf 1548465))) (node (node (lf 221205) (lf 50033618231379) (lf 3195211) (lf 134148203511828)) (node (lf 22542605918217) (lf 6376087631) (lf 981874339165716504) (lf 13153894436)) (node (lf 16711622839) (lf 1144046262788374734) (lf 1135039058432458864) (lf 945866977925742642)) (node (lf 125908377182341) (lf 139105000128700) (lf 945832893064839180) (lf 125908377182341))))) (node (node (node (node (lf 1597579) (lf 47834058006599) (lf 140204511772862) (lf 7748326142271943819276)) (node (lf 679987) (lf 7718232147) (lf 3359063) (lf 13288128532)) (node (lf 101716168335497) (lf 8523604047) (lf 819744752848519196) (lf 16778215460)) (node (lf 16711622825) (lf 7584211049) (lf 6641602569237720039448) (lf 1126010965704917042))) (node (node (lf 756688309946753156) (lf 128106595147973) (lf 3211535) (lf 1044912086343630860)) (node (lf 14362787998) (lf 1761367) (lf 3211625) (lf 891820483057057812)) (node (lf 97318524477583) (lf 1621361844068098088) (lf 918826693899681832) (lf 13556596786)) (node (lf 8389107741) (lf 13724936103172250681396) (lf 9150395803058917769260) (lf 9224480031222948347974))) (node (node (lf 86321394720901) (lf 1679437) (lf 3260709) (lf 115458251046926)) (node (lf 10478020867438799962132) (lf 67626341195851) (lf 3309943) (lf 1098993765584617492)) (node (lf 16174686353) (lf 876619) (lf 900818892459933748) (lf 115462277578826)) (node (lf 12819325103) (lf 139654621749430) (lf 9126969352) (lf 12819325103))) (node (node (lf 927828394321764490) (lf 113813078204559) (lf 3260741) (lf 1071941381091704852)) (node (lf 160532187643941) (lf 1794261) (lf 774708755769425936) (lf 111061009776666)) (node (lf 65424767508519) (lf 1639378441600843852) (lf 981896879892283468) (lf 891820483057057842)) (node (lf 1663171) (lf 114248139087094465260372026) (lf 1071931485487251464) (lf 1663171)))) (node (node (node (lf 13221601413) (lf 179226167328839) (lf 1056889) (lf 1098955282677268492)) (node (lf 3557007381) (lf 117661972979906) (lf 3408225) (lf 15972810772)) (node (lf 1044936280432255112) (lf 1925349) (lf 981874339434151964) (lf 945866977925742628)) (node (lf 67623924949019) (lf 7986913395) (lf 6641602572536254922782) (lf 1108000964973576242))) (node (node (lf 9597722763) (lf 1663051) (lf 3424537) (lf 9224479999337111142412)) (node (lf 84628054252200188107194376) (lf 14430134471) (lf 3211631) (lf 1071964470836232212)) (node (lf 7583703087) (lf 136904835899561) (lf 878300894926897196) (lf 16375513138)) (node (lf 16980091067) (lf 136905641205973) (lf 7527109346167288709164) (lf 9003083080138081812562))) (node (node (lf 7527046286980976582794) (lf 5167947789) (lf 3211559) (lf 1071934784022134798)) (node (lf 10537361549) (lf 67626072629275) (lf 3219847) (lf 1108019656671526932)) (node (lf 1482805) (lf 16846282987) (lf 1080962877555081268) (lf 137452510462026)) (node (lf 17114325167) (lf 113643749955257345633878072) (lf 9127215112) (lf 17114325167))) (node (node (lf 9346855575561) (lf 1071970524325265550) (lf 3211591) (lf 294932)) (node (lf 161631833489447) (lf 1745101) (lf 734172511369134104) (lf 909811792090644506)) (node (lf 16577388711) (lf 13503521126143666798638) (lf 1144026466477916236) (lf 1071964470836232242)) (node (lf 178125984563269) (lf 1135045110511911098) (lf 9224479997138087886856) (lf 178125984563269)))) (node (node (node (lf 1188989886728962057) (lf 1646665) (lf 3350935) (lf 111060070252556)) (node (lf 46732801187861) (lf 64327135158341) (lf 3539297) (lf 107756703334420)) (node (lf 12617908397) (lf 128658162860194) (lf 774708756708950046) (lf 11140481062)) (node (lf 137451705696443) (lf 8255365235) (lf 6862999537914772619308) (lf 1126030756914511922))) (node (node (lf 13624270987) (lf 1486246157188956235) (lf 3473693) (lf 78068681179150)) (node (lf 50029859676187) (lf 5973401685) (lf 3506545) (lf 1107994367903711252)) (node (lf 7583703057) (lf 136904835670185) (lf 927836092177694764) (lf 115461874925636)) (node (lf 12684992669) (lf 1117027413064843444) (lf 409633) (lf 9224480049914646020200))) (node (node (lf 43433863553039) (lf 13758931085) (lf 3359023) (lf 84664811470868)) (node (lf 105014032031887) (lf 14698569883) (lf 3416479) (lf 945840589646364698)) (node (lf 64325524299813) (lf 8389533803) (lf 918836589504331834) (lf 135254024044626)) (node (lf 1564857) (lf 136905574121656) (lf 115457848393736) (lf 1564857))) (node (node (lf 96766755192972) (lf 5436448785) (lf 3424585) (lf 111055640756244)) (node (lf 100066833784994) (lf 1679517) (lf 878304192119652376) (lf 9224254827052323602458)) (node (lf 12416639157) (lf 140203907735759) (lf 1135024764781297750) (lf 945864778902454322)) (node (lf 112713432342661) (lf 16980599029) (lf 9395404812) (lf 112713432342661)))) (node (node (node (lf 92919001391241) (lf 57729259970569) (lf 3178761) (lf 134149814779916)) (node (lf 14429905055) (lf 14295916741) (lf 3260771) (lf 130849266090004)) (node (lf 26941189316623) (lf 134155989721284) (lf 981874339568369694) (lf 9224281855247157641254)) (node (lf 4094124077) (lf 8255332403) (lf 7822230229749414133804) (lf 7748542345840383574084))) (node (node (lf 42333143965709) (lf 8043708269824413548682) (lf 3522847) (lf 9529753614)) (node (lf 981871590655615114) (lf 8120901705) (lf 3309941) (lf 1107996566926999572)) (node (lf 11879686289) (lf 1117020815994978472) (lf 1080958479508570156) (lf 111063962566726)) (node (lf 4228341815) (lf 140204444672215) (lf 7748263089678137262088) (lf 4228341815))) (node (node (lf 113810124972175) (lf 61028197556239) (lf 3506497) (lf 891797393312530452)) (node (lf 270361) (lf 138003407855819) (lf 3408255) (lf 7748380193164053757978)) (node (lf 16376070325) (lf 8389533773) (lf 1080966176089964602) (lf 134156391448686)) (node (lf 1515697) (lf 68727731871803) (lf 891787497708077064) (lf 1515697))) (node (node (lf 417813) (lf 5839167571) (lf 3244363) (lf 11140382740)) (node (lf 57727112241189) (lf 8523604059) (lf 1134996726496591896) (lf 13288128548)) (node (lf 12416622761) (lf 1080995317913600174) (lf 1135043456478969976) (lf 1044946171204288562)) (node (lf 8412634141899923931268) (lf 69827243729007) (lf 1125976880844013580) (lf 8412634141899923931268))))))
set_option maxRecDepth 524288 in
private def p13672 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1134076489f88e6082a418c38f1061227609180ec91370e5424c4899806a02f40238064912f118c0f847eb8566085211ac7eb046920d610c8834912b20441054835906a082a449c063111d224609e838a911f073406c488d804a0614058488b870e21a41b44327879a0c9a444c2170679221e37a80830ed5221612d8234884b10942414883854e220614a828e851b0a9c14a828c90ff0b8c1494237849208da43ec2e3087d21ee0f4880290f307a43ff47778d6a01fc3bb43a7879a0e9a34cc08701021a6223cc49d061a11fc239847890ef087c19447f584ba08d206dc0e301b508ae11587f480a70a54148404f80a60004027487585aa0a4223cc25d08f121ce001887184060ba4148447988f2082a437c249093a0c3423f844b046f08dc1618291052a07ca436c2e3052121ae153829290d312ac24c48678636089c00781fe90cb0a7c148486385460a3a084c10901e92186186825d1059217e06680bc90bb096c3ed485b88e6083242cc00d0ffd215e1a7848a90ab0e1c1944105820a03d2429c08710a3020434b484f884a11aa426c2270421212e07e80e490931f0c42347f5801a1fd2423c25b041d211616182389087089c109481f8f8608323f1c2490fb51f4e0f1831b062d0fc607e844e81c30fc407044e1843a083226ec0810d3d0ea61e683a889af09743e982348327035403241918322064a26ac24d0fb5064e0c981e08993132426a83f4899f0934021c06f0085133610d820c8997020433844c584920a640f944c38202039225ec0fb01e912e609580f489670fdc1f744ad8492129e3e68234892b00c400781e30011122e0f1881e877b0f3424d84c307790fc620d84e086cf0fc41c2836688f308d410b824703fd1186126823488bb09741074401857a1172057c2bd015d088613a8220879f103c1e740c981ba0322063c0dd018d032e06e80ca81c3102c200407181c201c2054c0df015102ae06f80aa87eb10341fa443b88c210ea22cc49508f1109622c84248847122c2114477899611da244c4d70911022626e8088894b12cc25e44a1898a12b224bc4cf094d124626684b8891f1334252430d89420c32184c49706111236248830888bf123c184442b891a0c220e9c45f03a50226215808886e30ffc1a4837081b7078c3f140d181b60342069c0db01a51fe60f187f88feb078c3fa41ff83c607fa120c1e70481080e0f18202851f07a4147428d83d20a3209ac4110269084e0f2821284230794108429183d20a4211ec1e7047909160f3824481eb038c07a423f83ce08fa121c1e7048503de07180f681f3038c07c481b83c6206a22dc45b03a5210606a806690530b0c40347bf806a20a23dac7bf10821e741d087b490830e741cf878e8fab0d3415482c90fa91efe1cc839b072e1e42258c30d0f7e12c222bc4dd08ad20fe10587c588de110a24cc4990619105620a823905861f14149483d86961f6241dc2c30fb11f1615387c4852707a414948399022083241bc01900c91f463e882389027204c1054835902207ba403c0d5100d20ce005880290630f341de47df84921f7a404c0e908830c34404844089a3131425843e786920e5c1ff83e68827118c0f943e787ce104c268482f86921f12416c473041d20ae06a80a6893f127c186482981aa01aa257c4cf095d03c623a80f08fcb1f9407844a389460c3224dc49b0619209e10c81ee815f037404a8173015d12d61a5836f046a120425a4825828e01e21c4c4110711206e006831b1035088615c81ed0441208e06e81a10172031a22ec09508b9208618c83168f830794006822903fd10e624a8438887f07943e0441d883a10fa40fc31d062d00a6114802888670aec06e8175012a02bc21980c688bb037c40f40ad83a602b422e842f899610ba249c0dd016e0c0424980c8885300dc0044419883210a221ec4dd0879207e05784330195130e26784c2903b00cc004481b845607fa40cc00b00111f0e3e1830c8fb70c343ed8234886710cc26b842c902f00e40044815841a204e0f888118f9611b226ac4d709a9203e0f9846b101b1f9c0744469889a03ba225c48b08d1105e225841703e5202e3f884c888c70c342318809899a1262403c0350185201606a80be900700c4004441f899a107a400c2af04291ffe01a80088ffb0564074421583ca08523fdc1ad038a07823fcc2e705d2080a100c1e304011c560f2800889270c2421984d7091d106e20d849306111c4638a82cb0e211fde0c786108feb0c6c1004337866e0f5a227c30d089e03b21e5c40507951fce1a783168807102c18384028fe3135c21947ef898a1342243c4dd090d121626e8484895713342554473891611ca3f6c0ed01ce11363f0844c8fc700bc3f14417882e11aa3f5c7d10415115620b845488eb1154107841708e9109e26784268fd309741a387d98fb20c3223fc4c508fd1f9e20b844a8fcb0c34227c44f099e126a3f1c00f00111f8626684408843133421047df868e1f7620a82368fb71efc23f47d98942120411c47cd8f9a07ba240c48b09011056240830d082a12823ebc25b0fab08e43e9c20f0fa311bc23e47cf846e07cc3e6c47b0f97133423147c9801600bc00447c7849207ca3e2c30d041e1f0e24d846f899e11ba209c413093b127418647c1855e0a4a3dfc4c509391ef6267844e826b09e409a83250711) (ReplayFast.packedGroup 6 0xd141a3874e887f021c39340df86a6037a076c47501d90ebe21f82af05ce0a3a197c16f01ee0f241978187075e0f5a0bdc17b0161213e4278042902f0ab443f47ed868a0c323bdc0370ef50f9e0c583e688c30d1c23047a38fc2228a3d0c0fd01cd1e7e1e383730671105e3fe829d082d1c8638180850da51c7e18d833e827303dc09c80f88e3b040c09380f48e230ff417586e08e1f050c03d45af83aa056a0d0c1a3034216ba37bc1e7102d0b46118845f09120b42131c20704c513de18c833c89eb13d427b80088deb08c4168451b8a32146c00441b38366056a379c2b110fd1b8615082908dbf03fc41a836311791b6607e87ec8daf1b5c36c82cb059a1e8236cc7a3059e1e7a36bc6f70dea0b2437946d58dbe1b6436b82c90da91b7e38882cf059a1c3a36ec6dd0e421b7c167871c8dbb1b8416682c90db91b8638f86e08797051c03b43c5816202820bec3c50fe60f2c0be831b07ad24e649c8716839305840cb81c9017d24f6071893b0e2d07fe10082ef03fd24ee03f867e9273021c38d493781c6002248ac297122924d608a80e89267048c396493180721b4a483c031120d1e563dc8794876b0c641da49238632248a3d9c3a10f6521ee071887a80530034014490f8072243a478c03911e1241e16d8906925f00cc470492d828a0e32495c1e701c60d4c4104929821603da06fc03701bd222607184288f571eac23787bd04162224076490f86a6243a478c35311e1249e19f8145071524961a8831692470f441d9492185961d3a1f1c3ff07c5247e1a5872c911303ec444488590320ee23d5c38506dd1c7e165871e888b04fc44243b7888a039210ac3430f5506661e883b681bf099c06f8214819f033c0cc491d85b608fa3dcc39b073e1ee248dc731072e1cca0e5c26b0256072c3bc48e186a2238248cc68307361a4a3c7c78f071e1e323cac795072e1e5a328c16b0ca10c961278115064911461a18450922f0d2c2514915853a1a2a481c347120523be08088ee9227213c074491186960c32487c2e50485243608a824f018a01140f9490b868e1a2225ac25f096924261a1868e920f095412149058e5e0c6439547d184ba1f4422e4451870e1142481c3430e95213e2118448808b213c022480d822a2032480c8fd0d0523fe1278115008923f608a87fc91eb23d424c48f7853223da47dc24f104d23e60a981510d2123de14b869091eb1f2c41348f3853a05641ac43ab853a05641c883aa8f670e541cf87b291e30b9412248ef82a2039a44ac21b112922ce1a286ec80e7091c459820a809701cc02548ed861e04f2475c3430e59225644a88c6821f03d407c8179021d23a610d820a864b0c3424e8499089612843f0832503dd11162228368917f086c45f48e78fce228a228c36f08a22292192c32506d10ca610c87e10f96123c072882706c60ca2472c247082522160d8811690930d2c42444bf897e22121aec0e906ba231a322c3470c891116250844491c7071447144bd8fce047425e80e690bb0d0c124885c830b05ac0c280f691c7071c07c4651820e03da1d5c345075518ee1a1830c89a305bc07b44c589a218ec0a8865088c70d1c23184c491c3099412282e9048110160b7840501ee0f1c197818707ad237e10d81f090330b9c177824284670924119463788da08322c8c31306222062268c15302b218da233c19b09a108de1a3823686b7054c1acc3ab06b207cc23584670fce12941ad80e886b30d741ac85908757127c2518413094a1f9c1d5836501d121be1a3886e91bb0d1c1248412917709943f540df85d20912056c0df0159222e1a1888a8fc70d1c3f143a7871e0e9a1d4c38f075121ce189887289a30d4c45d41d183a2101a078c261024603c2228c4d108a10e260b780f8825f04bc1c4417583be07740ad40ad858205d4056437186920dc246dc2b10525236615182908853079c21448d786320f4419c433b86320f4419d436b868a0daa264c4c9079d235617484b28e1b235433e82990e19235614b829b0ce5207e10c881e91a705bc3bc435b86b60eaa468c1190a6920160008804919f0d0c24c48cd86a20912465c22706360cf2464c11501c922161f98391053a05641d543b587a20ed21b5c3f307220daa1fac1a707e9046e17680bc823304640ee811a87030d2c4424137826e09ec1c44215806e099c12041cb842a0dfc1c0834f03951dee1a882690481193e0b680f887070e0c326c64d04be09843ba464d8f0209743bd464b83a203621c1c64f0c96096c326413d86fa0e0c09e838c8ef304ac07c476d8ef2086c3b648c7843607ba0c2c1850141231616f829291870a3c17382929183042c07a423984be08e245fc29d03e122f610c8329041611cc25443c5880a0f1245dc2df048522e61a7882087870ac41474337830e0cda0e5c1cb0786101a0c4c189016122de16f829083370ba4177829083330144026813f00f105860cc81d50335057e0b081db02bd22d612388b384b2090225fc44b097d16461d5880d098116362d7858d016a1642420c035108122c61cb830c915f110407348ad84961f6a1b8c371072e12c2434c24903de112c1a3830c86d721a41b54325864a0392455c03905c2090a11ac25d046922a60718316914f027c032487b801621ea248c4910931229607f80ec9147056407348a1871e0c32226c0ff01ca)) (q (ReplayFast.packedGroup 6 0x140cf809905d2049406080150a2615842bc80b9015216041f086ec815300540bd857301320ba42bc8005033e0494060819b0ac2144c05c86e904fa15dc189815f0766060c1df85af080d012e002819f01320ba409280c10226066c00a817b0626057c1d9804b0a2615cc2b08579034602e406486e9015210c4162827d07c210f42bb8581077e101c0e881bd01a21482025c19f01320ba4092817b0156012c2ac857101720f7c05440ab833e026417481250336142428783df0152188c12a89210eb102a6002819f01320ba409280c10dd9012e08981a501320ba400a817b0626057c1d98183028e012c0ad81d501520f7c1ee851f0af6070405a840701920efc2188575087a0c1406840a9802a05ec189815f0766060c0a3804b02b6075408981a5033e026417481250aba14641ed8301016e158c064840708620eec1df84870ab609f415b82aa8097051c08981a5000a067c04c82e9024a03040cd801502f60c4c0af83b30306065400180e302ea056c0ea80d9015a02a412a804b021a02ac21687f10192032c0b98164815702f41ef84fd015614aa0b9c0b9031e13f404a8682817b000c002855d09ea149413880ae8153069400180e3000a05dc21a80a9085e004c08680bd0fee13d429280ab812a0af40b980aa82ef000c00280c901961fdc0b2c09509e902a60018005086a10bc05e87f709ea025415e80a8815b00140cf809905d20494060801502f60c4c0af83b30306056c0ea80d902260654058809b009602f400a817b0626057c1d9818302b607540ba8147022606942068005033e026417481250182066c3fb855d0ab60f6c16782cd056e158c056862c828f044c0d2815f07460fd426d843904f5012e00180050095044e04c82e90336067c00a819502f6150429c8147022504960028124828f005404c817b0626057c1d98183062a04c646a81a902b5044e00281130a6204960d481c8822714f42818005031602e41ef80c105021be204cc19f002a06540bd8003062600141018051013214d42a08503022600fc273835f0a7e051c0bb838a8227065400a80990a82067c28181a7034214c40bd85390a6a0c541898003000a014417d820302be0ecc0c183a302260f641f683f509b2136c23b84390192032c05a80950a2e0d7c0ba84f30a7e0e341c580b101360cc41bb80130a7614cc29b8207044102660d08313032a00540018005033e01440bd82fb04060264289856d0ac2010406b82d90227063431140d78c26092430b40bd8116180204cc09903420d942ab819f0a1605ec00a815f000600140ca8051062606cc0d2840d07660d842b481130582045427586fb0e0e051c1e5818f071a1b4c1e880bd01ae101a089c5570c46060428580dd000a24f430586110226063c04580c9017a10e40e881d3078205942aa409983420d942ab819f0a1605ec00a815f0746000c002819500a20c4c17d81b3034a0ecc1ec82d505ba0fd426984db08ae10e41b08569054a032406580b505a214740ba80990c960e341c5855500aa0ccc1b68379037e149c2a1813102490a9608a872083670c541f68365036509ee04880ca8367155c2b783dd0c4606c608a8706834306a400a817b06260a940af419f802a05ec189815f0766060c0d9418d8c261844124818f0c2e0b6c3014181831a18420bbc535007e093c12684e700ee1dec39a417181aa02f2056c005062a0b0c122840904d20ddc03b80d90abe13a428c827b007a124a00ac15f05d60bd40bd82f9036a06541d683f7002a056a045c1150c050056001800500a20c54121831304060a440eb81df02e205fc0c08177032e030400a853d09fa15c42b3850f012a01042fd82490bf10056001800500a2038c36a86dd002a140c288850109de141c284840f026203f40df819f01590056189800304061b5c00a807b0026022c0d8824f0ad613e40d08557017210ca0d8c53900821592045c1b106c6022c27d43638006001404a829909ea02e4303401581c61b7436a8003004e005427384eb09da138c27281a3008203f420040158626000c10186d701c61b7436a82c103620d8c2ac84fb0a5202e400a85ba86c7025414c84f101fa16fa168c565012a13e2160c03d007e14d20d8c5fb0bfe0b3c2f9419582be06c417a82f9032906c60d8817b06260a961d9818302b505ee17982ef02f606560ca811884e30f6407183df0daa1b7407e852484630bf413882d0832b000c002804d088a01420bdc2f3032a0bc42a082ef0a6a0c54001800500a20b9c40c835f0a7e057c0ba83b102f60a841c58231049e093439a42318c2e15041af853f0a7a0c5412482310c5214dc164837707d618aa0cac15f02ea0ec40bd83a305e20bbc001800505e6014415281a3099215b42bf804106c615f41c68321096606a40ad81d702e206040ca84ff01660b04064880b079d12ce17382f10af20bbc2b682a105e60c540028819096603042b086d70172092430244c985de0bc417982a5034605d415083b107460c54001800500a20b9c40c836506c2159c2b58569071a0c8426481a9096603042ab86d507be02e408a86088993056c0eb8171030213e416084c907b20f7c0cb8556854b144c1b2850a82f7000c18982a504060bd41d94007800e00143f940a3814605ec05348bd81aa028a083c38f0825040e081810703c121c615188709147) (q (ReplayFast.packedGroup 6 0x9e406e80b905fa106c18484b7087604d409b88230192164c2c180930076007c387402580a206e40da80210b3206ec2c580dd035e165c0ee80250b4e0afc03885ab009e0db41bc83770b2a167413982f1071a0c8401f85a105d6168c17e80970612163c21d88230136024a01fc273040e0c0c246842b08ee121411180d70026015402b88250b05008e13a80dd01720f8411882ff012a167418480550876107401180c90b1e00fc02f858280e306e40d781b50b2e070c0108599004a169c15f80510376162c06e81dd05ea0bac2cd838b0b4609d41b683e105fe0382027c1dd071500960ee804f037206d4296852f004a16ac18b838b06da0dd42ce807907f601c203cc307037206bc0da8597038606ec2c583bb08060bac26f82f50b4612242cd80b907c21bd2038c1db07a501460da81b90a5a14bc208840b081e16942d580250b4d013e195838c804b076c0ea83f907f610241eb837306560c5a011c1c101a500860dd81b9036a162c0d7859703b606740ee81d505ea0fe417882eb0b36168c05c80c7086a10dc3f8842f0832008401280b50b2e162c2d180b90b3e166c2c3802300f601e40178051001e030432e822d04921984133823e8047004c01180af0b2500962c5859b0042165c2d180b90b3e03740278583007e09dc01285870be617fc2da82bd07c2117c2d582c5058e10242fe85fb06a222aa012c0b10026009403881330b25008604980b1111a004c01085930b0600fc13b813300e1031e06480c7007e024c2c180b5804202c204bc40f01ba167c15d842b087a165c0e080b501a1025613a845f0fe2032401d803f00ee160a049c0930b0e02542cf4093812e024c2c44111900a1ffa06bc30304c502f637f81150c2902de1a58115049a0e1c1db40ab91da080a054c08300fa19c204cc28b077101362e480810bc501062ee82190bbd00f63b68015843a087c3b34003809a00f405b803d0df6000c150803d0095000e01e80030626005417a82eb04060a4404c80ab008214e405481188083005417a803d0626000c10182f905d60a4404c80ab0aca143400281110082014405e4099802a0bac1488315000a0bd412183130006080c17c803d07ee0fec05480990232030436a850f0ace14f402080d68227132c38440bd8c1e013401e85f502aa183200ac01506260ee4026803d016f1bec38281550cdd013601e801500060c4c0028315009a0bdc17682f30a92080c12186fd04921c02026c0b7002a00f4189804d0772152c382866f0536044c38188730df9013605b801505ce013405e4113816e00f400a8313052a0a741dc8704816f00f400a80030626001418a82f505d60bc417c820304861534148854b01560fdc1fd86d501320302055c70d0e161c4c14e8678809b00542a9801505e60bbc2a480ab06ca14b201ec03d009a00540018313000a0c5417a82eb05e202a42a4824304060464296811501ad00f649e804d007a005400183130aa602dc2a4819b05de0ee42a580e3074a032c2a8825704020cdc08c85230a5a03fc07e81150c3608ac2de40b7802a01342a9800306260d7c1b2854f0a5a05041c68117036e06ac05e82e70ff20ee42a5811311ee07b42a383310aa20e9405b875482271cec1f980cb05aa1cf2071c0870ea90136026803d02a2005418988f907720a84047c0870d150136047803d02a20bd4054804d0bed023e01e8151000a0c5404782f505d6090c344408f807a054400a8313000a0c543448819077223e201ec005062a00f4047811305ea038a047c131007a001418a808f01c70bac1218726811f00542a4803d00060c4c2a9835f06ca153c29681410232045c0db81ab0a0a023c17387f90772152c048869b0d2e1a8407182d307e60a5c3c8403d802a00f40988549024a0934296861106ca02a42a94131802a0c4c0cd82f505de1ca41dc854b0e5e0a6c34141258232005400183130a9202a4124855306be153c0a08117036e06ac04782e70ff20ee42a586970ee20a6c1f9876b05aa1dca047c5450a0a154c00283150a9a03041f780b907be1bc201ec125007a1844026c115049a234201ec12500060014054868302620bcc028804d027e045c0d5808f062a0b9c1f782f3007a144a054c003000a0be4028804d037202a2098c1250626000c10180150d060ee40ac87710492159414c80970f1a142c1768290824b0054189819b05ea0bbc34183b902b202043c641138d06056400a8313000a0c5439788850e4d038e002831504aa0b6412140d9810a196a065c9150e6e0a6c34240bd8a9a14142a98005062a15141f780c1017902de397801505aa0b5c0b087630dd6063c2a240ad91ee1cea055c003000a06ac08c804d015304fc08b4099800a072201ec00505ce030418a8819002a1414284850f02a205641ef87870de21e6c16582a10f210056189831502f600540af83b303060264098803c8097021c381403d81320ba40cf804b015202ac01e83df0a1e02b40c780c50d0502b604c82e9033e012c00281250182044c01d808a807b02ac0cf809905d2044c092804b015202b4065803b000a03040cd8509007a13a405b808b81161b4a05bc55d0006001418a82cf059a031405b851b0c96017c12286b88197001406085150af6158c05ec0b907be1bb2056c0a9033e0264174812501560f741ed855c8157044c0d8804a8153) (ReplayFast.packedGroup 6 0x29a0d0c10101cd067e187879e833b0e3c1de404186961f5a00ac015008105ce1a4817283330d1c119419583ce2492064c39b019103761d080dc83230c640cc418f84d608420c6c3d106320ecc0da8198831304544254183822a18720c0c0830c7905f600f80a081cb1f1407240858e520214371417b84c220ba0bbc92306ce235a0bac35305be08f20b9c39707c505b61f487d282d700dc4704165849a222a02fc21900bd058e0438646826f089c09b415f8002057618e887082b710143f940cb822a133a056c0cb015a1d520acc159075203fc47384c0828b11f42378846821b0f4418788d7067e0514086414785ce08f20a0c03708cd04fe1c78491075104ee31d8261105904de18d81fe814b02940c483c8826b0e443f641298252193a058c347016104ce0f487f282630d2c11c412f83c2064442f4125863608ac17787c0822f00cc23340f784ba082a070c2f7017d03761cd83950f61035e10e883f098503460a6814b01a1025624d84990f7a1f8404a80ee80f3092c25340558106021c027c07f0cc500b6041805500fe00b40278669010e198c32b815300f217cc1d7865f072a21bc1ad8661052a00cc1478591054e035c2e14079849e04540748449089601e40f98661052a22dc1b5866c812f193c0b681cd014102560a480e68127133440888c680e3093c209402d80aa01fc041802d00e20c6c332407180aa024a016c05500fe020c32b8083009e015403f86690642013c18f8083010e0154189831100fe0e540a98663005a039c03887e1119e12641a2866b0562199c0be866c805b03ec08080ff0cb2170c04b832101ee05ac1ea80f5023a0ebc188800d126e197c0af866b079a00b414785b3052a07e41d485b1005612ec103806d00b6109c02c8630805b058c153809d106200b4263821710b501c60738443088e1f8424b84a509320c9c1ab83a680ab01fc02a809500e21a22063c0c70619035e10d84cd018e11b4224830d0f960d72069c25d082903261cf83950f75015604a8055009e01fc43780c907360e543674079889601e2064c347056203241e140d188d2039a064c249052a0a4c16187ce818f11cc225820d054e22040f840c183ba077c0ae40b984ba1f8a05ac347049223d2058c249046902be12d889f12210256043807f009e015436383950cf2054c48a835880e711cc225820b116a07ba02fc49b11ea11bc039405580aa01fc043867900aa01fc04386ab00be0154027831300fe021c363839502a61bdc24a81fb0bfa243c08a86cb068a202202fc05500be01fc04386b880ab01fc038890b00e2017c027807f0d521af41ca867702a6202408a805480bf025402f87e1068e02bc027807f010e226c36340af809e01fc24c839f07360e5436786f30da1025e158832f0785025604a807f0ce5025618d8347009e0c4c188807f010e19ec33c867d072a0ebc33a830d08e60254153820d08ba087431988590b8902561d7867506260c44149828f058607f43f487ff0c65017e02f8153009e023e03f869080bf01fc074811500be0c6c342405f809e01fc18f8055862612542fb404f811e0154027831d00fe0abc3538055009e0ac404b8347012a023c02f82a7063a0c4c188807f0d6219cc1cd830d08e60834423820f08ba087435782590c72172c3e487bf0bf204740958115089a1a0204dc39f07361e9204bc055012a01c4047831d00fe1aa204ac08f063a024e03f80830cb9023e02f8055009e0a9c03f808301260254124808f055e197a04ac09500aa013c157809300fe020c32f804f00aa024c02f82a700fe020c10c8097041a11b43e581f1052a22dc33640958126020c373409380be015402782a700fe01c404980950432083423687cb03e20a5443686c1012f0e7c1a2881e812b024c027805500e201fc15786b28127017c02a804f054e01fc124886f0736023c15882af0d6d023e10c8839104d01e6240823680bf0c6418e807f00be1ab203bc24d0fb9017e18c807f0106199402a831900fe01c435d8055009e0c6403f834700ee0a543e3844b0562017c366407780aa013c18c829110da0b0c3ef839f07360ac43db4071861e015e1708039007d015602782a7063a0c4c188830f00fe021c04180570cf2198c35580550bfa20cc2e6821f00e21ad415989070d9201e435c40558106021c03f86630cf20a9c08a824f011e1ad415986c907360c94445805500ee1b12047c219107223ea03cc39b10d101de01c88e080e3087c08083290c6d017e1cd830c80af0c6403f80870d8501561a38746809f013c028c07f011d013e150828e807f2064148403b849a0daa012c1d503ba04b2011c13b00ed00860e78406800f001c4704013837606e40da858b035e165c0ed819d03aa00842cc8051004a169401f80230b560fe417883fb05d610241eb85a306da169c19180130076167201fc03f037206d402785ab004701440dc81b5004216640dd858b035e165c0ce81dd05ea0bc4175859b0b3e168c15c8022809f07541fc8408807f0bac01f8321037206d42d1801386da06e40da80210b3200942d2827900a206ec2c581af0b2e076c0ce81dd05ea0bc42cd859f03da0ae401185ab06f6165409784b70872116441182250126004c058403f86da0c840dc81b50042166401285a500a206ec2c581af0b2e06742ce82eb0b460bc401dc59f0572)))) (q (q (ReplayFast.packedGroup 6 0xa9c0ef85c681ef001402580ed80fe1a22055c04b00fe02aa075c39b0ead02ae2fb800501561a22072c68710fa1a2a055c04b02c206cc043802d01121a14345824b10fe012415380ab0d1d022634383af0d15012e320800502c206cc025872704721ca443f886d054e039439780890e620a7c0754089852a0d1c2db85b90e5203b4090811f033a04fc0ac816702ae0222072c86d10fe0a8c15780e481db0d1c07f88a5089e11541c780450e5e0a8c391404b80961caa075c729102e039639180e50e49012e025818902c206cc075864101da0d1c1a7872910fe080c15387230492135a076c34f01da080c39140ed868e097412487e3050e135a075c04b031205840d982390e4a079410f83470e5e1ca443f886d01ee0ab414a87230e620924083404b831200140b081b3009608141c1864101d6247c396872910fe03b415380fd09ae173c123824910361c8a075c933123e1cb407587230636067c23e849b051204c2075c85d04920a1c055404b8c8206240258725075e1ca2025c1170e4a012c1c2872d034a091c124824d0e46219c308404b8e5a03ac397839302da012c39181250b9d03ae396825f123e03ac46b833b021a085c07d872303320a240a741178e4a045c1c28933123e1cb4398825f06de0e6425841178e5a1cc41cc811703aa03ec4658722833706ec1cc87c2831300143934179854e220446f413384b60d2c11a412380fe18d2076c89d01da114c153848105260b0c09840f7853e21d2072c0ff04ba086436f80e501ed045e091834b089d044e1cc83930f3102a61a78202809f0d1c0bc404b82460d2c1f84005809e012c002893108cd013e00280a88097012c02740e1801a0892025c0050095013e0898005809e0b9448780e10009013e002814100aa08ec120800502820212002c04f022e08ec02781c9121e094c39b823b009e0724394890f048e23c412c835303ce00143a08895042a175a002c1e701d600140d887530bae04cc22886d90ea2054c0fd8754809f08ec02781ab121e066c123803903ce191c30c8737031208b42eb4189822a213c0c441ab82c2013c0b5805505be0a4414f86e4809f08ec122804e8117090c394404f82c208ec0b5804f05be0a4414a86030356022c127880e848b0904487819b048701fc3454241921e066c394423d85ca243c070c03701aa038211dc087047302043414237843601ca0e5c1150bed05860418160831f0d0c192417f84b620f2057c21d015d02de08080b6824f0a8c0bf409f813e230a001c1e30456000a053c38902de1fac44980a6820b049c0824021831e072c01084b883bb096c0ee42358416204c238829508fe211414842338fce245a0afc15f0463078c116c00d001104360928227021907c613f820c82b70a0c0f840038006056a115c00310ad04460018110832b000c0ca422580061bda111c0030851088600187c8843f000c45c4215800620ca103c00310f1080e00187d28403000c24a41ff80061ffa0fdc003104107e6001880283eb000c38a41ed80060c5a0f5c153115d075e15888c2833f12bc3d540898112116a0c8c25b0fa905fe148828f05860a9c020417984921fd20b6c297072623720a7c4a3112e1f9c14a80e7029e0642086c00303c60f44410810d0e3e075c0bc817f078e067c1da816d081103b6130812301d9077e26687c50f41076e0ed86ee83bb0d241b884bd0945076e03f866083b303d4448833a8163086405841d584be1f8a0d8c00303610026001800883a71bec0e7c07f0cdd06fe0b581bd810606ce0b581af80fe196a077c47501dd06ae0a8865a82eb01fc0b5c6e302c301f434141458de201f435240a78566029a099c71b0246191a03dc2d310c9012600181328033050c024801900f504f6113831b034d02ae0a28380808b120c0d940338c76098444f4007874206aa002c0ab000e06bc0228265000a02ac108821706a208f4003824703de112c056830c80430cd44964005806609944708211000a01140f5835103ce22ec0108317065a0c7a019c16b000e011405588e1006605d4132803906a204f4325811905da08ec0b080550e1105860b081470c32093c2c686e8835f22ec3da417591c200141a881e71041051e08a861881b31d641f98754815b0d143ac4021800e09941a8837f00420df2022c04501570994400404584ca0d44022823d04820b9c01c88bb110e09941a88007037e06f40558021080e0dfc0ec838c808b094439b400784ca23c44978211000e02b40a3804501b21a2a022c21711e205d414c87030c321ba41278115018a01120bac003035e23c404081ce828f099445b82ef02e902b60018007035e0b6437081d2800f0994478892f000e06f40a388b70159074e4298736815b02b40e881cf839e1862003c26504220d4400381d303ea0b6411e4045808a07ba0e9c31f000d074604080d8839f1cdc38186e9121a1a2a0e4c1c10e51070e2f881150c7d070604186e8828f09941a882ef028d06fe00088e0837b099442641bb855211720dcc347068a08520ccc2490f9a066202dc1a10f8a1382013c2951029008e000802700b6008a0dbc03908cd06d643188d9054e0b0c3e841b1801606c20d9c46b046d06c60f3881c835f0d4c245401380260ff20d5c393073a1e6a0d3c927067105de12487c703de0a5410b8176834b048c25a41a382de) (q (ReplayFast.packedGroup 6 0x41401a82070022035444c817b05d607140f0800103d2088401780d5012e03340b880a303520262004c00900321c9c014800103be002400c81d30e4e0e5401b8903094500de3f383950d1223f4479808a805300241d1815b003200a425c80fb0e4e228c0f5819c8053002400c83a302b61c9c0dc874b093a1fbc3a7874d01060fcc1ff81db02e603fc1f2401980020504000801900ba00dc1d1815b093a1fbc39987310e5a0fcc1ff817307ca028405d86e280130024047872e801300240e94027843621fc013886c8013018c00480290e4d018e004802900c60e6c0cf4063801200040ef80090052240c004802900c600041d7873f0002048425187e7061a112c24e84a103d217541108617049e23ec08a88c903de0da43a480fb042e0e1427b406380c608ac39a40639206128c3f387350d12036c0a889350c2d00a60a080008013002400c8727001200640764021834a00a43c2400980120084031800103720ebc0f4835503da00b43ba87850efe08640d280c680c700840e98009000200dc1d7805d0e4a246c396872b031e048430881b10b9d00de1a1803680bb06f40508000804300040f4831903da00841aa4029834a0e7c3d640218002074c00481e9063207b41a083af014206f4399872512361cc437188b10242108c2e781b10d06031430840098012039c00fc00103d20c7400ec35503d90026000807b0375000600f8001014e0acc0f240018002007400f4001803e000400481370e621c8c1cc84630d050026004801f01be10fa000c01f004208ec000806303a6007c010805d0052036c3c585e30c4a02dc3c440638476002400f80df0e8d000601480db020a089c426813d06360e2c19e8187000203cc03183c4800303d438780f9108600044534093868e0d0c3d4408b8e6a036c30b401f803e1ca400f824280cb096441d817a803f021c00f800900ca1c9439386fb068e022c3978393012605b43914093897203ec06d81130c21022e25c822b11a61c8c398824907320aa405a80930e56042c2e7406583a2021c39280870012007c393806500831374143828900810196393872d04b618ec239848108c2184406d80650e4623a42e7406985321a6a033c0bd02ca1852032c71d006a03543288129025d007e00f8729003e002411e81c0803f002411e81d0803b017439440198032222200dc1670e4d004606a803500ca1c3c07a4009803e0024008805d0d390046078800983a2007c010803503ea0074040801f001200d401080870d3e1a8c34d86a505920f9c08d400983a2007c13382110446210400d82670012004200fc01f0eee1a6400fc067003e0722033c1d1003f01a400f88d300cd007e0998069003e022c09c843e803f04ac460801e82730204347869503221a4a099c13300d2019c09c413391a604e2033c03501aa04cc0b784d102fa09b4033401f825612e4087803501aa019415a801f1179043e25c812b006a043c0a1819280d301a404541a387420e743cb419787420e7439941858d2a01fc399406980d2074200ec01d026500de1a28760803300dc134812b00321dea09cc0d50271030e3d9879107221e3205fc10b03b101a601b80d505b602fa00cc069003203d205fc0c3017e06b4471819682f7030c3fd80be82730ad4051413381aa05bc0c283c4801300e40f38009042207dc48e401183ce0b6c0084073843601ca096c2a902f5048610d80c6804b0ac41c484d1034607340124047843604ca008c1ff008e0042088c1f3041e091c12c823e812f07a404b410385620e2444781a2804f0a9c013404781aa00bc4038111035a011c0cb81c700c902860f482e1012f0484148401d82de0e2426880a10272007404b80d5025902860b784d1003a0282012c025020508a612c8213848e2252052c16f056202920f2c16f1055033e17088d880e701cc186403185c22192007c00f0062095c067411b900e035408d4137810e0172000c001026d044e22088c880c308cc477405d875e090a014c00d0452079410982110012018402e80f9013a00a2044c1130111031606288fe845b01f433f415587e605541d34203868e1c020efc02d0091075603f869483771a1403f872283570e6c1c7872e834b0e5c1cd8786833f01fc35f419d80fe19da0ccc72f07221cca0c5c39f072a19520adc0c902b506261a6869482eb0e6c1ca865282cf0d34399416187360e7c3db415b82b60e441c7879c82b71e641cb879a82270e84089415985ae1b820abc613044217420a7c12502e9043608683af0e49052603e869e827f11940ad849a826300d4118404b809606fc077812583d20b8c436812185e60442068c0fd012b034404a411f80fe1ae208bc07f0b99043611d872881ff062c41440f789361f642378285041d03c603f872881df08ec04540e78d5201fc3b440e5914211cc474408981ba1e3a025c04b02460394025800502c206cc04480f701da01fc077814900fe1a3407f80e7088611bc078845c81df0014076825d0d1a03fc07780f1854e21fc345408981ca022402581610366021c03f80f10d261bcc34540f1863605a4345887f00920a9c078868e81cb012c0b081b301ee01fc072410780fe1a1a044c0890246012a07bc087009502260258089015701fc34240898156012c0b081b301ee021c03f808904ba041c0a587e2820f1a2c0f4887f042a) (ReplayFast.packedGroup 6 0x8bc0068093005a080423c814d028e04642d6816f0035003e02a8009010e038408f4009801e19040df8009001e007c0088347002a004c2ee8249068e1fd423d84810f961f1c14a886d0bda22c40454015802a0d1c00940158bba178c0588249068e066c2f287f50bd611ec3e584ab0f8e05dc14b85e88027018c3914011801e06fc0088015001e1c9c00980110012003c00f81bf0072005c39180670e661ca41a881e707460e7402f890503d9005e0f3821f11e2243c12c82470e4620d439540138022003c0df8013002b01143934013803e06fc00780090022005400b80210f061da43c380130d3500861a8802f0072001c0338072802f1c9c00f88f1121e096412388950e4500562f0804500990046004800f003e06fc10280170022009c2e7801500621da43268021043601d440984a9052a00a418c807680630b8414982a70062083c106826104361dba018c46d0f96010c39140158b9e011c01a82610ede02940324011802e002400781bf003e004400a8031006600f413081a30f1500f610d88e908de1ca4185813e80671dcc1ce876a80630054023803104c21e2c3b7821b061a225c23981f0806300d400ac2050bce014c02d863b00660984239801500d61792008c0170012003c0df801f040a00c42e780110f021dbc109890e8023007c102803100221da43be821b00d2204a008c205006224ac01e80110e5611b4080848f10a9005e004800f037e007c00b806f00f2066401a82610e5901e62f485e10bce17b4170839110d604ea037c06f000f001c061406f80de01e4130876f0f261e5c009869e80f300d40374047868206e401c804706921cb2023c773008e1e5a037c5dd0bd217b41d585c8802f005c013c1b70bc2009c3b44017840a00c400b8729006a0e4c397403591d60c3423988e90e45005e2ee85e90bc617842f382970726243c1a188e48013007c01a8017001e06fc059800900dd019e1a2873280b7178c1ce85ec80a71ed42f185ed0bce04b42f5403184b223c4326401780de005c02980170062003c037816701a6007a00bc03100de003c0df801f10da21fc153825d03c6173c0338049015207f40fc845d00f211b410e810101ae016c20f8017011a072a033c87f00ce06ac052873080cf247c033408b814a17aa018c1bf001e01bc018872680f71cbc4808610806b003c0df825d0b9e080401a861080f300d4313406f801e1ca411c800f8246003c00f805100de01e40f4807f005a07b41a0868500c6171a03cc347036901be0078051037e007c03f802d00f201bc03c81e903da1a5434285c706820e7c0904079819e1a2203bc3d1076606343884075843611cc2258179041101be0db8735004e1752035c3d10632082c10b81a6801f003c0914067854e2182029c0a502b5003e00f800f04ba06fc028808f072a01fc0168053014a019c0c485c70d0a03943494067801e01fc00f85c7037e080412e80350bed014e43f8049054e2124347403f873e1b42007c00f01d9004e25f88be801f06fc00f800f00a2004c0db818b007217043218043089618ec01f8648802701fc04783950d0a171c0218013089604d2021c2e100a6237a009c21b05c206dc01c80330ec20d4446682291155003e0df803102c606fc0338043010e038c0a980d9001e046430c814700de004c2c285a9018201d2021c163121e094c12380870c321d540a3804302a6244a033c087022d01963ca812080c7097410d84ac80c30e3c351405d87420e543d980dd00061eba023c2370c7500fe170803e808b0b8401c803f86a200fa01ac461084a032a017c8510ed5008e23388c5013a008a00fc01f021900a63bf87810ed217841c3810110ed007e09b810680370e840754019901a0112004c727019e1b8a000c00103ae0022008c03d0415002600880090002053c3414011801206f409280008013004448d801100020ebc3928009003e00a400c81b30022006c39580b50e45006e117801b01b600d4399401f802200041d78725001208bc008801b000200a40958779003e06cc39982cf006a00bc3ec8259013e01aa01ac2cf00ee184200fc0290ef204ac0848105001208bc008801b003d00a60048011005200d40d982cf02fe052201ac001012e0b0c008800902fe1cb2014c00100220024117801b0f2e096c3ec82c3012e0512008c011003b0e6c1cf87648023007401481bd003a12e407d81d3001208bc451801111f222ba00fc03501aa0194035401d801200041a3801f003a05840048001075e0e6c1cf87a70f72096c06481e9024e026c10c804700f2017200ec0c9045e07a418c801c80bb18bc11085ee80770ebc083401f803e06f201bc1e903f5007e00481d300020ebc0f48037003e1d143a1806704421a1c03085d2803f00241a3803709321f2c25187e7093e129400081d303d2007c47c80e900ba000447c80e903d2045401d8063044201ec05a81a102ad01ee34687390bb222fc3ad4063822a072c30f861b02aa188201dc0db0262072c01d861b00c216f202ec75d0ec2045405786230442176a00fc0370012007c0dd807f016a1a3200fc009045e007a01bc0010012074c1d78011006e041a01dc75f0c3a060c01d403780fe061447c868f03ba1a4a014c1bd003312e40958001006a081c08780d5106d0046004822f000207a418c81ed06aa04ac08488c10ef2))) (q (ReplayFast.packedGroup 5 0x11cc225800c801f008c00280fd0022003c08e807f0b8e1a543448013073e17dc00a824b003211fc00d82590f7e18d2007c02300fe074c0258695073e003c0b481d70d25008e000893a802f0e4400b401f803e1ff200bc7a3002d00860ac81be803f1f8400b4005800a025200dc0050fe9006600288ac802f001424c4015800a1272009c21503d203ba007c0050fc90026002830c800f012c0e94005801e001c002804b0405001e45183410012001c02b88b2800f01f40034009801202b2007c001001e24e41a0822d00ae1b6a007c3470e31002e00780510016004c069807f037a04c431a4013839e003c03f80d10b8d002e008800a801f003c008c04b039d003e1a681d4801b0a4c14882a7052a0442005c39f03a9000e0cc839f072a1d8a000c001000500260408007868a1a52001c1d30006190409180038006001c004801f001e004c391872704ba02c4124804f0e56129c23e847b0216230410b842708421f2c08e87c700b201b4015800b0d060034308400f8006001c077801f0012003c391835103621844127801100ce00543978037008a1cac47a8103123500560d88611049e045420b8682802306dc0b5400f836223ac391800f03621cb43088261049e20d43958011033202fc48d4011918224a408581b10045003e39686110276220c038400d812223fa003c00d000e0e7c0778009001e020c03f802d029606cc43d80110e9e006431140118092009448c400f800e0e7c1cd80ef001200b40ca800f004a1d92007c1e906a622a2006c0030155001e077801f00060024006800700fe02e43444007800e020c0d9887b0e6a097426a8612801b00b40ca800900fe020c00f800301de02ac0d889090d1e196c2fb813b05c20a340384007868e1cd2001c003001a1902001c00700220034004801f002a038400b80030456003a00ac00700220034004801f01c2005400bc87b02be1c9c0cc887f054e117423687e100f50056070872900821c9a007c1970e51001e0d98011001a0024007807d02be1a8408180608007001c001808880230044006801f002a005c00980d30e4d005e10080130e4e097407b87db049a189200ac00901c20042009c3470e4d0046006816a801f0214006c009001a003c009801102ba075c0ba40118012004c0078017002221ec117864502be070c24c87e10029005e0098180802b13140744013803e0044007800900260e6c1ca80830366057c03f803f10fe0ac43674013868e003401684788023002400681bd044a03b2007c163001e0024006801f010e00441a3836d00fe00b423c839f00ba08ac3654011803e00240078087045e0814137805504ba) (q (ReplayFast.packedGroup 2 0x400380030012074c00280210e5e007c34140038042000a004c00502d6074c08a80050012004c3084009800a000400381d300420022000c00500021c5a004c7330d06173c39780fd002d001604181af0076074c011807f000a03f400485c70d0a038400586888013008c008800f00720b8446d801d0012) (ReplayFast.packedGroup 0 0x1de)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13672 : (runProg 6 (evenMask 217) (s13672,get4 s13672 0) p13672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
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
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h54 h67 h74 h75 h82 h85 h89 h110 h115 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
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
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s13672 := ⟨⟨⟨⟨⟨(R u65 Z20 65),Z1762,Z3235,(R Z6932 u82 82)⟩,⟨(R u9 (R u1 Z415 1) 9),(R u9 Z2090 9),Z3668,(R Z7217 u74 74)⟩,⟨Z1005,(R u48 Z2405 48),Z4126,(R (R (R Z7504 u21 21) u82 82) u85 85)⟩,⟨(R u96 Z1451 96),(R Z2838 u115 115),Z4730,(R Z7708 u89 89)⟩⟩,⟨⟨Z185,Z1840,Z3372,(R (R Z6980 u21 21) u85 85)⟩,⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R u110 Z2168 110),Z3773,(R (R Z7245 u74 74) u89 89)⟩,⟨Z1165,Z2628,Z4246,Z7617⟩,⟨(R u32 Z1522 32),(R u49 Z2913 49),Z5437,Z7747⟩⟩,⟨⟨Z267,Z1920,Z3488,(R (R (R Z7107 u21 21) u85 85) u89 89)⟩,⟨(R Z669 u73 73),(R u48 Z2261 48),Z3849,(R Z7271 u74 74)⟩,⟨(R u96 Z1242 96),Z2681,Z4362,(R (R Z7653 u21 21) u85 85)⟩,⟨(R u32 Z1575 32),Z3032,(R (R Z6736 u21 21) u85 85),(R u32 Z1575 32)⟩⟩,⟨⟨Z342,Z1996,Z3620,(R Z7194 u74 74)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2339,Z3885,Z7422⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R u54 Z2749 54),Z4546,(R (R Z7684 u21 21) u85 85)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3121,(R Z6831 u89 89),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),(R (R Z1787 u3 3) u33 33),(R (R Z3261 u111 111) u128 128),Z6945⟩,⟨(R (R u9 Z429 9) u11 11),(R u9 Z2102 9),Z3735,(R (R (R Z7230 u21 21) u74 74) u85 85)⟩,⟨Z1024,(R u48 (R Z2471 u46 46) 48),Z4146,(R (R Z7515 u82 82) u89 89)⟩,⟨(R u96 Z1458 96),Z2865,Z4959,(R Z7712 u89 89)⟩⟩,⟨⟨(R Z189 u67 67),Z1848,Z3395,Z6994⟩,⟨(R Z587 u11 11),Z2203,Z3799,(R Z7249 u74 74)⟩,⟨Z1191,(R (R Z2651 u50 50) u51 51),Z4286,(R (R (R Z7636 u21 21) u85 85) u89 89)⟩,⟨(R u96 Z1546 96),(R Z2970 u50 50),Z5441,Z7799⟩⟩,⟨⟨Z286,(R u54 Z1930 54),Z3495,(R (R Z7114 u21 21) u85 85)⟩,⟨(R Z695 u46 46),Z2312,Z3859,(R Z7276 u74 74)⟩,⟨(R u9 Z1257 9),(R u49 Z2692 49),Z4434,(R (R Z7661 u21 21) u85 85)⟩,⟨(R u96 Z1601 96),(R (R Z3049 u115 115) u121 121),(R (R Z6753 u74 74) u89 89),(R u96 Z1601 96)⟩⟩,⟨⟨(R Z349 u67 67),Z2019,Z3639,(R Z7199 u74 74)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u112 (R u110 Z2376 110) 112),Z4006,(R (R Z7427 u21 21) u85 85)⟩,⟨Z1375,(R u54 (R Z2757 u50 50) 54),Z4606,(R Z7689 u89 89)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3133,(R Z6836 u89 89),(R u113 (R u65 Z1705 65) 113)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R (R Z1814 u67 67) u115 115),(R u48 (R u32 Z3284 32) 48),(R (R (R Z6971 u21 21) u85 85) u89 89)⟩,⟨(R u9 Z466 9),(R (R Z2134 u73 73) u121 121),Z3760,(R (R (R Z7235 u21 21) u74 74) u85 85)⟩,⟨Z1095,(R u113 Z2509 113),Z4178,(R Z7545 u82 82)⟩,⟨Z1502,(R u49 Z2898 49),Z5213,(R Z7717 u89 89)⟩⟩,⟨⟨(R u65 Z225 65),Z1873,Z3451,(R Z7038 u74 74)⟩,⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R u75 Z2231 75),Z3821,(R Z7255 u74 74)⟩,⟨(R u32 Z1212 32),Z2671,Z4326,(R (R (R Z7641 u21 21) u85 85) u89 89)⟩,⟨(R u96 Z1556 96),Z2988,Z5614,Z7830⟩⟩,⟨⟨Z298,(R u110 Z1955 110),Z3501,(R Z7125 u89 89)⟩,⟨(R Z747 u11 11),(R Z2319 u46 46),Z3869,(R Z7291 u74 74)⟩,⟨Z1315,(R u113 Z2719 113),Z4458,(R (R Z7667 u21 21) u85 85)⟩,⟨(R u96 Z1608 96),Z3080,(R (R Z6819 u21 21) u85 85),(R u96 Z1608 96)⟩⟩,⟨⟨Z379,(R u48 Z2032 48),Z3645,(R (R (R Z7204 u74 74) u82 82) u89 89)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u112 (R u110 Z2386 110) 112),Z4058,(R Z7443 u89 89)⟩,⟨Z1413,(R Z2813 u51 51),Z4654,(R Z7694 u89 89)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z3158,(R (R Z6889 u21 21) u85 85),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩⟩⟩,⟨⟨⟨Z179,Z1821,Z3335,(R (R Z6975 u21 21) u85 85)⟩,⟨(R u75 Z544 75),Z2145,Z3765,(R (R Z7239 u74 74) u89 89)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R u113 Z2550 113),Z4210,(R (R Z7570 u21 21) u85 85)⟩,⟨(R (R Z1517 u85 85) u89 89),(R u49 Z2907 49),Z5433,(R Z7730 u89 89)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1897 u5 5) u33 33),Z3456,(R Z7043 u74 74)⟩,⟨Z628,(R u48 Z2253 48),Z3842,(R Z7265 u74 74)⟩,⟨(R u96 Z1232 96),(R Z2675 u115 115),Z4342,(R (R Z7646 u21 21) u85 85)⟩,⟨(R u96 Z1560 96),(R Z2997 u121 121),(R (R (R Z6451 u21 21) u85 85) u89 89),Z7851⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z1977,Z3613,(R Z7189 u74 74)⟩,⟨(R (R Z774 u80 80) u111 111),(R u110 Z2329 110),Z3876,(R Z7410 u82 82)⟩,⟨Z1327,(R u54 Z2742 54),Z4526,(R (R Z7672 u21 21) u85 85)⟩,⟨(R u96 Z1645 96),Z3105,(R (R Z6823 u21 21) u85 85),(R u96 Z1645 96)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R u48 Z2047 48),Z3658,(R (R Z7208 u74 74) u82 82)⟩,⟨(R (R Z988 u67 67) u115 115),(R u112 (R u110 Z2390 110) 112),Z4086,Z7473⟩,⟨(R u96 Z1444 96),Z2822,Z4702,(R Z7699 u89 89)⟩,⟨Z1752,(R u110 Z3194 110),(R Z6907 u74 74),Z1752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1763,Z3236,(R (R Z6934 u21 21) u85 85)⟩,⟨(R u9 (R u1 Z423 1) 9),(R u9 Z2093 9),Z3670,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89)⟩,⟨Z1021,(R u48 Z2406 48),Z4130,(R (R (R Z7505 u21 21) u82 82) u85 85)⟩,⟨(R u96 Z1452 96),(R Z2839 u115 115),Z4800,(R Z7709 u89 89)⟩⟩,⟨⟨Z186,Z1843,Z3378,(R (R Z6981 u21 21) u85 85)⟩,⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z2170,Z3774,(R (R Z7246 u74 74) u89 89)⟩,⟨Z1167,Z2645,Z4262,(R (R (R Z7633 u21 21) u85 85) u89 89)⟩,⟨(R u32 Z1533 32),Z2946,Z5438,Z7753⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1922,Z3489,(R (R Z7108 u21 21) u85 85)⟩,⟨(R Z670 u73 73),Z2295,Z3852,(R Z7272 u74 74)⟩,⟨(R u96 Z1244 96),(R u54 (R u49 Z2682 49) 54),Z4386,(R (R Z7654 u21 21) u85 85)⟩,⟨(R u32 Z1576 32),Z3044,(R Z6749 u74 74),(R u32 Z1576 32)⟩⟩,⟨⟨Z346,Z2002,Z3632,(R Z7195 u74 74)⟩,⟨(R u113 (R u65 Z872 65) 113),Z2340,Z3974,(R (R (R Z7423 u21 21) u85 85) u89 89)⟩,⟨Z1360,(R u54 Z2750 54),Z4550,(R (R Z7686 u21 21) u85 85)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3126,(R Z6832 u89 89),(R u113 (R u65 Z1695 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z1788 u3 3) u33 33) u51 51),(R u48 (R u32 Z3274 32) 48),(R (R (R Z6947 u21 21) u82 82) u85 85)⟩,⟨(R u9 Z460 9),Z2110,Z3756,(R (R (R Z7231 u21 21) u74 74) u85 85)⟩,⟨Z1025,(R u49 Z2499 49),Z4154,(R Z7524 u82 82)⟩,⟨Z1466,(R (R (R Z2890 u104 104) u118 118) u128 128),Z5089,(R Z7714 u89 89)⟩⟩,⟨⟨(R Z190 u67 67),Z1860,Z3401,Z7000⟩,⟨(R Z588 u11 11),(R Z2212 u11 11),Z3810,(R Z7250 u74 74)⟩,⟨Z1193,Z2665,Z4294,(R (R (R Z7637 u21 21) u85 85) u89 89)⟩,⟨(R u96 Z1547 96),(R Z2971 u50 50),Z5442,Z7814⟩⟩,⟨⟨Z294,Z1931,Z3496,(R Z7119 u89 89)⟩,⟨(R Z697 u46 46),Z2313,Z3861,(R Z7277 u74 74)⟩,⟨(R u9 Z1264 9),(R u49 Z2693 49),Z4442,(R (R Z7663 u21 21) u85 85)⟩,⟨(R u96 Z1605 96),(R (R Z3051 u115 115) u121 121),(R Z6754 u74 74),(R u96 Z1605 96)⟩⟩,⟨⟨(R Z352 u67 67),Z2022,Z3641,(R Z7200 u74 74)⟩,⟨Z936,(R u112 (R u110 Z2377 110) 112),Z4014,(R (R Z7431 u21 21) u85 85)⟩,⟨(R u75 Z1394 75),(R u54 (R Z2759 u50 50) 54),Z4610,(R Z7690 u89 89)⟩,⟨Z1712,(R Z3152 u121 121),(R Z6837 u89 89),Z1712⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1815 u67 67) u115 115),Z3322,(R (R Z6972 u21 21) u85 85)⟩,⟨Z471,(R (R Z2135 u73 73) u121 121),Z3762,(R (R (R Z7236 u21 21) u74 74) u85 85)⟩,⟨(R u54 Z1108 54),(R u113 Z2510 113),Z4182,(R Z7549 u82 82)⟩,⟨Z1508,(R u49 Z2901 49),Z5314,(R Z7727 u89 89)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1892 u33 33),Z3452,(R (R Z7039 u74 74) u82 82)⟩,⟨Z618,(R u75 Z2235 75),Z3823,(R Z7257 u74 74)⟩,⟨(R u32 Z1218 32),Z2672,Z4330,(R (R (R Z7642 u21 21) u85 85) u89 89)⟩,⟨(R u96 Z1557 96),(R Z2993 u121 121),Z5640,Z7831⟩⟩,⟨⟨Z299,Z1957,Z3505,Z7170⟩,⟨Z748,(R u110 Z2326 110),Z3873,(R (R (R Z7399 u21 21) u82 82) u85 85)⟩,⟨Z1316,(R u113 Z2724 113),Z4462,(R (R Z7669 u21 21) u85 85)⟩,⟨(R u32 Z1642 32),(R (R Z3101 u108 108) u128 128),(R (R Z6820 u21 21) u85 85),(R u32 Z1642 32)⟩⟩,⟨⟨Z380,(R u48 Z2035 48),Z3649,(R (R Z7205 u74 74) u82 82)⟩,⟨Z967,(R u112 (R u110 Z2387 110) 112),Z4062,Z7445⟩,⟨(R u32 Z1430 32),Z2815,Z4666,(R Z7696 u89 89)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R u54 Z3163 54),(R Z6902 u74 74),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩⟩⟩,⟨⟨⟨Z180,Z1822,Z3337,(R (R Z6976 u21 21) u85 85)⟩,⟨(R u75 Z545 75),Z2146,Z3767,(R (R Z7240 u74 74) u89 89)⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R u113 Z2551 113),Z4212,(R (R Z7571 u21 21) u85 85)⟩,⟨(R (R Z1518 u85 85) u89 89),(R u49 Z2908 49),Z5434,(R Z7731 u89 89)⟩⟩,⟨⟨Z247,Z1906,Z3458,(R Z7050 u74 74)⟩,⟨(R u9 Z637 9),(R u48 Z2254 48),Z3843,(R Z7266 u74 74)⟩,⟨(R u96 Z1235 96),(R Z2676 u115 115),Z4346,(R (R Z7649 u21 21) u85 85)⟩,⟨(R u96 Z1561 96),Z2999,Z6716,Z7852⟩⟩,⟨⟨Z329,Z1989,Z3614,(R (R (R Z7190 u21 21) u74 74) u85 85)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u110 Z2330 110),Z3878,(R (R Z7411 u21 21) u85 85)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R u54 Z2743 54),Z4530,(R (R Z7675 u21 21) u85 85)⟩,⟨(R u96 Z1648 96),Z3108,(R (R Z6828 u21 21) u85 85),(R u96 Z1648 96)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R u48 Z2050 48),Z3661,(R (R Z7209 u74 74) u82 82)⟩,⟨Z989,(R u110 Z2399 110),Z4094,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89)⟩,⟨(R u96 Z1445 96),Z2833,Z4706,(R Z7701 u89 89)⟩,⟨Z1757,(R u110 Z3203 110),(R Z6909 u74 74),Z1757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z1765,Z3248,Z6938⟩,⟨(R u9 (R u1 Z424 1) 9),(R u9 Z2096 9),Z3680,(R (R (R Z7228 u21 21) u74 74) u85 85)⟩,⟨Z1022,(R u48 Z2408 48),Z4138,(R (R (R Z7509 u21 21) u82 82) u85 85)⟩,⟨(R u96 Z1456 96),Z2840,Z4811,(R Z7710 u89 89)⟩⟩,⟨⟨Z187,Z1844,Z3380,(R Z6985 u89 89)⟩,⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R u110 Z2179 110),Z3793,(R (R Z7247 u74 74) u89 89)⟩,⟨(R Z1172 u21 21),Z2647,Z4270,(R (R (R Z7634 u21 21) u85 85) u89 89)⟩,⟨(R u32 Z1534 32),Z2958,Z5439,Z7768⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z1923,Z3491,(R (R Z7110 u21 21) u85 85)⟩,⟨Z676,Z2307,Z3854,(R Z7274 u74 74)⟩,⟨(R u96 Z1245 96),(R u54 (R u49 Z2686 49) 54),Z4426,(R (R Z7656 u21 21) u85 85)⟩,⟨(R u96 Z1599 96),(R (R Z3046 u115 115) u121 121),(R (R Z6750 u74 74) u82 82),(R u96 Z1599 96)⟩⟩,⟨⟨(R Z347 u67 67),Z2015,Z3633,(R Z7196 u74 74)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z2341,Z3986,(R (R Z7424 u21 21) u85 85)⟩,⟨Z1362,(R u54 Z2754 54),Z4594,(R (R Z7687 u21 21) u85 85)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3127,(R Z6833 u89 89),(R u113 (R u65 Z1701 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1789 u3 3) u33 33) u51 51),(R u48 (R u32 Z3280 32) 48),(R (R Z6948 u82 82) u89 89)⟩,⟨(R u9 Z462 9),(R Z2130 u121 121),Z3758,(R (R (R Z7232 u21 21) u74 74) u85 85)⟩,⟨(R Z1036 u82 82),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z4162,(R Z7528 u82 82)⟩,⟨Z1479,(R (R (R Z2892 u104 104) u118 118) u128 128),Z5093,(R Z7715 u89 89)⟩⟩,⟨⟨(R Z191 u67 67),(R (R Z1866 u104 104) u108 108),Z3433,Z7009⟩,⟨(R Z590 u11 11),Z2229,Z3813,(R Z7251 u74 74)⟩,⟨(R Z1198 u85 85),Z2666,Z4318,(R (R (R Z7639 u21 21) u85 85) u89 89)⟩,⟨(R u96 Z1548 96),Z2985,Z5446,Z7817⟩⟩,⟨⟨Z295,(R u54 Z1934 54),Z3498,(R Z7120 u89 89)⟩,⟨Z705,Z2314,Z3866,(R Z7281 u74 74)⟩,⟨(R u9 Z1270 9),(R u49 Z2698 49),Z4450,(R (R Z7665 u21 21) u85 85)⟩,⟨(R u96 Z1606 96),Z3054,(R Z6757 u74 74),(R u96 Z1606 96)⟩⟩,⟨⟨Z353,(R (R Z2024 u104 104) u111 111),Z3642,(R Z7201 u74 74)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u112 (R u110 Z2378 110) 112),Z4022,(R (R Z7433 u21 21) u85 85)⟩,⟨(R u75 Z1403 75),Z2787,Z4614,(R Z7691 u89 89)⟩,⟨Z1723,(R Z3153 u121 121),(R Z6838 u89 89),Z1723⟩⟩⟩,⟨⟨⟨Z158,(R (R Z1817 u67 67) u115 115),Z3326,(R (R Z6973 u21 21) u85 85)⟩,⟨Z472,Z2136,Z3763,(R (R (R Z7237 u21 21) u74 74) u85 85)⟩,⟨(R u54 Z1114 54),(R u113 Z2517 113),Z4186,(R Z7551 u82 82)⟩,⟨(R (R Z1513 u85 85) u89 89),(R u49 Z2902 49),Z5418,(R Z7728 u89 89)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1894 u5 5) u33 33),Z3454,(R (R (R Z7041 u21 21) u74 74) u85 85)⟩,⟨Z621,(R (R Z2236 u108 108) u111 111),Z3824,(R Z7258 u74 74)⟩,⟨(R u32 Z1219 32),Z2673,Z4334,(R (R Z7644 u21 21) u85 85)⟩,⟨(R u96 Z1558 96),(R Z2994 u121 121),(R Z6035 u74 74),Z7832⟩⟩,⟨⟨Z300,(R u110 Z1959 110),Z3506,Z7171⟩,⟨(R u75 Z761 75),(R u110 Z2327 110),Z3874,(R Z7403 u82 82)⟩,⟨Z1317,(R (R Z2731 u85 85) u118 118),Z4478,(R (R Z7670 u21 21) u85 85)⟩,⟨(R u96 Z1643 96),(R (R Z3103 u108 108) u128 128),(R (R Z6821 u21 21) u85 85),(R u96 Z1643 96)⟩⟩,⟨⟨(R Z400 u80 80),(R u48 Z2041 48),Z3651,(R (R Z7206 u74 74) u82 82)⟩,⟨(R (R Z985 u67 67) u115 115),(R u112 (R u110 Z2388 110) 112),Z4078,Z7446⟩,⟨(R u32 Z1432 32),Z2816,Z4674,(R Z7697 u89 89)⟩,⟨Z1750,(R Z3181 u46 46),(R (R Z6903 u74 74) u82 82),Z1750⟩⟩⟩,⟨⟨⟨Z181,Z1828,Z3339,(R (R Z6978 u21 21) u85 85)⟩,⟨(R u75 Z548 75),Z2156,Z3769,(R (R Z7241 u74 74) u89 89)⟩,⟨Z1148,(R u113 Z2556 113),Z4218,Z7605⟩,⟨Z1519,(R u49 Z2910 49),Z5435,(R Z7732 u89 89)⟩⟩,⟨⟨Z261,Z1918,Z3460,(R (R Z7070 u21 21) u85 85)⟩,⟨(R Z665 u73 73),(R u48 Z2255 48),Z3847,(R Z7269 u74 74)⟩,⟨(R u96 Z1236 96),(R Z2677 u115 115),Z4350,(R (R Z7651 u21 21) u85 85)⟩,⟨Z1572,(R Z3023 u51 51),(R (R Z6719 u21 21) u85 85),Z1572⟩⟩,⟨⟨Z330,Z1990,Z3616,(R Z7192 u74 74)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u110 Z2331 110),Z3881,Z7415⟩,⟨(R (R Z1355 u82 82) u89 89),(R u54 Z2744 54),Z4534,(R (R Z7677 u21 21) u85 85)⟩,⟨(R u96 Z1649 96),Z3109,(R Z6829 u89 89),(R u96 Z1649 96)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z2084,Z3663,(R (R Z7212 u74 74) u82 82)⟩,⟨Z992,(R u48 Z2403 48),Z4102,(R (R (R Z7502 u21 21) u82 82) u85 85)⟩,⟨(R u96 Z1446 96),(R Z2834 u115 115),Z4714,(R Z7705 u89 89)⟩,⟨Z1758,(R (R Z3206 u118 118) u128 128),(R Z6910 u74 74),Z1758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z1770,(R (R Z3260 u111 111) u128 128),Z6939⟩,⟨(R u9 (R u1 Z426 1) 9),(R u9 Z2099 9),Z3716,(R (R (R Z7229 u21 21) u74 74) u85 85)⟩,⟨Z1023,(R u48 Z2409 48),Z4142,(R (R (R Z7511 u21 21) u82 82) u85 85)⟩,⟨(R u96 Z1457 96),(R u54 Z2841 54),Z4953,(R Z7711 u89 89)⟩⟩,⟨⟨(R Z188 u67 67),Z1847,Z3384,(R Z6986 u89 89)⟩,⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z2189,Z3794,(R Z7248 u74 74)⟩,⟨Z1180,(R (R Z2650 u50 50) u51 51),Z4278,(R (R (R Z7635 u21 21) u85 85) u89 89)⟩,⟨(R u32 Z1535 32),(R Z2968 u50 50),Z5440,Z7796⟩⟩,⟨⟨Z284,Z1924,Z3493,(R (R Z7111 u21 21) u85 85)⟩,⟨(R Z694 u46 46),Z2309,Z3856,(R Z7275 u74 74)⟩,⟨(R u96 Z1247 96),(R u54 (R u49 Z2687 49) 54),Z4430,(R (R Z7660 u21 21) u85 85)⟩,⟨(R u96 Z1600 96),(R (R Z3047 u115 115) u121 121),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u96 Z1600 96)⟩⟩,⟨⟨(R Z348 u67 67),Z2016,Z3637,(R Z7198 u74 74)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u112 (R u110 Z2375 110) 112),Z3990,(R (R Z7426 u21 21) u85 85)⟩,⟨Z1369,(R u54 (R Z2755 u50 50) 54),Z4602,(R Z7688 u89 89)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3131,(R Z6835 u89 89),(R u113 (R u65 Z1704 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z1791 u3 3) u33 33) u51 51),(R u48 (R u32 Z3283 32) 48),(R Z6956 u82 82)⟩,⟨(R u9 Z465 9),(R (R Z2133 u73 73) u121 121),Z3759,(R (R (R Z7234 u21 21) u74 74) u85 85)⟩,⟨(R Z1041 u82 82),(R u113 Z2507 113),Z4170,(R Z7539 u82 82)⟩,⟨Z1485,(R u49 Z2895 49),Z5209,(R Z7716 u89 89)⟩⟩,⟨⟨(R u65 Z221 65),Z1871,Z3434,Z7036⟩,⟨Z591,(R u75 Z2230 75),Z3820,(R Z7253 u74 74)⟩,⟨(R u32 Z1210 32),Z2669,Z4320,(R (R (R Z7640 u21 21) u85 85) u89 89)⟩,⟨(R u96 Z1549 96),Z2986,Z5455,Z7827⟩⟩,⟨⟨Z297,(R u54 Z1943 54),Z3500,(R Z7124 u89 89)⟩,⟨(R u110 Z706 110),Z2315,Z3868,(R Z7290 u74 74)⟩,⟨Z1307,(R u113 Z2718 113),Z4454,(R (R Z7666 u21 21) u85 85)⟩,⟨(R u96 Z1607 96),Z3078,(R (R (R Z6818 u21 21) u85 85) u89 89),(R u96 Z1607 96)⟩⟩,⟨⟨Z354,(R Z2029 u111 111),Z3644,(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u112 (R u110 Z2385 110) 112),Z4050,(R Z7436 u89 89)⟩,⟨(R u75 Z1406 75),(R Z2810 u51 51),Z4618,(R Z7693 u89 89)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z3156 u121 121),Z6883,(R (R (R Z1735 u2 2) u33 33) u50 50)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z1818,Z3328,(R (R Z6974 u21 21) u85 85)⟩,⟨Z478,Z2144,Z3764,(R (R Z7238 u74 74) u89 89)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R u113 Z2521 113) u115 115) u121 121),Z4194,(R (R (R Z7567 u21 21) u85 85) u89 89)⟩,⟨(R (R Z1514 u85 85) u89 89),(R u49 Z2904 49),Z5432,(R Z7729 u89 89)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1896 u5 5) u33 33),Z3455,(R (R Z7042 u74 74) u89 89)⟩,⟨Z622,(R u48 Z2243 48),Z3831,(R Z7263 u74 74)⟩,⟨(R u32 Z1221 32),Z2674,Z4338,(R (R Z7645 u21 21) u85 85)⟩,⟨(R u96 Z1559 96),(R Z2996 u121 121),(R (R (R Z6449 u21 21) u85 85) u89 89),Z7842⟩⟩,⟨⟨Z310,(R u110 Z1968 110),Z3536,(R (R Z7188 u74 74) u82 82)⟩,⟨Z764,(R u110 Z2328 110),Z3875,(R Z7404 u82 82)⟩,⟨Z1325,(R u54 Z2736 54),Z4518,(R (R Z7671 u21 21) u85 85)⟩,⟨(R u96 Z1644 96),(R (R Z3104 u108 108) u128 128),(R (R Z6822 u21 21) u85 85),(R u96 Z1644 96)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R u48 Z2045 48),Z3654,(R (R Z7207 u74 74) u82 82)⟩,⟨(R (R Z986 u67 67) u115 115),(R u112 (R u110 Z2389 110) 112),Z4080,Z7452⟩,⟨(R u96 Z1440 96),Z2821,Z4686,(R Z7698 u89 89)⟩,⟨Z1751,(R u110 Z3190 110),(R (R (R Z6905 u21 21) u74 74) u85 85),Z1751⟩⟩⟩,⟨⟨⟨Z184,Z1834,Z3351,(R (R Z6979 u21 21) u85 85)⟩,⟨(R u75 Z557 75),(R u110 Z2167 110),Z3771,(R (R Z7244 u74 74) u89 89)⟩,⟨Z1154,(R (R Z2574 u82 82) u118 118),Z4234,Z7611⟩,⟨(R u32 Z1521 32),(R u49 Z2911 49),Z5436,Z7741⟩⟩,⟨⟨Z262,Z1919,Z3467,(R (R (R Z7083 u21 21) u82 82) u85 85)⟩,⟨(R Z666 u73 73),(R u48 Z2259 48),Z3848,(R Z7270 u74 74)⟩,⟨(R u96 Z1241 96),(R Z2678 u115 115),Z4354,(R (R Z7652 u21 21) u85 85)⟩,⟨(R u32 Z1573 32),Z3031,Z6724,(R u32 Z1573 32)⟩⟩,⟨⟨Z335,Z1993,Z3618,(R Z7193 u74 74)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2338,Z3882,Z7416⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R u54 Z2748 54),Z4538,(R (R Z7682 u21 21) u85 85)⟩,⟨(R u96 Z1652 96),Z3115,(R Z6830 u89 89),(R u96 Z1652 96)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),(R u9 Z2087 9),Z3665,(R (R (R Z7215 u21 21) u74 74) u85 85)⟩,⟨Z993,(R u48 Z2404 48),Z4114,(R (R (R Z7503 u21 21) u82 82) u85 85)⟩,⟨(R u96 Z1450 96),(R Z2836 u115 115),Z4722,(R Z7706 u89 89)⟩,⟨Z1761,Z3222,(R Z6916 u74 74),Z1761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13672 ok13672)
