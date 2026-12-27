import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s14986 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 16845889723) (lf 2023543) (lf 107762206408726)) (node (lf 14161436819) (lf 972891882211803272) (lf 3522845) (lf 135256305746036)) (node (lf 3691307015) (lf 1098997070630109380) (lf 981894683016511560) (lf 111061815083046)) (node (lf 32439284441139) (lf 17114587355) (lf 107761535320076) (lf 9076897073632771997770))) (node (node (lf 4764852231) (lf 12819325103) (lf 1702429936633724986) (lf 97867675353126)) (node (lf 963870386419859607) (lf 59928551661581) (lf 3227973) (lf 7748515298953851863062)) (node (lf 828759099802173576) (lf 135804116164759) (lf 7231763262812585050120) (lf 108863597101106)) (node (lf 103915996995749) (lf 1990851) (lf 1163278) (lf 103915996995749))) (node (node (lf 122891) (lf 1614019) (lf 1139548161054703804) (lf 135251876560946)) (node (lf 1270064574955225098) (lf 13893165199) (lf 3473749) (lf 7748380198661611896868)) (node (lf 130304007577765) (lf 16711885015) (lf 91268592222216) (lf 108864805060676)) (node (lf 135802102669479) (lf 1135039063399366828) (lf 91268994875406) (lf 135802102669479))) (node (node (lf 113811198828687) (lf 4899528711) (lf 3350935) (lf 129755928952906)) (node (lf 122058542669974) (lf 185823505596499) (lf 3391869) (lf 135250937036836)) (node (lf 1564847) (lf 1126021967399051466) (lf 115458116829196) (lf 9076707920249398837318)) (node (lf 12416639145) (lf 16577880243) (lf 9076689875064563744782) (lf 12416639145)))) (node (node (node (lf 13020315780) (lf 4094074909) (lf 140204444672183) (lf 1228822)) (node (lf 30238650327047) (lf 1486237360156401674) (lf 3326245) (lf 9002749780780306956310)) (node (lf 12215189671) (lf 65426781003847) (lf 1135026965952036954) (lf 8707809049979369701414)) (node (lf 102816619602099) (lf 14967038111) (lf 9076743917160580661260) (lf 137453047332946))) (node (node (lf 1122313) (lf 12819292319) (lf 1144052860663513306) (lf 115459861659686)) (node (lf 101715094462601) (lf 130305886822541) (lf 3162443) (lf 7748542320551616135190)) (node (lf 1523884) (lf 135804116066455) (lf 9076437670186895654920) (lf 8707773027779420438578)) (node (lf 9002857885867424759972) (lf 15906676901) (lf 7231799294908138962958) (lf 9002857885867424759972))) (node (node (lf 9887797121270329483274) (lf 1613893) (lf 17114816759) (lf 1605700)) (node (lf 4093878285) (lf 14027448525) (lf 3375457) (lf 9076599815166644076580)) (node (lf 130303739076749) (lf 16711885001) (lf 115457848393736) (lf 9076707919149887209540)) (node (lf 135801968418983) (lf 17047617742) (lf 7453286324582622838798) (lf 135801968418983))) (node (node (lf 927837191354318991) (lf 113263121064130) (lf 3211535) (lf 1720402)) (node (lf 160531650773029) (lf 8929206032956583854226) (lf 963877532842246168) (lf 8707664934791293583398)) (node (lf 11745419407) (lf 8389369885) (lf 135249326424076) (lf 9224317901636362715206)) (node (lf 12416622745) (lf 2007157) (lf 8707809036785230168078) (lf 12416622745)))) (node (node (node (lf 11074117765) (lf 12685107357) (lf 1144050111280234678) (lf 91270471270436)) (node (lf 10256777031044749778950) (lf 119860459299010) (lf 3195187) (lf 7748380190965030502422)) (node (lf 92919941079177) (lf 103367511432038939215052822) (lf 8043537107742221467678) (lf 134151559610406)) (node (lf 1089971177462849682) (lf 1827037) (lf 137448349712396) (lf 137455329034356))) (node (node (lf 110512261243017) (lf 17114325151) (lf 2072701) (lf 135251071254566)) (node (lf 3959676957) (lf 44535523139599) (lf 3342667) (lf 9002956946363166375958)) (node (lf 11879686285) (lf 9076770979996205891734) (lf 107761266884616) (lf 115460666966066)) (node (lf 1499191) (lf 1099008066820014244) (lf 6125057700878335901710) (lf 1499191))) (node (node (lf 112711552868493) (lf 178126521466949) (lf 17114783935) (lf 115462009143366)) (node (lf 120958896808076) (lf 16174948557) (lf 3285391) (lf 9076689887159191650340)) (node (lf 11879702695) (lf 67626072694859) (lf 78074720927756) (lf 9224317900536851087428)) (node (lf 135801968320663) (lf 16175177905) (lf 9076599803072016171022) (lf 135801968320663))) (node (node (lf 79724190736521) (lf 40136939708425) (lf 3293463) (lf 137453047332946)) (node (lf 125906229502117) (lf 51132995625029) (lf 981891931754414110) (lf 107763280150566)) (node (lf 16174686383) (lf 14832804045) (lf 90169349013516) (lf 137452242026566)) (node (lf 16711622809) (lf 139104933028021) (lf 135249460641806) (lf 16711622809)))) (node (node (node (lf 1543577607) (lf 12684992669) (lf 136905708208312) (lf 1343524)) (node (lf 118209782210711) (lf 59928551710789) (lf 3326259) (lf 9076545764274534137878)) (node (lf 101716168319113) (lf 135804250415255) (lf 8043618184630142189620) (lf 9076897053841562697766)) (node (lf 33538661834789) (lf 1810641) (lf 91268994875406) (lf 33538661834789))) (node (node (lf 900812294652502148) (lf 1548473) (lf 139105067245805) (lf 115460666966066)) (node (lf 6107160587) (lf 13893198023) (lf 3277139) (lf 135249997512726)) (node (lf 15906218149) (lf 5973385241) (lf 134149546344456) (lf 135251876560946)) (node (lf 65424633159703) (lf 1941613) (lf 6567788565847425204238) (lf 65424633159703))) (node (node (lf 43432789794823) (lf 8412670172895966150788) (lf 3260675) (lf 135253218738246)) (node (lf 105014031999119) (lf 1728595) (lf 3187075) (lf 115459727441956)) (node (lf 11879702671) (lf 138003542139091) (lf 82472767504396) (lf 137452107808836)) (node (lf 9076653869361651826838) (lf 16443662547) (lf 9002893891570336563214) (lf 9076653869361651826838))) (node (node (lf 936845489248256136) (lf 110514274869385) (lf 3293467) (lf 2048122)) (node (lf 1026919682631049348) (lf 119311307530437) (lf 981891933230809140) (lf 9002902911963730853926)) (node (lf 11879653521) (lf 16980353181) (lf 7453286323483111211020) (lf 129755928952906)) (node (lf 138001394393267) (lf 9298276040563618513108) (lf 9224470993237368012814) (lf 138001394393267))))) (node (node (node (node (lf 1204357) (lf 16845856947) (lf 7986667575) (lf 108861718052886)) (node (lf 115460667523219) (lf 1663051) (lf 3178789) (lf 137455329034356)) (node (lf 10846928735012546469894) (lf 1098999269653364932) (lf 963886881576763476) (lf 9076707902657212792870)) (node (lf 168228903354419) (lf 14967070879) (lf 108861046964236) (lf 129756465823826))) (node (node (lf 2617434119) (lf 12819325087) (lf 139105067229371) (lf 107763280150566)) (node (lf 963870386419851410) (lf 114912724082829) (lf 3293509) (lf 107762206408726)) (node (lf 828759099802157192) (lf 135804653068487) (lf 7305550239107557474312) (lf 9076689894855773044786)) (node (lf 134702859460787) (lf 16242213058) (lf 129751902421006) (lf 134702859460787))) (node (node (lf 5033287691) (lf 1630403) (lf 1139548161054572732) (lf 137450899849266)) (node (lf 1270064576834273290) (lf 8191291231262545068174) (lf 3539285) (lf 91270471270436)) (node (lf 130304007577741) (lf 14564384921) (lf 97865662087176) (lf 9076689904751377694788)) (node (lf 135802102669463) (lf 1080994217999302828) (lf 8707610878401625505806) (lf 135802102669463))) (node (node (lf 95668115996815) (lf 5839052807) (lf 3178765) (lf 134153975529546)) (node (lf 122058542669966) (lf 133605092909203) (lf 3416479) (lf 7231925408891845099558)) (node (lf 1433743) (lf 1126020867820241098) (lf 1146892) (lf 9224281872839343685702)) (node (lf 12416639129) (lf 16846315731) (lf 7748542316153569624078) (lf 12416639129)))) (node (node (node (lf 9463472261) (lf 8389107741) (lf 1144050661371822294) (lf 134150485868566)) (node (lf 47830836371463) (lf 1486237360290619402) (lf 3211559) (lf 6567788570245471715350)) (node (lf 12215238823) (lf 47834326425623) (lf 6641539521041959993372) (lf 9002956955159259398182)) (node (lf 133602945163411) (lf 14966972575) (lf 129751768203276) (lf 134156257230956))) (node (node (lf 110510650499205) (lf 17114325175) (lf 1144052860663513274) (lf 1359910)) (node (lf 119307280507017) (lf 130306960629901) (lf 3244363) (lf 111060741341206)) (node (lf 1523886) (lf 9076798002144061571270) (lf 90169080578056) (lf 9002920932959310135346)) (node (lf 1098981675520925874) (lf 16443547845) (lf 7748308128972945932302) (lf 1098981675520925874))) (node (node (lf 9887797121271134789642) (lf 1459212463857270853) (lf 17114816735) (lf 134153572876356)) (node (lf 6241361933) (lf 14027448521) (lf 3408225) (lf 7748515306650433257508)) (node (lf 130304812884109) (lf 14564270233) (lf 129751499767816) (lf 9224281871739832057924)) (node (lf 135801968418967) (lf 17047617710) (lf 97866064740366) (lf 135801968418967))) (node (node (lf 113261375897743) (lf 117661167575234) (lf 3244303) (lf 129756465823826)) (node (lf 160532187643941) (lf 8929206034056095482002) (lf 981891931351760920) (lf 9002812839971183280166)) (node (lf 11879702701) (lf 14832853205) (lf 6051207673089068548108) (lf 129755660517446)) (node (lf 16711622837) (lf 68727597867061) (lf 9076743918260092289038) (lf 16711622837)))) (node (node (node (lf 13221601413) (lf 16980091067) (lf 136905775554777) (lf 108862657576996)) (node (lf 10256777044239291965446) (lf 119860593516738) (lf 3227955) (lf 91269531746326)) (node (lf 97318121824393) (lf 119311441748167) (lf 9297915704756752678942) (lf 135251071254566)) (node (lf 1089973376486105234) (lf 1827033) (lf 9076861010750892507148) (lf 137455463252086))) (node (node (lf 756688309946753156) (lf 1564861) (lf 68727732084845) (lf 137450094542886)) (node (lf 6107160605) (lf 43435743043599) (lf 3162451) (lf 9224317875248083648534)) (node (lf 15906250925) (lf 9076798001593970114710) (lf 111059801817096) (lf 9224317890641246437426)) (node (lf 30239992635415) (lf 974919) (lf 7231862345302922264590) (lf 30239992635415))) (node (node (lf 774704907479523460) (lf 8412670172896167502018) (lf 3162371) (lf 1622086)) (node (lf 1302559) (lf 14027432081) (lf 3482023) (lf 7748542328248197529636)) (node (lf 11879702671) (lf 6107586635) (lf 7453124193896525578252) (lf 129755526299716)) (node (lf 7010591510958326464662) (lf 132506990543024) (lf 7453367389375915655182) (lf 7010591510958326464662))) (node (node (lf 97316510998665) (lf 12101460473106039095304) (lf 3408153) (lf 1933420)) (node (lf 810742502202318980) (lf 64327135158341) (lf 981891932425502760) (lf 9076680881059448520742)) (node (lf 11879686313) (lf 16980353237) (lf 7305658327697637818380) (lf 9003074066341757288518)) (node (lf 1531963) (lf 136905641205973) (lf 137448483930126) (lf 1531963)))) (node (node (node (lf 2617319431) (lf 16980091053) (lf 136905573990584) (lf 129753378816036)) (node (lf 819742003801809042) (lf 42336231399437) (lf 3350935) (lf 7748434234160559046678)) (node (lf 828759099802173604) (lf 122609976631495) (lf 8043735279319965663286) (lf 9224480013630762303526)) (node (lf 64324987412517) (lf 122060556402896) (lf 108861181181966) (lf 64324987412517))) (node (node (lf 1006739467) (lf 1548465) (lf 139105067245789) (lf 1458226)) (node (lf 6107389983) (lf 113813078204559) (lf 3293523) (lf 137449020801046)) (node (lf 12684992653) (lf 5973286937) (lf 135249057988616) (lf 137450899849266)) (node (lf 101717107957911) (lf 68726792233005) (lf 7231871352502177021966) (lf 101717107957911))) (node (node (lf 81604190059559036492267526) (lf 1630279) (lf 3293443) (lf 137452242026566)) (node (lf 122606218043535) (lf 1522266157846528083) (lf 3219847) (lf 9076743930354720194596)) (node (lf 11745419407) (lf 138003407855819) (lf 97865930522636) (lf 9076897070334237114436)) (node (lf 1515577) (lf 16443662515) (lf 9076680867865308987406) (lf 1515577))) (node (node (lf 936845489248239752) (lf 114912455614601) (lf 3326235) (lf 134156257230956)) (node (lf 1368103) (lf 134704470319301) (lf 963877534855512118) (lf 9076689888258703278118)) (node (lf 16174686377) (lf 6376087631) (lf 7748434228663000907788) (lf 134153975529546)) (node (lf 16845873339) (lf 9298276040563618513076) (lf 90170020102166) (lf 16845873339))))) (node (node (node (node (lf 1597573) (lf 1126004373065261234) (lf 136905775538359) (lf 111060741341206)) (node (lf 1237015) (lf 12175256455500821782538) (lf 3260709) (lf 7748371183765775745046)) (node (lf 100617059377319) (lf 1098999269854716100) (lf 981901280086278228) (lf 9224281855247157641254)) (node (lf 168229171789875) (lf 14967038159) (lf 111060070252556) (lf 134154512400466))) (node (node (lf 4764917767) (lf 17114325179) (lf 140204578857147) (lf 108862791794726)) (node (lf 1253401) (lf 112713566560397) (lf 3342661) (lf 108861718052886)) (node (lf 12483674284) (lf 122609976533143) (lf 7453124191697502322696) (lf 7748542335944778924082)) (node (lf 134702322573477) (lf 16443613413) (lf 134149948997646) (lf 134702322573477))) (node (node (lf 614411) (lf 1663171) (lf 1139548160517701820) (lf 108864805060676)) (node (lf 1270064576834289674) (lf 5436465225) (lf 3359063) (lf 9076545771971115532324)) (node (lf 103915460010125) (lf 14564368585) (lf 108860778528776) (lf 7748542345840383574084)) (node (lf 105015642841255) (lf 1135037413527748780) (lf 9002758783581515202574) (lf 105015642841255))) (node (node (lf 113260302041231) (lf 118211393167559) (lf 3244301) (lf 135253487173706)) (node (lf 1351717) (lf 8929206034056162730178) (lf 3506557) (lf 7453286337776762372134)) (node (lf 105015105872015) (lf 1126021967331868874) (lf 129751768203276) (lf 115462009143366)) (node (lf 16711622839) (lf 16846315699) (lf 111060204470286) (lf 16711622839)))) (node (node (node (lf 11074084997) (lf 12685107381) (lf 1144050661371822262) (lf 135249997512726)) (node (lf 47832447049751) (lf 120410416455883) (lf 3309863) (lf 7231871356900223533078)) (node (lf 1384489) (lf 65426781003799) (lf 6862999529118679597084) (lf 9076743931454231822374)) (node (lf 133603213598867) (lf 17114587295) (lf 134149814779916) (lf 135255768875116))) (node (node (lf 92919001391241) (lf 12819226783) (lf 1135045111048782010) (lf 129753513033766)) (node (lf 119309428007049) (lf 8707854109071898132676) (lf 3260747) (lf 115458787917846)) (node (lf 1417261) (lf 8191327264458147414166) (lf 91268592222216) (lf 9076707909254282559538)) (node (lf 1098979476296319140) (lf 16443547813) (lf 82472901722126) (lf 1098979476296319140))) (node (node (lf 95117487743109) (lf 178125984563269) (lf 17114816703) (lf 135253084520516)) (node (lf 1279072875734867980) (lf 16174948559) (lf 3514795) (lf 107763145932836)) (node (lf 8707709976289488437388) (lf 16711884953) (lf 135249057988616) (lf 115461874925636)) (node (lf 105015642742935) (lf 16107815086) (lf 8707664921597154050062) (lf 105015642742935))) (node (node (lf 1187857) (lf 117661570228418) (lf 3211543) (lf 134154512400466)) (node (lf 160532187676709) (lf 1744981) (lf 981891931620196380) (lf 9076599816266155704358)) (node (lf 11879702697) (lf 14832853197) (lf 82472767504396) (lf 134153707094086)) (node (lf 12416524441) (lf 1675407238955171892) (lf 129751902421006) (lf 12416524441)))) (node (node (node (lf 13221798021) (lf 12685058221) (lf 136905775325369) (lf 111061680865316)) (node (lf 100615985504407) (lf 1679437) (lf 3277107) (lf 8707610882799672016918)) (node (lf 101716168335497) (lf 135804250415303) (lf 6862999530218191224862) (lf 137450094542886)) (node (lf 1089973376620322962) (lf 1827025) (lf 9076897039547911536652) (lf 9224471044914414518380))) (node (node (lf 900803498022609028) (lf 1564857) (lf 14020088513050675216444) (lf 108863597101106)) (node (lf 6107389981) (lf 52232104534031) (lf 3195219) (lf 129752439291926)) (node (lf 12684992677) (lf 5973401685) (lf 1114120) (lf 129754318340146)) (node (lf 65424633258023) (lf 974887) (lf 7748371179367729233934) (lf 65424633258023))) (node (node (lf 918820095555379332) (lf 8412634141899923931268) (lf 3195139) (lf 129755660517446)) (node (lf 2080563215) (lf 16174948553) (lf 3309941) (lf 111061680865316)) (node (lf 1450159) (lf 8255135827) (lf 7748272099076415275020) (lf 134153572876356)) (node (lf 9076653869361651925158) (lf 16577896691) (lf 7748515294555805351950) (lf 9076653869361651925158))) (node (node (lf 114908697043081) (lf 114912455614661) (lf 3244315) (lf 1998964)) (node (lf 1026915284316102788) (lf 12544308438262711230546) (lf 981891932693938220) (lf 7748524314949199642662)) (node (lf 11879686289) (lf 16980353229) (lf 7748380185467472363532) (lf 9224480031222948347974)) (node (lf 8254873651) (lf 136905641205941) (lf 9003074035555431710734) (lf 8254873651)))) (node (node (node (lf 1543626759) (lf 16980091037) (lf 2056315) (lf 134151425392676)) (node (lf 963857191877664914) (lf 59929625469003) (lf 3547567) (lf 97866601611286)) (node (lf 792726454291169416) (lf 135804116164807) (lf 76974940848136) (lf 7748515314347014651954)) (node (lf 101716973740197) (lf 1990885) (lf 111060204470286) (lf 101716973740197))) (node (node (lf 106507) (lf 1515697) (lf 139105067180253) (lf 129754318340146)) (node (lf 6107389963) (lf 13893197967) (lf 3342675) (lf 7231871364596804927524)) (node (lf 15906218125) (lf 14564384981) (lf 7748371176069194350600) (lf 9003074055346641010738)) (node (lf 135802102669491) (lf 1639378441399271468) (lf 7305658328797149446158) (lf 135802102669491))) (node (node (lf 81605370651179753903570950) (lf 5302198343) (lf 3318163) (lf 115462277578826)) (node (lf 104464276177038) (lf 185823237144659) (lf 3244411) (lf 9224317882944665042980)) (node (lf 1433767) (lf 999920078253867210) (lf 108861046964236) (lf 7748542346939895201862)) (node (lf 3825639449) (lf 16846348531) (lf 108861181181966) (lf 3825639449))) (node (node (lf 12013723795) (lf 119310502125705) (lf 3391773) (lf 135255768875116)) (node (lf 3691323431) (lf 990910679573217476) (lf 981891933365026870) (lf 9224263840848648126502)) (node (lf 16174686353) (lf 14967070935) (lf 97865930522636) (lf 135253487173706)) (node (lf 12819325107) (lf 9150688575524852891828) (lf 91269531746326) (lf 12819325107))))) (node (node (node (node (lf 1597587) (lf 4094124085) (lf 140204444672215) (lf 115458787917846)) (node (lf 30238650343447) (lf 1486230763086635018) (lf 3309861) (lf 90170020102166)) (node (lf 11678318759) (lf 1761367) (lf 1117012567442522202) (lf 115459861659686)) (node (lf 168229171806259) (lf 17114587351) (lf 115458116829196) (lf 135254024044626))) (node (node (lf 4765048839) (lf 12819292335) (lf 140204578660539) (lf 111061815083046)) (node (lf 1261056277933662216) (lf 130305886871693) (lf 3457353) (lf 9076689879462610255894)) (node (lf 1425580) (lf 135804653068439) (lf 78074452492296) (lf 111062620389426)) (node (lf 846777897163571364) (lf 15906676933) (lf 137448483930126) (lf 846777897163571364))) (node (node (lf 1155085) (lf 1728707) (lf 2089087) (lf 111063828348996)) (node (lf 1286173) (lf 5436416017) (lf 3318163) (lf 97867541135396)) (node (lf 130304812884133) (lf 16711885013) (lf 111059801817096) (lf 111063828348996)) (node (lf 100617327796375) (lf 17114456239) (lf 9076545759876487626766) (lf 100617327796375))) (node (node (lf 113261375783055) (lf 963883583378350274) (lf 3293453) (lf 137452510462026)) (node (lf 29140078370853) (lf 8929188018558074372242) (lf 3383707) (lf 97867675353126)) (node (lf 12819226791) (lf 6241820701) (lf 134149814779916) (lf 9076743949046417866822)) (node (lf 12416622761) (lf 16309182643) (lf 115458251046926) (lf 12416622761)))) (node (node (node (lf 13221568645) (lf 12685107373) (lf 1117028513516011702) (lf 137449020801046)) (node (lf 47832446984199) (lf 113263389532354) (lf 3162419) (lf 7305658333195195957270)) (node (lf 22542605918217) (lf 65426780905495) (lf 8043591149838238384156) (lf 9224317884044176670758)) (node (lf 1089973376620331187) (lf 1585318752055656528) (lf 135249326424076) (lf 135256305746036))) (node (node (lf 110512261177481) (lf 17114325167) (lf 1144052310303523002) (lf 134151559610406)) (node (lf 118759605084296) (lf 1695823) (lf 3293515) (lf 8707809041183276679190)) (node (lf 59926403915789) (lf 9076798002144061571222) (lf 97865662087176) (lf 9224281861844227407922)) (node (lf 1098981675319574692) (lf 15369543845) (lf 9224047654872394416142) (lf 1098981675319574692))) (node (node (lf 95118293082253) (lf 178126521434181) (lf 17114783967) (lf 111063962566726)) (node (lf 14765490333) (lf 14027432137) (lf 3309933) (lf 108862657576996)) (node (lf 1433647) (lf 1794139) (lf 137448081276936) (lf 9076743947946906239044)) (node (lf 135802505322663) (lf 17047339182) (lf 9002812826777043746830) (lf 135802505322663))) (node (node (lf 9346855575561) (lf 1646665) (lf 3277079) (lf 135254024044626)) (node (lf 125905692598437) (lf 48933972369477) (lf 963877533244899358) (lf 7748515307749944885286)) (node (lf 11879702673) (lf 16980353243) (lf 9002686724887965515788) (lf 135253218738246)) (node (lf 16711622825) (lf 139104933028069) (lf 134149948997646) (lf 16711622825)))) (node (node (node (lf 1006706695) (lf 16980091061) (lf 136905641107641) (lf 115459727441956)) (node (lf 118208171532435) (lf 44535388921925) (lf 3309875) (lf 9002758787979561713686)) (node (lf 97318121808009) (lf 119311441649815) (lf 8043591150937750011934) (lf 9076861025044543668262)) (node (lf 1482805) (lf 1810649) (lf 82472901722126) (lf 1482805))) (node (node (lf 900812294115631236) (lf 1564849) (lf 14020088509751603462204) (lf 111062620389426)) (node (lf 3959676939) (lf 14027448519) (lf 3227987) (lf 134150485868566)) (node (lf 11611185293) (lf 5973385289) (lf 129751499767816) (lf 134152364916786)) (node (lf 65424633258007) (lf 581671) (lf 90169483231246) (lf 65424633258007))) (node (node (lf 918828891648401540) (lf 8412670170696942895236) (lf 3227907) (lf 134153707094086)) (node (lf 6375596047) (lf 14027399313) (lf 3252619) (lf 9224281854147646013476)) (node (lf 11879702695) (lf 8255135819) (lf 78074720927756) (lf 135253084520516)) (node (lf 9076653869361651925142) (lf 16846332147) (lf 107761669537806) (lf 9076653869361651925142))) (node (node (lf 936845489248256140) (lf 119310502125765) (lf 3277083) (lf 2015350)) (node (lf 1026919682362613892) (lf 12544308438262711230532) (lf 954870335466537012) (lf 108862791794726)) (node (lf 16174686381) (lf 14832738461) (lf 91268860657676) (lf 115462277578826)) (node (lf 12685107379) (lf 136905641074869) (lf 9076897040647423164430) (lf 12685107379)))) (node (node (node (lf 2617368583) (lf 12819325111) (lf 1702428837122097210) (lf 135250937036836)) (node (lf 963870386017198226) (lf 59928551710733) (lf 3178821) (lf 8707664925995200561174)) (node (lf 828755251310133384) (lf 118211661586583) (lf 78074452492296) (lf 107764085456946)) (node (lf 134702591025331) (lf 1876163) (lf 115458251046926) (lf 134702591025331))) (node (node (lf 5033271307) (lf 104466222612656) (lf 139104664527037) (lf 134152364916786)) (node (lf 1270046982769180682) (lf 14966972615) (lf 3391829) (lf 7305658340891777351716)) (node (lf 97318390243469) (lf 14564384969) (lf 7305658325498614562824) (lf 9224434984231558283314)) (node (lf 101717107859607) (lf 132507057823949) (lf 7748380186566983991310) (lf 101717107859607))) (node (node (lf 81605370723245044522893318) (lf 5839069255) (lf 3326211) (lf 1654858)) (node (lf 122056462221454) (lf 185823505580115) (lf 3277179) (lf 129753378816036)) (node (lf 12819226767) (lf 1126021967399051474) (lf 111060070252556) (lf 111063962566726)) (node (lf 12416639157) (lf 16577880275) (lf 9002902898769591320590) (lf 12416639157))) (node (node (lf 14161207443) (lf 972891882211819716) (lf 3490077) (lf 137454792163436)) (node (lf 2751782919) (lf 1098999269854716114) (lf 981891933633462330) (lf 7748542329347709157414)) (node (lf 1466419) (lf 14967070927) (lf 9076599801972504543244) (lf 9224434997425697816650)) (node (lf 138001528610995) (lf 9298262528114529304756) (lf 97866601611286) (lf 138001528610995))))))
set_option maxRecDepth 524288 in
private def p14986 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x101444948e383f604a2250c4a109121fca470c12b11bf041c093821f11b7078446d48dd8256049c46dc173041e08fa46cc2650585235e469825091ab0a5412848d38f720b7a468c3e705cd233e1e083c3042e110e1ba8442919b0e2406f48cb867a0e141cd48c98892102a413c3cb079e209c08348c786b60a42462c3e50325230e111838301c1230603d816f024d22fe0f2841a917b0d0420c48bb80fe0c841ef82e680d301a404cc389013208a407048b9867e0d2c04f48b7865209b245ac34d0835208e0938221025106be1b6837105d1017e00e846908da017c4118092835b06bc11c81ac9167049c083810b026622c60f0823e915f0d3c14944d389a6093a456c3e3074500d6038803491570f943fe48a9802a03d2453c1b30305229618f82ea914701b424d48a186a60b7a44fc489113b0114145489b892a060a44cc48301d90a96152828e903f011440f4897826e004407a4895801a044407a4893874a0e8a448c2450745223e020845a911b020417544e187520e8a1c7c4e1071d01be01d806e8fff00ec3ff488b8222041a153c2a7051d22260f2841886c30dac1b0422d802a09520f6c22d01c502be01881ed015d221e0358065110b05bc03d488384de09aa440c29904a20a24176834f05d121fe0d8810890fb0b341e9487b803a205243cc21502d608fa0dac1b50305212e179862e8497092c2508489050e0abc425826c90830c34420487783ce048243ac1a5032121ce1a782de8497092c137826b10970c1c425487185ba09bc183826a90df02040ca486d8032115a435c29904a1205622b884909122052434c18710cf125422c4865829e11aa431c2b7107521860db818690bf02040c9485d84f209aa41ac83504a1216e1268815902a0a1a428c85105d121661da86f090af0eac12a4855876a1c1a429c2fb05ce21460018258909f0f8c175484d893e0932425c2dd096e12cc244849f050e20541254849906a0932423c28b0fa31f4416f484586a62072421c1b7106d21060dc8023012520fe136826b055e09bc3cf8286907b003c13c87e2907709d41344839821e03a241bc19b030520d624f8000906701c401b4831802e116a417c45b092e060a416c1e103ad135e1d784d69057112c1e44829893e092a037c06f0091209e166817b07a52096263828b10470c1c410c2af04d9207e1a9826904d60abc183881d85161f44263481b855e122414548198032116a40bc2c104d1205613782af04d1204e1eb843b08591ffe00b806f08ae119402444d98336060c26c80ec838f0f9403e81c703291fd612083d70ffd134612184d089af005407c44d585ba1ee412844d187ae1352265c29f050d13260c384990961131e1a982e0893b0db41af4473867211ca24dc00f0fe9120624e848088bf126c22f44998936126223dc49b08f511e6263847888e3131c2384467898e119a23bc4d108ed119626b8464871f132c1c7445389920e3a000c4530001117e22f800088ab1154000481184821eb212bc01504ad139612084e484ab090412a428f848a0a3a12cc24104b10b9e12382e685cb091c17242538482094a135c24304d509a6121826885d3091c17442eb848e0baa148c2450521203e160826c901b01c4031480b827a04a222cc459000120260ad810a88d7010423544df89a2137a403c2e1100b011425c47a3808a0d5c145446b81aa007402f80010f4611aa03bc17500ed0e1e1c3832a9007087422247bd859e0db41cd44e5874e0962266c33f070a0b2c1cd40bf80021ef405f447f82b604aa239c367014d10de1b48473086e1394266847e90030f541d147ff87560e8a3fec24307451fd613c803684af0ebc12b447384160332053c0a708e60332271c3ad01ed134e3fa80ea88fb056c083447388fa138c23944a789a6129a3fdc00b00111fe600680088fef057408544e189c613823fac4870947131c25147f380860a1a3f8c2e10973000425c84d108b11fbe18f826c897f088c07142f7871e12fc17b410582da041409047ed84221fae10f823e8fd30f5c1d147e786fe0e6a3f2c34908351f8e12082568c9b188c26dc3b50c9912fe26584e3097d11b626d846c8daf1b741a986d68fc3087c110810a8fbf0b7c06284b708eb135c23a41c583fe0f940e2818e8fbb087c09547db87ba0e8a0d4c21503511f661c1835c8faf090c00444ab85c212ac23647d5874e0e8a3e9c2890fa3122425b47cf83e6053c09547cd89ae11aa3e2c3e10f890a4e12282928f970f941d147c988920f3a3e3c20302551f161d783a28f870b440bb83d28f83112420842678486099a2cac4490791137626b84dc89cf0f6c1f0859489ab0eb41d144c587c20e8a25dc4e7098909b6121826c88bb0b7c1f6c4bb07da117426a47bf81021582237c4d108dd1e963d2828a88af115c00047bd8f4611d222dc00108ba116a234c4db08d11eee00780088957136c25a448989ae12aa230c46109111ee624f84b28f2f00043cb80ec8f6f06143d782de8f6b131c25d47b389a212e23d8c2e1030e1ebe25d84c7092d1eb600980088f5706d40c344d9891e120e26c84828f53066c0c2446389b2118a24ac4d109291e9e14487a5800212ac3d1c4d708ad1e7e3cf824c895f131c25747a185320a223cfc4a9093f136424f479d80e2019a3cdc0eb0f3300043cbc48309b2114a245c4db0915) (q (ReplayFast.packedGroup 6 0x143a4d1c3b70c5605360ae8955024e041c0b9814c9343031423c8496933f01b4029499d8526053c157846a93370edc3834995932a010406a82af08ae1e5c1498475025a0d3c09481f3018926661db862e932f066c427499580821e5c1ad846a932701b401b484f890e125c42749918f9e061a213c2bd1246058c1498427079d263e010888e931b0e943a9498b876e1bc2285c50b02ba262608581e1020d230e4618292930f05e44a449858cea0eac32449838042249231fc60b00fa18fa4c0c07100a525fe1db862a92fb01f4304497b876e0ecc31586770a1605740e0c1c1021525e618c88c892ef118424c884e9187248c0b188c300d52526083810b03c2048a36fc6cd074e1b7a10bc2f3042d1ec61798948811302243d84973816e024a4a9c1b10fed0a8e329896f12a60a8c4b9497592e2197a4b9c07d0cbe18244b8c025061624fa4b7c0810cd125b61018128886f0d4c0228436922f01141a987a4854b0edc36142a3854a0af414782a3122d25ae1d288f9889223e42ca4917874a058c4708916854f0bcc32b42a5857a0a94153480582c6049a25cc0250972242a16dc353100a0b6a4a9c44712a625a60e487f687df0fbc2154929827624a2067c05300ae0ddc067496786fe0d824b2c4a3095e216a438c871049d258e1da85f092c3043c293495d853220520bec17702fa015a49ac39d03fa0654113812a893b0a4c147837d093920862e282f30b7d1ebe012845a8beb10cc20f4447888e17722f4c499126917863d782dc8a33089c43c4517876e178228ac821113914362f482f30be9142e4aa815d11c2042c3f5812a816b24bc2cf40b3873a2572058c0b30162142c05a8516816302ec05840b38a1a1464059851492bf09f4135495d86261334173495b889210a24acc1150211255e252824e880b1044202840a9137015410c8056860b0b9c175836b06091216075889b090925560ae88e492a717741d985f08287052c0a1823e92a304c411f494f88c212641dd488d82ba22324a6c353103e0b7c13782649297066c1dd494991a6093a4a3c449081925161a9828890ff121c24b83bb90fe03aa10bc19b05ba085c2598483093e03b41dd825084bf128c3da825e90ff043443f818284bf0b7412f824e928709ec13449418406202a49fc303097a131a49ec353113923d62f883b50b8106d60cd81b487930e041e448c7840611121adc12d11e906be1ad88c7035e0a4a49dc36b0735220e25288829273008c18149038f82238c48188c8926f0d4c02287a69107220c127493581fa060a453c19b114d0e5e25c890e8607011422f430186060e5c1804447876e1702210c187084206c42238410915f0abc45748e38276238a499c19b126307d41aa87b6854f0a9c1d8492f85e6169248ac34f122924b615c892a922b0a5414848f3876e1772470c13102aa049a46fc2b911e510de25c82de85d30eb4174422d875e08b2105c20b086d230603d88c0911b23840854035801600d2429c3ab10a5047e1f3888c823b047c11e811c914b01fc45248d191be20223e0c3dd0f8123261ee88c8916b05741e74175868e05d2437c1f11169217e04088d0815f0d2c057480387ce21ba222c3e710bd0dce1bc880286cb086c1b9844486c70d941c883629197055c085450f83a2042a1f8c32904d50fb609c8124816302c4287421783360fb416e41c78892232a0e2c3df063a0baa0c7c15d020d051e0e483e10892103410b8147038a042c084815703de08fa0a3c3e10392112410b840d0f8207ac0a381ff0216055c11f414783920f842068341031e21bc215842f038e0fc40a38926842f07e448a8217031d07660ef81d890270db4409492b84d209b4137830706e1227e44f84b6925307dc094492786fa0cb21fbc38901c105d60f583f7083501ee0ba807a924b010422f492382c604aa422c0451089248613582cb04d9236e1ea889291970f74217428b87ae10e4216415f89620a2a0a9c15f02a608fa427c0ed030a138e09681f302510ba610f80f911b6138a0d7c2c907c606bc1f1884f11960ba248fc3d71125247609780e8923705741e6491985ce0fcc205491787a60f3248ac3e503f210aa489c1e703be0422199c35505c10cc61998393066124461208243072e0e6413f432b848e090c19f832a872b09041218395072609fa082c1e10209243e1aa82de899b0d1419e826a828f10442068315083505160a38141047d04fe09f8145047d0dc616e82658f72093a12bc2bb051d08b61218265099a08b41b88256921b0734085490b86160b72484c13702510cbe134826d067e0cba483c231071a038a482c44507fd225e09b88969207079411f4901875a200244bc1270252208c44b48ff85e6235a3eec2270fb923f6109812891f70f2447cc3cf11ef05c41e944cd899a0e1412b833d073523ce14787bd852609a4136837d0f7923be1c481ec912f004409b889711de23cc07c47d186a2211a21ac3530fa222721c7c38f086923d60a7812691e304a409380f501f223c410688f491e7083447948f5844223ce0b6823e91e303e40f380f48233003408c80f691df04dc008889703ce03e2476c38901c523a6006811111d123ae1b8839a91d303d410a80f691cf0ca404f481d86a2207246fc15b11be11fa472c12b041e049a0a8c15102f6041a3dec33f0f7910160f288890836) (ReplayFast.packedGroup 6 0x14364bd8045135214340a3801d139d14360a3814d074a25ec12f850d11a2177a286c01d086d051e4d982f3029a0e944bd82d9010a020c0a38099125d051e4c984bd0962131c183830d04da1a0415781470f461a0a21ac9a1030d05360a6899712560abc21a897a829b05341d689cd13920b64179850d04be1dcc04283f693af0d4c44fc89f114127461a989d0829b265c4e6897b139202144ea802307ee05342e149d586a601144e9c45f13a312f42588515898e0c1c28a49cd939a25ec021801d104b117c25e84b106a620924e7c45f13810c8e19182bf04d9273600e897b1392097c4e8843692f7261c4e789cd139216744bd8168939b24b44e48257139a0e942d149cf930e273c4e989c912f70bcc4bd49d3930e24b417989c91339274615383a50ca9265e4e4899693670bcc4e4825f132e0e943b6499784be1daa3e7c9b3132d154e01e855280770a8401d88348523007402080d508b220d423b829505220a3c1a782af018a1f3c23549cf932627024e6c2d904ae02d24cfc0c7133d272e14c884c9393257c14c884d130d257e4af865e930f097c3294169858224aa034c80f058205a4404847d138e261c03449c7901e0b040b4880908fa01a40178268811b0314046818690f70a6443d49c588ee031202fc14f00bd21364a2881f095209bc426487b808621ea4e1c0190a4d1f7e06a87de938312f42528870933705fc4cd49b582fe020a439c01d008221ca4d9c4a30f6a26be128891505bd266e16c89bc8133203c0b48809058202640354993803a249205cc0b905c126461dc814c87ef0b04491880f02c601ac11183f6931f06cc011804101aa116c22a84971322017a4c5c25f0dee23442ee48c3857a230a271c0e909c6061a3ffc12f0ffd257e12f87bd91be194a18ac31512bd095e12b82bb0f7925f607289c08f4301141a987a0928b01144a245ff932602042ff497180fa1ad2427c84f0c9121f614c87d284bf21f412f897c82bf0114159898302bd21f643e896f12e2266a43ec25f0c7517fe4c9807f0bfd1aae03e86aa850f1ddc040872682ef05dc43e4271840204aa12fc25f050e1b7c13883af07720edc12f814d0d85097e12f8271109f0e9c3394271850e192212fc98b132e097c427898f135e01fc138450b8bfa01fc31442638cd201fc304425f9316066c4bb8997097a263c12f8045098e098c22d425f84be0edc28549af876e26ba4c5c9ab13160eac4cc498b93560a1c4c549ab877203940a6484f9356066c4d98045109d26ce4d5825f132e0edc4c7850b8e0223442f2414d8a1605324d5c2871309181632e807f0c0917ee2fd807f0c2d1ebe3bc83a90da90a1e14389ab04be197c4ce867307521864334899700fe182402287ae93570a1c4ce82f3133610dc0108027135526764d986729337097c32f497b8ef20e943bd47d3808a0d4c3e988a185e62282143c97b008a266c3158027050d266e07d89ab00420a1a4bdc97b076e097c380497b81de25ec4cd446788ce121a4cdc25f07720edc0a6870092f7097c1db850b0e011efe01f8834850f117c25284b105320a1c12e824c84bf097c077897e84bf097c30c455b80fa1ab2060c0d508b202fc23b81f3018204ac1a7899c84e3179c468899a84bf1efc03f80810ab61a743df807f0ab625ec138825f007a26b622d899684e31efc03f855b04e225ee0108027135d09c63df807f0ab609c430083ab0c1509c63df807f04be156c4bd82710c15264e303807d0c71097e4bd825f0ab6161c03f856c8ab7097c2ad8669010218ea2bdc38b01c1156e2ad89930af626124d1c12f007a1e5a4c9c55b13691f763c283ab0e99156e2ad87bf01021f723dfc25f0cd1156e2ad89930af7265c01e87ae8ab7268c4bd857b0102156a2bdc97b04be1efc2bd49a3932600944bd819b132a155c46883b70aed012e150812f0095264e4d18675004a25ec138484f8f5e213a138c3a5000619cc4d6803d054204bc2438457109203a4232826f04e2264a4d1c97b0ac5097e12f89a3074e19224d1c25f12f6268a4e0c71f075e1b1a3eec97b076e1f7231fc2f30c7d097e16c825e86e30bcc485425f84be0dc2459c2a1007a20d22acc55b00fa15623eec6e701de05744aa810b029a1f74459437186e225f64be863a86e30dc41db897b138226dc31583ad074a05324e0c025121612f44b4c03d08bd0dc61d983b712f615f42c789690aed0986131826106e126e6150803d109119ee179867a936f0bcc33a471185e6159a26ac15d1115097e12f84d50e221b7e36f83a9075e1d4a388c25f09aa25ec4dc83b7136e0ecc4df89c10e220bcc01e8873004226aa439c83508be0a5425e88730521270635a83a90d0d26fe0bf89bd810a020a26ac97b076e13544db49bb875e18624d2c5b7075e175a26ac3b9137213544d1c649075e268a26ac3b3076e0a844dd803d0e220bcc26a826310691c4638889a50f1d26ee1db867505e6094426a84a5061626bc131803b08bd26e61d683a5029a0a924dbc5710aee03be0ae812701de041a4dac0e512f60edc2c08577074e05324d9c3a50ce926c631683a50c5d26be34988d10b5926b64c789ab0ac6009c01e845a935718ac4d4c8d10b41264e08685351326012212fc0e512f6097c1d389a284bf03944bd825f074a268a12fc6750c920bcc12f8996934f00ec22d49a582ba))) (q (ReplayFast.packedGroup 6 0x138a25dc091000e0e8c1ea82650976145435b44bb8122001c1d183dd0d750c4625d83108a2b0bcc499450d92ee12f2132c05b04ca19ac04883f70bf509964da83f104de22dc1578091000e0e8c1ee83d505720992271c6830b4e0bcc0a3895684cb016c271809104ca0fdc30a4265812209941fb861c8a17199c132868289c719ec285890f096e1224271450b8efe09943ca44e38cfe1e8c33043f7800604e447842e3829a0992148c6330c5e0d543d8426585e60994450424f855e0ae4127428786a61c12127c6330c4e18bc1aa889e83730d44157884683330ed43c04099894a12c41fb405b91be066402d808105b217fc143829100bf2234310405b8332016c02f85ff0c520a4446f828680bf237c02d89cb0c4e0b8c048800704920e8c02f87cb07c2062c1ed866706c61994180866306aa06e4179851a80bf024400383a305c6066402d89cb0c4e008c150859d0082264c06a8455097a11b4420872d0ab60f5448782f30e55016e0cc809911a2016c2ff859f10f6017c143405b8332272c17188df00b5017e020801d01aa115c22a800100be11d4241810d01d204b40938129029e07cc127405b91a202443fe809900061674020801d01aa115c22a800100be1f34241810d01d204b409781270252053c0f9818d00b602fc4cf857885c706644e5821791be18da0ccc091000e0e8c10b83d907be0b8c0cc80990a1a203c3b9859d0cca198c020801d10ce210a10bc199042e237c150888d09c6178c4c786fe89c70a4443d85be83db0aec1364199842e22342858199076a138a0ccc21703321814048800707460f7c3ed81ec89c719bc03f860c8333085c04c80450a2a0664243849701fe223428540ff820203fc27140b981722102269c041003a035440d8458842f085c1da89cb11be201210bc2171396237c332424f88d622bc06242178132024400383a307aa272c2698217049d134e048800707460f7404c84d305e6066c42d89310c65134e4e58091000e0e8c1ea824f91be198a10bc2f30336085c183826b04de093c26985e90949216e04c819b042e253c1838882907f0d540fa88218082007406a89c508b11906320807d0c1915a644b85688bfb188403e85fc903711bc04946c98f961f6c3644805911a189a2f0c30d0bc22182321c7130fb61c5204cc8df0131183e307807d0c851aae15788b6813302644e5865e8c6f1aac31b403b85e600ea2adc3dd07c21cba261c3b50e59120609b80f883db0ae424e826c82230d5c144409991be044404881ed09861ddc28a80030e0e120404c80170bcd130e08886d883db237c0f681110ab6130a3dcc043003e2052261c1ed022218142618787876a1e1a0f6c11103da237c0018091100a120400c87b8900b008c3dcc7770532205402182a10bcd0d961fe836507f514f61fe83fb08760bf2240c707021215220f6c0850222237c36982990f7220540f684810032271c29e47b980860a842da4111812214343dc410991d2222c0888895021203dc0b58227122608fa3dcc07f0f7218223ffc3b50ced1ee632f8299008a205400e80230b42026431543f78532011442d42a185420fda3d7c3ff07f207ac45e450f93261a42240c68500461b020f6c685003a16d2057c0af0a1e120445b838b03d9143600383a305c614323b9c299008a20fa37cc3df0745177e04885c3800e1f6a261c299098515fe44b857e89b31cb449c86ec8987011441f8329063a020a048c25f0122194a260c01f0075129e36783ad0ed9120645b80af00c2143a1b3c329101d0ce61ce8329081d02461b38339008a02441a988a105e612dc40d892a86cf0ce404889cb133907460df89588123024413140af83a20ca405783f08673197c048826305720a4c134826d051e0d3c1378307052a0b843dc824c85eb07cc0c342a18582058c407809700d502be08480af0141051e00f8924812302444c340c1911a1842048c0c101221862060c0c1075219ca077c1b3105d03061508085028e03bc0604147854221ec0a342a192be0a46011851484e706cc434414784e6051c46f862684e7051c12f8624828f051c13988df01221eba139c14704be09cc1d4865484e7024412f8612828f03bc4c84091812202040a386688123024431d40cd88c212644a54091812203341488091054209ca163c2570b410a860668085018203344d442738122033413982918366136409688050b4109ce4c580cd803a01044d640918c7603344c380910082011404283f711be1792048c023133a02442d0825712ba197a066c0cd0bbe0244042888d07ee170c1d285c4819b177c04880850199066614c8964819b26ac060c3f70b310246048899c80bf042408381b100bd024643d8041003a1164237800108c603540a3825f0cbe265414880c103320d9c04882f50986130424084a7019a0a8409787ff13720124163827281230cd419c80908bbf097c44686248a2b01144ae450d857209b20a6c26f103d051e0a682f3028e25ec21b80230c5505364bd8045139a051c0a683a512f6097c28a86f90b8a14340b4451586a6097c011845908ae1ecc24485150ed914364e68147029a0e9416c808504be1be41fb882084a30a6c12842a386de0d720a3c50d028e25ec151892b055e275a151c97b028e143421b801d029a0ea416c808504be2284259849f04a20a6c04182a30b05) (q (ReplayFast.packedGroup 6 0x66066835503ea00643fc853e831b09143ed80b50ee21b3c44b81f5042e160a05ac18d016a07b415c8449051e16541e782d1077e23da0f6c6f7016a063416d842703660e74223876d089201042698273060e07cc1f788c8816b063416e82d903da0ae41498267051e02d41b6828d074a0d7c168844f11f50b761ad83a505ba1bf441f85bd057b058c15e8127079a1f0c14742dd848a06cc066877103ea085c16e8186831b063412287da85bb06cc01182dd0b061fec2a2418d831a0914400418d86b603941fb8257031a02d61fb879105b220fc05a435b87ee1db205ec3b30d8902e63f88915109102de1868023017202ec24b8861016e02f425542df8f3220e216ec10f0922123c245848302060d6c41c42db85e6229c24c85c6816f008c42080b701750aee01189d4831b21cc0c685f881df008c077416588fa056c0b288dc84cf0b64149828f093a0d3c14a826705be09bc41484b284c30354278418d83ea243c0c684bd0932061c0d985b10a2a171210bc03d04e507b615d849d03d906360fa835500821f7a0c5c439078903362ac80070122062c3ed818d019a0ecc320418d831a0ecc048818b04c20b7410b80e5031a001c28684dd10fa1f6c16d42178316024400387e9042d0b7600383c8842f09840c58091000e0b7410b84b907931f6c33242dd800e1f6c30f4261831a0ecc0c58091000e098417982dc84c30244212818d0792187c2b4818b0a1a137413088b289bb001c26e450d800e0ee43ed855b0c3d13763ed867c884b06341d9818b07ee024400382dd8fd2085e00387db0d010636048818d05ba085c0c5800709ba18940ae8827025610941d144dd831a0f2425ac3b50cb1085e1dc821685bb06340c58091000e12d432782dd0973066c28688a0896b062c0c68091000e0fdc16ec7e90cad03361e480cd05e6173c0c58091000e0b6e1d983a307ae1e3a066c99b0b9e242c25e80cd004a062c048800707661f6c36487cb12d215fa066c2db0b9e242c25e8983019a001c048818b0fb60ecc3e588d10ba103362e7890b097a260c16d80070122062c3ed83b3074603341eb88d10bed0b6e16d85cf07660f240c58091000e0edc3e586ec85b7173c012830b05ba12e425a846d05b617840db897285b70f242e784b900820c2c01282db010a0edc26e45cf800e02440c5899b031a1f2c39045738d7e225c2b945cd876a1d821e4c5df031505960e7816502150dc61a883c8819b0dc406684bc87ef0bcc3e743c991a621aa0c5c18b07920fda2e3c4a5097a26ba1fbc3f70c660edc1fb818d0cb50fde2e383f70ab2062c2e683b70bf91736042830b004a0ccc25e830313060edc37288c30b71171e0c583c887ef062c1e485c70ab20fdc04880070766200431845c7876e156226ec7031186171a1fbc1f50ab20d542e685cf05e6243c25b84dd012217d41db862d07ee18422e7c9990ab117362ac8515133117261da872287931fdc4aa815d079204aa2acc18d0ca50f2610f8204851b0a341e4835e842f184c1fb86548317024400384c5042e024400387f703160e8a26cc3550ec5085e0c6821708d70ed41db8658842f063431283b30c61063616c818c8173008c05c845a831b237c003809109b20e8c0c587f70542085c05785cd09b21724048800707460634095814f10160f6c2ac892b055e11ac2ce82e30b49156617980b50e22198c317829b0f71085e05785cd09b2172404880070746063440583db0f96156401e8605042d172600380910f96016c33f85fb0cfa0d5418682e1097a264c15085a289b3173405784d90b9e183446f872d0e5e0c342e483328c1b024400387e911be173c26c85cd015e1cb4395830d05e60b742e4c4bd13260a842e445cf89b202bc10b44d98b9a02bc2e782a1111a136418684c7097a264c18180230b71136614184d913a1173e32083b5111a17f22e6c091000e17341d183e111b602bc2e789bd0c7e24b431b45cf8122001c2e683a307c2236c3ed80af008a173c30289d105c60c0c01186ea8b9f02bc2e6800711b602441d183e1008a1f6c468860513a20b8c4c985ce8c0b183c31f81b88b9b024400384c5015e016c30280af00b6223437486150046183402182a10b99183602d8091000e1f6c39f845908ae1ecc244890f06660bcc183873d04da0f54157860c8c2b016c2fd460d8f462244394417985e606e203cc17900f10a0616b82808c0b237c39445fb92e218f22f4c01d08e3010c22d40b9861a02e2057c46f076a02ba05cc4710f6a02e2057c0af0ced178e02081f504e511be446862a81770c340db84590fe211bc24a8093017621822d3c2f3019a27022bcc43907fd156e1fb867c8847108c1e2451b802e2752285c0450082178a271c0d5018902be4df80ae897704e407c429185362052139c02304e5006600c886d08b21fc4046c475092a02320dcc1b91255099614d824a849f0d444e940ff85e621c2057c0ff116e0abc05782650122001c1d183dd07aa1e2415c865d0cda1e8c0cd8977096103fe057826500b6024400386af0b861acc46d86b1033607d43d48497091e124c24184dd01da04b407f88df0d5103fe1ab804512ca107c14a8431078902be1328091000e0e8c1ee83d5097622dc1f880af055e09bc127851505220ae433180450f4612a425684b10906125407f845e849f09bc127850b04ae) (ReplayFast.packedGroup 6 0xabc422895e858f0b1c4c3435f8122217429a82c7803626b40228041058e197a1aec091075619d21a8c31d10b90a3e06a828e869b0a7c49b4311860e21120e3c39d038d0c3e1118062838f0c8c224808f038d02460488648861714ac0944309870a23620b7c16b02de033a16dc12b11c6054a16bc01106bd0b4e47089028223011408842d187ca14fa145c2fb0a29099e114850c80ef005403b41f783ee099a084c00d021109561b6859483a701fc249407987ae14f2017c2d7005e01e2035c00300d6019412a81d3110909562cc8886846304bc41c422f853e00fc091c3510f4d042e091811d03c2042a115c3b50a99080616483cc83a70b4c12a419f8612067c37d830b0e19067e186830f0de9062e188845283130e0c25f4171844221e2099c5350b8e1862045c3d7087215e41d283f903d6022c10a8133047e0804215812b045e21e2045c3d70872062c48f8245048e05c4045838d031210b4409835c831305c40c5891f048a091c0458231074a10e41e083d707f215e40f585c48117022c1b687d882e30f5c1d2843907f2062c1e082d1123e090c123837d000e15e40f582db051605c4215822b0812067c0eb4171841a087c0c481710ab6074a16dc43907ae028c04e834d070e10ac1e882da870f1024444437d86820df40458407070d0df61b6837d07350a2e1eb83a508720fe448f828b048e090c1988341124e101c045428b88320a2a1a4c34904fd0a2e48f8247048a062c145836d06b90a2e1d2843907820f5c1fc857903d60a2a0cfc3d1033d10661d2843907ae0fe42bc81eb0726112c20884188517022c14582250b8b08342e241a3848613120cfc19f034608fa2f0c00b0fad0596001816504d5128e25187b501fd04fe11f813f022e03ca2efc29b11fd1746100823e84bb01c412e45cf848e1be2037c29f00dd171e087862a89fb182c30382f30c01028607180a089bb0edc26e40b1899602c21c4c247000e090c1c4418189f213fc0c084fc8b8b0f4411f45bd8c2e19b40cd86388af30f5c1d2857881170f5c04545b185321e7c144459985960b5c03243f58362134a15fc39d081e0fd40c842b7857e0ada1afc897073e0d7a147c1b7051d15ce1f28572899b034c18380a286ff0c74175c2eb06d70b9c136892106fe0dac266839a860b0f7c18e830485b7083416d459586fe0b241cd457f82da08f411b88dc82cb0e140b2457b868e23222b9c2030a33064c0ca81df025614640944569807200cc16b827e88370e7420d82ea8ab705ec458455988920f2a29fc1ff085e08ac0ca452f84f209a2295c2050442049a220c441043623f228ac3ab07b22142109c213047d0cf6003838b070a02720d2c1a50679143604a838d01c1138e167839a81b30834110823e80c30364030812b11ca081226ec6450ca2180c00c863486131a3c34c83090d210e261c4809b066113661db8766856f0adc1cd42ff85fe038a265c675033618ea263c3b7042d06ae11d823d035504561c18389023d044e0898115047d12e6295852f033614e225bc38504aa0b240b244ab85ce259c17544a785960b542ca449d832a06443f0820d047d124e1ce88a5063e106e136837f12420b9c059893a82830fcc1a3886f0836070c04f4077828205ec03b448b86d60bf418e89210fce09b2233c46700dd11fe120847587562002227c3af1151111615987f283170e940c5442986ae2082213c8990951109612087d481a304e40684417807e132a200c3e5040606521f7c20312450f26087879a877f0f74270437985860f32002c00507450b7e00d82de86e70f744ad435f812200221adc3e1032104860b98120867b0f6c43a42ff8452027c06f42e985fa215c17f4217842e13643ae421786a60d5c3b440d1875203d203bc3af01e9013e10c804f00ee0e640684077809e01da0e9c10703a506961ed81a5042d0b7600f89a685b7077c3f542d983be25b428c87c682cf059c48642bd8542002215dc04109c502260b0808885730ae41a983550e950ae63a883570e890a8e36b835706aa1b4a143c2870e1e0d5c37f428786aa0a1a149c0810642072c05141d990060764222428f861a12ac049428d8c46212c3144267826a04a212ec0630af6019a12bc37306f2202c068421785d2064a0b8c22702e208fa0f6c2bf1055070601f829b0511063620b834d013e027411481d482cb1f8c12a833d11d50556227840c8177091c45640b98756263205bc3d910a502d60058832803302d44ba8018816b02d400c80250616021405b85a10082134c05c81b104ba219408540b782fe00f205ac97f003100f6404847d08fe00f410f882c8113055411f401980320224329408f854610aa046c3d7074a1ff2044c88d0cbe02240fa80450486023404780b5003a264c05d843709621c6c17987a10e32247c38b40b58cbe023404481f3124623d2047c08903ea008c05b8303086e12c417987a10f261e3c48f878c811b197c15d8401011207d4121864313960b8c4d8408b887210a2044c353008a022449f8457011a1162044c353008a02240628475092612dc0c3808f098d022604580888033223400c403d82b607040b24019803200f405a82570e260c340db84d30b3102d637b803d803202dc46f876e8033237c00c80b5094e1b3c17983a910e60af42234019816a063435f82450ae600f400c87db0df9)))) (q (q (ReplayFast.packedGroup 6 0xb140da85850fea24f4157852f0b1a15f41fc851c836b007c22d849704820b741a687f501431cd43c581b5114e1e3435a80a10fb50b7600f87f50ef204bc3cb877b03361c9a162c01f08be12c41f282c50b0a24f4157852f0406064c0cb83c70a390b161f2801f08b21ecc1628353069a080c1708193060e065c42e83c70a950b1600f8779025e10cc3cb4199829a104c2c1801f0ebe0d343b5414d829a012c0cc8786829b012c0a680fb033203b20a6c04b029a06644b1414d80960e9c209842b003e0b7424b865303320534162842f0c7610dc176883d080a06d40cd83c70a990b161d388aa829b06641d388ab0fea05320ccc3dd0849053616e8497098606640da877c8197007c412404b80961d3402585d70096104c215801f0e8220943a3408b81120492025c4230096007c2cf801f082610ac2a8801f01960a6c1a988ff0b4a235c176808b0b4605342d840cb803e1672064c4130b39012e21d85730b0e104c215845f09620004231845b099e107432e829b106a212419b84410772105c097804b08160a24162837b0706032c06483e9071d1106209865d053620d4176866b0c72022c2de80fc8877104c215845f096211643d984230876197c45087a107e6159c0468564887b0bcc33143f388be0fca21dc3530873104c32f4433832e080c462442f811610b617684368847108c209842b08be12c422c87b30c9e19442ae88a10f420a6c32b865504aa1efa215c0450082154a211c01f0b3510660d984d2846304bc233823082cb023c0b24413876e1ef2205c5610b7a268c33544098036007c29044078046007c2d44405876a1e3a089c43902250fe60cd83c6839b006c29141bf840a04920adc2410f7500f623e803d1012056c0df81cd11b90b261f182c887ef0abc45a43f38962070215bc1fb020d005e00b804313a50aae15582b687a3066c2f4887e864b0abc48d42b7856e0c920dbc1b7003a20ba1e4c3bb011e0e8a1c0c2e706c30fcc46442f984a60c741e4808104a60c741ef81c505ce0be41b0838107650f261f0834110bd0f1e00d83c8839701f40e5439b83360bcc3db42bf91c224a449a823e839307242e741cb8652072c15f81a281430ca41f880a11192070c3f240fd8f3603f441740b7864202da1b5c1c901750b6616c840084db0e9c136431f801e217413c84b704d109b6154826c84a7094c04843138532111217dc1f3025a049216cc2d9000e1f2a16cc3e504060b640c942c9863e229403f836a8527007c2384275853620d2136c13d0846202a12ac2ed0115047e04d88ef013d045612188da81bf037c0d140b7823e217c0e582930f820452048c2c9016e024412a826c84a70c7418d831307560bec13a825307350d7e04083e706bd0b9618e82e4877b043c0d9848487770f7c1bf434787360adc4a14341889223241a383b2831b0d04209818c85ff0bfc04e4115822a0d821d9c40b117e10421bac32901450dbe0fa818485cb0f9c04082ea859f196c0fa863485930bec1ec82e485170b3c13f427587560f643d7837506de0a2a129c27504a60b2441d43b18272135a1c5c7870e0d0e1e08780ea864b09a4136832509c50e0e14c83bc81eb003407a437d848624021afc1d3063e1fbc05d889109550d761cf839d08090cfe21e843b0761025604a8062835f254c41b40ed8aee0ed42c740df83960282034c99d0b160e9c2c080690b0e0bcc0d7858311be25342c24069835e160c19f80ed0afa039404781d30ada0d742c783b50aee037c03481b10aae0d7c20d435d835e160c0e4c08f06b906be076857d076e0ecc0e4857681db267419f80ed033606140d781f30706248c2ab40ed867e26740cd848f090603b40968497024e0df41c1888e835f0cfc4ce819b030a07cc1c3848708b604ac0d7858500860df60b18556835f162c1d38581067e267404783f70b0e06bc1be4387933a0cfc41b819b01d603f41dd857687070cfc2c583a70b0226740cd8021003a007c2c1856d0aee074c2c384a310fd0df60fa8590839307242c7435f860e134a1aec31d08350cfe1cf839d0b1613842b8422188ae117c24484a51101084e1108212865f04ec0944277867e0cb2089c3a507fe0f1417688d4820f044c08341ed82a20f4a0e4c1c901bf232c047839d093a244c0c8409184ee0c4c135408f811e26ec048408f811e261a049c01f00822092047c08f012618ea047c8df0122218c1d3807d0102037c3e3820311ee071c0f6808f065d037e04883a7075611041d7888d06ba04740018007057a01f406f808101260df41af87070f0617fc2f387890a9210cc06a810f0a250df61ae807d11be000c00382bd111a0ce41be845f008201142f2437d93a2197a19cc339003e0074349436d81aa1442047c39d0f8e080c1e3808f085d0d761ae896e86bf020404883ab0f090d76048827904d20abc42e830711be211432f4343868600d206fc8cd01be0e2c1364339938616b2163c2c70e660d5c39242c786a60d54397428f803a0a3a050c39d06520c8c19c8367082221bc22880a084bf09e440f409388de0d7416388a7092e124423681b30046066c1af8093008a20ba049c0230122097c00380030ebe0af42f2804101aa20640498547060e21721afc35d058e229c24b8023010a223c46f825f11861772163c35d0122098c4c3835f060e0b1c29a827904d2) (q (ReplayFast.packedGroup 6 0xd4c022824302ae1a2417988a10ff612cc2b5849f04a1055e06682430002055c2d3869282af000434b87f702ba063c3fd81b1131204342b781d701760a6c22684af07ee0a120a0c12d009a1cc4022804d0db21ab43c280010336055c0a0870c82af06dc2f3414187a217aa09ac12d009a1d341a989d109321b34351871f026a0004421883712a61bca09ac5d9051e1d6a096c04504860f5c449812d028204d41a985cb13a2207c13785b113261a7a09ac045009a04d434d4141808a05041a98019103e09bc2d886b48283011402686ad026b01342f38783003a2572096c243112604844e8881f04f61a8c09689930bb504b642c830d03da0c944224121809a1d3208bc6ef00021b2a026c02b009903fe008848081ef1ce41da86e681eb045c07a40ef85361e7c0e040ed920e03741148410809b237c02640e983ea03a2026c04d01da090c110804a81db013440240e9803e219c3d540bb890e125c07482fb030d0246308819b0c5d02361da879280df03540fa8357086901360e4846f12c601341b5806e810303dc09080f880df024402680bb075e090c1f184e104aa11ba026c06f01020eec048806f08de01341da808d075e1d5a046c3e70ff901360378091008611bc00f83b504860f9c270804d0f1901be0e4806f08de010c00f845f09620ed407f87ef055e1e8c3c9406f848601bc1ef8091028202344be83a2811b02440378141008611bc00f845f0962090c1ef84e10746023c1d781c5069e09cc0f9890905121d4c14f858080df0504048846f011a01bc1d784da80df010c13981f300de04e4094406f876a1e3400f804301de065c1da827303e6242422b846501f604a4095812d026a0224076811900de15320a0c1c9049a11bc048801f00860ed413981f3121204a409c881505320a6c2c94091812211bc000836b0461024604880810776095c237809102ae0d7c07f83e7010205040d8819503e610a43c9414181020f9c0a084d281231684129822b063a02441ec846f0486224c021801f0c920134339425384a6095e4b1846e84a7090c11583d9112611bc12982558086007c1da878d009a1d5a115c1c904560936046846e845711bc07d88f5045608c61da86e0845710140cd8043003e03f20abc3b508dd041e11f8157020d08861ef83c8843b0d5c3d181f5095a125426f842083b3128412641d3811e173a0e5c7fb01d906d615787a283330a6c088416f847605ba035c08f00d5037e04782be816f087412b407b8396037a033c2cb0611016e047893480030394000404d80b60882015c243057a0b0440b8163079a019c09382d50056013403d4001876e00041f18653076a19dc05b837e80030004334417589961e6a0adc0ab051500061db815b00020ed4150808f000e1f6c3b7415b876e06d4000819902b6006c40881750a8906d60e98001033206d40ad8249048205fc4088535021e076401f82df0f3604bc265884f0fd107660ba8582833319241db81b50ca6090c0048199003218220ccc1990001074e1db800108261d7c025816305821f220dac5730c7505d60b182c110c605d20ccc163101e0b0440b831700ce00ac1404185807e0a420bac8c100cd053647185d105b5044e1db85c881d71924329831f0a6902de04785c280030004047800701671f6c3ff40018b4210e40598001016e0edc0208113021e007c22d848707c6091c1d180eb03362614110899c82270ed41f182470a8a153418e83a305ce0d841a040b7876e000405b863b00820f1c0cb88c6816f02cc2a180b30002104c2a2822b11560f8c17c831d07020f8c18e83050af60b9a059c0b300020edc1f183b5016e05340ba8351022505d600f804108b212541f182470d4a106445384490fb60c1c48c876c829b1dbc35c841902830c1c17540b7876a02dc164876e816f091c3ed83211176050446440b3876e000405b80b307c6091c3dd8113011902ce00080fb0406053417281d905a20d64059414d83a622aa05bc41300021c84463840103620f8c05b86a509a60c1c1738175119212d205bc0b70969044e0e2831d062a122c17340ff876a1ae2059c8ab0166106c18d834681930224138823e811b0ed439c404b876a1df2000c3b7000101261a9815e800319a402484130002012c2f288f30bc215cc2f6808d0143006c293408d92c2011449b879b0b960a640cd85d70fea17ba025c0010092104c4a085e50bba178402285cb0a4e006c4d6843704aa17ba000c0490826000404682430ae6197c3d68041003e11641a9845f09621ecc22d849701421e8449e871f05620ad449b89ad0fe20a7402540a184861d4c05088a1133a1fa2046c041003e117c258875f0ae61c843b589ad076a1e843b6876f08fe1d02025c437066a0bda009c43705da096414a893680030124000826d0849000620980490026104c0498041003e11643d98001093e1d1c04680ff0ef5004e00f875f0192004c154804a8193010400f845b0ebe11643d98001093e125c4a0813d10161d040f98721114206143b6819707ae044a025c42d09c9012606485e701920534025841308561d943c18587003e1ddc14f82310a9204bc22d8001090e118c48e8049021a228a064c14d009606642cd8557082610ac06485ed025e0a7c4a284a908c6120c02480e900da043424d89608333053402584130856007c22f84b10332) (ReplayFast.packedGroup 6 0x3d611f814501e903fe02685cf0d4d03ce07f813712520e740798823024e06440f0813f020904560448451021205dc1e540c581760312088c01b04e901a614c829b00d104361da88df0e9100ee3bc877b0b0a00ec2f2410b803e006c294410981120f3a083c01f00361492081c4c50715040600f834c804f007c01340f7876e1732077c3b700561d92076c3b509b1009e01381cc81d3006c11740d7876a145a05ec0fb076a02f436840d38056024a062c3b70ee1030e1d788968097012c46f846a80cf039403340c185060062049c5b7018a1b6406080c30d9e024c20986d481a3007c4e940cb919a03b2062c04d0d9e030e44682a4817b0edc05e40bb80820e5a036c1f506aa0ccc0c3806d018902e6038800b0065026600d8012804b0094181408d8262049a036c1b109990156036805480cf0234033803d0132010c057c02b0be1026600080990036093c3c94099850605fc00c854c811b0ed4033406f805623d2033c06700de00f4015851b0b8101be141817f00321504033c03d050605fc00c815d031e1fdc08581b113a205cc24c82f5024900f6026803d0db101662468103029e02ea01ec04d007a00ac03385e70086016407d83f9071611fc3c24059809a1d3401585e7008600f4000878900ce006c07d845f07f20e2c2588785022a1e0c14c8110807b0134383803d050605fc00c815d031e1fdc4a481cf047605440b98559037d00f6026803d0086223402c403d809a0e2c033828302fe0064026803d02ba063c3fb8949036205cc09281f3030e125c41885e680cf0a0c0bf8019009a152202cc02b0b7d00c6021803f0aa9006632f803104be0062018c04d0e62006418f83a7075609e4134886304d608b41578165102e092402682430ff6223403380590716179c018806e80cf1b0438587090aea066c0978427082d016600086d880631b640cd87dc803300ac02c800d003200c404680670186065c04c824311b60ea41a9873705e6177c3e9845d0afa0a542188149078902661d4810901ed0236018801900b2019c046837d0e6a21f439b408d89aa03da033c0190e3d00c6046801980b2003405c809900ce034c06180cb04860efc0cb8019009a02bc006881f13a212641b781830c6606c4068803111ce051c2d740d380b2003405c809900ce193412183bf13a212643ac836f032e030a033c09900ce024c2d040678132016405c80cb01ae006402680af062a0d4c022881f13a209ec23d849900ce18cc0fa80c5030e034c0d883750d25035e2eb80930c45019e1ee84d1089223e403383b2819702e402c864d001a090c02680af0011026602c804d024202e406580990bce003412180c3032e0efc06b806f809a1e24037836f0d5a125c45b84af0369035e026870f050e07d41b7849708f212bc15d87a30d561a4204cc04d0bce026400f804d008a25743c14099809a1c2402680988197013405c838a81870ea425d40b989aa016602c80b9011a172c02280cb0dcd02e605c811700b2023402682c7008a1cec40f89d104de09f42e585b113261cd40bc80ef0e6e0e9434e81d102ce041c21f812d0af90236026873080b3045c05c8045009a02bc44680c306a6006402c808d03ea207c4e8826f08f61264062818701a606c41ba8687009a02bc022835308f6031406981b106ea0064121839b0b62117c080869511b61a5a046c04513a2117c319801f0be5016605c8117111a030c04688f503ea00641a9804504b6207c4e8826f08f6126449280c500b2061a046c0b9111a023438a40c3808a013406182a30d8216d436e806f003e1a14074810d0db5030e02280d7026a0d5c0fa8141116e0fc419482af04de1dcc44e80ef095a11dc24a84df01861ea4105841e828307d4022804d028216fc13985aa8283013421486ac826b013433840d7809a0e2a02cc04501ae016440e87d103b2100c17882ef052e062a096c14305560f1208bc04d01720ae4446871f022e04b42d980930d7904b608b864d0bae274423d84990eb207d415d87a90d4622dc19482af0c960f5410e4117808a01343a885d50e3a1bbc00f83b50e9e01bc350810d916e0abc3d2406f808a06cc03740998ee60264194850e817302e40268243022e043409687db038e07cc12187db062a0c8c1a38449067e0dcc0c486c7019a0c5400c868706520dd41ae81b1030e125c25787a10c3504b6366810d826a0434000811706a602e418a804d048604b42dc87db0892071c0f988210d160ca43b9835d0dd104b609a8117021a00041a980b9062a013412180190fb60c8c1a381c7073207cc1cd812d06521dcc4d8412d84861f6c34b88db12d604b434a4135821a000408b80b90dc600042dd8353062a013412187db06460d1c04781c7067e07cc1b9818910421a3445b8375055e06c4264893c825b0abc1888772821b02e402682430219045e02681170db104363ed810d038d045e05c8315009a090c00087db064611240e3834703e60cfc1b9834f021a045c2df88210d220ca43b9835d0e1104363f0815d056d02e609a812d017203341a98243111a207c13780ef039502e638f86cd00021bc40e88167020e27442308499017206bc3aa40b984860f5c1d180b9031e238c086891d0b0104d602686d9009a000409a888d0e1904d6026888d10a904b609681350282055c4e885cb13261a720abc019019a))) (q (q (ReplayFast.packedGroup 6 0xe840e180bb128d008647180150742008447080c903c607c40f48947006d008647180210192002c039857f0065008600a8247111a1a4c00685c10742090c005823501ba03540108307066202ec22483f508190086123824305a6067c277400d802a091c4468243001a08d4062809501d2008434980b50662067c27d8037006a13a4043839501c213ba01bc247111a0904121839f015a01e402d4021801a02a4010400d801a02340a64021803a001c05c8035004215fc0a681c3117200da00ac01d00ba005402b892311c202040548095004225e401b405782c601c43ce806100c5015611c800d11c900de01a82410486129c13f402180e2223400380b9006a0084195809f006e02cc0ea402181b60cf40324015803a00541218113002a091412180f7002a024402e80070486015400f804305260edc1da845f08b2008424b8775097a11dc0364055802a090c06b405191ca04ac111823e806f001c05481e1013d005601b8015046a08cc08a8822806f005409e8822802b0154093801500ba0074005803700a20c9c18c80e300ae02a409d823e80af22340038241048615a404d81c30235014600383a100a20bfc04e8393071a0eca028c2450122091c1b18093074202a4055886f047e06a41d9840f0432083c13380b0806f005402e80070742002c01b8057047d00de02e8015006e014403a805501220074123888d000e09041d08243073e091400582150436052c1b283ff07a606341a482e907220de201bc88d0482090c0058077047e046c44d803302b600da03bc0070742002c02bc1c3015202ec0aa80e301350056048801d048e09041d0839f001608ec11e807300ee00540a18173006e24440d3808b1209005602e8015000e0e4c055831905fd0056005807300ae0904121828b002a00da03bc073047601540488241073e0914005807702e605ec02b805306ee110c1e08201055901de0058073006e017401980ab0262090412180be80ab0174120824300160154039816b02da00cc01b815b00ad015603b80910126091c4468245047e04ec1978363041a01f40488054817f0a2c02b407780ba001c05480768177090412181ef03e210542b440b5848e0e84121809501d2103c0aa832d04ee0d0a04ac1ef03e202e202ec01d00b90036005815302760034094407d8236009202ec2470482090c26e4055848e090c12284c6803b00741218104809304ac4728127043e2542012c4f909e6039c27a4021848e090c076401d848a223431380bb012a22342e0800b003a01f40108049111a090c3124021848e22341208243073e091400586ef0dea1bfc15980210082057c22f8287096207e40ff87f3062608fc14a870902fa050c1e1401d8b8201040f9824704860914349801d01aa02d437a86ff0566009405f84550962031c23487f300ba0a5402a40b5848a07cc349870106a6208204ac0bb01b208dc05a809500e2002c00a40b58176036403880070742002c0c88015047a08ec1208243017202d4067834b02e21e74165827e819f01c400580ce812b02e40ac8071012a097206cc007074203640c880e501d3078c0f080b881cb087c00587ed047e083c4c040d980e2083406280d9061e08fa062c1e903ce02e205dc3a1000e1462059c2270452018a053c209014d00fe01f83f281230014000809281170d1417e407d846a01f40dd80a9013e23b404d408183f6174203bc1c3023d016e1808331051a067c2814027835a223405c809300020a3427b80910c410076010801d0d1d005611d8173019d004e1218474802307ac207400d84222602002c105048600141d688010ffd001608288df000a030c16b8648800b0414002865f0022004a002c015020a001407d800d0ce500560828015004e016c2af8647087a130401d405b820a004633a86490ac60bcc008403b80561672013c015020a090c12d8249075e02cc075865f0cf203a42b14015820a004e0268668801b04e41d48019002a0ec4006844e802300fc132400d90ee08f40d58080800b00141f281f7040600340478193033a03c4045400d87ca0e8c00382d8800b00341d683db0746001400381a4801b104c00680f307520ed408b80fb01ea00440098243020613144db88f50f26042c05d4013876e1d9415380268023104c00680f301f601dc324400d802200ec009800d022e10ac0828669136e016c3bc85850982179202dc2430ffe1314034824a80270044009803b80b6225a009c00d0022004c072811900760ebc36f89a50e8e04042c0403b84860c7c26284da80270edc08b80fb01f100360088117001a004c124830106c60edc07789b7019a00ac00482170a09004e01581188023045c00880f5002610ac33489b7018a041c01d40c5804e06e4088402781f6009c06284468027046412180fb022e0edc00880f501f2004c20487590c8e1d4c117858080270ed41d78015098a042c009804a82330edc3a0846b04821f1207cc76504861d343e2838a81eb00ac08240f3875204e4006811901f2068407a81fd02c20fb203bc3a902720ec422788cf00ee21da02dc08f001a04dc494890901e6033c093819d00e60362008c011026e07dc44b808f00b6049c079816f024104961da83b70e85028600f80a08223153c08885908233067408c410381f6040a07ac3a901e904860ce823e822f0134082c3b70ca5) (ReplayFast.packedGroup 5 0x142c06f845f0962007432e86710332158200ac01d0029009e016802080272234006c0350ca611bc002861908de000433c801d08de004c01b8005007a05fc060803f0072019c124824300560ce4013800d097213f4497810f036611c402c400d91b619cc2d08043001900fe2378013000a00dc01e8169007d009e07e8043004d00fe2378013006e0004002803d0b42010c0dc8678807300dc03388b7055e05fc0608005007a0d9c05089168027004c01bc8df0cbd009e2cb83bd0a3d004e324846f004e019c0bf80c1000a14d4099801b00561684009804302e900d61db846e806711bc1da835305c6213401f806909ce1ff2017c45f13a2012a016c02708dd00a61f78090803b045c23740038006178200cc00306b500260018008802f000c0c8400b821a0492003c00b000711bc00b8003009a001c00c81128007023c00b846f000a013400185cf0179000e23783b708de000400181b30046005c0268085000e196c1678187092e116c2f180450b36230c327401983a6005e0018085000e020a001c00304c50056446838a8007001c00a800300bd0056001888d00521b0c00a80c3000e0084012801900062234380888d0006007400a83530042005c40782c1012e01aa014c02111be0084001888d0e02019c1a98007003200741b380178b82005c29640038042237c32f80070042006400a8535011e000c04c4027800a034a012c8df0041005600a8021003a237c03f80cd000a034c00082b9019a00940228646804b001c00c80cd0c8e274c00d853080430414237401d800e007444686930106023c1da80fe803b22341db8692802b033444686f0800f11bc0478007098a1ffa006c2990245002e3fd839f112e008411c8235001a005400e8247111a001c1228363050e0814491812b004a02a4275811f0016077c27c40258b821a4c06e8260801700540068245048e22341438363004208e411a801d040a13fc10382411016076c00580470052029401284ed08e618a431186330c4e0dc43164025832e08e41858235040a0914123888d050e0d8c1d0839f009e02dc019850903de07841fd850703020fac375402191c2091c4468015001a091414383630016011c01480210276239402a81290426024c108820d0a12014c27684f9004a0da4017802d0a0213ac19d81dd014d008611f808902560124028822509e204241e582cd101a22340038243048a170416180d5070a028c349400d801a238c47080c8801b00840058035004202a4006803703c207940ef800b0072091c120839f004e0c041a28078804f0074123824107420e7c1fe8026806f02a411a8007013e026c1c480e2806b)) (q (ReplayFast.packedGroup 4 0x74004802111be00ac002824308de00a400082b90016000c2048007060e00341f084c501be06f40088016801b11bc002800109b5002e00e802111be11bc0148001000a0ae400483b5005610ac006807b001603442ed400d8042237c015800508de0004203865f0042237c015842b104a002600e800500021d32003c8070fe201042e940058042090c002800f0011001600e846f004200ac00388df00520d8c3ff83e100f6032c33c835501f6001408e86090b4204cc1b64007803a19a2000c001001a11bc003801f00420ed4057846f0042007c011807b0056165a003c025002a008400389d50cbd001e010801d000e1ddc00e846f076a090c0c285890056131401880691029005600a801d0a91005623783b500420054121884d05c60a6429c853711b614ea00ac0250a650006000800d88de03ec006863a800311bc01080fb002a01bc23780150002008400d8041005d0056012846f0002008400d81a3004e005402083c7032e00640de80df0066197a00ac001004a008423781a3003600542438387032e006401581bd01be00cc2f2401588de0094010801b08b6011401d40018042237c00e846f01f60004006873080030074010846f0002121c32e802b0526167a000c01d08de005401080270002090c00d8387032e00ac2628019037a) (ReplayFast.packedGroup 0 0x130c76)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14986 : (runProg 6 (evenMask 217) (s14986,get4 s14986 0) p14986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h2 h9 h10 h13 h50 h51 h52 h57 h67 h69 h74 h77 h85 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u16 := (R (R (R (R Z6209 u10 10) u52 52) u74 74) u116 116)
  have u80 := (R (R (R (R Z6210 u10 10) u52 52) u74 74) u116 116)
  have u64 := (R (R (R (R Z6211 u10 10) u52 52) u74 74) u116 116)
  have u128 := (R (R (R (R Z6212 u10 10) u52 52) u74 74) u116 116)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s14986 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R u85 Z1507 85),Z2999,(R (R Z7178 u10 10) u74 74)⟩,⟨(R u65 Z452 65),(R Z1870 u116 116),Z3458,(R (R Z7290 u10 10) u74 74)⟩,⟨(R u51 Z956 51),(R Z2186 u74 74),Z4572,(R (R Z7606 u52 52) u116 116)⟩,⟨Z1255,(R u112 Z2430 112),(R (R Z6995 u52 52) u116 116),Z7815⟩⟩,⟨⟨(R u1 Z101 1),(R u96 Z1600 96),(R (R Z3131 u53 53) u57 57),(R (R Z7216 u10 10) u74 74)⟩,⟨(R Z563 u67 67),Z1943,Z3635,Z7355⟩,⟨(R Z1040 u116 116),Z2231,Z6738,(R (R Z7699 u52 52) u116 116)⟩,⟨Z1338,(R u113 Z2518 113),(R (R (R (R Z7047 u10 10) u52 52) u74 74) u116 116),Z1338⟩⟩,⟨⟨(R u13 (R u1 Z205 1) 13),(R u113 (R u65 Z1695 65) 113),(R Z3206 u128 128),(R (R Z7246 u10 10) u74 74)⟩,⟨(R u13 (R Z640 u9 9) 13),(R u119 Z2022 119),Z3712,Z7494⟩,⟨Z1134,(R u112 Z2274 112),(R (R Z6812 u52 52) u116 116),(R (R Z7735 u52 52) u116 116)⟩,⟨Z1395,(R Z2782 u117 117),(R (R Z7101 u52 52) u116 116),Z1395⟩⟩,⟨⟨Z346,(R u51 Z1775 51),Z3328,(R (R Z7267 u10 10) u74 74)⟩,⟨(R (R Z773 u77 77) u80 80),(R (R (R Z2109 u9 9) u33 33) u57 57),Z3874,(R (R Z7555 u52 52) u116 116)⟩,⟨(R u119 (R u85 Z1189 85) 119),(R Z2345 u77 77),(R (R Z6910 u10 10) u74 74),Z7774⟩,⟨(R u96 Z1444 96),(R u113 Z2934 113),Z7143,(R u96 Z1444 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R u32 Z1531 32),Z3032,(R (R (R (R Z7182 u10 10) u52 52) u74 74) u116 116)⟩,⟨Z529,(R (R Z1896 u33 33) u53 53),Z3496,Z7317⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z2203,Z4704,Z7613⟩,⟨Z1281,(R u112 Z2434 112),Z7020,(R (R Z7822 u52 52) u116 116)⟩⟩,⟨⟨Z141,(R u96 Z1604 96),(R Z3152 u117 117),(R (R Z7220 u10 10) u74 74)⟩,⟨Z599,Z1969,Z3661,Z7370⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z2235,Z6746,Z7707⟩,⟨Z1355,(R u113 Z2555 113),Z7058,Z1355⟩⟩,⟨⟨(R Z270 u2 2),Z1712,(R u119 Z3248 119),(R (R (R (R Z7251 u10 10) u52 52) u74 74) u116 116)⟩,⟨(R u13 Z679 13),(R u112 Z2058 112),Z3758,Z7520⟩,⟨Z1140,(R u112 Z2285 112),(R (R Z6863 u52 52) u116 116),Z7746⟩,⟨Z1401,(R u119 (R (R Z2834 u115 115) u117 117) 119),Z7120,Z1401⟩⟩,⟨⟨(R Z351 u67 67),(R (R Z1814 u67 67) u115 115),Z3384,(R (R (R (R Z7272 u10 10) u52 52) u74 74) u116 116)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z2134,Z4100,Z7583⟩,⟨(R u119 Z1193 119),(R u48 Z2364 48),(R (R Z6915 u10 10) u74 74),Z7781⟩,⟨(R u96 Z1451 96),Z2946,Z7153,(R u96 Z1451 96)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u96 Z1548 96),(R Z3051 u115 115),(R (R Z7202 u10 10) u74 74)⟩,⟨(R Z534 u9 9),(R (R Z1922 u69 69) u117 117),Z3555,Z7325⟩,⟨Z1018,Z2214,Z5203,(R (R Z7620 u52 52) u116 116)⟩,⟨(R Z1304 u81 81),(R u112 Z2472 112),(R (R Z7026 u52 52) u116 116),(R (R Z7841 u52 52) u116 116)⟩⟩,⟨⟨Z187,(R u96 Z1608 96),Z3158,(R (R Z7225 u10 10) u74 74)⟩,⟨(R u13 Z621 13),Z1981,Z3670,Z7380⟩,⟨(R u85 Z1124 85),Z2239,(R (R Z6754 u10 10) u74 74),(R (R Z7712 u52 52) u116 116)⟩,⟨Z1360,(R Z2574 u116 116),Z7082,Z1360⟩⟩,⟨⟨Z289,(R (R (R Z1737 u2 2) u33 33) u50 50),(R u119 Z3255 119),(R (R Z7258 u10 10) u74 74)⟩,⟨(R (R Z721 u77 77) u80 80),(R u112 Z2070 112),Z3823,Z7537⟩,⟨(R u85 Z1175 85),Z2312,(R (R Z6884 u10 10) u74 74),Z7753⟩,⟨Z1406,(R u119 Z2870 119),Z7126,Z1406⟩⟩,⟨⟨Z380,Z1822,Z3428,(R (R Z7277 u10 10) u74 74)⟩,⟨Z927,Z2141,Z4236,(R (R Z7591 u52 52) u116 116)⟩,⟨(R u96 Z1236 96),(R u112 Z2385 112),(R (R Z6953 u52 52) u116 116),(R (R Z7786 u52 52) u116 116)⟩,⟨(R u96 Z1458 96),Z2985,(R (R Z7161 u52 52) u116 116),(R u96 Z1458 96)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u96 Z1559 96),(R (R Z3103 u116 116) u128 128),(R (R (R (R Z7209 u10 10) u52 52) u74 74) u116 116)⟩,⟨Z557,Z1930,Z3561,Z7330⟩,⟨Z1029,Z2225,Z5603,Z7630⟩,⟨Z1312,(R u112 Z2478 112),(R (R Z7040 u10 10) u74 74),Z1312⟩⟩,⟨⟨(R Z191 u67 67),(R u96 Z1648 96),Z3189,(R (R Z7241 u10 10) u74 74)⟩,⟨(R u13 Z633 13),(R u119 Z2015 119),Z3703,(R (R Z7386 u52 52) u116 116)⟩,⟨(R u85 Z1128 85),(R u48 Z2255 48),(R (R Z6761 u10 10) u74 74),(R (R Z7721 u52 52) u116 116)⟩,⟨Z1380,Z2734,Z7096,Z1380⟩⟩,⟨⟨Z318,Z1763,Z3323,(R (R Z7263 u10 10) u74 74)⟩,⟨Z767,Z2083,Z3866,(R (R Z7546 u52 52) u116 116)⟩,⟨(R u119 Z1184 119),Z2327,(R (R Z6901 u10 10) u74 74),(R (R Z7758 u52 52) u116 116)⟩,⟨Z1411,(R u113 Z2927 113),Z7134,Z1411⟩⟩,⟨⟨(R Z404 u80 80),Z1848,Z3447,(R (R (R (R Z7282 u10 10) u52 52) u74 74) u116 116)⟩,⟨(R Z934 u81 81),Z2164,Z4452,Z7602⟩,⟨(R u96 Z1244 96),(R u112 Z2390 112),Z6984,(R (R Z7803 u52 52) u116 116)⟩,⟨Z1499,Z2993,Z7171,Z1499⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1510 85),(R u51 Z3019 51),(R (R Z7179 u10 10) u74 74)⟩,⟨(R (R Z455 u74 74) u77 77),Z1871,Z3488,(R (R Z7291 u10 10) u74 74)⟩,⟨(R Z957 u17 17),(R Z2187 u74 74),Z4652,Z7610⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u112 Z2431 112),(R (R Z7003 u52 52) u116 116),(R (R Z7818 u52 52) u116 116)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1601 96),Z3138,(R (R Z7217 u10 10) u74 74)⟩,⟨(R Z564 u67 67),Z1954,Z3639,(R (R Z7356 u52 52) u116 116)⟩,⟨(R Z1041 u116 116),Z2232,Z6739,Z7703⟩,⟨Z1340,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R Z7048 u10 10) u74 74),Z1340⟩⟩,⟨⟨(R u1 Z207 1),(R u113 (R u65 Z1701 65) 113),(R Z3207 u128 128),(R (R Z7247 u10 10) u74 74)⟩,⟨(R u13 (R Z643 u9 9) 13),Z2025,Z3715,(R (R Z7495 u52 52) u116 116)⟩,⟨Z1137,(R u112 Z2275 112),(R (R Z6833 u52 52) u116 116),Z7739⟩,⟨Z1396,(R Z2783 u117 117),Z7102,Z1396⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u51 Z1785 51),Z3372,(R (R Z7269 u10 10) u74 74)⟩,⟨(R (R Z774 u77 77) u80 80),Z2125,Z3875,Z7578⟩,⟨(R u119 (R u85 Z1190 85) 119),(R Z2346 u77 77),(R (R (R (R Z6911 u10 10) u52 52) u74 74) u116 116),Z7775⟩,⟨(R u96 Z1445 96),(R u113 Z2936 113),Z7145,(R u96 Z1445 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u32 Z1535 32),(R Z3046 u115 115),(R (R Z7185 u10 10) u74 74)⟩,⟨Z530,(R (R Z1897 u33 33) u53 53),Z3500,Z7321⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z2204,Z5060,Z7615⟩,⟨Z1296,(R u112 Z2436 112),(R (R Z7022 u52 52) u116 116),(R (R Z7834 u52 52) u116 116)⟩⟩,⟨⟨Z180,(R u96 Z1605 96),(R Z3153 u117 117),(R (R (R (R Z7221 u10 10) u52 52) u74 74) u116 116)⟩,⟨Z600,Z1970,Z3665,(R (R Z7371 u52 52) u116 116)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z2236,(R (R Z6750 u10 10) u74 74),Z7709⟩,⟨(R Z1356 u74 74),(R u113 Z2556 113),Z7061,(R Z1356 u74 74)⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1733 u33 33) u50 50),(R u119 Z3251 119),(R (R Z7254 u10 10) u74 74)⟩,⟨(R u13 Z680 13),(R u112 Z2061 112),Z3759,Z7524⟩,⟨Z1141,(R u112 Z2286 112),(R (R Z6869 u52 52) u116 116),Z7747⟩,⟨Z1402,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R (R Z7122 u52 52) u116 116),Z1402⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z1815 u67 67) u115 115),Z3385,(R (R Z7273 u10 10) u74 74)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z2135,Z4104,Z7585⟩,⟨(R u96 Z1229 96),(R u112 Z2375 112),Z6918,(R (R Z7782 u52 52) u116 116)⟩,⟨(R u96 Z1452 96),Z2959,Z7156,(R u96 Z1452 96)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u96 Z1549 96),Z3081,(R (R Z7206 u10 10) u74 74)⟩,⟨(R Z538 u9 9),(R (R Z1923 u69 69) u117 117),Z3557,(R (R Z7326 u52 52) u116 116)⟩,⟨Z1021,Z2217,Z5206,(R (R Z7621 u52 52) u116 116)⟩,⟨(R Z1305 u81 81),(R u112 Z2473 112),Z7029,(R (R Z7842 u52 52) u116 116)⟩⟩,⟨⟨(R Z188 u67 67),(R u96 Z1643 96),Z3163,(R (R Z7226 u10 10) u74 74)⟩,⟨(R u13 Z622 13),Z1990,Z3697,Z7382⟩,⟨(R u85 Z1125 85),Z2241,(R (R Z6756 u10 10) u74 74),Z7717⟩,⟨Z1374,(R u51 (R u49 Z2589 49) 51),Z7085,Z1374⟩⟩,⟨⟨(R Z294 u69 69),Z1759,Z3317,(R (R (R (R Z7259 u10 10) u52 52) u74 74) u116 116)⟩,⟨Z724,(R u112 Z2071 112),Z3830,Z7539⟩,⟨(R u85 Z1177 85),(R u13 Z2313 13),Z6893,(R (R Z7754 u52 52) u116 116)⟩,⟨Z1407,(R (R Z2892 u116 116) u128 128),Z7129,Z1407⟩⟩,⟨⟨Z391,(R Z1843 u52 52),Z3433,(R (R (R (R Z7278 u10 10) u52 52) u74 74) u116 116)⟩,⟨(R Z930 u81 81),Z2144,Z4296,Z7595⟩,⟨(R u96 Z1238 96),(R u112 Z2386 112),Z6962,Z7788⟩,⟨Z1466,Z2986,(R (R Z7162 u52 52) u116 116),Z1466⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u96 Z1560 96),(R (R Z3104 u116 116) u128 128),(R (R Z7210 u10 10) u74 74)⟩,⟨(R Z559 u67 67),Z1931,Z3613,Z7346⟩,⟨(R Z1037 u116 116),Z2226,Z5688,Z7632⟩,⟨Z1316,(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z7044 u10 10) u74 74),Z1316⟩⟩,⟨⟨(R u1 Z195 1),(R u96 Z1649 96),Z3190,(R (R (R (R Z7242 u10 10) u52 52) u74 74) u116 116)⟩,⟨(R u13 Z634 13),Z2016,Z3704,(R (R Z7387 u52 52) u116 116)⟩,⟨(R u85 Z1129 85),(R u48 Z2260 48),(R (R Z6762 u10 10) u74 74),(R (R Z7722 u52 52) u116 116)⟩,⟨Z1389,Z2754,Z7097,Z1389⟩⟩,⟨⟨Z321,Z1765,Z3325,(R (R Z7264 u10 10) u74 74)⟩,⟨Z768,(R (R Z2105 u9 9) u33 33),Z3868,Z7550⟩,⟨(R u85 Z1186 85),Z2338,(R (R Z6906 u10 10) u74 74),Z7766⟩,⟨Z1413,(R u113 Z2928 113),Z7135,Z1413⟩⟩,⟨⟨(R Z405 u80 80),Z1851,Z3449,(R (R Z7284 u10 10) u74 74)⟩,⟨Z936,Z2170,Z4492,Z7603⟩,⟨(R u96 Z1245 96),(R u48 Z2403 48),Z6985,(R (R Z7805 u52 52) u116 116)⟩,⟨(R u85 Z1501 85),Z2994,(R (R Z7174 u10 10) u74 74),(R u85 Z1501 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z1515 u77 77),Z3029,(R (R Z7180 u10 10) u74 74)⟩,⟨Z512,(R Z1893 u33 33),Z3493,Z7313⟩,⟨Z967,(R Z2188 u74 74),Z4656,Z7611⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u112 Z2432 112),(R (R Z7010 u52 52) u116 116),(R (R Z7820 u52 52) u116 116)⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1602 96),Z3144,(R (R Z7218 u10 10) u74 74)⟩,⟨Z565,Z1957,Z3641,(R (R Z7364 u52 52) u116 116)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z2233,Z6740,Z7705⟩,⟨Z1342,(R u113 Z2553 113),(R (R Z7050 u10 10) u74 74),Z1342⟩⟩,⟨⟨(R u13 (R u1 Z212 1) 13),(R u113 (R u65 Z1704 65) 113),(R Z3208 u128 128),(R (R Z7248 u10 10) u74 74)⟩,⟨(R u13 (R Z644 u9 9) 13),(R u48 Z2035 48),Z3716,Z7499⟩,⟨Z1138,(R u112 Z2279 112),(R (R Z6850 u52 52) u116 116),Z7741⟩,⟨Z1397,(R Z2785 u117 117),Z7104,Z1397⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1796,Z3375,(R (R Z7270 u10 10) u74 74)⟩,⟨Z883,Z2130,Z3878,Z7580⟩,⟨Z1191,(R Z2347 u77 77),(R (R Z6912 u10 10) u74 74),(R (R Z7776 u52 52) u116 116)⟩,⟨(R u96 Z1446 96),(R u113 Z2937 113),(R (R Z7146 u52 52) u116 116),(R u96 Z1446 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u96 Z1546 96),(R Z3047 u115 115),(R (R Z7186 u10 10) u74 74)⟩,⟨Z531,Z1899,Z3505,Z7322⟩,⟨Z989,Z2205,Z5116,Z7616⟩,⟨Z1299,(R u112 Z2437 112),(R (R Z7024 u52 52) u116 116),(R (R Z7835 u52 52) u116 116)⟩⟩,⟨⟨Z184,(R u96 Z1606 96),(R Z3156 u117 117),(R (R Z7222 u10 10) u74 74)⟩,⟨Z611,Z1971,Z3666,(R (R Z7377 u52 52) u116 116)⟩,⟨Z1095,Z2237,(R (R Z6751 u10 10) u74 74),Z7710⟩,⟨(R Z1357 u74 74),(R u113 Z2557 113),(R (R Z7062 u52 52) u116 116),(R Z1357 u74 74)⟩⟩,⟨⟨Z285,(R (R (R Z1735 u2 2) u33 33) u50 50),(R u119 Z3252 119),(R (R Z7255 u10 10) u74 74)⟩,⟨(R (R Z697 u10 10) u16 16),(R u112 Z2064 112),Z3763,(R (R Z7525 u52 52) u116 116)⟩,⟨Z1147,(R u112 Z2287 112),(R (R Z6872 u52 52) u116 116),(R (R Z7748 u52 52) u116 116)⟩,⟨Z1403,(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7123,Z1403⟩⟩,⟨⟨Z353,(R (R Z1817 u67 67) u115 115),Z3424,(R (R Z7275 u10 10) u74 74)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z2136,Z4172,Z7586⟩,⟨(R u96 Z1232 96),(R u112 Z2376 112),(R (R Z6926 u52 52) u116 116),(R (R Z7784 u52 52) u116 116)⟩,⟨(R u96 Z1456 96),(R (R Z2971 u50 50) u57 57),(R (R Z7158 u52 52) u116 116),(R u96 Z1456 96)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u96 Z1556 96),Z3088,(R (R Z7207 u10 10) u74 74)⟩,⟨Z544,Z1924,Z3559,Z7327⟩,⟨Z1023,Z2223,Z5236,(R (R Z7622 u52 52) u116 116)⟩,⟨(R Z1306 u81 81),(R u112 Z2474 112),Z7034,Z7847⟩⟩,⟨⟨(R Z189 u67 67),(R u96 Z1644 96),(R Z3181 u64 64),(R (R Z7239 u10 10) u74 74)⟩,⟨(R u13 Z628 13),Z1992,Z3699,(R (R Z7383 u52 52) u116 116)⟩,⟨(R u85 Z1126 85),(R u48 Z2243 48),(R (R (R (R Z6758 u10 10) u52 52) u74 74) u116 116),(R (R Z7718 u52 52) u116 116)⟩,⟨Z1375,(R u51 (R u49 Z2590 49) 51),Z7088,Z1375⟩⟩,⟨⟨(R Z295 u69 69),Z1761,Z3319,(R (R Z7260 u10 10) u74 74)⟩,⟨(R u13 Z735 13),(R u112 Z2073 112),Z3848,(R (R Z7540 u52 52) u116 116)⟩,⟨(R u119 (R u85 Z1178 85) 119),(R u13 Z2314 13),Z6894,(R (R Z7756 u52 52) u116 116)⟩,⟨Z1408,(R u113 Z2921 113),Z7130,Z1408⟩⟩,⟨⟨Z392,Z1845,Z3445,(R (R (R (R Z7280 u10 10) u52 52) u74 74) u116 116)⟩,⟨(R Z932 u81 81),(R Z2159 u10 10),Z4352,Z7598⟩,⟨(R u96 Z1241 96),(R u112 Z2388 112),Z6964,Z7796⟩,⟨(R u13 Z1485 13),Z2987,Z7164,(R u13 Z1485 13)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1561 96),Z3105,(R (R Z7212 u10 10) u74 74)⟩,⟨(R Z560 u67 67),Z1932,Z3620,(R (R Z7347 u52 52) u116 116)⟩,⟨(R Z1038 u116 116),Z2229,(R (R Z6725 u52 52) u116 116),Z7690⟩,⟨Z1335,(R u113 Z2508 113),(R (R Z7045 u10 10) u74 74),Z1335⟩⟩,⟨⟨(R u13 (R u1 Z199 1) 13),(R u96 Z1652 96),Z3192,(R (R Z7243 u10 10) u74 74)⟩,⟨(R u13 Z638 13),(R u119 Z2019 119),Z3706,Z7491⟩,⟨(R u85 Z1131 85),(R u112 Z2269 112),Z6799,Z7724⟩,⟨Z1390,(R (R Z2759 u50 50) u53 53),Z7098,Z1390⟩⟩,⟨⟨Z322,(R u51 Z1771 51),Z3326,(R (R Z7265 u10 10) u74 74)⟩,⟨(R (R Z771 u77 77) u80 80),(R (R (R Z2107 u9 9) u33 33) u57 57),Z3869,Z7551⟩,⟨(R u119 (R u85 Z1187 85) 119),(R Z2343 u77 77),(R (R Z6908 u10 10) u74 74),Z7769⟩,⟨(R u32 Z1425 32),(R u113 Z2930 113),(R (R Z7139 u52 52) u116 116),(R u32 Z1425 32)⟩⟩,⟨⟨(R u65 Z446 65),Z1853,Z3452,(R (R Z7285 u10 10) u74 74)⟩,⟨(R u51 Z945 51),(R Z2184 u74 74),Z4496,Z7604⟩,⟨(R u96 Z1247 96),(R u112 Z2428 112),(R (R Z6986 u52 52) u116 116),(R (R Z7806 u52 52) u116 116)⟩,⟨(R u85 Z1503 85),Z2996,(R (R Z7175 u10 10) u74 74),(R u85 Z1503 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u32 Z1520 32),Z3031,(R (R Z7181 u10 10) u74 74)⟩,⟨Z518,(R (R Z1894 u33 33) u53 53),Z3495,(R (R Z7314 u52 52) u116 116)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z2189,Z4700,(R (R Z7612 u52 52) u116 116)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u112 Z2433 112),(R (R Z7016 u52 52) u116 116),(R (R Z7821 u52 52) u116 116)⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1603 96),Z3147,(R (R Z7219 u10 10) u74 74)⟩,⟨(R (R Z591 u10 10) u16 16),Z1960,Z3656,Z7368⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z2234,(R (R Z6742 u52 52) u116 116),(R (R Z7706 u52 52) u116 116)⟩,⟨(R Z1354 u74 74),(R u113 Z2554 113),(R (R Z7052 u10 10) u74 74),(R Z1354 u74 74)⟩⟩,⟨⟨Z247,(R u113 (R u65 Z1705 65) 113),Z3211,(R (R Z7249 u10 10) u74 74)⟩,⟨Z671,(R u48 Z2048 48),Z3756,(R (R Z7516 u52 52) u116 116)⟩,⟨Z1139,(R u112 Z2280 112),(R (R Z6857 u52 52) u116 116),(R (R Z7742 u52 52) u116 116)⟩,⟨Z1400,(R u119 Z2833 119),Z7105,Z1400⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z1812 u115 115),Z3378,(R (R Z7271 u10 10) u74 74)⟩,⟨Z894,Z2133,Z3881,(R (R Z7582 u52 52) u116 116)⟩,⟨(R u119 Z1192 119),(R u48 Z2361 48),(R (R Z6914 u10 10) u74 74),Z7780⟩,⟨(R u96 Z1450 96),(R u113 Z2939 113),(R (R Z7152 u52 52) u116 116),(R u96 Z1450 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u96 Z1547 96),(R Z3049 u115 115),(R (R Z7187 u10 10) u74 74)⟩,⟨Z532,(R (R Z1920 u69 69) u117 117),Z3553,Z7323⟩,⟨Z992,Z2209,Z5122,Z7617⟩,⟨(R Z1302 u81 81),(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R Z7025 u52 52) u116 116),(R (R Z7840 u52 52) u116 116)⟩⟩,⟨⟨Z186,(R u96 Z1607 96),(R Z3157 u117 117),(R (R Z7224 u10 10) u74 74)⟩,⟨(R (R Z617 u74 74) u80 80),Z1977,Z3668,Z7378⟩,⟨Z1114,Z2238,(R (R Z6753 u10 10) u74 74),Z7711⟩,⟨(R Z1358 u74 74),(R u113 Z2558 113),Z7067,(R Z1358 u74 74)⟩⟩,⟨⟨Z287,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u119 Z3254 119),(R (R Z7257 u10 10) u74 74)⟩,⟨(R (R (R Z720 u74 74) u77 77) u80 80),(R u112 Z2067 112),Z3816,(R (R Z7533 u52 52) u116 116)⟩,⟨Z1148,Z2295,(R (R Z6873 u52 52) u116 116),Z7752⟩,⟨Z1404,(R u119 (R (R Z2839 u115 115) u117 117) 119),Z7125,Z1404⟩⟩,⟨⟨Z354,Z1818,Z3427,(R (R Z7276 u10 10) u74 74)⟩,⟨Z922,Z2138,Z4232,Z7590⟩,⟨(R u96 Z1235 96),(R u112 Z2377 112),Z6929,(R (R Z7785 u52 52) u116 116)⟩,⟨(R u96 Z1457 96),Z2983,(R (R Z7160 u52 52) u116 116),(R u96 Z1457 96)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u96 Z1558 96),Z3094,(R (R Z7208 u10 10) u74 74)⟩,⟨Z551,Z1925,Z3560,Z7329⟩,⟨Z1027,Z2224,Z5242,Z7625⟩,⟨Z1307,(R u112 Z2477 112),(R (R Z7037 u10 10) u74 74),Z1307⟩⟩,⟨⟨(R Z190 u67 67),(R u96 Z1645 96),(R Z3184 u64 64),(R (R Z7240 u10 10) u74 74)⟩,⟨(R u13 Z632 13),(R u119 Z2009 119),Z3701,(R (R Z7385 u52 52) u116 116)⟩,⟨(R u85 Z1127 85),(R u48 Z2253 48),(R (R Z6759 u10 10) u74 74),(R (R Z7720 u52 52) u116 116)⟩,⟨Z1376,(R u51 (R u49 Z2591 49) 51),(R (R Z7089 u52 52) u116 116),Z1376⟩⟩,⟨⟨(R Z296 u69 69),Z1762,Z3321,(R (R Z7262 u10 10) u74 74)⟩,⟨(R u13 Z739 13),(R u112 Z2074 112),Z3854,Z7545⟩,⟨(R u119 Z1181 119),(R u13 Z2315 13),(R (R Z6895 u52 52) u116 116),(R (R Z7757 u52 52) u116 116)⟩,⟨Z1409,(R u113 Z2924 113),(R (R Z7131 u52 52) u116 116),Z1409⟩⟩,⟨⟨(R Z403 u80 80),Z1846,Z3446,(R (R (R (R Z7281 u10 10) u52 52) u74 74) u116 116)⟩,⟨(R Z933 u81 81),(R Z2162 u10 10),Z4444,(R (R Z7599 u52 52) u116 116)⟩,⟨(R u96 Z1242 96),(R u112 Z2389 112),(R (R Z6965 u52 52) u116 116),(R (R Z7797 u52 52) u116 116)⟩,⟨(R u85 Z1497 85),Z2988,Z7170,(R u85 Z1497 85)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u96 Z1599 96),(R (R Z3130 u53 53) u57 57),(R (R Z7213 u10 10) u74 74)⟩,⟨(R Z562 u67 67),Z1934,Z3632,Z7348⟩,⟨(R Z1039 u116 116),Z2230,(R (R Z6731 u10 10) u74 74),(R (R Z7691 u52 52) u116 116)⟩,⟨Z1337,(R u113 Z2509 113),(R (R Z7046 u10 10) u74 74),Z1337⟩⟩,⟨⟨(R u1 Z201 1),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3202,(R (R Z7245 u10 10) u74 74)⟩,⟨(R u13 (R Z639 u9 9) 13),(R u119 Z2020 119),Z3708,Z7492⟩,⟨Z1133,(R u112 Z2273 112),Z6809,Z7726⟩,⟨Z1394,Z2772,Z7100,Z1394⟩⟩,⟨⟨Z326,(R u51 Z1773 51),Z3327,(R (R (R (R Z7266 u10 10) u52 52) u74 74) u116 116)⟩,⟨(R (R Z772 u77 77) u80 80),(R (R (R Z2108 u9 9) u33 33) u57 57),Z3870,(R (R Z7552 u52 52) u116 116)⟩,⟨(R u85 Z1188 85),(R Z2344 u77 77),(R (R Z6909 u10 10) u74 74),(R (R Z7770 u52 52) u116 116)⟩,⟨(R u96 Z1440 96),(R u113 Z2933 113),Z7142,(R u96 Z1440 96)⟩⟩,⟨⟨(R u65 Z447 65),(R Z1865 u116 116),Z3456,(R (R Z7286 u10 10) u74 74)⟩,⟨(R u51 Z946 51),(R Z2185 u74 74),Z4536,Z7605⟩,⟨Z1254,(R u112 Z2429 112),Z6990,Z7811⟩,⟨Z1505,Z2997,(R (R Z7177 u10 10) u74 74),Z1505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14986 ok14986)
