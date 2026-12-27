import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s15205 : Store4 := (node (node (node (node (node (node (lf 141841429446666) (lf 9224416962136467374116) (lf 141841429446666) (lf 141841429446666)) (lf 130305886871693) (lf 3293461) (lf 1157540563961659428)) (node (node (lf 1243039680132513813) (lf 1126015369120530514) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 8120901705) (lf 3457387) (lf 74771354402824)) (node (lf 57727112241189) (lf 1892551) (lf 9371765728147973521432) (lf 9224470992137856385036)) (node (lf 8389107741) (lf 9150697582724241866934) (lf 9371864833728054919240) (lf 137452510461972))) (node (node (node (lf 1188989886728896521) (lf 1044943972181000230) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 14027448525) (lf 3162407) (lf 141303753916484)) (node (node (lf 84628054252200188107194376) (lf 9224480049914646020200) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 6241820701) (lf 3424633) (lf 1062960571861532680)) (node (lf 1941669) (lf 199019792793707) (lf 9371765736944066543656) (lf 4563714062)) (node (lf 581699) (lf 68727732002875) (lf 9372081008709192351820) (lf 82467935797270))) (node (node (node (lf 110512261243017) (lf 1099005860212703270) (lf 110512261243017) (lf 110512261243017)) (lf 1744981) (lf 3547567) (lf 1157562557281550418)) (node (lf 1302559) (lf 14967038111) (lf 954849988058570782) (lf 1062926485121302540)) (node (lf 12416622757) (lf 111225898279994892218925104) (lf 9298239969427482083368) (lf 129755928952846)) (node (lf 118210990497927) (lf 1153061709118619870) (lf 9372081032898448162936) (lf 1044925280483065892))) (node (node (node (lf 43432789811215) (lf 1099005860212703300) (lf 43432789811215) (lf 43432789811215)) (lf 47834326425623) (lf 3195219) (lf 74769340940296)) (node (lf 1315079681179164706) (lf 194620672196642) (lf 1135023662652096547) (lf 1125976880844161036)) (node (lf 8120639513) (lf 1675407238955171892) (lf 9371909859828724056118) (lf 1098968476816801812)) (node (lf 128107668906121) (lf 3326211) (lf 141298250317838) (lf 9002902910864219226148)))) (node (node (node (node (lf 11074084997) (lf 9224471005331995918372) (lf 11074084997) (lf 11074084997)) (lf 52232104501263) (lf 3424537) (lf 141300532297766)) (node (node (lf 1252047979033116695) (lf 1126029662771691628) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 16711885015) (lf 3441009) (lf 1125974681820905480)) (node (lf 89464347826477860678582280) (lf 66528037642281) (lf 9371765730346996776988) (lf 137447140917262)) (node (lf 4228341791) (lf 113643749955257345633878072) (lf 8855401035659521736776) (lf 1062977062656868372))) (node (node (node (lf 110510650499207) (lf 1126008766681628710) (lf 110510650499207) (lf 110510650499207)) (lf 14027432081) (lf 3326247) (lf 1157552660871446598)) (node (lf 7969822190145161576584) (lf 14832853197) (lf 3539321) (lf 9224317867551502254088)) (node (lf 129754989887628) (lf 1639378441399517260) (lf 1116985074618155048) (lf 127550328455182)) (node (lf 1728707) (lf 69827243499579) (lf 8855401042256591503444) (lf 1062931982679588886))) (node (node (node (lf 1006739467) (lf 1126034055449444390) (lf 1006739467) (lf 1006739467)) (lf 64327672045637) (lf 3293509) (lf 1157562558757945448)) (node (lf 122056529404054) (lf 761937) (lf 954862082686615587) (lf 738667309266403340)) (node (lf 1499191) (lf 16443662547) (lf 9372080988917983051816) (lf 1062977062656868366)) (node (lf 8486466157489704943750) (lf 1056881) (lf 141296371138568) (lf 1125990074983694372))) (node (node (node (lf 26939175854093) (lf 1108015258624950340) (lf 26939175854093) (lf 26939175854093)) (lf 135804250415315) (lf 3473755) (lf 945830694041534472)) (node (lf 160532187619362) (lf 1892547) (lf 1080983764853276707) (lf 1125976880844406796)) (node (lf 16711622839) (lf 9298276040563618513076) (lf 9372080996614564446262) (lf 108856349081620)) (node (lf 1044953874766045320) (lf 3482023) (lf 17247535124) (lf 1062960573740580900)))) (node (node (node (node (lf 13355786375) (lf 115454224400422) (lf 13355786375) (lf 13355786375)) (lf 999913480378728646) (lf 3391773) (lf 141303753916454)) (node (node (lf 118209782161559) (lf 9003056058540317540434) (lf 118209782161559) (lf 118209782161559)) (lf 1794139) (lf 3539313) (lf 1062924286098440200)) (node (lf 128104447385737) (lf 136904835899593) (lf 9371765731446508404766) (lf 891802890870751246)) (node (lf 466993) (lf 9445854497302812360888) (lf 9298239987019668127816) (lf 1099008059235991572))) (node (node (node (lf 92918464454789) (lf 134153975529510) (lf 92918464454789) (lf 92918464454789)) (lf 12470404365078758056002) (lf 3522857) (lf 1157562556476244038)) (node (lf 1786012) (lf 16980353229) (lf 3416479) (lf 9076861008551869251592)) (node (lf 1491124) (lf 2089191) (lf 9371846801737359360040) (lf 127550328700942)) (node (lf 1459212463588810818) (lf 139654823035098) (lf 9371927891819419615318) (lf 1062960572801056790))) (node (node (node (lf 1207006482650996746) (lf 1062958370958917700) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 1098999269854716114) (lf 3260743) (lf 630578717172793352)) (node (lf 270353) (lf 1827025) (lf 1144014369366499382) (lf 8560027917512914272268)) (node (lf 16577388695) (lf 2056435) (lf 9372026952319524274228) (lf 1062931982679457812)) (node (lf 57729259987013) (lf 2105585) (lf 1157554855733985288) (lf 1044925280483311652))) (node (node (node (lf 87970662154376) (lf 1126010970805583942) (lf 87970662154376) (lf 87970662154376)) (lf 135804116066455) (lf 3514795) (lf 1125974681820708872)) (node (lf 12148056197) (lf 15638241445) (lf 1135043453861691427) (lf 1044946173620453388)) (node (lf 12416524441) (lf 69827109511255) (lf 1144026463994478650) (lf 134148203528212)) (node (lf 119860593516738) (lf 3178761) (lf 141303619682324) (lf 8560235096289913225252)))) (node (node (node (node (lf 22541666230281) (lf 135247849619494) (lf 22541666230281) (lf 22541666230281)) (lf 7583965261) (lf 3195173) (lf 141301337702468)) (node (node (lf 963870386017198214) (lf 9224471030620763357266) (lf 963870386017198214) (lf 963870386017198214)) (lf 14698569931) (lf 3211639) (lf 7748524298456525225992)) (node (lf 127555698237576) (lf 9150634525732254580904) (lf 9372080983420424912926) (lf 1062939679260966926)) (node (lf 2105529) (lf 69827377979499) (lf 9372081006510169096264) (lf 738672804811276310))) (node (node (node (lf 110512261111941) (lf 1062964968028782630) (lf 110512261111941) (lf 110512261111941)) (lf 120410953392339) (lf 3350935) (lf 1157552661676752978)) (node (lf 10478164998020239958036) (lf 17114587355) (lf 981863889644052496) (lf 76968364245004)) (node (lf 1482805) (lf 13577380161132188991568) (lf 7896161319033439420456) (lf 1044943972181000206)) (node (lf 1468216364308684866) (lf 9445872513900345000124) (lf 9372026973210245202010) (lf 90164517191716))) (node (node (node (lf 13758505101) (lf 137452510462020) (lf 13758505101) (lf 13758505101)) (lf 134155184283858) (lf 3490121) (lf 7748263089678137262088)) (node (lf 1319057) (lf 1777873) (lf 119852807700515) (lf 111060069957644)) (node (lf 3825639449) (lf 68727597867061) (lf 9150485880549023481910) (lf 891802890870751252)) (node (lf 99135754527527676485877768) (lf 3219847) (lf 1157552656979132428) (lf 1125990074983940132))) (node (node (node (lf 29139004497941) (lf 9003056051943247773766) (lf 29139004497941) (lf 29139004497941)) (lf 9076798002144061472918) (lf 3260771) (lf 738665110243147784)) (node (lf 1324087979945549858) (lf 1908967) (lf 7896107262643771342864) (lf 9224317869750525509644)) (node (lf 4094124085) (lf 1684415537923153974) (lf 1117024657037197370) (lf 137447141310484)) (node (lf 130306155323595) (lf 3440913) (lf 1157552657650221078) (lf 9224317882944665042980))))) (node (node (node (node (node (lf 1106053) (lf 9003074047650059616292) (lf 1106053) (lf 1106053)) (lf 990906280989769868) (lf 3277079) (lf 1157552658589745188)) (node (node (lf 1237015) (lf 1099005865984163944) (lf 1237015) (lf 1237015)) (lf 8120901657) (lf 3178861) (lf 111059801522184)) (node (lf 57727112241161) (lf 16577781959) (lf 9371864807339775852568) (lf 90162369560590)) (node (lf 1548469) (lf 2039929) (lf 7896134315027861192776) (lf 1044950569250865172))) (node (node (node (lf 1188989886728962057) (lf 1062958370958917670) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 14027448521) (lf 3211559) (lf 141304022384708)) (node (lf 119307280507017) (lf 6241755165) (lf 3449251) (lf 1126010966644834312)) (node (lf 1548429) (lf 1941613) (lf 900812289283145768) (lf 108856349081614)) (node (lf 680003) (lf 68727731871803) (lf 9150666037728258162766) (lf 891795194289373206))) (node (node (node (lf 7379454313395251101828) (lf 1108013059601661990) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 64327135158341) (lf 3178821) (lf 1157554862176436328)) (node (lf 34636696838159) (lf 14966972575) (lf 981871586225446942) (lf 1125976880844013580)) (node (lf 16443154597) (lf 16175177961) (lf 9372026945722454507560) (lf 137452510461966)) (node (lf 118211393151111) (lf 2105473) (lf 141296371245064) (lf 1062939679260983332))) (node (node (node (lf 43432789794827) (lf 1108013059601662020) (lf 43432789794827) (lf 43432789794827)) (lf 65426781003799) (lf 3277139) (lf 74771354206216)) (node (lf 1315079681179164706) (lf 1892581) (lf 981902372551442467) (lf 945832893065232396)) (node (lf 12416639157) (lf 136905641205941) (lf 9150666024534118629430) (lf 1107975676205760532)) (node (lf 1044953874766045382) (lf 3350935) (lf 141302814277646) (lf 9224263839749136498724)))) (node (node (node (node (lf 11074117765) (lf 9224480012531250675748) (lf 11074117765) (lf 11074117765)) (lf 14027448523) (lf 3473689) (lf 17248632870)) (node (node (lf 118208171548823) (lf 1126034060818202740) (lf 118208171548823) (lf 118208171548823)) (lf 14564384921) (lf 3457393) (lf 891787497708224520)) (node (lf 89464347826477860678565896) (lf 62129453998121) (lf 9371864809538799108124) (lf 82465922400270)) (node (lf 8523341883) (lf 136905775456473) (lf 9150548940839411433544) (lf 1099005860212703252))) (node (node (node (lf 92919001325703) (lf 115462277578790) (lf 92919001325703) (lf 92919001325703)) (lf 16174948497) (lf 3424553) (lf 1157554859894734918)) (node (lf 972878685320454280) (lf 16980353243) (lf 3187075) (lf 8707908112678497615880)) (node (lf 3288670225) (lf 16980484301) (lf 7600959370658021179432) (lf 129749620146190)) (node (lf 46734412161093) (lf 67627146502203) (lf 9372026969911710318676) (lf 1107967979624382486))) (node (node (node (lf 1155085) (lf 1126035154961088550) (lf 1155085) (lf 1155085)) (lf 51132995510293) (lf 3342661) (lf 1157559260491448428)) (node (lf 270367) (lf 106390194915959185433296928) (lf 981883680853491747) (lf 7305649320498383061004)) (node (lf 65424633159703) (lf 2007283) (lf 9371765743541136310324) (lf 1099008059235991566)) (node (lf 1646665) (lf 2105599) (lf 141296371531784) (lf 891802890871013412))) (node (node (node (lf 26939175854089) (lf 1126034055449444420) (lf 26939175854089) (lf 26939175854089)) (lf 119311441649815) (lf 3539291) (lf 1044909887320080392)) (node (lf 12148088997) (lf 133056343867586) (lf 1117012562409111587) (lf 7748524300655548481548)) (node (lf 12416622761) (lf 9298276040563618382004) (lf 963880277192015930) (lf 13556301844)) (node (lf 120410416455883) (lf 3514795) (lf 141301337702420) (lf 1098989370759610404)))) (node (node (node (node (lf 13355901063) (lf 127550328700966) (lf 13355901063) (lf 13355901063)) (lf 7583965263) (lf 3522845) (lf 141304022384678)) (node (node (lf 100615985488007) (lf 9224416987425234813010) (lf 100615985488007) (lf 100615985488007)) (lf 1558312547588472923) (lf 3178869) (lf 1098953083654275080)) (node (lf 128105521160329) (lf 9150666052579048063176) (lf 9371864810638310735902) (lf 111061680553998)) (node (lf 96718788214909369626001440) (lf 9445854497302812229816) (lf 9372026963314640552008) (lf 1108015258624950292))) (node (node (node (lf 110510650499205) (lf 135253487173670) (lf 110510650499205) (lf 110510650499205)) (lf 1522263958689046594) (lf 3391797) (lf 141303083516012)) (node (lf 1786014) (lf 14832738461) (lf 3383707) (lf 9224434961141814099976)) (node (lf 16241836212) (lf 1892559) (lf 9371864816135868874792) (lf 129749620391950)) (node (lf 1459212463857246274) (lf 68727732084845) (lf 9150666042126304673878) (lf 1126010967584358422))) (node (node (node (lf 86321394720901) (lf 1126008766681628740) (lf 86321394720901) (lf 86321394720901)) (lf 120960776315090) (lf 3293511) (lf 630578719186059272)) (node (lf 1319071) (lf 2105567) (lf 1144021519950659638) (lf 9076536751577721241612)) (node (lf 135252279746710) (lf 1990867) (lf 9372080995515052818484) (lf 1125982378402168852)) (node (lf 40136939708425) (lf 3162371) (lf 1157559253780561928) (lf 1062939679261229092))) (node (node (node (lf 114359947894924) (lf 8560235114981610897478) (lf 114359947894924) (lf 114359947894924)) (lf 9076798002144061571270) (lf 3539297) (lf 74769340989448)) (node (lf 15369412773) (lf 16443613413) (lf 1144052852273938467) (lf 1062960572129968140)) (node (lf 16711622825) (lf 69827109511223) (lf 981902372551442490) (lf 137447141064724)) (node (lf 1679437) (lf 3211529) (lf 141303753916436) (lf 8707809048879858073636)))) (node (node (node (node (lf 40133852274697) (lf 137447141310502) (lf 40133852274697) (lf 40133852274697)) (lf 7583965257) (lf 3260709) (lf 141302814277700)) (node (node (lf 13745439023113) (lf 9224480037820018114642) (lf 13745439023113) (lf 13745439023113)) (lf 16846119115) (lf 3342711) (lf 8560181037701221892104)) (node (lf 1044936279962452104) (lf 9150666052579047833768) (lf 7379517376979811090472) (lf 1098968476816801806)) (node (lf 2105505) (lf 69827377979483) (lf 9371900864724097204300) (lf 909817294748942358))) (node (node (node (lf 92919001391241) (lf 1098993765584617510) (lf 92919001391241) (lf 92919001391241)) (lf 1089988771796639938) (lf 3408193) (lf 1157554860700041298)) (node (lf 10478164998020239958028) (lf 14967070879) (lf 954846689523687448) (lf 76970377510924)) (node (lf 64324987297813) (lf 13577380161132188991536) (lf 9298113868637915480104) (lf 1098987168514752526)) (node (lf 1468220762355195970) (lf 9445872513899808129212) (lf 9298276037806919712880) (lf 891802890870767652))) (node (node (node (lf 10537246853) (lf 1044950569250865220) (lf 10537246853) (lf 10537246853)) (lf 134155184308437) (lf 3539273) (lf 8559919828922833928200)) (node (lf 303139) (lf 2105561) (lf 1144026463994478627) (lf 945832893064986636)) (node (lf 8120639541) (lf 66528305913909) (lf 9371846809433940754486) (lf 111061680554004)) (node (lf 99135754527527676485861384) (lf 3260675) (lf 1157554856002420748) (lf 909835987386417188))) (node (node (node (lf 46731190542357) (lf 9224416980828165046342) (lf 46731190542357) (lf 46731190542357)) (lf 9076798001593970114710) (lf 3309923) (lf 909817293809418248)) (node (lf 161631833481250) (lf 16577798375) (lf 9371864802941729341456) (lf 9076842996352382992396)) (node (lf 8389107771) (lf 1684412239320891446) (lf 1144046255204073530) (lf 1062958370958917652)) (node (lf 114912724082829) (lf 3490065) (lf 1157554856673509398) (lf 8707908128071660404772))))) (node (node (node (node (node (lf 13020217476) (lf 9076861023945032040484) (lf 13020217476) (lf 13020217476)) (lf 1062970472298815628) (lf 3293463) (lf 1157559255659610148)) (node (node (lf 47830836387863) (lf 1099008065007419500) (lf 47830836387863) (lf 47830836387863)) (lf 14564384981) (lf 3285391) (lf 945830694041731080)) (node (lf 57727112224777) (lf 1908841) (lf 9372026936926361485336) (lf 2550300686)) (node (lf 1548445) (lf 66528440393833) (lf 8855365006862502707272) (lf 1062964968028782612))) (node (node (node (lf 84122371432583) (lf 1098987168514752550) (lf 84122371432583) (lf 84122371432583)) (lf 14027432137) (lf 3260711) (lf 141300801781830)) (node (lf 119309428007049) (lf 8389369885) (lf 3473785) (lf 8560235080896750436360)) (node (lf 1941693) (lf 68726792478797) (lf 954855485616898088) (lf 13556301838)) (node (lf 1630403) (lf 69827243630683) (lf 9372026966613175435342) (lf 111060741046294))) (node (node (node (lf 7379454317793767399558) (lf 1099008059235991590) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 46734814781461) (lf 3195205) (lf 1157559260223012968)) (node (lf 52228882882575) (lf 17114587295) (lf 954855485616750627) (lf 675616912469835788)) (node (lf 134702591025317) (lf 16577896691) (lf 9298275998224501112872) (lf 1062964968028782606)) (node (lf 8486430125394151096454) (lf 1056893) (lf 1157502079175065608) (lf 1098968476816818212))) (node (node (node (lf 1187857) (lf 1126027458379579460) (lf 1187857) (lf 1187857)) (lf 65427317907527) (lf 3293523) (lf 891787497707782152)) (node (lf 160531382312994) (lf 1990885) (lf 1135024762163740707) (lf 1062926485121695756)) (node (lf 12416639145) (lf 134705544077493) (lf 9372026953419035902006) (lf 1125990074983677972)) (node (lf 972891882211819656) (lf 3416479) (lf 141303619682318) (lf 945866983428735012)))) (node (node (node (node (lf 90169349832837) (lf 108856349327398) (lf 90169349832837) (lf 90169349832837)) (lf 13893198023) (lf 3490073) (lf 141301337702438)) (node (node (lf 100615582834823) (lf 1126035160329830518) (lf 100615582834823) (lf 100615582834823)) (lf 16711885001) (lf 3482023) (lf 945830694041976840)) (node (lf 101716168319113) (lf 66527500509225) (lf 9372026939125384740892) (lf 90162503909390)) (node (lf 4228309023) (lf 136905775456441) (lf 9298122893429356281928) (lf 1108013059601661972))) (node (node (node (lf 110511187370119) (lf 127556905664550) (lf 110511187370119) (lf 110511187370119)) (lf 1728595) (lf 3457321) (lf 1157559257941311558)) (node (lf 1294492) (lf 14832853149) (lf 3219847) (lf 9076842994153359736840)) (node (lf 7583703081) (lf 1135039063399366860) (lf 7896107275837910876200) (lf 135247849373710)) (node (lf 11953868503918762827842) (lf 139654890217714) (lf 9372081013107238862932) (lf 1125982378402299926))) (node (node (node (lf 42333143965709) (lf 945864778902454340) (lf 42333143965709) (lf 42333143965709)) (lf 64327672045589) (lf 3162439) (lf 1157560360003092588)) (node (lf 270365) (lf 1827037) (lf 981884780365135907) (lf 909817294077853708)) (node (lf 12416639127) (lf 16577880275) (lf 9371864822732938641460) (lf 1126034055449444366)) (node (lf 44535120453701) (lf 2105597) (lf 1157533965012746248) (lf 111061680816164))) (node (node (node (lf 82209907429036952849072136) (lf 1126035154961088580) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 135804116164807) (lf 3318163) (lf 1062924286097997832)) (node (lf 11342749829) (lf 15906709733) (lf 1144034160575987747) (lf 8560181039900245147660)) (node (lf 12416622745) (lf 9298276040562678857908) (lf 1080973869248479290) (lf 115454224154644)) (node (lf 113263389532354) (lf 3547567) (lf 141302814277652) (lf 1107996570014367780)))) (node (node (node (node (lf 108861718593671) (lf 129749620391974) (lf 108861718593671) (lf 108861718593671)) (lf 5436465169) (lf 3408159) (lf 141300532297796)) (node (node (lf 118209782210711) (lf 9003074072938827055186) (lf 118209782210711) (lf 118209782210711)) (lf 14832853195) (lf 3277173) (lf 1107960283043233800)) (node (lf 101166412497032) (lf 9150666052579048063144) (lf 7896161313535881281566) (lf 945846087204503566)) (node (lf 1548473) (lf 9445854496202495295672) (lf 9298276015816687157320) (lf 1126034055449444372))) (node (node (node (lf 92919001325701) (lf 137452510461990) (lf 92919001325701) (lf 92919001325701)) (lf 1522266157712302146) (lf 3359035) (lf 141303754604662)) (node (lf 1286173) (lf 6376087639) (lf 119859854393379) (lf 9224470989938833129480)) (node (lf 1982644) (lf 2089167) (lf 8855364989270316662824) (lf 137447141310478)) (node (lf 1630279) (lf 114852675792886373586534460) (lf 9372026971011221946454) (lf 9224317875248083648534))) (node (node (node (lf 9731940485) (lf 115462277578820) (lf 9731940485) (lf 9731940485)) (lf 1098999269854716114) (lf 3342663) (lf 7305541231908302716936)) (node (lf 1319069) (lf 1810649) (lf 116553870164003) (lf 76970377658380)) (node (lf 1515577) (lf 2007157) (lf 7896107283534492270646) (lf 90162503909396)) (node (lf 57729259986953) (lf 3187075) (lf 141296639574028) (lf 1098968476817063972))) (node (node (node (lf 114359947894920) (lf 9224317901636362715206) (lf 114359947894920) (lf 114359947894920)) (lf 8191327264458147414166) (lf 3162467) (lf 1062924286098046984)) (node (lf 1026919682362613892) (lf 16443547813) (lf 1144052856904466556) (lf 1126010966913269772)) (node (lf 16711622809) (lf 69826975031351) (lf 1135024762163740730) (lf 127550328700948)) (node (lf 59928551661581) (lf 3293453) (lf 1157515274254319638) (lf 9002956954059747770404)))) (node (node (node (node (lf 40134926016521) (lf 111063962533926) (lf 40134926016521) (lf 40134926016521)) (lf 5436416017) (lf 3309861) (lf 141303082745924)) (node (node (lf 84628054252200188107210772) (lf 9076861061328427384936) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9224371956933029675210) (lf 3375481) (lf 8707754990291166740488)) (node (lf 1548453) (lf 9150666052578913616040) (lf 8855256902879259574312) (lf 1107975676205760526)) (node (lf 140750106329248) (lf 69827377979451) (lf 9372026965513663807564) (lf 7748371183765775745046))) (node (node (node (lf 110511187435657) (lf 1108000964973576230) (lf 110511187435657) (lf 110511187435657)) (lf 1089990970819895490) (lf 3440961) (lf 1157559258746617938)) (node (lf 85837127663781805736230924) (lf 14967038159) (lf 981868287690563608) (lf 891789696731086860)) (node (lf 11363716799950966136868) (lf 13577380161132188794928) (lf 8855401018067335692328) (lf 1126008766681628686)) (node (lf 1468220762757849154) (lf 9445872510601273245884) (lf 9372063014101892137072) (lf 111061680570404))) (node (node (node (lf 13758472325) (lf 1062964968028782660) (lf 13758472325) (lf 13758472325)) (lf 1761367) (lf 3375437) (lf 9076428662987640897544)) (node (lf 319523) (lf 2105553) (lf 1144026463994478659) (lf 1044912086343532556)) (node (lf 3825541145) (lf 1675407239156768852) (lf 9371864823832450269238) (lf 945846087204503572)) (node (lf 128107668906183) (lf 3293443) (lf 17247141902) (lf 7748524313849688014884))) (node (node (node (lf 46732801155093) (lf 9224471024023693590598) (lf 46732801155093) (lf 46732801155093)) (lf 8120901719) (lf 3342691) (lf 7748371176069194350600)) (node (lf 1384489) (lf 15638257863) (lf 9372026932528314974224) (lf 9224416948942327840780)) (node (lf 4094074909) (lf 9372063017957968363734) (lf 1135043453861691450) (lf 1126008766681628692)) (node (lf 130306960629963) (lf 3522833) (lf 1157560354231730198) (lf 9003056033251550101540))))) (node (node (node (node (node (lf 9463472261) (lf 9076897052742051069988) (lf 9463472261) (lf 9463472261)) (lf 1695823) (lf 3408153) (lf 1157560355171254308)) (node (node (lf 47832447000599) (lf 1108015264262176876) (lf 47832447000599) (lf 47832447000599)) (lf 14564384969) (lf 3408241) (lf 1062924286098194440)) (node (lf 89462576903014139050622984) (lf 66528037642313) (lf 9372080980121890029592) (lf 129749619998734)) (node (lf 2072765) (lf 113643749955258445145505848) (lf 9150512912042392404040) (lf 1126015363751493652))) (node (node (node (lf 92918464454791) (lf 1107994367903711270) (lf 92918464454791) (lf 92918464454791)) (lf 16174948557) (lf 3309863) (lf 1157540566243360838)) (node (lf 972878685320454294) (lf 14832853205) (lf 3506553) (lf 8707809033486695284744)) (node (lf 1941645) (lf 68727060930637) (lf 1080956277062320168) (lf 115454224154638)) (node (lf 1663171) (lf 69827243630651) (lf 9372081009808703979598) (lf 945838390623125526))) (node (node (node (lf 7379454317793767399556) (lf 1108019656671526950) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 64327135158293) (lf 3260741) (lf 1157560359734657128)) (node (lf 86441664369572614550765582) (lf 778329) (lf 981877083783626787) (lf 738667307253137420)) (node (lf 1098981675520925860) (lf 16846332147) (lf 9372062974519473537064) (lf 1126015363751493646)) (node (lf 8486466154191170060422) (lf 1056889) (lf 141296371089416) (lf 1107975676205776932))) (node (node (node (lf 9346855575561) (lf 1099008059235991620) (lf 9346855575561) (lf 9346855575561)) (lf 65426780905495) (lf 3342675) (lf 111059801325576)) (node (lf 1315079681179164706) (lf 1990887) (lf 1144031961552699427) (lf 1098955282677530636)) (node (lf 12416639129) (lf 9298276040563618513108) (lf 9372062982216054931510) (lf 4563714068)) (node (lf 8560262142083443769480) (lf 3449251) (lf 141297310679060) (lf 1044946175231066148)))) (node (node (node (node (lf 10134560903) (lf 13556547622) (lf 10134560903) (lf 10134560903)) (lf 14966972619) (lf 3522841) (lf 141302814277670)) (node (node (lf 118207768879239) (lf 8707908153360427843666) (lf 118207768879239) (lf 118207768879239)) (lf 16711884953) (lf 3506545) (lf 1044909887320522760)) (node (lf 128105521160357) (lf 128108608430249) (lf 9372080982320913285148) (lf 90164517175310)) (node (lf 516145) (lf 136904835801273) (lf 9371909869724328706120) (lf 1126027458379579412))) (node (node (node (lf 110512261111943) (lf 129755928952870) (lf 110512261111943) (lf 110512261111943)) (lf 12470404365078758056002) (lf 3506473) (lf 1157560357452955718)) (node (lf 14631026844) (lf 14832804045) (lf 3391869) (lf 9224416946743304585224)) (node (lf 7583703057) (lf 1974479) (lf 9150485872852442087464) (lf 137447141064718)) (node (lf 1459208065542299714) (lf 139654890217690) (lf 9298140915524447191126) (lf 1062931982679834646))) (node (node (node (lf 1206980094371930122) (lf 1044943972181000260) (lf 1206980094371930122) (lf 1206980094371930122)) (lf 64327135043605) (lf 3211591) (lf 1157562559697469558)) (node (lf 270361) (lf 1827033) (lf 1144014369366392867) (lf 7748371178268217606156)) (node (lf 16577405111) (lf 2023667) (lf 9298122882434240004148) (lf 1126035154961088526)) (node (lf 48933166964805) (lf 2105593) (lf 1157552656710696968) (lf 945846087204765732))) (node (node (node (lf 82209907429036952849055752) (lf 1062960576022282310) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 118211661586583) (lf 3440993) (lf 1107960283042791432)) (node (lf 99517145063557) (lf 16443580645) (lf 1144046259834699888) (lf 9224263826554996965388)) (node (lf 16711622837) (lf 2023543) (lf 1117002666804314170) (lf 129749620146196)) (node (lf 119860459299010) (lf 3383707) (lf 141303082745876) (lf 1126010968523882532)))) (node (node (node (node (lf 1122313) (lf 134148203773990) (lf 1122313) (lf 1122313)) (lf 5436448841) (lf 3178789) (lf 17248632900)) (node (node (lf 118209782145159) (lf 9224435001823744327762) (lf 118209782145159) (lf 118209782145159)) (lf 14967070923) (lf 3309941) (lf 1125974681821151240)) (node (lf 127555698237604) (lf 8855486620552901755048) (lf 9372026940224896368670) (lf 1044925280483049486)) (node (lf 2105533) (lf 2056315) (lf 9372062992111659581512) (lf 1126035154961088532))) (node (node (node (lf 110511187370117) (lf 1044950569250865190) (lf 110511187370117) (lf 110511187370117)) (lf 1522266157846519874) (lf 3391803) (lf 141304023040122)) (node (lf 51129237020685) (lf 14967070935) (lf 954842291477176336) (lf 9224479997138087886856)) (node (lf 1982646) (lf 139654084739278) (lf 9150512894450206359592) (lf 945864778902454286)) (node (lf 47834058006599) (lf 9445872513900345131196) (lf 9372081014206750490710) (lf 9224470997635414523926))) (node (node (node (lf 10537279629) (lf 129755928952900) (lf 10537279629) (lf 10537279629)) (lf 134154915848402) (lf 3457353) (lf 909804099669688328)) (node (lf 1319065) (lf 2105565) (lf 117653516009507) (lf 891789696731234316)) (node (lf 8120639543) (lf 68727597867093) (lf 8855337975369133785142) (lf 90164517175316)) (node (lf 57729259970569) (lf 3195139) (lf 1157507577001721868) (lf 1107975676206022692))) (node (node (node (lf 936836693155217544) (lf 8707908146763358076998) (lf 936836693155217544) (lf 936836693155217544)) (lf 9076770979996205891734) (lf 3195235) (lf 1125974681820758024)) (node (lf 161630893957154) (lf 1099008067021611172) (lf 9371765723749927010320) (lf 8560235083095773691916)) (node (lf 172627486801979) (lf 1684415537923154006) (lf 1144031961552699450) (lf 129749620391956)) (node (lf 12249124504285802504260) (lf 3408145) (lf 1157540563022135318) (lf 9076743930354720194596)))) (node (node (node (node (lf 40134926082057) (lf 945864778902454310) (lf 40134926082057) (lf 40134926082057)) (lf 7583965201) (lf 3326245) (lf 141303619682372)) (node (node (lf 84628054252200188107210760) (lf 9076897090125446414440) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 6241869853) (lf 3408249) (lf 9224263824355973709832)) (node (lf 1351821) (lf 8255283307) (lf 9150404808059149271080) (lf 1125990074983677966)) (node (lf 565315) (lf 68727732002907) (lf 9372062994310682837068) (lf 9076536757075279380502))) (node (node (node (lf 110512261177481) (lf 1126015363751493670) (lf 110512261177481) (lf 110512261177481)) (lf 1089990970954113218) (lf 3473729) (lf 1157560358258262098)) (node (lf 990895282853224588) (lf 17114587351) (lf 981870486713819164) (lf 1044912086343385100)) (node (lf 93091568025198314593222676) (lf 13577380161131920359472) (lf 9150548923247225389096) (lf 127556905664526)) (node (lf 113812943986823) (lf 2089087) (lf 9372081028500401651824) (lf 945846087204519972))) (node (node (node (lf 13758603405) (lf 1126015363751493700) (lf 13758603405) (lf 13758603405)) (lf 65426781003847) (lf 3162451) (lf 738665108095483912)) (node (lf 1351717) (lf 9445732885817342951584) (lf 1144026468625399884) (lf 1062926485121449996)) (node (lf 8120639529) (lf 1675405039931916340) (lf 9371900852629469298742) (lf 1044925280483049492)) (node (lf 128106595147913) (lf 3318163) (lf 141297310679054) (lf 8707755005684329529380))) (node (node (node (lf 1243039680132481045) (lf 1062964974337228882) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 8120901717) (lf 3359083) (lf 9076536749378697986056)) (node (lf 22542605918217) (lf 2023655) (lf 9372080975723843518480) (lf 9224434963340837355532)) (node (lf 8389107765) (lf 9372063017957968363702) (lf 1144052852273938490) (lf 129755928952852)) (node (lf 121509793849485) (lf 3277077) (lf 1157533966891794468) (lf 9076843009546522525732))))))
set_option maxRecDepth 524288 in
private def p15205 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf342b482dd05b6064400b83f70aba0c9c267855f06ae192c0f4861d05de0d9c1a4863b048a17ba267c191002e0b6c16e81e5099e0f2c1e88565079a15a41fb855d064e038416b819b033217bc05582530a02026c2fd826f0131133e1e583d10aca0f342b483f70aba0c9c0c8801701c20b4c0cd8199032e004c0e080c901ae17ec2b08511010a14021fbc191002e03841e582dd05b60b5c26884cf09ee08140f4804b00be0c14284833d0abe0fdc489833a87ef064400b83cb079e159c16d819b03320a0c469433b879a0f2c2b48181054a03441e7856707860cea19ec3cd079615a40c082a501a20f3c2b383c306ae09fc19dc3890ba2127a0c8c2dd05b6064418281e907960f442b283cf0ace06441848521079a15a41e1863d008200fc28084f7019e087c19d855d064e0fdc025806f07f60fac247833c87ef0f2c1e88565079a15a419380e10bb601341fb433b87960f442b283cf0ace06441848521007e13dc02085010c7a038416e82d7067608121fbc9150a110cee1e583d10aca087c067804b00de0fdc1f284110676017c284433b879a0f2c2b482a5030202ea0c8c0e107960f442b283cd0ad20b7416b833b064e1574102804b00b2017c27b850901a204bc152818103220fdc2e8c3e5082202ea268c3cb079e159c16d819b0332058449288d28323012c02c84f701a2064219dc0e107960f3c2b383d10aca0f342b483c30ba218f419d848907ce128449284d10abe0d5c13f838889a30f2c1e7856701c21744492864303be187431581cb09a20904490827d037606c4493c37d089924960af81610a420104280492181c217441e583d10aca18f419d848907ce12841e7856707860b6c16b838912270d5412d433b87960f442b283c3067518f6096812f0a4200fc27b4191843e01ba070c3cb079e159c1e6856905b60b5c31e80e105da0bcc322835704b6157a070c3cb079e159c16d82d701c2064413f82530abd2326097821f0681121e0bf83b4832303841e883cd065a0f2c16b819b032e23240c8850900be02fa0c8c63d06460f2c1e7856707a215941e6856907860b6c0cd8199054a06041da82c9095e06440af816107ca1484280848701560d04020821b0ab523261e583cf0ace0f342b482db05ae0d541ab88c8859306041528389076a127c25884ae81c30f441e6832d0c7a0c8c1e583cf0ace15942b483c305ae066c0cb80e10a42057c0968921124a0e2424f84a107ca0f9c257848906820b2410f83b509ee060402c8912924b0f2c1e7856709a60b6c0cd819905020a0c2ad85010156245c01b800492430f341e583cf0ace15a40cc819706aa0d642a58121028d234e0558500899f0b740cd805900ed107e20f81b2835b06b420fc44b118e03a2070c3d1079a0cb40f9863d0796133c26984d1079e03f4469834906ce0da41758241027203ac17c86030c36107c070491f883a1126236844891a70f2c48f8199032e234c46ec9210a95107e20f88dd0365234e1e583cf0ace0f441e6863d0ad20d644698644923f0f2c269891f061e248e1a982ea923f0f2c26983cd123e18f41e785670ad219141ac89230a95247e1a482eb061e247a31ec63d07960f442b283cf0ace0c1c2ad83090a420c1426983530266248e0cc80eb023600bc48d492181d6051a31ec92107960f3c2b383cd0ad20b6c16b82510abe0d5c31e861f048a17c2490c3cb07a215941e785670612148418282f30696247e1e783cd03320da448ec0eb022d246e01c80048be717cc1c285ec888706bc1708443123312ac23a491785b6066c0cc80a7001e02aa48ac2d70336065c05f4913817e1422488c351026d243e1728136921b0bd4459c34b1165242e1e883cd07960cdc17383ac83930c040e4490985ba0b6c00381e887e312ac1f84907827603a2482c3d1079a0cb2481c0eb022907260d281c883d707ac10849018876064a47fc1a5037e001247ec15311f70d3c09a48f987ce128247bc2cf042123d6258843281af035c47782db033923ce0c1819c91e30d4417548ef81ae02a2466c8cd084523b618082ea91d70bfc17548e9834e07c2473c4b3086910fe1e4833f0326122c246843e91cb0d3c17544838956120a212c47705c1100e2128485080515fe16e82d7001e001400382048a530b740cd852780b201ca291c3d1079e14a429183070a4d0e7e1cf857e918b0f341e588c491c723540dc48e188da114a1f1c429046e0f8c23348df916e10822d9c3d1079e16ca46ec3e30895236e1f1842891b310a40de83e308a90f661ec81a1089e06f2468c1a311a1235e0d080dd07a20f3c1898315039603f40dc80f711ab114c236842691a70be418943db87b600022b1c3d1079e0c2c18685628b670c2c18685b291a306f411b88cf889e23362568460919706cc1eac44307aa0f4e1e98000919309542af48c787c6107a462c351075908d60d1823491870df422f48b1800222c407448c1801e001245fc46d08c911e6170823508f2118e2428462917b01f42f848bb85b60b5c12d48b988f20b8245bc4ab082d22d6014807491670f3c1e6814306d10df6255844284db0f3c1e5826d06f90f7e170847b07bb0f7c1ee80009163105c25583d287af0f5c00048af88ee22b6256844e91570df40a88274915312b421148a781ba03ea118c1a30461229610d812d06160cfa451c199022d) (q (ReplayFast.packedGroup 6 0xf4427e83cf0b7a148428281610506012c0e183ed802e06641e583d10032150c08a80df0036164c26e8305079e16f40b08283079a16fc1e1854b120615441ac83ed027d152e1e683cb07a216fc0bd857a8387033c050806f0812128c1fc408787a20f2c16d82d3033209e40a985b5010e01620e0c3d107960b740cd81c3002207042d280750b2613f400d80610b8d14ce17883128a630f2c1e882dd033601d427e82db043a07942c94521922e1444289c3d1079613bc002451185b6066c0cc80070155142e0cd819905b6029a27dc1d10c42097c30c401d8616007205ec1810179121e1ac84868677056c1c4425584aa0cec30a81d50c3511d61e883cb08ea0c1c27d447587a20f2c23a859289b70c2426d450381420fdc05e4499895a126212ac33b03ae0952280c62b0c76097c32644fb861a150a267c2f501e902362a48307011911d61848530803b00742e7442d879a0f2c1e785c107a216fc16e82db03d21664183801b0b9d073e1e683cb05a6066c0648519079e17041e182dd05b6078c2f1861b0c5217e42cc80c5039e0b2c1c488f908dd09560e98628827b0f441e7831b079616f428285430b260c34046c01f0b9d0156046825506aa133c182813d079e0f2c2cf83d10b3a0f0c02a89170a060a0c1c484a107ce122423a842d09f6137e097821f067d11d6267825505de0f4423a405580aa0f2c26f8004811b0f2c02a84df079e167c0af8533011a001212ac501027a0f2c1e685a100aa137c1e7859f05b60b5c0cc8197028e0cf412a854d0a06166c284c3591179140609e819703320d4c254c147026910b60cc802702290fb61c484330962127a046c3cf0796167c16d819902c2055c28180590056023447743e9847202ca0d6c13d035a065c0944055827a06b40cb812907d2133c182813d079e0f2c2cf83d10b3a0f0c16d819b0332012c003842d0b8602ac281828302c201541c484fb095204bc10f806f07da0ff227bc34b05d50fa600b8199027a0f2c1f481150a650fa600b83cb05ba0b6c0cd819909ee01dc1f444f78796005c16d819b033202ac281801900aa13ea267c13d035a0f3c1e5859f07a216740cb8129099e14cc18484f71212001c02a85810b9e007427d44f7879e0f2c2cf83d10b3a133c2998309027a180c26f800509ee003c2e780ff0c1d13de1e583cd0b4204f41e7859f07a2167426785330612137c2b8817b067a140c141815f07860b4c0cd80c90a2610b40c4838902ee239c24e44db8032173a267c13d11450da645782e083570f3c1e682db05ae0da40d5834904a505fe16e819b00e904f608f80df079e0f2c2cf83cd0b420f442ce82d7033606640cb813d060a0c1c18485810a66136c27d84cf01a203ac2a6817f017e142c08c815b002e0104281828300f2028409f88f5080d13760cc802f0231133e1e583cf0b3e0f442ce813d061214cc1e685a106b2133a26dc2dd033600fc03b4475879e134a09ec47505e20f3c1e8813d09a70be418a44d1894a0e2209ec3cb027a133e075854c827b24341e583cd0b420f3c2cf815b02fe0d6406f83c3027a10cc1f2849f071209fc45d859a88eb06b41e583cd0b42190c486864507662314324441f88ea0b82128c27d071106b622b84d102720f341e883cb09b613741e7859f0b42167416e82db05ae133c1ab859b0242241417182e505da094420f8385060e16040f1826d0c4206b4303441f8c06107c30d43e989f600641f444cf89a20f341e883cb09b613741e7859f0b3a133c079832c89a30f341e883cb09b613741e7859f0b4216742a6845706b20484267c605120a0bb4322861f060e0c240d7891f01c9115e1e883cd05e60cb2216c3cf0796167c1e685a10332065c1aa8359028e15321fbc4110962101a1f4c0ab0a050db61aa814686d706640cb814686cf065c00280f1000e04a218ec3d1079e1914302811106370c74171831a867717342e581d10b9d0c9e1c481db094a123422b42c986960da20d5c36d05ca0daa0c8c00b0009038616e82d7040901761f6843080b3016445d805c80b306ac17783cf079a0f440c8831305ce0da418e835501c20f2c2698199032e240c07580170252001c02c833d0a01016602583cb07a215941e785670322156c183828104360f0c0b0838909420f9c02c80cf07f2142402b84f7025e01ba02cc04b07960f442b283cf0ace06442ad830705020f342b483c305920cec19384f700b2157219ec917000906ae1e583d10aca0f342b480e1079e159c0c8855b060e190c193855d06aa0a0426982db033606640d5804b00b2017c27b85090676058419e41ab87960f442b283cf0ace06442ad83070bda0f342b480e10c860c9c2ae84d305b60b5c0cd8199032e04a405f850903560cf628080ab0afe029a0d5c0df07960f442b283cf0ace06442ad830705020f0c0b080790712152c25280eb07d21484216812d003e042a02ec3cd079615a41e785670abe0f442b281910ab60c1c07082dd05ae06640cb81ab0aba0814025805d06ce016402f84f70a120cf40af815b11ba148202ec2d705ba03841e583cd0ad20f442b281910ab606ac2ae820500960f3c2b3830709a6066402c805d00be13dc284833d02be05840ad85210a02152c075811b005600121b3c3d1079e0f34177836705ce0c4a0d5c327035618720c8c0e107960f3c2b383d10aca) (ReplayFast.packedGroup 6 0x170448b850702c2033c177835500160b7416d81e30b32095410d8307001e17b430d824b039d00e617783cd07960f3c2e0800b05ba0b6c16b82530b5a019418383090b3215240f4802f007201de1e683cb00d713d400240658bda186c1228638803b0f341e583cf0b82002c0cd82dd05a6066402c801d001e045c10880c90a92169c28c830900c2178a00ec00b079a0f2c16e82db0332046c0f38549003a166202cc3cd07960f3c2e0800b03360b6c0cc80130022045c054854909b6141a02ac04d034a0d2c476404d832e0bd4179812880170f441e582d70336065c005804d017e1432026c00b07960f4416e819b0332065c02c808300ca01dc06b84fd0a0a01ac02a804d0b8a026c2ea406b85ba002c03582d704050196035800b05ba0b5c032820303590196032800b032e022c4868128811707cc22b806587960f4400b808f07960f3c1e885bd079a16fc02c808303020a9416d819b03320192035c05901060f341e583d10b7e060415283cf0b7a0b6c0cd81990116005c03585ab00cb019413f80cd02c201ec05083f70171022e1e883cb011601ac2d5408b87960f3c1e885bd032e066402c808301ae14140b0828305ba066c005807709fa0f342df80cd07860b6c1ab807b01160f94203849f01420e2400d830503d2164a035c3cb07a201ac2dc829905b60b5c129406b852202d40584065814e141202cc3cd07960f442df8181054a0f3c2de83c30332065c02c83e5095e01940358323090e0ed41b6855080d701ac00580e080d7019400581970252019402c83e5095e0f341e583d10b7e0a941e785bd078606640cb832308ae121c0a3855080cb0f441e583cd0b7e0f3c2de818100b20f9425782a50786019419183b506ae16ac1aa88ba80cb002c16e82d7040a0194035800900aa0244035800907960f4400584ef1182175a048c3d1079613bc02684fd00520012032c06b00120f2c1e884ef00ca0244075855100f20cf4282409180d600241e883cb09de0f3c2de8475063623042fc406580d60b740cd800b07960f441e685bf00b20f941e785bd030210cc06f809d0aa20fbc0328090813b0d640ad813e812300240758043122e011a047c8bb0b5501ae1e883cb00b20f94045806b0b55022e1e583d105ba066c005807709fa12bc20883cd0b7e060415280cd079e16f41e182d706ae0ed4191808b017a013410281ac81170f441e582db0336066403d80ab0a0901ae16d82d7121a096a02cc3cb07a2033400583cf0b7a0f0c16e82db05ae066c203849f00b214141418161013e027400b807b00ee16ac27e801b0b2607a412d8355060a0e2202cc2db0336066405383cb079e0f442de805902be022c2a1405987960f44035855100b216d41e583d10786127c1e785bd04fa0b6c0cd8199032e02ac0e18009042a051c1aa83888117066c0cc82db0156245c1e583d109de031a02cc3cb07a210ec1e685bf030203341e785bd0786022c048808f0a2e01640ab818d03260f2c1e8800b05ba0b6c0cd819901560fbc1e883cb09de04ac2a180c7806a0012035c43b082a101c1e683cb07a216fc0c080cd00160f3c2de83c305ba066c0ad81c10a0a0874163827d050216d42c9850b0116024428b8059031a064c03984fd00d60f441e582db0332063c09580690a86031c0208517011623ba035c3cb07a20f3c2de821d0502164c13e85b5058e101c0e0850502b610ec20a83cd0b7e0604066800b0786175c04580910a2e01640c68193018e04ac0358543008217121f7c07309f908761e583cf07a216f40ad83cd0b7e0d641e1849f0712101c0e0850505b6066c0cc80ab0386085601b803508e9070e48b85128383056c066828300f2027209ec5f30be1021e067850280170f2c1e8808709de00141e583d10a4214141e685bf079e16f416e82db05ae06640cb800b000e045409e890903ca0bf418a82ef04b6051c2d585090aa1030e0038004810f0f2c1e885210a0a07041e583cf07a216f40b0828307860b74169819b00ea003c0088029004e032423a831b0a2e17e42f1808701860dbc1c3849d07de10d41e683cb07a216fc2bd817b02ed07061e583d10a4214141e782db05ae06640cb81c3042a070401783f902220be418982ef04390fe610a8199023e045a0e0c2150332070408c83ed87a20f3c0cc82f906260bc408a41c187960f44290850509fa08540e083eb85b60b740f243e787a20f2c19b41c180060f441e583cf05a6066c0cc80130192046408a851705fa0bc40e083130b6a23fc04285a500c2177a10ac3cb07a213f400185210a0a033c0258543003204ac1f5813d07da0f9c1fc806f042a169447f853087db00641e583cf07a216f40b08283019e0f0c16e82db0812128404f808307da079c182838706de021a1f6c00307a20f2c169819b11fe16942e380c900c2145a1f5c5210386000c008804707960f442908505079e0b7416d82d70332065c0f182f9062a0bbc178821d828e096c2a8807d0b55070e1e583d109fa000c1e785bd0a4214140b08283019e0f0c16e82db07da070c10a821d0b4a164c47f854d0a86006405085c9081a003c1f585e7094e021c2a581e28a9b000c47f802f0a610fb61e583cf07a216f4290850502c20a0c06783c3033204ac2a183ed01421724206800f00220fac2f384a7023e021c08b854b86de0c141c341c38796))) (q (q (ReplayFast.packedGroup 6 0x13fa012c017003a0f341e583cf0b82002c1e1859904360a040128507005219142f6802d03b61164238848f067e22940978549007613fa016c01d079a0f2c16d82d7049e00ca014c3cb079a009428383cf0b821664140800b043600741e883c30332065c18d81110076051c27f8553025e056c19f848b091a00ac2684025804a020c1e683cb079e17042cc8281002e0f441e180cf02c2027c2068471094e0e24014831b022200ae00e83cd07960f3c2e082db05ae06640cb814704b6154c1ad85ac80530f341e583cf0b820f0c0b085990502005c0128083019e027c2068471094e0e1c1b7800b0436103c220845b03b211cc24784f505ba0b6c16985e300520b2c10482650b4e16dc1088273053207bc19c83230afd00a600583cd0796166410d8017079e17041408083019e058404f840f0882116c0ed83c3081a11c42538389003a0b6c16b8249006500961e683cb0b32005c00e819b05a6032428c850b0a0e00a432285e3004a17e2014c3cb079a142c2838599002e0f441e7831b022200ac1e683cb003a0b6c16b8199032e051c2a980290be201f4019402b87960f34285850705a6066c06485190b32005c00e831d0bea00942f04029879a0f2c169819b0192146409d85e70bba00960628034803f00741e683cb079e170400583c303360b6c169801f0b32086c1838281005a005c008800f0192146401486450bc618a42fc80c5006a141c012802b09fe1524097815f067e122c24684a5005e0e1a01ac0cb079a0f2c1e785c10502002c183821b003a0f0c16d82d705a6058404285b704f20dbc1c384a1094e128c238846f081a0b2c050824d0067096c2d64029879a0f2c169819b005a003c06485190196004400b800b079e170400f8599060e086c1e883c300520c6c27f802b025e141c19f83cd07960f3c2e081610502002c183821b07860b6c169848b091e123423884a5081611641c3809f03b200be1b78267006500b600583cd07960f3c2e0801f0b320c1c0cd82dd05b6066403a84ff005e004c0548507003600b42e7402f805e007c016402f87960f3400f82550b3100b61e883cf07da0c6a00fc037037e0fac01b81bf00160f2c1e6801f09fe087c09780d1079e17041e1819b05b60b4c00b800f005e00b406485490a0e1464184815f05060cfc245848d094a102c1c3809f06de00d201bc3cb079a0f4416e82db0b4e00dc01c801303ce013617c833680730f341e585a7006e007c27f819b05b60b4c0cc80a90192141c28c80610b8e00642a484dd061e0f9a01bc00b04260f2c1e6801f09fe04bc06883cf0b820f0c0cd82d3002e003c01780c90a9214641848061067e01b4247847107f5007e0cd82dd116900761e683cb079e170400583c306aa007c182801d122e141c0b082830712128425184890052137c27f402987a20f3c0cd82dd00ea00a4013831a806b0214019c2790b6d00761e683cb00d600e400f8305003a0d541e683cb079e170427a800b07a20f0c0d580330b320c6c14080350062141c27f816107121284251848901162322019c3cd0796065c0038009003e0c141aa83cf0b82002c1e180370066141c27f816105060e2425084a30912232419181288073007c01c82fd07960f3400e84f509ed00e61f583cf0332007c00e83d1063622cc08a401f879a0f2c1e785c109ea002c0cd82db05ae06640cb801f017e00e402680ab0a0e01942cc83070b9e006c27f8053000901961e683cb033600e40cb82d7003e02fc27a89090009013601c819705ae066c00f808d017d00e60cd8355079a0f2c1e785c100160f0c16989170a0e033c0b08077002e004400780c90a3200e42cc821b060e01342f685f9010a073c03285b704960fa42d6403980ee0044047401f80720f341e583cf0b82007c48b85070a1e002c0cd82d30022003c0648519011e166418385ed0bf201ec04280650b5a16dc11c80ae811f0b7416d81e280730f2c1e68039003d01de1e583cd0073245c28383cd0796066c16e842d00ea13fa00fc3cb079a00e42a983cf0b8213d4005819b05ba0b6c0cc8077015607a42838599060e173c00f8549023603bc002407787960f341e785c109ea002c03b83070612166448d854880ef0f341e584f501860f341e583cf0b8201dc1418161002e143c066835507860e242538471081a027c041861b0bda0b7416d80550bb2078c31480b70b3207340e7408d879a0f2c27a80c280ef005c1e683cb0a1e03341aa83cf0b82002c1e1819b05ba0b6c0cc8507014e01dc0f1803d0082015427f8549009604bc10f830902be01bc03283fb04de11c42db84a704a101de1e583cd0072154c1aa83cf0b8213d400583c30b32086c183828100ee1524096815f0712128425184890682022e191836680ef0f2c1e6850709ea031a032c3cd07960b6c16b825300ca16b202cc15f02c215240208506809b086c1838281064d00e600e83cf079a04e4164401d879a0f2c27a82f505de00e4026808b00b20d942a9801d0a1e00141e683cb079e170400582dd05b6245c28380790bda0c1c18485990a9200bc0f4401d81160f341e584f500ae017c27f8005003a0a640f7405985ea0bbc026808b079a0f2c2d6805900ed022e1e683cb079e170400581991212144400385990a0e046c046405985de0bd41e683cb0116004402c817f09fd022e1e683cb079e) (ReplayFast.packedGroup 6 0x14c1a9827300760b9406e81bd089e114c256846d08ee109c01280fd01ed009616e83cb00720f4419b82d305b600b4012890500f6078c01b405381ba069c01c82eb026e04d40a4813901e6014c31485ff020203ec46f80e280a704dc0a481a700de00d412e8053011713ec01f404581b601f201ec2670379002e022800a807706840d18626807300e401d82e905ce0b8c16d82d705a6066417c82ff060200f408b82791166096c11d403b80760ccc01c82e9010e182a01dc03905fe00ec19982e9010e18d201dc8c501ba0c0417c82e7007618a432481a1026e04d40a4813901f610a42118439095a11f420c807b024203a4301403b80720c0417f82f906660ba417382d70332065c043813702a6023c01d808b006e025404b805b0159022e00588c506e218941e783cd036e18dc2b7839d0b2900ee1e8803b01160c34184858481170f441e785a30616161a022c045006d021e14c81f08107036c074407b80ea190a022c375008900e6180803880770f441e7803a80cb0f3c032852280c318c4045864e808f020c308403f8c52191c12f863880730bfc023807b0c9e184406e862f03420f3c1e682f90c8e021c030803f007a002c01c8149114e10a421c847d005e0b8400d83990a460c242be4087808e0be432382db05a609cc043803f007a00da041c60904be183201ec2e90332045c01e8118806f0f3c01b8082808f011c17482e703360b5c0cb8087007204d408f80f1000a02fc04980ac810f06640a9803880db0f3c1e58555010e163a023c19905f2045c19982db05a609cc17483cf079a0b5c48580390292054c01f808d05220a740f6852900da011c04886090c5218c42ff800b02020dc4291839d0a8902460cc8117079e06dc12f86410c721834300802f02020c1c29b40478332045c01b86290c1e18e40d080dd008d01b60cc8117079e024404e825f0c1218a403685fe813b066408b83cf0c721834300806d80160404036409187a20f3c1e683cb0b06163c2c4858d0b1614b42b584f904260c240af812d031605ec068843e811b0ba416b8197016202cc049805b800a016c00e408b84be190201cc2e7026d00de1e780390b6600da043c37306ea162a042c1a10371020e01c858b061214b203ec0e905c2246420b407b87960b9c1e683ac80ef006c1704075863e0b82037c1a111b2229a01ac1a111c6229a016c3cd079600d40168577073615d201ac3cd079600d42b9406d86e214ba035c20711d10196184856e80c3018412f82670bed00e61e88038805f002c1e883cf005e0e742918579061a15b2017c3d1079e0f3401740618c7e09842fe40398a7a16cc2c4400b879e0f2c005847500720c2c2cb4059895a118411b4053853208fa00dc3a1074e006a022c3d1079e01142b1855706121562023c3e301f501161e883cf0a3a147c183851a807f0c0417c808e807b0024460403b8a6a14dc183852a80730f3c1e584750a8d00de183853e806b16bc1ce85b0806711f4170402f8b7615041868590805b0ea41d1801a8007011c00180448057061400e4029835202cc11f82c10191009611081ea803f089415482de803b035405f401b803a006c2f2801f0055006e00f8025003600b40ef801d079a0f2c0cd82db05ae06640cb8147015600ac12d85530a0e00a42f8402d803e0f341e583cf0b82002c0cc802d0612045c2a4402980fa16b200dc01b005100b600e86450c060f341e58199032e00ba014c00b079a0f2c2cc821b079e17041408025036a0c1c0ec845908e2129c00f801d078606640cb814700560cec2a9401b879a0f2c2cc819b05ba005c03a84ff00ce006a00fc0df004a00741e683cb079e170400583d103360b7400f84ff00ea00a42cc8307063a00b417e8532805300741e683cb079e170400581df007e00b42a483090c89007e1e683cb0052002400f806a805b0f341e583cf0b82007416d82d704b616b40198247005a186430d83850c420d4c181826c806717c42f4813d04860c0c01985ea8053007c1e683cb09ea06440144033869a09b200dc3cb079a066c0cc82db0156141c00e83cf0b82002c00d80370ba600b42e4402987960f340cd819905b602ac283801d05ae065c05f80390066143a012c02907960f3416e819b004a01d427f82d7032e02fc01a850e807317542e480670bb900a61e683cb0052143c16e819b004a01d401a84fe806f0a0c10f812f01a20c1c00d806f03b60ff4220845a806b0f2c1e6819b03320b6c0558507003a0b7416b81e504b616642d6801b00f61722014c01f079a0f2c27a805b000900961e683cb079e170400582dd05b60094182830703c61662012c3cd07960f3c2e0802500b200940148035006e0f2c1e6803909fe034400b803b08e20fec037805309221104218848b091a12941e785c1078600f42a480410222141c141802b0711014e00583c3067d00f607e804b07a20f3c0cb810b01be0be418a82ed025100ee01280370052002c1e1848f067d00e60128029002e00741e683cb079e17040cd82dd00e600fc01e804b0a92141c0af80cf050600ec2d680570a1e01ec01c80a102fa10342a9847106d610bc06f810a8077007445d403980f60a840434037879a0f2c005819b05ba087c10c84ff0a4e1682019c07b006500d60478024805f17b40a3813b0aa500a600583cd079604b40978549007e)) (q (ReplayFast.packedGroup 6 0x77612f80ee80df004c0ee826b00dd094e15382af00b107ee10581fb011509460488119840e0462126c1d101be249c0c541af835e037a125c1d104310926466809e847f09c4009806e847b096416a8256847701f411d81b7836e033211dc325010608e41b0407d81b6067c03e4239816e106a11bc743063e1d02119c747063e1d120ecc2910892076402c406b80d6037a0e7c08b11d207cc14881ce845f0a440f9805882af090c04f846108be22b41be80cd03660242077c1a301dd03460cf81568033034400c421585f20852110c007118100f60d0803c843f0d4c030405f830a017a023c175008d08761a9813684370d4c09a4219848603ee0c5825f01f5075e0eb80de842b0d0c18a420184ce032a0e4c34f02a204ca0acc2ab005d033e06781591201058e1d583a5073d057617f821482b7080402c4153863e056a08dc16302a503e612f814680d7111422388ad08c60214035823481ef03e407b406d8342074408d405f80be057200fc1c9003e01b210ac3450331084e02c822111d108461628036810f069c0434209826a058c09b4203848a08d20f8c333011507be0d1847883db0f6423041eb85de13da0c8c2ef034e0d2c0c841e9839603f418c415b8766056a0f3c0ad055a00720f2c2ed0321078e13d82cf04ed077e130809e83b7058c0054035855600d20e1c2b10385043e087838d0635014e19a83af07620d1c029401f856e007a0aec2b30039041e004810d01e9035613880988047026c0114029830a02b200cc0db01ba00640ae8029020d007e143801e812b0254160807a81a7034c06a80ac839f073c06641d983e603320e7c8c30469073613088d0827b03fc049813d084101de1a98076838f0af40dd41c586a204d20e1c187065600d2023c28f008d070615482af00c9002e00588f2803f002c00f40e1801603820ddc00b05bd0676005819c80d70a4403541b383e600e6103808a801700e4005419780920f7202dc361046a22fc24b405581e608d201cc1b30016069402a80391246231400581a505ae0b4c0cb829d0376004c02d80b083770b4c03d82d7118a0b4c14e80b280ab06ec30583cb01ba0f3417283ad0c6e0154319831f121e052445388a9084a067c30b415b82b60ca20dfc10101ae237c049419985e60baa02ac1bb07a20f3416e82d7001604840938203065a0b940cc819700aa12a20dec011018506ee0d9800a837303ec0484119823223a20dbc91f010506ce01c83d10796083419b41b1848608c2028c04900a106be4938084835b074422141ab83960c5a0cdc38306f5064e12f809083230be4175406d860201b20c7c24306c106361218770827f098c09f418b84be032a0a2c145099d05fe148823482fb027c0e5825d00dd05ee0b4803e82c3074406c415f822600fa0adc483083d04f645b813c82af0f5406c4147848e027a09fc14b011104f607f80d6825f052c453411b86d2032a08cc2910139045e1c2835e81df03bc050410b819603ee467809e80a3019c02840f98486091c3ab40f78faa09143b040f3917e1072074c24501d103c6121809e81df22fc04f40e9813e039e46180cc81cb0efc1bb40e382ca23f2070c16b11e503360cf81b28177033405d40df833e06c206cc19f035d035e06d80e4819706840dd40c981b6039a063c4410825000621c8000818b11b420240bf88da100205ec46d07e9029e24680a6817312c421b40a9896602a205bc485092902d624283fe815f12b41f940ab8956124a054c47f0641029e2408320814311ec170400187c2000204fc1a3046502760d18236812f037407c409381ba03da048c1a10379023e06d8906811b05ac481407181b201c2039c0d900e5022e0d381ec80f7034c0644077835208ea03ac3c9114901be0d281c680db06940e24065835208f2030c1a9047d01660d381ee80a70f341de4047879e0e5201fc3cf072500ee1e78390806f0f2c1e04035879a0eea017c3cd077100b61e683b68053064c21e84a3085500960d382ea803706a4175400b80720f441e582dd05a60cdc108800b0036066c1a68299026e0544014401b801600e41e783cb05b60b4c1a788ab026d002e01c83cb07a2002c16e833705a608440d3820703362314309801b06a60a6409b823f00520254059401b8c12068416d82d304e6183402381bd005a113c1488058801700e41e583d101ba0b7419b82d30422069c10383cf05b62314005801b062a0bac46b80fd06960d4c31786310c5a189c01d827301ee109c214842308da10e4256846508fa126c20c80250262052401780750a02048407285fe805f0f34016837b052208bc1ad83570a9d009607e813901d6038c2ff401b8332065c17282f105de12a2005c2dd079600e41e8833705a6084446280dd040e0f3c1e6805306960d4c01d80250c5e18a4318862d070a002c0a480fb085210e423e849b05c20de400d83990af9002e314862f05b60b4c13981990262023c48e800a804b00e41e583d1066e081c16e82d30422014c1a98025029201bc0458034804b0b6c169803907960f4419b820705ba0844462805306a609cc04780250c46193c324806103a201b2012c3cb00720f4419b82dd05a60844103805306a6023c01d80dd004a00fc27d81b9089e114c256846d08ee109c07b80fd005e01dc032402585b60b4c01c83cb07a20cdc10382dd0422) (ReplayFast.packedGroup 6 0xa2414241e58346079208bc1a1014100ee01d811682670b94171838106c604ca0e0c2c300f50626023825681b30b6447b409f8312027a042c8e10892036404240ab863e1a9a01dc0ab01d500a610f80290075018602c834d03820182070c0e10261002e09a82090015094e1a8891103b604d20c0c00f05e502ee1528181017500b60c3802c82eb0ae414e417382e6009a01fc28f02ea00fa0c6c1a1031a062a120c2f905da0b5a111c28d044606ea11ac7a30f56097c3d340f781ee1f3c3fa824f0eb904261208235021209ea120c85d10ce091c3bb42358eee04243c24089914e100c04440d381262354048402981a600a20edc0d303b50066069801881c3034c07041bb81a606ea030c0d3069a23a41098061041e09a203cc15100f108ae0cf80cd819a0df407541ef8342000414041e5831a09e20eec2ed05c1071e0d381c586a607920d6c31f014106760cf8000832f03f40cb4077848201da0cbc1a101260234213409d834602720cac08d055d063645680e2813b02740c4c00108cd05ee042800108a90016002819682f300140ee4075800a01d2077c00501dd05de00282d282e300140d6416b800a22c20a9c00505fd01b6002806c829f00140a94141800a0f7a09bc00503dd04ae00283d6823700141e940f5800a0f6a019c005006503b600288b881d7001420f40a1800a0282071c00508490006002800081bb0cc41d640db83a602e206ac1a705bd034618188e481730014068408d800a0f72038c005058901a600980d480cb0bc407a402b866a23a2005c0d3001500160028291016200ac06d80dd00be01643de402b800a0a44059808d0055016e417880f03ea1b6201dc35300c900a612981c6803f053c03440198026007a002c03b01a60014014819c800b001401d80710172006402d40b9872e006406d80dd01a61e6401480ad033a0ab403782090f8e02e41a587bf02b2098c0758037053a038c0f1820d060a022a075c2b9056e038e27284e7073a135a05cc21d0236086a037c0d3069e01bc47d4071800a00ec00c80db01ba034c3e4891103b6071200cc0b901a6037404a821b026204d408e82e50696047c0ac808d033a038c0b3810700e208f406784c90982131426a84e1096e12ec0bc8189078a006204ac0d30129033e0678811102e091c3b340cf819e06343b640cf849e091441d40b981a6071404ac141001501be0ed81368077001415d80d301b6037403d808d00b606740058187024a086c0988135038a23ec16d87bf012a0d2c3e482110f8e1f141d984e509e60dc412f84f10f7600ec037817a80b7034c06d80dd041205341a5834f06a20d4c09887c50f8e1f243df813901c205bc3aa824700b608d41d9845f0f8602ac10a81170f810236069811d033a05040a6813080d30d4c099400580d2047403480d3000a05040ce4079869e04da002c13109b2034c034811d033a05a427583c7029a00ac261814102ce12f4265800502f2062406780b902ed00ae03d82cd0162047c015406981a601a42618079011a067426680db01ba04dc098834f06a205bc3e3821109d60dcc276408d80f20654069800b026101e606980db01ba025410f84e30f7e01e40ce8185016101e606d80dd029a053c3cc82630f8d01a606080b2800b001425c812b098e01e402b80d301b603740ce81230e1a01a4363405782d6015a03cc005097204ac26380eb0062015e0b2813080630474013c0d30339001625a822b09d204b4263803101da047c0388027000900c606d80dd006201c408a808d00ae05c426584bf097a01e43aa4031896a009c01880048457036c06e822b00e60cbc08f88e90f79050e1a5814302690a1617682ea838f0a140e3430580be02b217fc1a107b90066095801885eb069c478421585da0852037c2fd00dd08fe181823e85e7069c0024111848a1daa06cc1b301b103d6088800901e906e612f81b904ed0bae1a183128073238401c41b9840e06e20d5c8ad115202140d580928217090c085425988ce112c121825885d3112c233825885c30d3c17d802485bf0d3c4754075848a01d216ec2b9009b0d0c02642db81ba036c3e14075833e01d216bc343062d06ae07e81aa85ab093c08b42ab85560cb20bec24302f90b4e12181ee852b07f414a8058859711240eb42c7918e0b1a124c24504b104be09782630491026e17282e304e20e0203fc09b00fd056e14d815a85930a6c02c42c78202035a162c19f11950b06233844b02f90ace22488bf02fb05f406f40ef84c603ba158c247046906b60d081ac84cb0c7c3c041df849e09920b0c161051505fe13688cf03bd042612282430f2101d6465800103e6119c0bf805880bb01d4084805d092109fe0e8827e82c30744470844902c10abe21388a68477093c09d823a80fb04ec03e42a7853623a201cc1f300720212150c1d108aa112c0b0c08503660582145c101083a035a141c1d100d70914035428188aa119c128427f848a037a137c1d3048a09ba13ec1d3010909ee127889480470754082802284f3098404841ed84c207b40ef4277848a073a137c0df124e09b613080ca84d71cac18f872e838f23a410981c680fb0c7c03e425b84a6096a134c2690375099645b837d0156032406f830d06bd0966066822f0469095e17282e307020dfc14582bf04e9007e10688e9003e022a12ac3110701)))) (q (q (ReplayFast.packedGroup 6 0x244389870f039e04540498207041e082c38e8719035e074c0e8865f0e2e0a54176834301a206ea049c06d0e26024438f831f03e201bc38e4091838201b604881db00da1f7400c87e48123024403687bb00321ef2048c11904a601b404987db0fd61fbc3e68243019a056c33d807702ca049c10c87e901da037c0de83b3016e072c3f3818f06ba04e41c1813101220c62066c7cd04861b34024830100de1fb4097819f0f36046c231801306fa05f2049c06d0126049c00c87e10fc61f2c3ef83b3063e00cc07688db016e063c065c1390365024e03680190fc21f2c0c686ca8073064401c406d8232094c036406980d204da036c06f036a032c01c81db0126034c06c87d7100e202c4028243063e0334036820d0da606543cf40d984be03640ab821f03e103663ea87d90fa60664470814f0325034e3e787f50ff21fdc3f9831f0332238406986cf029e054401e867d032a1e72069c7f90fe60c7c3e780f70199024e17c81db024e0bb41a1804d040e042c07e80930f8e1f5c3fb81ab088a11841248762812706d40ed80d904be064c072845111b6118c04980d301e21ee2085c20f06860bb410a8241051a088c0fc82ab042503663df86cf00920362026c8e905ba013206cc34305da0be40d5812a8197076c06587ed043202843f288bf0fd6097c07887cc8197076c3f287ed036a1fac12f87cd0072042c06581cb0cf6057c16780d90099087e404831f1005053e103814f011506ce0f088a6817306cc05c420d83ce19fa0e0c20d0e2502ce05981c111d1039622a849b01c908663f7831f0fd107be13081ee83cb1cd418f8732831719c418f866c81cb097c0c980e5031502ae05586a883b31adc18f86b0831b08fc12c4177809205aa0a9c0050cad036e0e9821901b501de173800a808f01dc02340618532018207dc0a1048607640bb40d580020842035c04902a500e601c806b0fb6014c3f1831f0fbe1f2c01487dd0eb2091417487110002012409386ca80d701ac3f387cd03b61f940e8875b048a03ec03787ec80d700e402981db01aa20043fc87d903a201ac3b240d581aa04661a5800a81ab076c0b2811901aa1d7c0c6875c83c30524098418d81ee1d5c126876282330c7c08c816501aa049c0c687f10e2e1ff436881e10ffd063607b818d024a0a54013801d016202b414b807b029a04c409c81e503a202140d78497040e0b5413b87f683cb1f3c36487d70e1e0786024809e831b1fd43ea824d100d04663f987d30ff60bdc40181d101aa042c12f8804807300e43ed80290fba1f2c3ac80ed08c609141018069845e08aa01cc0390fce01a43f287cd03a206343f6821f00f21e6a034c7e700d21f3201cc0390142112403781e10fae1d8c13f87fe80db028445f82610232079201cc03900521fc2034c1d100d201b201cc0290071053e0f9814e807300e43e7406980d2037a12ac1d101bd07fe0fc808a83cf074c04280a082e7090c0b9404d806e01320efc7b3063e1ec20e1c31f10ad068602486f4825b04b43b540df8342037a0dec2cb0141052e059811d03cd00d60e18034825b04ec0ef405d825a0172068c2fb029501de17e80d0808f01dc023403f807e08520b9c0010581056e0d281bc81bb09040b9825680a7037416481ff0536056c153812300a509460248074847f01240004219836605ea106c0190e2107c608b81e1917e238412f82508373074c042419d833a0a8208ac245037103761a881e103e2045406e41e9800209620f0c16505e90656007819483af0234145415182a209f20d8c24503ad039610381cb01c906b600981a9856602820d1c13b02d5054645680e281a30d3c0a88271047e095406841a186fa03aa099c139010501de13881510266034201dc0770075067e03b8268833701dc131419980ee06b2002c077000905ae03b816a829f01dc0a7412b80ee04aa08dc077023503d603b80f4806701dc01940ed80ee03b2075c07701d5028603b80a081c701dc071400180ee0002022c0770089057e120815f04ad025e24c8096811b01dc04641878352071204bc19b012d05661a58198808f011c06840cd80ee07d406640cb83a6086204bc8ad1152032c0f4809680370bbc1a4801a81cb095c026838301c9052e1c581e1062502260a58088828301dc0a04035830e00d402c4103865a061c0ac407783b6067c0d181a10206067c03b410380322132014c29900510276024809c82030404081825d020a204a00cc20d11d20a5c106808b003206c20fec16501a907e60fe81f9037506c603d830480e3091403840e78486039c0d8425d81fe040a04dc38d0226085203bc1a310a9011e0a8804680d3097403b404780d2011c04d409f84be091c04f421184be0a020cac00705e50596172800a822b061c19581288123059408a40898112068410884550122018c0ca421191b6229a0bac211015a02cc15681748427084c02c81fd037509a602480f484c703d405a807e81930414064417b834205ea02ac24700a9082617c820884af0be41424235883a023a10fc26100d9027e0d1809e843b0af415f833681a71f8406987c4843708d410d882704c220f210dc26304ce207a080c1030d1e040434041db843a076c10d40d1834a03420b8c6c500921c2a02ac055011d00e60cf81d102e200e4050405d86160172081c6790fa2040c3dc4209850e) (q (ReplayFast.packedGroup 6 0x1dc00c808b11d20aa410282d1044a08a41138337030204740138037021a0304087800302da059c0c48106804b05ec0d7813f02fe204200ec829063e208a00dc2530d0e0c7c344400583b6025403b8025003a001400c801b063e00e40d38253025206fc01a81830056012c3bd86c10f0a1e2402481eb03de1d4403c800b026204243c982e50292097c04b84610461012e00d8005003a02540948185063e012a015c2910056058a025c183012a00e408c80b102620a440a488a7084e108445f88b7011e219c1018894804b025400e800500360c7c01c81a704a61c1c0ed8077046604a40df81850e9207ac3a58055052202c2002c1db00de012c01281a7000a088400e801b063e013418f801910a101363d7808910d1012e012801b063e00743994025834e001411080b302ca001400e806f00360c7c01282ad00ee07ec00c8095007204d409181bf0376017c013808b065e012c089838f0629012e3c4888f10ee045444e4025800a069c1108135015900760028253004a00fc00e8019012a00e40d381db00ee05640df884f10b6218439880490eea027c0378862803b094c04a8005007e049c00d8039034e012c0b081db00ee056402b878300de1e2c3c6825f026a049414a8037003a00bc0588163009a039a02bc06f012a069c00281db00ee056401c804b02c2094c01f8127003203c409d824f024a0a5400e80b1036e01360f9804d0115012e1298005004a076c01f8019012a00e40d38077009601240eb887302b207a443c404d82ca0cbc081404b80ee006404a8039034e1ce439b8159058e096439d403f8096026c036402583b6025400c81270072009401f86eb009a1bb41458449117e092435e404d800a07f4129804a807f009404a8127000a07f401c825302c200fc37b804b824a01340138113021500fe01280950072049c0b081fd01021bec08a86be804b006c18f8095024e059403b802503fa00e40d382530dc60d2c06f8135024a0a5401b802f02c6015435d4005812a00e401f801900360c7c002869d02c21a42002c095007200fc1458127000a05840254005812a00fc093803900320014145403f807e006400d831f034e015c34c869d038a1a6a040c0950072049406e81cb010a107421381330365015e01f801b063e015c09380290d4d015e01f805703b61a9202bc03f04a6076c05586690cb2012434680b90396065c12040058caa0014332404b811a198c0248652807f00fc04a801900360c7c01c825300961a7435582c7042201bc0ec404b807e025403b8019003600e40d38253024e056409a8125052a01bc01b802f02c606fc356869b0cd6196c12f809c807f094c01f81dd024a01340138057021500fe01f801b063e19d201fc01904a600fc0c5866503ba198c08a866e807f00fc03a807700360c7c0d381eb00960774348404b803203d4231807501b100fe024803f0096049c329404b80360c7c348403f8032006c18f806f007e045432a81270d3900fe32e81270d61006e00c8253007e012c34f869700361aa408a80a28037025412980390032012c34f803f01a20be434b801b0d6a08ec0e386b28097020400c825310a602040258099012a00e4129806f014e08441638864814f0204129886c8103012c01f8099012a00e400c8253048a0ba4163812f022a01bc450404b813201dc01f8019034e0204122827700ea081c02581eb04a621f43a681ed00920312040c09900ee094c0a7804b807e025401c82470276054405f88bf0102051c158829f056a0a4c2358469018e029c191804b017603341b04151812a00e411a803e829f069c0f5886a818b1edc11087008133094c0628099012a00e401f8253005204640d18898818b00a43a340998032094c02481a70132088401486f8813300a43da887500de226c044c267011100fe129803f03b61e1a01fc253012a054c36181510cee003c00c877d0072069c116804b029e01dc0ac81610f1e077401f80c5024a02640a6802682a7094c33b819502a3094c3bc8151012a094c01c81a702c2054c03b87530f1e09840f581570f2902b603d80ac82a7094c014878682a30064129877c829f094c3bc40d18d2e0584357404b809608b400c825301a21cf43be86ef10a6094443a40d1834e094c03b803901a2053c44b885f0f0e08ec0b0889903d6224a068c1a704a6034437f86c30476058438081eb0df9053e0378253029e079438481150e9d053e129804901aa21b403a8796814701bc35b404184ca1dfa01fc0a302be010401f414b80321da20a2c2fd034a07aa09fc18102e104de024872a826b083c14b88e8825f094c43d412b90720c7c41f40b9817205ea078c89f01e2224208dc095007103de173813481e321e408a888280d71b6c035872681cb1b5c024872281bf1b9c0ac86e4819b08e404740c586860be4104821d04e503060868144812b094c090811f01da047c06680e50296030408e806f004e024c04a80df0262109c0a680c5027e077a066c1db01be22a406680e281db04740a58027012a04c40a680b3052e01ea072c03311b6037e453809503c10366349868b01f21a52069c1c310b10346374831f0dc9033643f831f110102de0a986668127223418f8886812321bc18f887080db0494013403980da00e40ed87148073094c0368093012206d401c8712812701b4381871b048e) (ReplayFast.packedGroup 5 0x2bc0018127004a0c8c00c802d00561b8405488290092019c028804f08ba06e40108217054607da016c0250006007414a812500520464036802f029a0384067823d0a4a0e8429d401d8006049c0008027004a002408280ff01fa000400b8019026a00b439488210dba0404024801c805b000c17683430482134c085828d03fd00ae000802701ae107401280190e7a06e439a4025800a0092013c009007100960048039000604940938027029a1c94098813902d6012436c401d81b6000200dc831105a203c419824b10390026090800384a6000c002813500320074014811900de04ac01b8007005a00e400d800900aa003c0b1884a80370014424831f1089001e08f80ec800b046c09e80008007094c0018001012a04f410c4003906a0c7c417400184a60004003831f106a025401c80050006002c08c806f06a6222c04988810082003e04780f301f1001e001800104a622244178095007201040ed887f023201bc016817502c60154442400584a600040018091000a034c129800100060c7c11b86a10022076c43f8301034a030c379804902e60464442400584a6000c0008091046e076c0d286a31102222400880d30186068437a81f500e20102001c1210072000c00087250232049c41886d90092068c3b54003800202540018127007206fc39f86f100920234002400380da000c089821502de05a40984003824e000c04a80390002199c32b80b70092001621380cb02d5000e341800184a60014001800103b604aa000c253000a000c00c801d045a09ac00d8001034e001c1108135001e098408c806f0166078c03d8291047a033c28a80630399003e3d6831f0f51001e007800304a6001400c801d0002006c00381a703de01d446087a0801f000c129800500131dbc18f87728007049c000c00303b6001412980010db61a144088019007e1c9c40f883700920672000c005001219cc0048003000a094c01f800f0002001401280490e09009600286b88003069c000825902960354150884302ba2102007c0050ecd002600480050ca2198402480750d0100261298003007e001400c8009101a039403a40098012003c0248721022a01bc396400f8daa0a0c36e400980ea035403788188007076c00280030dbe20e409b876f00ea2052001c253000a076c135831f0dc2012441f8019003a000c01c817703de035409c87ad0392212a001c0050036002400180c10061000e00281db04a6006c00c801d0056081c012820b00e6083c01881cb0012055408680430006003c052816d02ce09d412d80cf00ca041c1978189043614e402e85a8804b0024012811d004e0304067402b8012))) (q (q (ReplayFast.packedGroup 4 0x408b40138012004c00c882480270004014883b03e201bc4234011800207c2004c01b101e004400487bd0222005400988310ed604ec00e80170d0601fc05a841b0105005e00b8014802700440a280148023000401087bd105a0284224876b048a06c40118683103a00440d4801306061e9407788328047000412a882c80430464000882d106204b4075401d80020bf400e87a48013047c004401f800200ca00bc0170ed5002636c880f03b620ac00480490242016c038876a803b09140d640138026050c41840138026006e0ed882a802700041aa880f105a090c00e81c90036004c07b81a8803b000409c803b1066011c12a881c800700240248002802f00040ed882b0022203c12283010351005640e8111000205e40378832801b000407140098e4a1c840ed87270e0a091400081db00d21c9a002c0010089000e0a08001800a007400c8001002e002400a82f3001a000a002c003024200143b58005003a000c00087a50f7a007c40e81a503b60c040ac882b0e4a20c4123813b0336012409386d8803f001400e87a50006000400f882d030e20ac137880e803f007400287a50002000c0ea8023015e0fc420c844d019209b4100813900da20ac00f8832801b049c006401d804a00740048052803b00140008027003a035c20e80bd0832) (ReplayFast.packedGroup 2 0x4c0078766801b002400680030dc1003600680191051003640d800d002e1a22006c15b105206543d6800d103600441b78061107e09843b980e903e6006c02c4011909600f41038011010e20fa00cc0190011007600c881e801b22b400640018002004a00dc29b00de212a000c00101f5005e00081e6802b)) (q (ReplayFast.packedGroup 1 0x3400186db023e1efc0038839023201f40094007800200a400e800100520054093806a8003001c005834b0001001e00380390032203403781191032) (ReplayFast.packedGroup 0 0x18001003e001446d80ca8007046c000c00900520004408876d04a6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15205 : (runProg 6 (evenMask 217) (s15205,get4 s15205 0) p15205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h57 h69 h74 h77 h85 h89 h98 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u77 (R u65 Z449 65) 77) 89)
  have u13 := (R u77 Z618 77)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u93 := (R u89 (R u85 (R u77 Z1509 77) 85) 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u86 := (R (R (R u85 (R (R Z1093 u69 69) u81 81) 85) u93 93) u117 117)
  have u87 := (R (R (R u85 (R (R Z1094 u69 69) u81 81) 85) u93 93) u117 117)
  have u22 := (R u86 Z1095 86)
  have u23 := (R u87 Z1148 87)
  have u88 := (R u119 (R u87 (R u85 Z1178 85) 87) 119)
  have u83 := (R u119 (R u87 (R u85 Z1187 85) 87) 119)
  have u95 := (R u119 (R u87 (R u85 Z1189 85) 87) 119)
  have u71 := (R u119 (R u87 (R u85 Z1190 85) 87) 119)
  have good : Claims4 f s15205 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z7556,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,Z1960,Z3418,Z6376⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z7802 u37 37),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R u48 Z2259 48),Z3806,(R (R Z6808 u83 83) u98 98)⟩,⟨Z993,(R u119 (R u113 Z2613 113) 119),Z5001,Z7035⟩,⟨(R u32 Z1535 32),Z3049,Z5760,(R (R Z7271 u37 37) u74 74)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z7599 u83 83),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u112 Z2058 112),Z3498,(R Z6564 u98 98)⟩,⟨⟨Z591,Z7842,Z591,Z591⟩,(R u48 Z2361 48),Z3860,(R Z6858 u37 37)⟩,⟨(R u86 (R u85 Z1128 85) 86),(R (R (R Z2705 u21 21) u37 37) u55 55),Z5362,(R (R (R Z7097 u71 71) u83 83) u98 98)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3114,Z5816,(R (R Z7322 u83 83) u98 98)⟩⟩,⟨⟨⟨Z187,(R Z7620 u83 83),Z187,Z187⟩,Z2136,Z3620,Z6652⟩,⟨Z724,(R u112 Z2434 112),Z4225,(R Z6912 u74 74)⟩,⟨(R u89 Z1335 89),Z2866,Z5413,(R (R Z7147 u37 37) u71 71)⟩,⟨Z1800,(R Z3260 u95 95),Z5872,(R Z7495 u83 83)⟩⟩,⟨⟨⟨Z309,(R Z7756 u98 98),Z309,Z309⟩,Z2204,Z3699,(R (R Z6735 u71 71) u83 83)⟩,⟨(R (R Z904 u2 2) u22 22),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z4665,(R Z6970 u83 83)⟩,⟨(R u32 Z1432 32),(R (R Z2971 u50 50) u57 57),Z5697,(R Z7212 u74 74)⟩,⟨Z1864,Z3327,(R Z6116 u71 71),Z7536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z7565,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1995,Z3434,(R Z6416 u83 83)⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z7811 u37 37),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R u112 Z2274 112),Z3828,(R Z6817 u83 83)⟩,⟨Z1014,Z2646,Z5137,(R (R Z7052 u71 71) u74 74)⟩,⟨(R u32 Z1575 32),Z3078,Z5775,(R Z7278 u74 74)⟩⟩,⟨⟨⟨Z174,(R Z7604 u83 83),Z174,Z174⟩,(R u112 Z2071 112),Z3506,Z6580⟩,⟨Z616,(R u112 Z2376 112),Z3864,Z6868⟩,⟨(R (R u86 Z1147 86) u88 88),(R (R Z2759 u22 22) u50 50),(R Z5370 u93 93),(R (R Z7101 u71 71) u83 83)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3121,Z5839,(R Z7327 u83 83)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z7631 u83 83),(R u1 Z195 1),(R u1 Z195 1)⟩,Z2153,Z3639,Z6672⟩,⟨(R (R Z775 u71 71) u95 95),(R u48 Z2462 48),Z4441,(R Z6949 u98 98)⟩,⟨Z1360,(R u113 Z2927 113),Z5417,(R Z7158 u71 71)⟩,⟨Z1817,(R u48 (R u32 Z3284 32) 48),(R Z5964 u74 74),(R Z7500 u83 83)⟩⟩,⟨⟨⟨Z356,(R Z7761 u98 98),Z356,Z356⟩,Z2218,Z3738,(R Z6741 u71 71)⟩,⟨(R (R (R Z908 u2 2) u22 22) u50 50),(R u113 Z2513 113),Z4693,(R Z7000 u98 98)⟩,⟨(R u96 Z1446 96),Z2994,Z5707,(R (R Z7218 u74 74) u83 83)⟩,⟨(R Z1870 u98 98),Z3335,(R (R Z6196 u74 74) u98 98),(R Z7541 u37 37)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z7590 u83 83) u98 98),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z2025 u71 71),Z3452,(R Z6444 u83 83)⟩,⟨⟨Z548,Z7820,Z548,Z548⟩,Z2295,Z3832,(R Z6843 u98 98)⟩,⟨Z1031,Z2668,Z5257,(R Z7086 u71 71)⟩,⟨(R u32 Z1636 32),Z3100,Z5784,(R Z7284 u74 74)⟩⟩,⟨⟨⟨Z179,(R (R Z7609 u37 37) u83 83),Z179,Z179⟩,(R Z2105 u9 9),Z3515,Z6600⟩,⟨(R (R u77 (R (R Z669 u69 69) u73 73) 77) u93 93),(R u112 Z2388 112),Z3875,Z6876⟩,⟨(R (R u89 (R (R Z1301 u73 73) u81 81) 89) u93 93),(R u119 (R u87 Z2831 87) 119),Z5381,(R (R Z7131 u71 71) u98 98)⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R Z3157 u93 93) u117 117),Z5856,(R Z7372 u37 37)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u22 22),(R Z7736 u98 98),(R (R Z270 u2 2) u22 22),(R (R Z270 u2 2) u22 22)⟩,(R Z2183 u98 98),Z3647,(R Z6718 u83 83)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2474 112),Z4511,Z6953⟩,⟨(R u89 Z1402 89),(R u113 (R u89 Z2937 89) 113),Z5649,(R Z7183 u74 74)⟩,⟨Z1821,(R u112 (R u96 Z3310 96) 112),Z6012,(R Z7525 u98 98)⟩⟩,⟨⟨⟨(R (R Z400 u71 71) u88 88),(R Z7775 u37 37),(R (R Z400 u71 71) u88 88),(R (R Z400 u71 71) u88 88)⟩,Z2235,Z3763,(R Z6747 u71 71)⟩,⟨(R u86 Z926 86),(R u113 Z2552 113),Z4721,(R Z7010 u37 37)⟩,⟨(R u96 Z1456 96),Z3005,(R Z5724 u93 93),(R (R Z7224 u74 74) u83 83)⟩,⟨(R (R Z1923 u69 69) u117 117),Z3351,(R Z6224 u74 74),Z7546⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z7595 u83 83) u98 98),Z158,Z158⟩,(R u48 Z2044 48),Z3489,(R Z6544 u98 98)⟩,⟨⟨(R Z562 u73 73),Z7831,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u77 Z2339 77),Z3852,Z6849⟩,⟨(R (R Z1040 u83 83) u88 88),Z2678,Z5312,(R Z7090 u71 71)⟩,⟨(R u96 Z1654 96),Z3107,Z5788,(R Z7307 u83 83)⟩⟩,⟨⟨⟨Z183,(R Z7613 u83 83),Z183,Z183⟩,Z2110,Z3613,Z6632⟩,⟨(R Z694 u13 13),(R u112 Z2430 112),Z4029,(R (R Z6904 u74 74) u83 83)⟩,⟨Z1307,(R Z2861 u55 55),Z5397,(R Z7139 u71 71)⟩,⟨(R (R Z1788 u3 3) u51 51),Z3207,Z5865,(R (R Z7491 u83 83) u98 98)⟩⟩,⟨⟨⟨(R u86 Z289 86),(R (R Z7747 u37 37) u98 98),(R u86 Z289 86),(R u86 Z289 86)⟩,(R (R Z2187 u74 74) u98 98),Z3658,Z6724⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2481 112),(R Z4533 u93 93),(R (R Z6963 u37 37) u83 83)⟩,⟨(R u32 Z1425 32),Z2959,Z5669,(R Z7206 u74 74)⟩,⟨Z1843,Z3320,Z6080,(R Z7530 u98 98)⟩⟩,⟨⟨⟨Z471,Z7784,Z471,Z471⟩,Z2240,Z3771,(R Z6796 u98 98)⟩,⟨(R (R Z960 u3 3) u51 51),(R u119 (R u113 Z2602 113) 119),Z4862,Z7021⟩,⟨(R u32 Z1520 32),(R (R Z3021 u51 51) u57 57),(R Z5747 u93 93),(R (R Z7256 u74 74) u98 98)⟩,⟨Z1953,Z3394,Z6272,Z7551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z7558,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1972 u98 98),Z3427,Z6380⟩,⟨⟨Z512,(R Z7805 u37 37),Z512,Z512⟩,(R u48 Z2261 48),Z3810,(R (R Z6810 u37 37) u83 83)⟩,⟨Z999,(R u113 Z2615 113),Z5028,(R (R Z7039 u71 71) u74 74)⟩,⟨(R u96 (R u86 Z1556 86) 96),Z3052,Z5762,(R Z7272 u74 74)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z7600 u83 83),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u112 Z2061 112),Z3500,(R Z6568 u98 98)⟩,⟨Z600,(R u48 Z2363 48),Z3861,(R Z6862 u37 37)⟩,⟨(R u86 (R u85 Z1129 85) 86),Z2734,(R Z5363 u93 93),(R (R Z7098 u71 71) u83 83)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3115,Z5832,(R Z7323 u83 83)⟩⟩,⟨⟨⟨Z190,(R Z7621 u83 83),Z190,Z190⟩,Z2144,Z3632,Z6656⟩,⟨Z741,(R u112 Z2436 112),Z4233,(R Z6916 u74 74)⟩,⟨(R u89 Z1342 89),(R u119 Z2867 119),Z5414,(R (R Z7151 u37 37) u71 71)⟩,⟨Z1809,Z3264,Z5874,(R Z7496 u83 83)⟩⟩,⟨⟨⟨Z315,(R Z7757 u98 98),Z315,Z315⟩,Z2205,Z3703,(R (R Z6738 u71 71) u98 98)⟩,⟨(R (R Z905 u22 22) u50 50),(R u113 Z2506 113),Z4673,(R Z6994 u98 98)⟩,⟨(R u96 Z1440 96),Z2987,Z5702,(R Z7213 u74 74)⟩,⟨(R Z1865 u98 98),Z3328,(R Z6148 u71 71),Z7538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z7566,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u119 Z2006 119),Z3436,(R (R Z6420 u37 37) u83 83)⟩,⟨⟨Z545,(R Z7816 u37 37),Z545,Z545⟩,(R u112 Z2275 112),Z3829,(R Z6839 u98 98)⟩,⟨Z1015,Z2647,Z5164,(R (R Z7055 u71 71) u83 83)⟩,⟨(R u32 Z1576 32),Z3086,Z5776,(R Z7280 u74 74)⟩⟩,⟨⟨⟨Z175,(R (R Z7605 u37 37) u83 83),Z175,Z175⟩,(R u112 Z2076 112),Z3510,Z6584⟩,⟨(R Z617 u74 74),(R u112 Z2377 112),Z3866,Z6869⟩,⟨(R u32 Z1218 32),(R u86 Z2780 86),Z5374,(R (R Z7102 u71 71) u83 83)⟩,⟨Z1723,Z3125,Z5849,(R Z7330 u83 83)⟩⟩,⟨⟨⟨Z247,(R Z7632 u83 83),Z247,Z247⟩,Z2154,Z3641,Z6680⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2471 48),Z4449,Z6950⟩,⟨Z1380,(R u113 (R u89 Z2928 89) 113),Z5597,(R Z7164 u71 71)⟩,⟨Z1818,(R u112 (R u96 Z3300 96) 112),(R Z5992 u98 98),(R Z7522 u98 98)⟩⟩,⟨⟨⟨Z359,(R Z7767 u98 98),Z359,Z359⟩,Z2224,Z3741,(R Z6742 u71 71)⟩,⟨(R u86 Z920 86),(R (R u113 (R Z2521 u81 81) 113) u117 117),Z4697,Z7002⟩,⟨(R u96 Z1450 96),Z2995,(R Z5711 u93 93),(R (R (R Z7219 u37 37) u74 74) u83 83)⟩,⟨Z1899,Z3337,(R Z6208 u74 74),(R Z7543 u37 37)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),(R (R Z7591 u83 83) u98 98),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u48 Z2038 48),Z3458,(R Z6448 u83 83)⟩,⟨⟨Z555,Z7822,Z555,Z555⟩,(R (R Z2319 u13 13) u37 37),Z3842,(R Z6845 u98 98)⟩,⟨Z1035,Z2675,Z5284,(R (R Z7087 u37 37) u71 71)⟩,⟨(R u32 Z1642 32),Z3101,Z5785,(R Z7285 u74 74)⟩⟩,⟨⟨⟨Z180,(R (R Z7610 u37 37) u83 83),Z180,Z180⟩,(R (R Z2107 u9 9) u57 57),Z3564,(R Z6612 u37 37)⟩,⟨(R (R u77 (R (R Z670 u69 69) u73 73) 77) u93 93),(R u112 Z2389 112),Z3881,Z6877⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u119 (R u87 Z2832 87) 119),Z5389,(R (R Z7132 u71 71) u98 98)⟩,⟨(R (R Z1737 u2 2) u50 50),Z3163,Z5857,(R Z7376 u37 37)⟩⟩,⟨⟨⟨Z284,(R Z7740 u98 98),Z284,Z284⟩,(R (R Z2184 u74 74) u98 98),Z3649,(R Z6721 u98 98)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2475 112),Z4512,Z6957⟩,⟨(R (R Z1411 u83 83) u95 95),(R u113 (R u89 Z2939 89) 113),Z5652,(R Z7187 u74 74)⟩,⟨Z1822,Z3317,Z6020,(R Z7526 u98 98)⟩⟩,⟨⟨⟨(R (R Z403 u71 71) u88 88),Z7776,(R (R Z403 u71 71) u88 88),(R (R Z403 u71 71) u88 88)⟩,Z2236,Z3764,(R (R Z6751 u74 74) u83 83)⟩,⟨(R u86 Z927 86),(R u113 Z2553 113),Z4729,(R Z7011 u37 37)⟩,⟨(R u96 Z1457 96),Z3006,(R Z5738 u93 93),(R (R Z7226 u74 74) u83 83)⟩,⟨Z1924,Z3352,(R Z6228 u74 74),Z7547⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z7596 u83 83) u98 98),Z159,Z159⟩,(R u48 Z2047 48),Z3493,(R Z6548 u98 98)⟩,⟨⟨Z567,Z7832,Z567,Z567⟩,(R u77 Z2341 77),Z3857,Z6850⟩,⟨(R Z1041 u88 88),Z2679,Z5353,(R Z7092 u71 71)⟩,⟨(R u96 Z1657 96),Z3108,Z5801,(R Z7312 u37 37)⟩⟩,⟨⟨⟨Z184,(R Z7615 u83 83),Z184,Z184⟩,(R Z2133 u73 73),Z3615,Z6636⟩,⟨(R Z695 u13 13),(R u112 Z2431 112),Z4093,(R (R Z6907 u74 74) u98 98)⟩,⟨Z1327,(R Z2862 u55 55),Z5401,(R Z7142 u71 71)⟩,⟨(R (R Z1789 u3 3) u51 51),Z3208,Z5869,(R Z7492 u83 83)⟩⟩,⟨⟨⟨(R u86 Z290 86),(R Z7748 u98 98),(R u86 Z290 86),(R u86 Z290 86)⟩,(R (R Z2188 u74 74) u98 98),Z3660,Z6725⟩,⟨(R u49 (R u1 Z840 1) 49),(R u112 Z2482 112),Z4617,(R Z6964 u83 83)⟩,⟨(R u32 Z1426 32),Z2962,Z5671,(R (R Z7207 u37 37) u74 74)⟩,⟨Z1844,Z3323,Z6084,(R Z7531 u37 37)⟩⟩,⟨⟨⟨Z472,Z7786,Z472,Z472⟩,Z2241,Z3773,(R Z6798 u37 37)⟩,⟨(R (R (R Z962 u3 3) u23 23) u51 51),(R u113 Z2603 113),Z4875,Z7025⟩,⟨(R u32 Z1523 32),(R (R Z3023 u51 51) u57 57),(R Z5749 u93 93),(R Z7260 u74 74)⟩,⟨Z1954,Z3397,Z6276,Z7552⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z7559,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,(R Z1976 u98 98),Z3428,Z6392⟩,⟨⟨Z519,(R Z7809 u37 37),Z519,Z519⟩,(R u112 Z2269 112),Z3823,(R Z6811 u83 83)⟩,⟨Z1005,Z2628,Z5053,(R (R (R Z7040 u71 71) u74 74) u83 83)⟩,⟨(R u96 (R u86 Z1559 86) 96),Z3054,Z5764,(R Z7273 u74 74)⟩⟩,⟨⟨⟨Z172,(R Z7602 u83 83),Z172,Z172⟩,(R u112 Z2067 112),Z3503,(R Z6572 u37 37)⟩,⟨Z611,(R u48 Z2364 48),Z3862,Z6863⟩,⟨(R u86 (R u85 Z1130 85) 86),Z2742,(R Z5366 u93 93),(R (R (R Z7099 u37 37) u71 71) u83 83)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3119,Z5834,(R (R Z7324 u37 37) u83 83)⟩⟩,⟨⟨⟨Z192,(R Z7624 u83 83),Z192,Z192⟩,Z2145,Z3633,Z6664⟩,⟨Z742,(R u112 Z2437 112),Z4285,(R Z6919 u83 83)⟩,⟨Z1348,(R u113 Z2921 113),Z5415,(R Z7153 u71 71)⟩,⟨Z1814,(R u48 (R u32 Z3280 32) 48),Z5956,(R Z7498 u83 83)⟩⟩,⟨⟨⟨Z353,(R Z7758 u98 98),Z353,Z353⟩,Z2206,Z3704,(R Z6739 u71 71)⟩,⟨(R (R (R Z906 u2 2) u22 22) u50 50),(R u113 Z2508 113),Z4685,(R Z6996 u98 98)⟩,⟨(R u96 Z1444 96),Z2992,Z5704,(R Z7214 u74 74)⟩,⟨(R Z1866 u98 98),Z3331,(R Z6160 u71 71),(R Z7539 u37 37)⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R Z7588 u83 83) u98 98),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,(R u119 Z2015 119),Z3437,(R Z6424 u83 83)⟩,⟨⟨Z546,(R Z7817 u37 37),Z546,Z546⟩,(R u112 Z2285 112),Z3830,(R Z6841 u98 98)⟩,⟨Z1029,Z2648,Z5189,(R (R Z7082 u71 71) u83 83)⟩,⟨(R u32 Z1578 32),Z3087,Z5777,(R Z7281 u74 74)⟩⟩,⟨⟨⟨Z176,(R (R Z7606 u37 37) u83 83),Z176,Z176⟩,Z2083,Z3512,Z6592⟩,⟨(R (R u77 (R (R Z665 u69 69) u73 73) 77) u93 93),(R u112 Z2378 112),Z3868,Z6872⟩,⟨(R u32 Z1219 32),(R Z2781 u117 117),Z5376,(R (R Z7105 u71 71) u83 83)⟩,⟨(R Z1733 u50 50),(R (R Z3153 u93 93) u117 117),Z5852,(R Z7331 u83 83)⟩⟩,⟨⟨⟨Z262,(R Z7734 u98 98),Z262,Z262⟩,Z2155,Z3642,Z6684⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2472 112),Z4493,(R Z6951 u37 37)⟩,⟨(R u89 Z1389 89),(R u113 Z2933 113),Z5624,(R Z7171 u71 71)⟩,⟨Z1819,(R u112 (R u96 Z3306 96) 112),Z5996,(R (R Z7523 u37 37) u98 98)⟩⟩,⟨⟨⟨Z378,(R Z7768 u98 98),Z378,Z378⟩,Z2229,Z3756,(R Z6743 u71 71)⟩,⟨(R u86 Z921 86),(R u113 Z2549 113),Z4705,Z7003⟩,⟨(R u96 Z1451 96),Z2998,(R Z5713 u93 93),(R (R Z7220 u74 74) u83 83)⟩,⟨(R (R Z1920 u69 69) u117 117),Z3339,(R Z6212 u74 74),(R Z7544 u37 37)⟩⟩⟩,⟨⟨⟨⟨(R (R Z139 u71 71) u83 83),(R (R Z7592 u83 83) u98 98),(R (R Z139 u71 71) u83 83),(R (R Z139 u71 71) u83 83)⟩,(R u48 Z2039 48),Z3462,(R Z6536 u98 98)⟩,⟨⟨Z557,Z7824,Z557,Z557⟩,(R u77 Z2330 77),Z3847,(R Z6846 u98 98)⟩,⟨(R (R Z1036 u83 83) u88 88),Z2676,Z5292,(R Z7088 u71 71)⟩,⟨(R u96 Z1648 96),Z3104,Z5786,(R Z7291 u74 74)⟩⟩,⟨⟨⟨Z181,(R (R Z7611 u37 37) u83 83),Z181,Z181⟩,(R (R Z2108 u9 9) u57 57),Z3589,(R Z6624 u37 37)⟩,⟨Z671,(R u48 Z2402 48),Z3954,Z6882⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u93 93),(R u119 (R u87 Z2833 87) 119),Z5393,(R (R Z7136 u71 71) u98 98)⟩,⟨Z1765,Z3184,Z5859,Z7382⟩⟩,⟨⟨⟨(R u86 Z285 86),(R (R Z7741 u37 37) u98 98),(R u86 Z285 86),(R u86 Z285 86)⟩,(R Z2185 u74 74),Z3651,Z6722⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2477 112),(R Z4525 u93 93),(R (R Z6961 u83 83) u98 98)⟩,⟨Z1413,Z2946,Z5666,(R (R Z7202 u74 74) u83 83)⟩,⟨Z1828,Z3318,(R Z6036 u74 74),(R Z7528 u98 98)⟩⟩,⟨⟨⟨(R (R Z404 u71 71) u88 88),Z7781,(R (R Z404 u71 71) u88 88),(R (R Z404 u71 71) u88 88)⟩,Z2237,Z3765,(R Z6759 u74 74)⟩,⟨(R Z933 u81 81),(R u113 Z2557 113),Z4732,(R Z7015 u37 37)⟩,⟨(R u96 Z1458 96),Z3018,(R Z5741 u93 93),(R (R Z7251 u74 74) u98 98)⟩,⟨Z1943,Z3378,Z6240,Z7549⟩⟩⟩,⟨⟨⟨⟨Z160,(R (R Z7597 u37 37) u83 83),Z160,Z160⟩,(R u48 Z2048 48),Z3495,(R Z6552 u98 98)⟩,⟨⟨Z588,Z7835,Z588,Z588⟩,Z2342,Z3858,Z6851⟩,⟨(R u86 (R u85 Z1126 85) 86),Z2680,Z5359,(R Z7093 u71 71)⟩,⟨(R u96 (R (R Z1658 u88 88) u95 95) 96),Z3109,Z5813,Z7313⟩⟩,⟨⟨⟨Z185,(R Z7616 u83 83),Z185,Z185⟩,(R Z2134 u73 73),Z3616,Z6644⟩,⟨Z697,(R u112 Z2432 112),Z4101,(R Z6908 u74 74)⟩,⟨(R Z1329 u25 25),(R Z2864 u55 55),Z5404,(R Z7144 u71 71)⟩,⟨(R (R Z1791 u3 3) u51 51),Z3210,Z5870,(R (R Z7493 u37 37) u83 83)⟩⟩,⟨⟨⟨(R u86 Z292 86),(R Z7749 u98 98),(R u86 Z292 86),(R u86 Z292 86)⟩,Z2189,Z3671,Z6729⟩,⟨(R u49 (R u1 Z846 1) 49),(R u112 Z2484 112),Z4619,(R Z6965 u83 83)⟩,⟨(R u32 Z1430 32),(R (R Z2967 u50 50) u57 57),Z5679,(R Z7208 u74 74)⟩,⟨Z1852,Z3325,(R (R Z6104 u71 71) u74 74),Z7532⟩⟩,⟨⟨⟨Z475,Z7795,Z475,Z475⟩,(R u48 Z2248 48),Z3774,Z6799⟩,⟨Z989,(R u113 Z2604 113),Z4900,Z7026⟩,⟨(R u32 Z1531 32),Z3046,(R Z5750 u93 93),(R Z7264 u74 74)⟩,⟨Z1958,Z3399,Z6288,Z7554⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z7564,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1977,Z3433,Z6396⟩,⟨⟨Z522,(R Z7810 u37 37),Z522,Z522⟩,(R u112 Z2273 112),Z3827,(R Z6813 u83 83)⟩,⟨Z1010,Z2645,Z5056,(R (R Z7048 u71 71) u74 74)⟩,⟨(R u96 (R u86 Z1560 86) 96),Z3077,Z5765,(R Z7277 u74 74)⟩⟩,⟨⟨⟨Z173,(R Z7603 u83 83),Z173,Z173⟩,(R u112 Z2070 112),Z3505,Z6576⟩,⟨(R Z614 u74 74),(R u112 Z2375 112),Z3863,Z6864⟩,⟨(R u86 (R u85 Z1131 85) 86),Z2748,(R Z5369 u93 93),(R (R Z7100 u71 71) u83 83)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3120,Z5837,(R Z7325 u83 83)⟩⟩,⟨⟨⟨Z193,(R Z7630 u83 83),Z193,Z193⟩,Z2146,Z3637,Z6668⟩,⟨Z749,(R u48 Z2457 48),Z4293,(R Z6946 u83 83)⟩,⟨(R Z1359 u74 74),(R u113 Z2924 113),Z5416,(R Z7157 u71 71)⟩,⟨Z1815,(R u48 (R u32 Z3283 32) 48),(R Z5960 u71 71),(R Z7499 u83 83)⟩⟩,⟨⟨⟨Z354,(R Z7760 u98 98),Z354,Z354⟩,Z2209,Z3706,(R (R Z6740 u37 37) u71 71)⟩,⟨(R (R Z907 u2 2) u50 50),(R u113 Z2512 113),Z4689,(R Z6998 u98 98)⟩,⟨(R u96 Z1445 96),Z2993,Z5706,(R (R (R Z7217 u74 74) u83 83) u98 98)⟩,⟨Z1869,Z3333,(R Z6172 u74 74),(R Z7540 u37 37)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R (R Z7589 u37 37) u83 83) u98 98),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u119 Z2017 119),Z3439,(R Z6428 u83 83)⟩,⟨⟨Z547,Z7818,Z547,Z547⟩,(R u112 Z2287 112),Z3831,(R Z6842 u98 98)⟩,⟨Z1030,Z2664,Z5192,(R (R Z7085 u71 71) u98 98)⟩,⟨(R u32 Z1629 32),Z3098,Z5778,(R Z7282 u74 74)⟩⟩,⟨⟨⟨Z177,(R (R Z7607 u37 37) u83 83),Z177,Z177⟩,(R Z2104 u57 57),Z3514,Z6596⟩,⟨(R u77 (R (R Z666 u69 69) u73 73) 77),(R u112 Z2385 112),Z3874,Z6873⟩,⟨(R u32 Z1221 32),(R u119 (R u87 Z2823 87) 119),Z5379,(R (R Z7106 u71 71) u83 83)⟩,⟨(R (R Z1735 u2 2) u50 50),(R (R Z3155 u93 93) u117 117),Z5855,(R Z7357 u98 98)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u22 22),(R Z7735 u98 98),(R (R Z268 u2 2) u22 22),(R (R Z268 u2 2) u22 22)⟩,Z2156,Z3644,Z6712⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2473 112),Z4509,Z6952⟩,⟨(R u89 Z1390 89),(R u113 (R u89 Z2934 89) 113),Z5641,(R Z7172 u71 71)⟩,⟨Z1820,(R u112 (R u96 Z3309 96) 112),Z6008,(R Z7524 u98 98)⟩⟩,⟨⟨⟨Z379,(R Z7771 u37 37),Z379,Z379⟩,Z2230,Z3760,(R Z6746 u71 71)⟩,⟨Z923,(R u113 Z2550 113),Z4720,Z7008⟩,⟨(R u96 Z1452 96),Z2999,(R Z5714 u93 93),(R (R Z7222 u74 74) u83 83)⟩,⟨(R (R Z1922 u69 69) u117 117),Z3341,(R Z6216 u74 74),(R Z7545 u37 37)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z7594 u83 83) u98 98),Z141,Z141⟩,(R u48 Z2041 48),Z3488,(R (R Z6540 u37 37) u98 98)⟩,⟨⟨Z558,Z7826,Z558,Z558⟩,(R u77 Z2336 77),Z3848,(R Z6847 u98 98)⟩,⟨(R (R Z1037 u83 83) u88 88),Z2677,Z5309,(R Z7089 u71 71)⟩,⟨(R u96 Z1651 96),Z3105,Z5787,(R Z7292 u74 74)⟩⟩,⟨⟨⟨Z182,(R Z7612 u83 83),Z182,Z182⟩,(R (R Z2109 u9 9) u57 57),Z3591,(R Z6628 u37 37)⟩,⟨Z689,(R u112 Z2428 112),Z4021,Z6883⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u93 93),(R u119 (R Z2834 u117 117) 119),Z5394,(R Z7138 u71 71)⟩,⟨Z1770,Z3206,Z5862,Z7396⟩⟩,⟨⟨⟨(R u86 Z287 86),(R (R Z7743 u37 37) u98 98),(R u86 Z287 86),(R u86 Z287 86)⟩,(R (R Z2186 u74 74) u98 98),Z3656,(R Z6723 u37 37)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2479 112),(R Z4529 u93 93),(R Z6962 u83 83)⟩,⟨(R u32 Z1420 32),Z2958,Z5668,(R (R Z7205 u74 74) u98 98)⟩,⟨Z1834,Z3319,Z6040,(R Z7529 u98 98)⟩⟩,⟨⟨⟨(R Z405 u88 88),Z7782,(R Z405 u88 88),(R Z405 u88 88)⟩,Z2239,Z3767,(R Z6763 u74 74)⟩,⟨(R (R (R Z959 u3 3) u23 23) u51 51),(R Z2574 u98 98),Z4848,Z7016⟩,⟨(R (R (R Z1487 u13 13) u21 21) u25 25),(R (R Z3020 u51 51) u57 57),(R Z5742 u93 93),(R (R Z7252 u74 74) u98 98)⟩,⟨(R Z1945 u37 37),Z3393,Z6268,Z7550⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z7598 u83 83),Z161,Z161⟩,(R u48 Z2050 48),Z3496,(R Z6560 u98 98)⟩,⟨⟨Z590,Z7840,Z590,Z590⟩,(R u48 Z2352 48),Z3859,Z6855⟩,⟨(R u86 (R u85 Z1127 85) 86),(R u49 Z2686 49),Z5360,(R Z7094 u71 71)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3113,Z5815,Z7318⟩⟩,⟨⟨⟨Z186,(R Z7617 u83 83),Z186,Z186⟩,(R Z2135 u73 73),Z3617,Z6648⟩,⟨(R Z723 u74 74),(R u112 Z2433 112),Z4169,(R Z6911 u74 74)⟩,⟨Z1333,(R Z2865 u55 55),Z5405,(R (R Z7146 u37 37) u71 71)⟩,⟨Z1798,Z3211,Z5871,(R Z7494 u83 83)⟩⟩,⟨⟨⟨(R u86 Z293 86),(R Z7753 u98 98),(R u86 Z293 86),(R u86 Z293 86)⟩,Z2203,Z3697,(R Z6734 u71 71)⟩,⟨Z883,(R u112 Z2487 112),Z4620,(R Z6966 u83 83)⟩,⟨(R u32 Z1431 32),(R (R Z2970 u50 50) u57 57),Z5692,(R Z7209 u74 74)⟩,⟨Z1854,Z3326,(R Z6108 u71 71),Z7534⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),(R Z7798 u37 37),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R u48 Z2254 48),Z3801,Z6804⟩,⟨Z992,(R u119 (R u113 Z2612 113) 119),Z4903,Z7030⟩,⟨(R u32 Z1532 32),Z3047,(R Z5752 u93 93),(R (R Z7267 u37 37) u74 74)⟩,⟨Z1959,Z3417,Z6368,Z7555⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15205 ok15205)
