import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s33438 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3326235) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 9371846788543219826704) (lf 1351717) (lf 1351717)) (node (lf 96718788214909369626001440) (lf 141296371138568) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070879) (lf 9224047654872394416142) (lf 14967070879) (lf 14967070879))) (node (node (lf 42334217707533) (lf 3424585) (lf 42334217707533) (lf 42334217707533)) (node (lf 12550791341) (lf 7895918118056491204636) (lf 12550791341) (lf 12550791341)) (node (lf 128106595147973) (lf 91270269943828) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835670185) (lf 747687700647411732) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7674638256168252833928) (lf 3219847) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879653521) (lf 8043537107742221467678) (lf 11879653521) (lf 11879653521)) (node (lf 1522266157846528083) (lf 1107976778603741222) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 66528440148023) (lf 9002956946363166375958) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10404368998033204142090) (lf 981897974504865827) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 67624059232283) (lf 9372026949020989390894) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973286937) (lf 9224263824355973709832) (lf 5973286937) (lf 5973286937)) (node (lf 14093889002893577273406) (lf 1108013062688784420) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 9597689991) (lf 3211559) (lf 9597689991) (lf 9597689991)) (node (lf 1026919682362613892) (lf 7379409281792660979736) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 9445588753034933305504) (lf 1157559253780561928) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827037) (lf 9076536752677232869390) (lf 1827037) (lf 1827037))) (node (node (lf 918820095555379332) (lf 3195219) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11611185293) (lf 7379481341585722294300) (lf 11611185293) (lf 11611185293)) (node (lf 7181393999) (lf 738678859641421846) (lf 7181393999) (lf 7181393999)) (node (lf 138554573095116) (lf 945863679390810132) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 47830836387863) (lf 107212852977692) (lf 47830836387863) (lf 47830836387863)) (node (lf 64324987297813) (lf 7896026205547059920926) (lf 64324987297813) (lf 64324987297813)) (node (lf 51132995510293) (lf 1157559257941311558) (lf 51132995510293) (lf 51132995510293)) (node (lf 1144050661371592886) (lf 7748380193164053757978) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1286173) (lf 6862873421732043227152) (lf 1286173) (lf 1286173)) (node (lf 4094124085) (lf 9371846809433940754486) (lf 4094124085) (lf 4094124085)) (node (lf 6107586587) (lf 1044917586317459468) (lf 6107586587) (lf 6107586587)) (node (lf 2105585) (lf 9002956955159259398182) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1188989885655154697) (lf 3457327) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1035927981128999046) (lf 9150395792063801491480) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8412670172896167502018) (lf 945844441829752844) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 23757406242) (lf 9002902898769591320590) (lf 23757406242) (lf 23757406242))) (node (node (lf 9961593105864873598986) (lf 3162467) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1360121175480778766) (lf 7600896313666168111132) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 1695823) (lf 738675003700289562) (lf 1695823) (lf 1695823)) (node (lf 139654084739246) (lf 1126034055449444372) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 7895918115861830975622) (lf 878304192388087836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416639143) (lf 9371900839435329765406) (lf 12416639143) (lf 12416639143)) (node (lf 1761367) (lf 1044913188002447368) (lf 1761367) (lf 1761367)) (node (lf 9445854496202495295672) (lf 1044950572606308378) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 990895282853224588) (lf 9371648630159615164432) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16980091061) (lf 9298140900131284402234) (lf 16980091061) (lf 16980091061)) (node (lf 6241869853) (lf 7748380185467472363532) (lf 6241869853) (lf 6241869853)) (node (lf 3547567) (lf 1099005865581510724) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261243017) (lf 3522881) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289447) (lf 7822347312344609701912) (lf 128104984289447) (lf 128104984289447)) (node (lf 118211393151111) (lf 747675612126429198) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577798375) (lf 882787994900283412) (lf 16577798375) (lf 16577798375))) (node (node (lf 9346855575561) (lf 3277173) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288719401) (lf 8043708243428550230044) (lf 3288719401) (lf 3288719401)) (node (lf 5436448841) (lf 747687700647411745) (lf 5436448841) (lf 5436448841)) (node (lf 1675405039931916340) (lf 7231871356900223533078) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 828750302635278472) (lf 1144001175226703902) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3825639449) (lf 7379535391378320605224) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 9002704737087451774984) (lf 118211661586583) (lf 118211661586583)) (node (lf 138555311210682) (lf 7305793448880598712356) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 7010483411371519295630) (lf 9371720687753653223440) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325087) (lf 9372026973210245202010) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 675618010907705358) (lf 16980353181) (lf 16980353181)) (node (lf 3326229) (lf 1108019664321953908) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597573) (lf 3473693) (lf 1597573) (lf 1597573)) (node (lf 1315075283132653602) (lf 9372062961325334003728) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1564833) (lf 738678858701897736) (lf 1564833) (lf 1564833)) (node (lf 17114587343) (lf 7305604285601620901902) (lf 17114587343) (lf 17114587343))) (node (node (lf 9887797121270329483274) (lf 3162443) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1523884) (lf 9297870667660967264284) (lf 1523884) (lf 1523884)) (node (lf 128106595147913) (lf 108862456250388) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150634525732254580904) (lf 127554354970644) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1269907) (lf 3375485) (lf 1269907) (lf 1269907)) (node (lf 12282405011) (lf 8043555122140730982430) (lf 12282405011) (lf 12282405011)) (node (lf 120410953392339) (lf 945863684692525124) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684412239320891446) (lf 1126027460258775062) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 102815008792731) (lf 981902379597906006) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548475) (lf 8043618184630142189620) (lf 1548475) (lf 1548475)) (node (lf 16711885015) (lf 1126027459319250952) (lf 16711885015) (lf 16711885015)) (node (lf 17114816703) (lf 9224480012531250675748) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 10134610055) (lf 3326247) (lf 10134610055) (lf 10134610055)) (node (lf 10846928735012546469922) (lf 8043492068447412797464) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1613893) (lf 725157614727577612) (lf 1613893) (lf 1613893)) (node (lf 1826977) (lf 7748380186566983991310) (lf 1826977) (lf 1826977))) (node (node (lf 7527046286980976582788) (lf 3342675) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1417357) (lf 7822230220953321111580) (lf 1417357) (lf 1417357)) (node (lf 1486237360290627594) (lf 882794047717539862) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 138553767592108) (lf 1126007667169984532) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 1252047979033067543) (lf 702640709056036880) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416622757) (lf 7600896314765679738910) (lf 12416622757) (lf 12416622757)) (node (lf 102762974726248130400518164) (lf 141302815146066) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13872528070710259515480) (lf 9224119719063502241818) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 33537051025421) (lf 7895891089861657165840) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094074925) (lf 9372026953419035902006) (lf 4094074925) (lf 4094074925)) (node (lf 121510733439131) (lf 7305604284502109274124) (lf 121510733439131) (lf 121510733439131)) (node (lf 3219847) (lf 1126027461332516902) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92918464454791) (lf 3408183) (lf 92918464454791) (lf 92918464454791)) (node (lf 26940786663433) (lf 7379535382582227583000) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172895966150788) (lf 1098966829160628236) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15436906690) (lf 9002956941965119864846) (lf 15436906690) (lf 15436906690))) (node (node (lf 113810124972175) (lf 3309923) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879702695) (lf 9150422815860589019164) (lf 11879702695) (lf 11879702695)) (node (lf 6375989263) (lf 1157516374034399258) (lf 6375989263) (lf 6375989263)) (node (lf 1657395039200477232) (lf 7231817313704694988822) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 7896026205551422750854) (lf 981870486713819164) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819292327) (lf 9150566932148176764958) (lf 12819292327) (lf 12819292327)) (node (lf 52232641470487) (lf 747672307484491784) (lf 52232641470487) (lf 52232641470487)) (node (lf 68727731871803) (lf 1099005862762938394) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 52228882915351) (lf 7379409277394614468624) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341815) (lf 9372026963314640552008) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 7305793435686459179020) (lf 8389369933) (lf 8389369933)) (node (lf 3178765) (lf 9224480030123436720196) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7379454317793297612932) (lf 3227973) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318121808009) (lf 8043744270026546003992) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486466157489704943750) (lf 945844441963970574) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892551) (lf 1098960780235292692) (lf 1892551) (lf 1892551))) (node (node (lf 26939175837705) (lf 3252619) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288702993) (lf 8043744272225569259548) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 891802896977936420) (lf 5436416017) (lf 5436416017)) (node (lf 136905641205941) (lf 9076545764274534137878) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 972878685320454280) (lf 981880382318559267) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8120639513) (lf 9372026945722454507560) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571270) (lf 1044925282630533128) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732084797) (lf 9076680879959936892964) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8191210140627843072142) (lf 9371756716550672252944) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325175) (lf 9372081032898448162936) (lf 17114325175) (lf 17114325175)) (node (lf 6376087631) (lf 891790796242714638) (lf 6376087631) (lf 6376087631)) (lf 3326231)))) (node (node (node (node (lf 106662426886276) (lf 3440927) (lf 106662426886276) (lf 106662426886276)) (node (lf 95119098552453) (lf 6862891440528599253016) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548449) (lf 1157532865501102088) (lf 1548449) (lf 1548449)) (node (lf 778329) (lf 9076491716680959082510) (lf 778329) (lf 778329))) (node (node (lf 95118293082253) (lf 3293515) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351112876781576228) (lf 7379454319987958022172) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 8560262142083443769480) (lf 15570575380) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16980517093) (lf 882796790993436692) (lf 16980517093) (lf 16980517093))) (node (node (lf 46731190542357) (lf 3473789) (lf 46731190542357) (lf 46731190542357)) (node (lf 12483739828) (lf 8043564129339985739806) (lf 12483739828) (lf 12483739828)) (node (lf 963886882651390098) (lf 1107993271278157892) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 140204444672183) (lf 7305649328194964455450) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 102815008776339) (lf 1135026961187029027) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564859) (lf 7822347327737772490804) (lf 1564859) (lf 1564859)) (node (lf 14564368537) (lf 7748272099076415275020) (lf 14564368537) (lf 14564368537)) (node (lf 2105473) (lf 9002893904764476096550) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355901063) (lf 3522857) (lf 13355901063) (lf 13355901063)) (node (lf 100617059377319) (lf 7379454317788934766616) (lf 100617059377319) (lf 100617059377319)) (node (lf 178126521434181) (lf 1157507577001721868) (lf 178126521434181) (lf 178126521434181)) (node (lf 1810593) (lf 9224119712466432475150) (lf 1810593) (lf 1810593))) (node (node (lf 25840603766799) (lf 3318163) (lf 25840603766799) (lf 25840603766799)) (node (lf 12684992677) (lf 6863008536317934354460) (lf 12684992677) (lf 12684992677)) (node (lf 1679437) (lf 1157540563022135318) (lf 1679437) (lf 1679437)) (node (lf 17114734799) (lf 1107994367903711252) (lf 17114734799) (lf 17114734799))) (node (node (lf 100615985504407) (lf 981863889644052496) (lf 100615985504407) (lf 100615985504407)) (node (lf 16443154597) (lf 9150422816960100646942) (lf 16443154597) (lf 16443154597)) (node (lf 134704738771141) (lf 134155989164148) (lf 134704738771141) (lf 134704738771141)) (node (lf 13872528070710125068344) (lf 9002893898167406329882) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 85837127537679366701088780) (lf 6198808649475800924176) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107757) (lf 8043699252721969889338) (lf 8389107757) (lf 8389107757)) (node (lf 999920078253867162) (lf 6125057699778824273932) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293443) (lf 7748524331441874059332) (lf 3293443) (lf 3293443)))) (node (node (node (lf 92918464454789) (lf 3359035) (lf 92918464454789) (lf 92918464454789)) (node (lf 10920724719606218145828) (lf 7822320290746845429784) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 179225630408775) (lf 88520215658510) (lf 179225630408775) (lf 179225630408775)) (node (lf 15638241445) (lf 1108013061212389390) (lf 15638241445) (lf 15638241445))) (node (node (lf 113811198697607) (lf 3408241) (lf 113811198697607) (lf 113811198697607)) (node (lf 12819226767) (lf 7822320292945868685340) (lf 12819226767) (lf 12819226767)) (node (lf 14966972615) (lf 945844442769276954) (lf 14966972615) (lf 14966972615)) (node (lf 1974449) (lf 9076491721079005593622) (lf 1974449) (lf 1974449))) (node (node (lf 31337759301641) (lf 819741997224189982) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015642742935) (lf 9372062969021915398174) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641372183) (lf 6051207670890045292552) (lf 52232641372183) (lf 52232641372183)) (node (lf 13946306041455445885018) (lf 9224480007033692536858) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 34636696838159) (lf 9371657637358869921808) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228309039) (lf 9372026966613175435342) (lf 4228309039) (lf 4228309039)) (node (lf 14832853197) (lf 9224254819355742208012) (lf 14832853197) (lf 14832853197)) (node (lf 3375377) (lf 1099005865715728454) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1812045835) (lf 3162439) (lf 1812045835) (lf 1812045835)) (node (lf 128104447385737) (lf 6346391615862070296604) (lf 128104447385737) (lf 128104447385737)) (node (lf 40136939708425) (lf 1157559254183215118) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 747682203089190932) (lf 15503777959) (lf 15503777959))) (node (node (lf 82209907429036952849072140) (lf 3375481) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7583703057) (lf 9371927859933582409756) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 1157559255659610148) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982748884) (lf 1044942875756363798) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 50029859676187) (lf 1144014369366392867) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622839) (lf 7527172396562072010796) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061472918) (lf 9076545756577952743432) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658288700) (lf 9002902910864219226148) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270361) (lf 8043618164838932889616) (lf 270361) (lf 270361)) (node (lf 516157) (lf 17248878625) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 1107963581577723918) (lf 8523604055) (lf 8523604055)) (lf 3473689)))) (node (node (node (node (lf 11074117765) (lf 3260709) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 8043483061248158040088) (lf 125906229502117) (lf 125906229502117)) (node (lf 2105529) (lf 1157540562082611208) (lf 2105529) (lf 2105529)) (node (lf 729169) (lf 7305649321597894688782) (lf 729169) (lf 729169))) (node (node (lf 112710479093893) (lf 3490125) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879686309) (lf 7822194192156302082076) (lf 11879686309) (lf 11879686309)) (node (lf 5302231051) (lf 135250735710228) (lf 5302231051) (lf 5302231051)) (node (lf 16174915757) (lf 1098969576328445972) (lf 16174915757) (lf 16174915757))) (node (node (lf 1243039680132481045) (lf 3383707) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1482805) (lf 7822230222052832739358) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 127556636950561) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204310192311) (lf 9076536759274302636058) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 981871590655615122) (lf 1144052856904466556) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1532059) (lf 8043744285419708792884) (lf 1532059) (lf 1532059)) (node (lf 67626206978075) (lf 945832893064839180) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056881) (lf 9002902911963730853926) (lf 1056881) (lf 1056881)))) (node (node (node (lf 40133852274697) (lf 3522861) (lf 40133852274697) (lf 40133852274697)) (node (lf 127005875364007) (lf 7379481339386699038744) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111478853765) (lf 747686058225090572) (lf 117111478853765) (lf 117111478853765)) (node (lf 2105553) (lf 9002893891570336563214) (lf 2105553) (lf 2105553))) (node (node (lf 43432789794827) (lf 3473761) (lf 43432789794827) (lf 43432789794827)) (node (lf 34637770711055) (lf 8043600157037493141532) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249052440094493409292) (lf 1157559254720086038) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 17114652847) (lf 134155988795412) (lf 17114652847) (lf 17114652847))) (node (node (lf 118208171532435) (lf 963853888912646168) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638307581975) (lf 8043681222930297585694) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269854716114) (lf 141304023285882) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905641238745) (lf 1044943975536443418) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 121506572230797) (lf 7379400270195359711248) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107357) (lf 9298122885732774887482) (lf 12685107357) (lf 12685107357)) (node (lf 1126021967331868826) (lf 9076536751577721241612) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3416479) (lf 9224263857341322543172) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110512261111941) (lf 3408193) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318121824421) (lf 9298059816646293913624) (lf 97318121824421) (lf 97318121824421)) (node (lf 127007486189767) (lf 725164211931660302) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443547845) (lf 9224480000436622770190) (lf 16443547845) (lf 16443547845))) (node (node (lf 927837190414786694) (lf 3506545) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11745419407) (lf 7822338307344378200092) (lf 11745419407) (lf 11745419407)) (node (lf 5436465229) (lf 1098966830100152346) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867061) (lf 1044925283570057238) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 84628054252200188107210772) (lf 963857187447529502) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3825655849) (lf 7822230227550390878248) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415303) (lf 6051225685288554807304) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204578660539) (lf 1044926384021225508) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 86441664369572614550798358) (lf 8043537100045640073232) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341871) (lf 9298140915524447191126) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 1044950571666784268) (lf 16980353237) (lf 16980353237)) (node (lf 3490065) (lf 1099005866521034834) (lf 3490065) (lf 3490065)))) (node (node (node (lf 221195) (lf 3293511) (lf 221195) (lf 221195)) (node (lf 8560081976655523119240) (lf 7379409283991684235292) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12101460473106039095304) (lf 141297310679060) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 128108474212521) (lf 127553683800084) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 6493974569610265067656) (lf 3473785) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16174686383) (lf 6715371534432717832222) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 1157533967026012198) (lf 14027399313) (lf 14027399313)) (node (lf 1135041811574325428) (lf 1044943975268007958) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 50029859659787) (lf 981894675969933347) (lf 50029859659787) (lf 50029859659787)) (node (lf 12416524441) (lf 9371756733043346669614) (lf 12416524441) (lf 12416524441)) (node (lf 5973385289) (lf 7748524298456525225992) (lf 5973385289) (lf 5973385289)) (node (lf 16980549853) (lf 9002956954059747770404) (lf 16980549853) (lf 16980549853))) (node (node (lf 1319065) (lf 7896107262643771342864) (lf 1319065) (lf 1319065)) (node (lf 499761) (lf 1157502079175065608) (lf 499761) (lf 499761)) (node (lf 8523603999) (lf 7305586271203111387150) (lf 8523603999) (lf 8523603999)) (lf 3195163))))) (node (node (node (node (node (lf 17314365450) (lf 3375389) (lf 17314365450) (lf 17314365450)) (node (lf 29140078370853) (lf 7822347307946563190800) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564861) (lf 725162012505718792) (lf 1564861) (lf 1564861)) (node (lf 14967038159) (lf 6051225688587089690638) (lf 14967038159) (lf 14967038159))) (node (node (lf 42334217805837) (lf 3457353) (lf 42334217805837) (lf 42334217805837)) (node (lf 12483674284) (lf 8043492070646436053020) (lf 12483674284) (lf 12483674284)) (node (lf 110514274869385) (lf 141298384551956) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579048063176) (lf 882795691481792532) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10403111059) (lf 3244411) (lf 10403111059) (lf 10403111059)) (node (lf 16174686377) (lf 9371702681051725103134) (lf 16174686377) (lf 16174686377)) (node (lf 185823237144659) (lf 1125991177113255974) (lf 185823237144659) (lf 185823237144659)) (node (lf 69826975031351) (lf 9224317875248083648534) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10404369013426366930954) (lf 963886874261880867) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 67624193450011) (lf 9372062977818008420398) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901657) (lf 1044950571398348808) (lf 8120901657) (lf 8120901657)) (node (lf 14093889002893308837950) (lf 1126027461198299172) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 10134560903) (lf 3227943) (lf 10134560903) (lf 10134560903)) (node (lf 1026919682631049348) (lf 7600770210677578252312) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1614019) (lf 1107974028146950152) (lf 1614019) (lf 1614019)) (node (lf 1827033) (lf 9224110705267177717774) (lf 1827033) (lf 1827033))) (node (node (lf 918828891648401540) (lf 3227987) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1417381) (lf 8043564128240474112028) (lf 1417381) (lf 1417381)) (node (lf 6107553803) (lf 1157515274254319638) (lf 6107553803) (lf 6107553803)) (node (lf 138554573095084) (lf 127556502716436) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 47832447000599) (lf 107212987195422) (lf 47832447000599) (lf 47832447000599)) (node (lf 11363464596172608667668) (lf 8043600158137004769310) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 64327672045589) (lf 1107994370789785670) (lf 64327672045589) (lf 64327672045589)) (node (lf 1117028512710705334) (lf 1044926383350136858) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 15944730714125) (lf 7379382255796850196496) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124077) (lf 9371900852629469298742) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694811) (lf 6051225687487578062860) (lf 67626072694811) (lf 67626072694811)) (node (lf 3162371) (lf 9224317884044176670758) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1188989886728896521) (lf 3506479) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1035927981531652230) (lf 9297969744653746339864) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7822338331541218279556) (lf 1157540562351046668) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 9076689875064563744782) (lf 1892581) (lf 1892581))) (node (node (lf 96216999387271) (lf 3195235) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879702695) (lf 7822257242551085383708) (lf 11879702695) (lf 11879702695)) (node (lf 44535523106831) (lf 738678859909857306) (lf 44535523106831) (lf 44535523106831)) (node (lf 131956832059566) (lf 1126035154961088532) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 7896026205551489900690) (lf 900805692213190684) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416639127) (lf 8043744273325080887326) (lf 12416639127) (lf 12416639127)) (node (lf 48934106587159) (lf 9224011622776840503304) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056315) (lf 9002956948562189631514) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 6198817656675055681552) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 9371927876426256826426) (lf 12684992669) (lf 12684992669)) (node (lf 6241820749) (lf 1044926382410612748) (lf 6241820749) (lf 6241820749)) (node (lf 3383707) (lf 1108013064836268100) (lf 3383707) (lf 3383707)))) (node (node (node (lf 6198790635083801870468) (lf 3547567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335497) (lf 8043735262827291246616) (lf 101716168335497) (lf 101716168335497)) (node (lf 8486466157489772093634) (lf 882794047180668942) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257863) (lf 891795194289242132) (lf 15638257863) (lf 15638257863))) (node (node (lf 26939175854093) (lf 3309941) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288719377) (lf 8043735265026314502172) (lf 3288719377) (lf 3288719377)) (node (lf 7583965261) (lf 747687708901818404) (lf 7583965261) (lf 7583965261)) (node (lf 1675407238955171892) (lf 7305658333195195957270) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 972865490711134344) (lf 981877083783626787) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8120639541) (lf 8043618178033072422952) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164759) (lf 9224065665972369047560) (lf 135804116164759) (lf 135804116164759)) (node (lf 139654822838458) (lf 7748515306650433257508) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 8191075032088930599054) (lf 7379481334988652527632) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325179) (lf 9372081016405773746266) (lf 17114325179) (lf 17114325179)) (node (lf 9298154428528259072156) (lf 738668406630416398) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3211543) (lf 1126035162343096438) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 1204359) (lf 1204359)) (node (lf 1315079681179164706) (lf 9372080975723843518480) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 2105535) (lf 747686057956655112) (lf 2105535) (lf 2105535)) (node (lf 14966972575) (lf 7748326143371455447054) (lf 14966972575) (lf 14966972575))) (node (node (lf 9887797121271134789642) (lf 3195211) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1523886) (lf 9371657643955939688476) (lf 1523886) (lf 1523886)) (node (lf 128106595131529) (lf 141300532297748) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579047833768) (lf 1098968476816801812) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14161240211) (lf 3391869) (lf 14161240211) (lf 14161240211)) (node (lf 12550840467) (lf 9371720695450234617886) (lf 12550840467) (lf 12550840467)) (node (lf 118211795902611) (lf 127556503478340) (lf 118211795902611) (lf 118211795902611)) (node (lf 1684415537855774774) (lf 9224480004834669281302) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 120407194837147) (lf 1144031966183538774) (lf 120407194837147) (lf 120407194837147)) (node (lf 16845873339) (lf 7822320306140008218676) (lf 16845873339) (lf 16845873339)) (node (lf 14564384921) (lf 5682236762817187397644) (lf 14564384921) (lf 14564384921)) (node (lf 17114783967) (lf 7305793449980110340134) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 11208351879) (lf 3375401) (lf 11208351879) (lf 11208351879)) (node (lf 1324083581899038754) (lf 6641584554839210524696) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 46734412161093) (lf 88520081440780) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810649) (lf 1044926382544830478) (lf 1810649) (lf 1810649))) (node (node (lf 1171471) (lf 3391829) (lf 1171471) (lf 1171471)) (node (lf 97318390243469) (lf 8043591149838238384156) (lf 97318390243469) (lf 97318390243469)) (node (lf 1486246156383649802) (lf 891801246972297238) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 17114734823) (lf 945864778902454292) (lf 17114734823) (lf 17114734823))) (node (node (lf 1252047979033116695) (lf 711647908310794256) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16443187381) (lf 7822257243650597011486) (lf 16443187381) (lf 16443187381)) (node (lf 119311307530437) (lf 1108000967859552338) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872528070710259515448) (lf 7305793443383040573466) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51129237069837) (lf 8043465042451602014224) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094074909) (lf 9372062982216054931510) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356763) (lf 7748326142271943819276) (lf 138003676356763) (lf 138003676356763)) (node (lf 3227907) (lf 9076897053841562697766) (lf 3227907) (lf 3227907)))) (node (node (node (lf 110510650499207) (lf 3424567) (lf 110510650499207) (lf 110510650499207)) (node (lf 31338833174537) (lf 8043618169236979400728) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 1107974028415385612) (lf 1630279) (lf 1630279)) (node (lf 1908965) (lf 9076743918260092289038) (lf 1908965) (lf 1908965))) (node (node (lf 113811198713999) (lf 3342691) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819226791) (lf 9297996768450533867548) (lf 12819226791) (lf 12819226791)) (node (lf 52232104501263) (lf 882794047985975322) (lf 52232104501263) (lf 52232104501263)) (node (lf 1657395039200477232) (lf 7748326147769501958166) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 1253401) (lf 981891931620196380) (lf 1253401) (lf 1253401)) (node (lf 12282290327) (lf 9298140884738121613342) (lf 12282290327) (lf 12282290327)) (node (lf 65426781003847) (lf 891787497707831304) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243630683) (lf 1108013062017695770) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 34636696870927) (lf 7526983229984559317008) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341807) (lf 9372081006510169096264) (lf 4228341807) (lf 4228341807)) (node (lf 6241755165) (lf 7748515293456293724172) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 1044950575559098438) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7379454317793767399558) (lf 3260741) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104984289445) (lf 9372026936926361485336) (lf 128104984289445) (lf 128104984289445)) (node (lf 1646665) (lf 127554154512398) (lf 1646665) (lf 1646665)) (node (lf 1892519) (lf 1107967979624251412) (lf 1892519) (lf 1892519))) (node (node (lf 44531361882121) (lf 3277175) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583703085) (lf 8855419025868775440412) (lf 7583703085) (lf 7583703085)) (node (lf 7583965201) (lf 945846092506480676) (lf 7583965201) (lf 7583965201)) (node (lf 136905641074869) (lf 9224119716864478986262) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1269787) (lf 981883680853491747) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 9372080988917983051816) (lf 12416639157) (lf 12416639157)) (node (lf 8191327264458147414166) (lf 9002749773083725561864) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329235005) (lf 9224254832549881741348) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1318945) (lf 7379517363785671557136) (lf 1318945) (lf 1318945)) (node (lf 12819226783) (lf 88519813898248) (lf 12819226783) (lf 12819226783)) (node (lf 8523604059) (lf 945833992576466958) (lf 8523604059) (lf 8523604059)) (lf 3375385)))) (node (node (node (node (lf 9463472261) (lf 3490079) (lf 9463472261) (lf 9463472261)) (node (lf 125905692598437) (lf 7379400274593406222360) (lf 125905692598437) (lf 125905692598437)) (node (lf 2105533) (lf 891801246032773128) (lf 2105533) (lf 2105533)) (node (lf 778321) (lf 9224065669270903930894) (lf 778321) (lf 778321))) (node (node (lf 112710479126669) (lf 3342667) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351112876781576204) (lf 8043537106642709839900) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 8560262142083443753096) (lf 17248878612) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175112365) (lf 891803990382395412) (lf 16175112365) (lf 16175112365))) (node (node (lf 46732801155093) (lf 3506557) (lf 46732801155093) (lf 46732801155093)) (node (lf 12215287954) (lf 9371729702649489375262) (lf 12215287954) (lf 12215287954)) (node (lf 981901281160872082) (lf 1126007669787672644) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 136905775440087) (lf 7748371185964799000602) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 120409073901723) (lf 1144034160575987747) (lf 120409073901723) (lf 120409073901723)) (node (lf 16845889723) (lf 9150539922645040398388) (lf 16845889723) (lf 16845889723)) (node (lf 14564270233) (lf 1044913188270882828) (lf 14564270233) (lf 14564270233)) (node (lf 1056895) (lf 9224254833649393369126) (lf 1056895) (lf 1056895)))) (node (node (node (lf 13356032135) (lf 3391789) (lf 13356032135) (lf 13356032135)) (node (lf 96218610196615) (lf 7895963151853741735960) (lf 96218610196615) (lf 96218610196615)) (node (lf 178126521466949) (lf 725164211797442572) (lf 178126521466949) (lf 178126521466949)) (node (lf 1777873) (lf 7305793436785970806798) (lf 1777873) (lf 1777873))) (node (node (lf 43432789811215) (lf 3375457) (lf 43432789811215) (lf 43432789811215)) (node (lf 11611185293) (lf 7379517370382741323804) (lf 11611185293) (lf 11611185293)) (node (lf 5436448837) (lf 127554154577942) (lf 5436448837) (lf 5436448837)) (node (lf 17114734767) (lf 1126008766681628692) (lf 17114734767) (lf 17114734767))) (node (node (lf 118208171548823) (lf 702645107102547992) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702591025317) (lf 9297996769550045495326) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206597) (lf 141303620632692) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554793) (lf 9076680874462378754074) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85837127663781805736280084) (lf 6420169578360718196752) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107741) (lf 8043708259921224646714) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675162) (lf 7305649320498383061004) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3318163) (lf 1044943978355015748) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110510650499205) (lf 3391803) (lf 110510650499205) (lf 110510650499205)) (node (lf 10920688686960707141640) (lf 7896107267041817853976) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 179226167279687) (lf 141296773791758) (lf 179226167279687) (lf 179226167279687)) (node (lf 2007269) (lf 1126027459721904142) (lf 2007269) (lf 2007269))) (node (node (lf 113811198828687) (lf 3441009) (lf 113811198828687) (lf 113811198828687)) (node (lf 1564847) (lf 7896107269240841109532) (lf 1564847) (lf 1564847)) (node (lf 13893165199) (lf 1157540563290570778) (lf 13893165199) (lf 13893165199)) (node (lf 16175145137) (lf 6125057705276382412822) (lf 16175145137) (lf 16175145137))) (node (node (lf 31337759285257) (lf 878304192522305566) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651826838) (lf 9372080983420424912926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65427317907479) (lf 7748308125674411048968) (lf 65427317907479) (lf 65427317907479)) (node (lf 13946297033705294348346) (lf 7231871364596804927524) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 52228882882575) (lf 6862945479326081286160) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228309023) (lf 9372081009808703979598) (lf 4228309023) (lf 4228309023)) (node (lf 16980353243) (lf 7748524300655548481548) (lf 16980353243) (lf 16980353243)) (node (lf 3408145) (lf 1126027463480000582) (lf 3408145) (lf 3408145)))) (node (node (node (lf 106507) (lf 3211591) (lf 106507) (lf 106507)) (node (lf 128105521160329) (lf 6420178592157042720796) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120453641) (lf 1107974028549603342) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608430249) (lf 882790193923571732) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 82209907429036952849072136) (lf 3408249) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11879702701) (lf 9372026939125384740892) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 1107975679092113444) (lf 14027432137) (lf 14027432137)) (node (lf 1135043461982748852) (lf 9002893895968383074326) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 50029725442059) (lf 1144021519950659638) (lf 50029725442059) (lf 50029725442059)) (node (lf 12416622761) (lf 9372026947921477763116) (lf 12416622761) (lf 12416622761)) (node (lf 9076798001593970114710) (lf 9224119709167897591816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227422780) (lf 9076689887159191650340) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 270353) (lf 7527172381168909221904) (lf 270353) (lf 270353)) (node (lf 516153) (lf 134151224172660) (lf 516153) (lf 516153)) (node (lf 6376054815) (lf 1125977980355641358) (lf 6376054815) (lf 6376054815)) (lf 3490073)))) (node (node (node (node (lf 13221601413) (lf 3309861) (lf 13221601413) (lf 13221601413)) (node (lf 810742502202318980) (lf 6198817661073102192664) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1450145) (lf 127554154463240) (lf 1450145) (lf 1450145)) (node (lf 1056857) (lf 7748371179367729233934) (lf 1056857) (lf 1056857))) (node (node (lf 112711552835717) (lf 3359055) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686285) (lf 8043555121041219354652) (lf 11879686285) (lf 11879686285)) (node (lf 7181393997) (lf 137449758998548) (lf 7181393997) (lf 7181393997)) (node (lf 16980418765) (lf 1107976775717404692) (lf 16980418765) (lf 16980418765))) (node (node (lf 1243039680132513813) (lf 3473791) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 64325255864341) (lf 8043591150937750011934) (lf 64325255864341) (lf 64325255864341)) (node (lf 46734814781461) (lf 127556637696070) (lf 46734814781461) (lf 46734814781461)) (node (lf 135805189939383) (lf 9224110711864247484442) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 981886983952629915) (lf 5756068777307456864272) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2056379) (lf 9372026952319524274228) (lf 2056379) (lf 2056379)) (node (lf 6376087635) (lf 127552744226828) (lf 6376087635) (lf 6376087635)) (node (lf 2105599) (lf 9076689888258703278118) (lf 2105599) (lf 2105599)))) (node (node (node (lf 40134926016521) (lf 3359023) (lf 40134926016521) (lf 40134926016521)) (node (lf 819750800968704134) (lf 7600842268271616311320) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 125908377247941) (lf 882794047046451212) (lf 125908377247941) (lf 125908377247941)) (node (lf 1712289) (lf 9224254820455253835790) (lf 1712289) (lf 1712289))) (node (node (lf 43433863536651) (lf 3490145) (lf 43433863536651) (lf 43433863536651)) (node (lf 11142112670088899641358) (lf 9371765730346996776988) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027432133) (lf 1107974029086474262) (lf 14027432133) (lf 14027432133)) (node (lf 15503843503) (lf 135255500439572) (lf 15503843503) (lf 15503843503))) (node (node (lf 118209782210711) (lf 981868287690563608) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424633159703) (lf 8043699237328807100446) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098997070630109380) (lf 1157562559697469558) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905641238713) (lf 9002902905366661087258) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 846764701413228684) (lf 7600761199080276983824) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16980091067) (lf 9371909862027747311674) (lf 16980091067) (lf 16980091067)) (node (lf 6241869909) (lf 9224110704167666089996) (lf 6241869909) (lf 6241869909)) (node (lf 3449251) (lf 1044950575424880708) (lf 3449251) (lf 3449251)))) (node (node (node (lf 92919001391241) (lf 3440961) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716168335525) (lf 9371846792941266337816) (lf 101716168335525) (lf 101716168335525)) (node (lf 113812943986823) (lf 738678859104550926) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443547813) (lf 693636807732150292) (lf 16443547813) (lf 16443547813))) (node (node (lf 927837191354318991) (lf 3539313) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12819226767) (lf 7896125283639350624284) (lf 12819226767) (lf 12819226767)) (node (lf 5436465225) (lf 1107974029354909722) (lf 5436465225) (lf 5436465225)) (node (lf 66528305913909) (lf 9002749780780306956310) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 84628054252200188107210760) (lf 981871586225446942) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3825655833) (lf 7379517376979811090472) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631495) (lf 7231817306008113594376) (lf 122609976631495) (lf 122609976631495)) (node (lf 139654890217690) (lf 9002758795676143108132) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 86441664369572614550798350) (lf 9371702673355143708688) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341855) (lf 9371927891819419615318) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 9224317869750525509644) (lf 14832803997) (lf 14832803997)) (node (lf 3522833) (lf 1126027464285306962) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1155085) (lf 3342663) (lf 1155085) (lf 1155085)) (node (lf 8560118005452542083208) (lf 7526983236581629083676) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12101460473106039078920) (lf 88521021014036) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 136905372803273) (lf 1098962979258581012) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7674566190327676371080) (lf 3506553) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11879686313) (lf 6862945487022662680606) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 945847192018108454) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 9076689879462610255894) (lf 2023543) (lf 2023543))) (node (node (lf 50031738740763) (lf 954875284275494988) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622825) (lf 8043618181331607306286) (lf 16711622825) (lf 16711622825)) (node (lf 8120901717) (lf 1044943974328483848) (lf 8120901717) (lf 8120901717)) (node (lf 9445872513900345000124) (lf 9076743930354720194596) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319057) (lf 8043681215233716191248) (lf 1319057) (lf 1319057)) (node (lf 466993) (lf 725157614459142152) (lf 466993) (lf 466993)) (node (lf 14967070935) (lf 1044917586451677198) (lf 14967070935) (lf 14967070935)) (lf 3244315))))) (node (node (node (node (node (lf 1106053) (lf 3391773) (lf 1106053) (lf 1106053)) (node (lf 10773132750418941878306) (lf 8043744265628499492880) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1564857) (lf 1157507576733286408) (lf 1564857) (lf 1564857)) (node (lf 17114587351) (lf 6125012664882062114830) (lf 17114587351) (lf 17114587351))) (node (node (lf 9887652997286160605194) (lf 3490121) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12483674284) (lf 8855148809891132719132) (lf 12483674284) (lf 12483674284)) (node (lf 128107132035271) (lf 107762944606228) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052579048063144) (lf 891802890870751252) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1237139) (lf 3277179) (lf 1237139) (lf 1237139)) (node (lf 16174686353) (lf 6862963501421172195358) (lf 16174686353) (lf 16174686353)) (node (lf 185823505580115) (lf 1157562554328760358) (lf 185823505580115) (lf 185823505580115)) (node (lf 1684415537923154006) (lf 1099005862494502934) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 10404369013426501148682) (lf 981901273039798307) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1414164371881811994) (lf 9372080992216517935150) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14564384981) (lf 9224317867551502254088) (lf 14564384981) (lf 14564384981)) (node (lf 17114816759) (lf 9076897052742051069988) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 11208302727) (lf 3260711) (lf 11208302727) (lf 11208302727)) (node (lf 1368103) (lf 7822131139562495524888) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 1157560353292206088) (lf 1630403) (lf 1630403)) (node (lf 1827025) (lf 7231871352502177021966) (lf 1827025) (lf 1827025))) (node (node (lf 918828892453732493) (lf 3277139) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12684992653) (lf 6862999529118679597084) (lf 12684992653) (lf 12684992653)) (node (lf 7181295627) (lf 747686058896179222) (lf 7181295627) (lf 7181295627)) (node (lf 131956697825452) (lf 1098986069003108372) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 47832447049751) (lf 119859854393379) (lf 47832447049751) (lf 47832447049751)) (node (lf 11363716799950966136868) (lf 7379535385880762466334) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 64327135043605) (lf 1126008769299300422) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144050110474928310) (lf 9002758790178584969242) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 33537051025429) (lf 7600743184681767469072) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124061) (lf 8043744286519220420662) (lf 4094124061) (lf 4094124061)) (node (lf 8255135771) (lf 6125012663782550487052) (lf 8255135771) (lf 8255135771)) (node (lf 3187075) (lf 1099005863568244774) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188989886728962057) (lf 3391797) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1384489) (lf 7379517368183718068248) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 127554154496012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 9224263827654508593166) (lf 1876163) (lf 1876163))) (node (node (lf 113809185431687) (lf 3228003) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879702671) (lf 8043618171436002656284) (lf 11879702671) (lf 11879702671)) (node (lf 6375989319) (lf 738675009941438490) (lf 6375989319) (lf 6375989319)) (node (lf 139654084542638) (lf 6051225692985136201750) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 7896026202252887867526) (lf 918841536836894748) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16577405111) (lf 9371909846634584522782) (lf 16577405111) (lf 16577405111)) (node (lf 48934106488855) (lf 693629111150739464) (lf 48934106488855) (lf 48934106488855)) (node (lf 69827377979483) (lf 9076743924857162055706) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 17044242358287) (lf 6346391609265000529936) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091053) (lf 9372026955618059157562) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 9076545758776975998988) (lf 8389369941) (lf 8389369941)) (node (lf 3178761) (lf 1126027463345782852) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7379382255801213173892) (lf 3178821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160359) (lf 9150539907251877609496) (lf 128105521160359) (lf 128105521160359)) (node (lf 8486430125394151096454) (lf 1157532865903755278) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 945838390622994452) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361898509) (lf 3342709) (lf 44531361898509) (lf 44531361898509)) (node (lf 7583703087) (lf 9150539909450900865052) (lf 7583703087) (lf 7583703087)) (node (lf 5436448785) (lf 747687706754334756) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028053) (lf 1044926383081701398) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 972878685320454294) (lf 981879282806915107) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 3825541145) (lf 7600959370658021179432) (lf 3825541145) (lf 3825541145)) (node (lf 122609976533143) (lf 7305649318299359805448) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072701) (lf 1044942876695887908) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843104918) (lf 7379508356586416799760) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819292335) (lf 9372063014101892137072) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 747675606019375118) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 9224480056511715786868) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 1597575) (lf 1597575)) (node (lf 1315079681447600162) (lf 5829873772398985314328) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1548473) (lf 1157516372826439688) (lf 1548473) (lf 1548473)) (node (lf 17114587295) (lf 1044919785474965518) (lf 17114587295) (lf 17114587295))) (node (node (lf 86321394720901) (lf 3244363) (lf 86321394720901) (lf 86321394720901)) (node (lf 1417261) (lf 6641584557038233780252) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 115459526115348) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052578913616040) (lf 1107975676205760532) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1728659) (lf 3416479) (lf 1728659) (lf 1728659)) (node (lf 12550856851) (lf 6862972508620426952734) (lf 12550856851) (lf 12550856851)) (node (lf 120410819158163) (lf 141302815031364) (lf 120410819158163) (lf 120410819158163)) (node (lf 140204444672231) (lf 6125057707475405668378) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 102814874558611) (lf 1080983764853276707) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107355) (lf 7822338320538517733428) (lf 12685107355) (lf 12685107355)) (node (lf 14564368585) (lf 6051171644292049518604) (lf 14564368585) (lf 14564368585)) (node (lf 17114783935) (lf 7748515307749944885286) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 13355835527) (lf 3424553) (lf 13355835527) (lf 13355835527)) (node (lf 1324087979945549858) (lf 6715371531134182948888) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1459212463857270853) (lf 141296639574028) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810641) (lf 9002758783581515202574) (lf 1810641) (lf 1810641))) (node (node (lf 17043571204107) (lf 3424597) (lf 17043571204107) (lf 17043571204107)) (node (lf 11879686309) (lf 9150395794262824747036) (lf 11879686309) (lf 11879686309)) (node (lf 1486246157188956170) (lf 1157533965952270358) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 16175128783) (lf 127556636950548) (lf 16175128783) (lf 16175128783))) (node (node (lf 87421443301523) (lf 783705503086960656) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685058213) (lf 8043618172535514284062) (lf 12685058213) (lf 12685058213)) (node (lf 121510330785989) (lf 1126015366369067090) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955258445950812216) (lf 7748515301152875118618) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51129237020685) (lf 9371630615761105649680) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389107765) (lf 9372080996614564446262) (lf 8389107765) (lf 8389107765)) (node (lf 138003407855771) (lf 1044919785340747788) (lf 138003407855771) (lf 138003407855771)) (node (lf 3252619) (lf 9224471006431507546150) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92919001325703) (lf 3473719) (lf 92919001325703) (lf 92919001325703)) (node (lf 26940786647049) (lf 7527172385566955733016) (lf 26940786647049) (lf 26940786647049)) (node (lf 47834058006599) (lf 1125988426924900364) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443580645) (lf 9224317870850037137422) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911367) (lf 3285391) (lf 96217938911367) (lf 96217938911367)) (node (lf 11745419407) (lf 9371783744745506291740) (lf 11745419407) (lf 11745419407)) (node (lf 12322848423588720590862) (lf 891801247240732698) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1974505) (lf 1044919786011836438) (lf 1974505) (lf 1974505))) (node (node (lf 13745439023113) (lf 1116978477548199964) (lf 13745439023113) (lf 13745439023113)) (node (lf 16577388711) (lf 9371927861033094037534) (lf 16577388711) (lf 16577388711)) (node (lf 47834326425623) (lf 1125974681820758024) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827243630651) (lf 1126027460527210522) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 52228882915343) (lf 7895918111459421437968) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341791) (lf 9372062994310682837068) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 1044942875085275148) (lf 8389369885) (lf 8389369885)) (node (lf 3211535) (lf 9002956972751445442630) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7379454317793767399556) (lf 3293509) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 101716168319113) (lf 9372080980121890029592) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453701) (lf 141302814588942) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 1125982378402168852) (lf 16577781959) (lf 16577781959))) (node (node (lf 44533509398537) (lf 3309943) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288670225) (lf 9150566931048665137180) (lf 3288670225) (lf 3288670225)) (node (lf 14027448525) (lf 127554355994660) (lf 14027448525) (lf 14027448525)) (node (lf 139104664330421) (lf 7305793441184017317910) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 17044376608779) (lf 963870381587218467) (lf 17044376608779) (lf 17044376608779)) (node (lf 12416639145) (lf 9371729710346070769708) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571222) (lf 9224110701968642834440) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020102025499227619420) (lf 7748524313849688014884) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 270367) (lf 9371765723749927010320) (lf 270367) (lf 270367)) (node (lf 17114325167) (lf 88520082333708) (lf 17114325167) (lf 17114325167)) (node (lf 6376087583) (lf 127552878444558) (lf 6376087583) (lf 6376087583)) (lf 3408153)))) (node (node (node (node (lf 11074084997) (lf 3178789) (lf 11074084997) (lf 11074084997)) (node (lf 99517145063557) (lf 7526974227183351070744) (lf 99517145063557) (lf 99517145063557)) (node (lf 1515697) (lf 1157533965012746248) (lf 1515697) (lf 1515697)) (node (lf 761945) (lf 6125057700878335901710) (lf 761945) (lf 761945))) (node (node (lf 112711552868493) (lf 3391821) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351112876580175884) (lf 6862963500321660567580) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 6107553869) (lf 134151224066068) (lf 6107553869) (lf 6107553869)) (node (lf 16980517069) (lf 945847186716147732) (lf 16980517069) (lf 16980517069))) (node (node (lf 46732801187861) (lf 3539325) (lf 46732801187861) (lf 46732801187861)) (node (lf 12483723410) (lf 6862999530218191224862) (lf 12483723410) (lf 12483723410)) (node (lf 981902380672499858) (lf 945864784204152902) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775440055) (lf 1044925283838492698) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 120409073868947) (lf 1144046259834699888) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325083) (lf 9298113875234985246772) (lf 12819325083) (lf 12819325083)) (node (lf 16711884953) (lf 693631310173995020) (lf 16711884953) (lf 16711884953)) (node (lf 1056893) (lf 7748524314949199642662) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1122313) (lf 3457325) (lf 1122313) (lf 1122313)) (node (lf 127005875314855) (lf 8043537104443686584344) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747322053) (lf 738678858970333196) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105561) (lf 7748515294555805351950) (lf 2105561) (lf 2105561))) (node (node (lf 43433863553039) (lf 3408225) (lf 43433863553039) (lf 43433863553039)) (node (lf 1433647) (lf 7527091322972686172188) (lf 1433647) (lf 1433647)) (node (lf 6241755205) (lf 141302814654486) (lf 6241755205) (lf 6241755205)) (node (lf 16174932143) (lf 127557442355220) (lf 16174932143) (lf 16174932143))) (node (node (lf 118207768879239) (lf 711652306357305368) (lf 118207768879239) (lf 118207768879239)) (node (lf 1098981675520925860) (lf 9371783745845017919518) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9003002018649834406084) (lf 141303754850422) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775456473) (lf 9224254827052323602458) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85837127663781805736280076) (lf 6641530507245635469328) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107381) (lf 8043735281518988918842) (lf 12685107381) (lf 12685107381)) (node (lf 1126021967399051418) (lf 7748371178268217606156) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3326211) (lf 9002902928456405270596) (lf 3326211) (lf 3326211)))) (node (node (node (lf 92919001325701) (lf 3350935) (lf 92919001325701) (lf 92919001325701)) (node (lf 10920724719606218145800) (lf 8043681219631762702360) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 179226167328839) (lf 725162012908371982) (lf 179226167328839) (lf 179226167328839)) (node (lf 1876165) (lf 9076897040647423164430) (lf 1876165) (lf 1876165))) (node (node (lf 783713206245908614) (lf 3457393) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1433743) (lf 8043681221830785957916) (lf 1433743) (lf 1433743)) (node (lf 999913480378695822) (lf 127554154610714) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 2007157) (lf 7305649325995941199894) (lf 2007157) (lf 2007157))) (node (node (lf 48929945329673) (lf 927828389891694622) (lf 48929945329673) (lf 48929945329673)) (node (lf 1515577) (lf 9371729708147047514152) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 1044917586049024008) (lf 65426780905495) (lf 65426780905495)) (node (lf 13946306040904549089338) (lf 7305658340891777351716) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 86440483642843358226989070) (lf 7379454313390888255504) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8523341879) (lf 9372026969911710318676) (lf 8523341879) (lf 8523341879)) (node (lf 14832853149) (lf 1044943974596919308) (lf 14832853149) (lf 14832853149)) (node (lf 3440913) (lf 9076897071433748742214) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1812062219) (lf 3227975) (lf 1812062219) (lf 1812062219)) (node (lf 6789194545579406164104) (lf 6641539521041959993372) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 48933166964745) (lf 1125988427059118094) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789388489) (lf 891797393312530452) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 82209907429036952849055752) (lf 3424633) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11879702697) (lf 9298275991627431346204) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 882796797234806822) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982617780) (lf 9224254824853300346902) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 50031738724379) (lf 981886979388424227) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622745) (lf 9372080991117006307372) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 9002893888271801679880) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025498824769596) (lf 9224263839749136498724) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1319071) (lf 7600959357463881646096) (lf 1319071) (lf 1319071)) (node (lf 516145) (lf 137449759055994) (lf 516145) (lf 516145)) (node (lf 8523604047) (lf 6051207674188580175886) (lf 8523604047) (lf 8523604047)) (lf 3522841)))) (node (node (node (node (lf 13221798021) (lf 3326245) (lf 13221798021) (lf 13221798021)) (node (lf 1026919682631073957) (lf 6420178589958019465240) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105521) (lf 141302814539784) (lf 2105521) (lf 2105521)) (node (lf 1056849) (lf 1044925283033186318) (lf 1056849) (lf 1056849))) (node (node (lf 112711552966797) (lf 3490127) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450157) (lf 9297933718055750565916) (lf 1450157) (lf 1450157)) (node (lf 6107537419) (lf 725164212468531222) (lf 6107537419) (lf 6107537419)) (node (lf 16980418733) (lf 1125991174495322132) (lf 16980418733) (lf 16980418733))) (node (node (lf 1237015) (lf 3506559) (lf 1237015) (lf 1237015)) (node (lf 33538661720085) (lf 9371756724247253647390) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135158293) (lf 127556637433926) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144050661371723990) (lf 7231871359099246788634) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 981886983818403986) (lf 5829855753602429288464) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16845856923) (lf 9372080995515052818484) (lf 16845856923) (lf 16845856923)) (node (lf 6376087579) (lf 1098955282677137420) (lf 6376087579) (lf 6376087579)) (node (lf 2105597) (lf 9224263840848648126502) (lf 2105597) (lf 2105597)))) (node (node (node (lf 40134926082057) (lf 3408175) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035927981531660455) (lf 7379508360984463310872) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 117111747289221) (lf 1157532865769537548) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445732885817342951584) (lf 7748524301755060109326) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 43433863667727) (lf 3514795) (lf 43433863667727) (lf 43433863667727)) (node (lf 1360121175547961382) (lf 7379535384781250838556) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 13758931085) (lf 1157560354231730198) (lf 13758931085) (lf 13758931085)) (node (lf 17114456239) (lf 137454523727892) (lf 17114456239) (lf 17114456239))) (node (node (lf 118209782145159) (lf 711654505380560924) (lf 118209782145159) (lf 118209782145159)) (node (lf 11437260579666835849238) (lf 8043708244528061857822) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1098999269653364932) (lf 9224002615577585745928) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445854497302812229816) (lf 9076689881661633511450) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 990895282853224602) (lf 7822122127965194256400) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12685058221) (lf 8855419042361449857082) (lf 12685058221) (lf 12685058221)) (node (lf 6241869901) (lf 7231871351402665394188) (lf 6241869901) (lf 6241869901)) (node (lf 3482023) (lf 9076743947946906239044) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110511187435657) (lf 3473729) (lf 110511187435657) (lf 110511187435657)) (node (lf 92919941079177) (lf 7822338305145354944536) (lf 92919941079177) (lf 92919941079177)) (node (lf 118210990497927) (lf 1157515273717448718) (lf 118210990497927) (lf 118210990497927)) (node (lf 15369543845) (lf 738672804676943892) (lf 15369543845) (lf 15369543845))) (node (node (lf 927837191354310790) (lf 3178869) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1450033) (lf 8043699236229295472668) (lf 1450033) (lf 1450033)) (node (lf 7583965263) (lf 1125988427864424474) (lf 7583965263) (lf 7583965263)) (node (lf 68727329169461) (lf 9076536757075279380502) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84628054252200188107194376) (lf 981891931754414110) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8120639543) (lf 7896026211044618059816) (lf 8120639543) (lf 8120639543)) (node (lf 122609976631447) (lf 7748326140072920563720) (lf 122609976631447) (lf 122609976631447)) (node (lf 139654890217658) (lf 9076545771971115532324) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 86441664369572614550765582) (lf 7379472327789397770256) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325111) (lf 9372026971011221946454) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 1099005861823414284) (lf 16980353229) (lf 16980353229)) (node (lf 3178773) (lf 9224471030620763357266) (lf 3178773) (lf 3178773)))) (node (node (node (lf 24740957921293) (lf 3375433) (lf 24740957921293) (lf 24740957921293)) (node (lf 8560118009301034123400) (lf 7600770212876601507868) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455614661) (lf 90170758299668) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803241) (lf 1107970178647539732) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7674638256168252850316) (lf 3539321) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879686289) (lf 7379454321087469649950) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 127554490212390) (lf 1728595) (lf 1728595)) (node (lf 69827109511255) (lf 9224263832052555104278) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 50031738707979) (lf 981896874993221667) (lf 50031738707979) (lf 50031738707979)) (node (lf 16711622809) (lf 7600959373956556062766) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 9002902895471056437256) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 9224317882944665042980) (lf 2089087) (lf 2089087))) (node (node (lf 303139) (lf 9150485859658302554128) (lf 303139) (lf 303139)) (node (lf 1056825) (lf 1157503178686709768) (lf 1056825) (lf 1056825)) (node (lf 14967070927) (lf 9002686725987477143566) (lf 14967070927) (lf 14967070927)) (lf 3277083))))) (node (node (node (node (node (lf 1204357) (lf 3440925) (lf 1204357) (lf 1204357)) (node (lf 10773132750418941878306) (lf 9372026932528314974224) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1564849) (lf 725164211529007112) (lf 1564849) (lf 1564849)) (node (lf 14967038111) (lf 7231817309306648477710) (lf 14967038111) (lf 14967038111))) (node (node (lf 9887797112474236461066) (lf 3539273) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1425580) (lf 9150296715071022415900) (lf 1425580) (lf 1425580)) (node (lf 128107668906183) (lf 141300398063636) (lf 128107668906183) (lf 128107668906183)) (node (lf 8855486620552901755048) (lf 945846087204503572) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14161207443) (lf 3309947) (lf 14161207443) (lf 14161207443)) (node (lf 12550856885) (lf 7527046288075924013086) (lf 12550856885) (lf 12550856885)) (node (lf 185823505596499) (lf 891820489163980868) (lf 185823505596499) (lf 185823505596499)) (node (lf 1684415537923153974) (lf 1108013061749260310) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 87421711769747) (lf 981902372551442467) (lf 87421711769747) (lf 87421711769747)) (node (lf 11585104751533025091610) (lf 9371765743541136310324) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384969) (lf 1099005861554978824) (lf 14564384969) (lf 14564384969)) (node (lf 17114816735) (lf 9224471005331995918372) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 13355786375) (lf 3309863) (lf 13355786375) (lf 13355786375)) (node (lf 30239724216359) (lf 7895918115857467949080) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 1125988426656464904) (lf 1728707) (lf 1728707)) (node (lf 2105567) (lf 7305658328797149446158) (lf 2105567) (lf 2105567))) (node (node (lf 918828892453707908) (lf 3293523) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1548461) (lf 7379508363183486566428) (lf 1548461) (lf 1548461)) (node (lf 7181393931) (lf 1157516373765963798) (lf 7181393931) (lf 7181393931)) (node (lf 138554572898476) (lf 1107993268392067092) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 1252047977422454807) (lf 684626310546522128) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 93091568025198314593222676) (lf 7527109338470707314718) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632852) (lf 1157562556476244038) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 9076545766473557393434) (lf 2039929) (lf 2039929))) (node (node (lf 51129237069845) (lf 7822104113566684741648) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107771) (lf 9371909859828724056118) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357961242) (lf 7231817308207136849932) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195139) (lf 1108013062823002150) (lf 3195139) (lf 3195139)))) (node (node (node (lf 84122371432583) (lf 3359031) (lf 84122371432583) (lf 84122371432583)) (node (lf 22542605918217) (lf 9371765728147973521432) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 141302814572556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 1044950571801001998) (lf 1892547) (lf 1892547))) (node (node (lf 96217938927759) (lf 3260771) (lf 96217938927759) (lf 96217938927759)) (node (lf 1450159) (lf 8855274910680699322396) (lf 1450159) (lf 1450159)) (node (lf 5302181903) (lf 747686059164614682) (lf 5302181903) (lf 5302181903)) (node (lf 139653413453998) (lf 6125012669280108625942) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 7896026205551489900678) (lf 963856087935901724) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107859607) (lf 8855419026968287068190) (lf 101717107859607) (lf 101717107859607)) (node (lf 65427317907539) (lf 738665108095533064) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827377979451) (lf 9224317877447106904090) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 34636696870935) (lf 6862900443329807499280) (lf 34636696870935) (lf 34636696870935)) (node (lf 16980091037) (lf 9372080998813587701818) (lf 16980091037) (lf 16980091037)) (node (lf 6241820701) (lf 9224119711366920847372) (lf 6241820701) (lf 6241820701)) (node (lf 3211529) (lf 9224471022924181962820) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7379454313395251101828) (lf 3195205) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 9298113859841822457880) (lf 128104447402121) (lf 128104447402121)) (node (lf 8486466154191170060422) (lf 891801246435426318) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2023655) (lf 127553415331860) (lf 2023655) (lf 2023655))) (node (node (lf 26939175854089) (lf 3211639) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288703017) (lf 9298113862040845713436) (lf 3288703017) (lf 3288703017)) (node (lf 7583965257) (lf 882795697723179044) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028021) (lf 9002758787979561713686) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7969822190145161576584) (lf 927837185984806947) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8120639529) (lf 7822320299542938452008) (lf 8120639529) (lf 8120639529)) (node (lf 135804116066455) (lf 7748371176069194350600) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732084829) (lf 9002893903664964468772) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 8191210140627843104910) (lf 7822230214356251344912) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819292319) (lf 9372081028500401651824) (lf 12819292319) (lf 12819292319)) (node (lf 6376087639) (lf 882783596853755918) (lf 6376087639) (lf 6376087639)) (lf 3293463)))) (node (node (node (node (lf 1597587) (lf 3408159) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 6198808653873847435288) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548465) (lf 882794046778015752) (lf 1548465) (lf 1548465)) (node (lf 778333) (lf 9002704740385986658318) (lf 778333) (lf 778333))) (node (node (lf 95117487743109) (lf 3260747) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068316686594672459788) (lf 6862945485923151052828) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7969930299079227113608) (lf 141301337702420) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1007723) (lf 1125990074983677972) (lf 1007723) (lf 1007723))) (node (node (lf 29139004497941) (lf 3441021) (lf 29139004497941) (lf 29139004497941)) (node (lf 102266796671122) (lf 7379481342685233922078) (lf 102266796671122) (lf 102266796671122)) (node (lf 981902380739748034) (lf 1157559257807093828) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 140204444672215) (lf 7231862351899992031258) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 120407060603027) (lf 1117012562409111587) (lf 120407060603027) (lf 120407060603027)) (node (lf 16845873339) (lf 9371864822732938641460) (lf 16845873339) (lf 16845873339)) (node (lf 16711885013) (lf 7231763265011608305676) (lf 16711885013) (lf 16711885013)) (node (lf 9445881521099733975230) (lf 1044942876830105638) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11208417415) (lf 3506473) (lf 11208417415) (lf 11208417415)) (node (lf 1324087980348203042) (lf 6862945483724127797272) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 178125984563269) (lf 725162012774154252) (lf 178125984563269) (lf 178125984563269)) (node (lf 2105565) (lf 9076545759876487626766) (lf 2105565) (lf 2105565))) (node (node (lf 25839664226315) (lf 3359067) (lf 25839664226315) (lf 25839664226315)) (node (lf 103915460010125) (lf 9297969746852769595420) (lf 103915460010125) (lf 103915460010125)) (node (lf 1486246157188972554) (lf 945844442500841494) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 16175128751) (lf 1098987168514752532) (lf 16175128751) (lf 16175128751))) (node (node (lf 118207768879251) (lf 927820693310300176) (lf 118207768879251) (lf 118207768879251)) (node (lf 16443220149) (lf 8855274911780210950174) (lf 16443220149) (lf 16443220149)) (node (lf 134704470319301) (lf 1157562557281550418) (lf 134704470319301) (lf 134704470319301)) (node (lf 13872528070710259286072) (lf 1044942876024799258) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 85835946946058649289785356) (lf 5829873768000938803216) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094009373) (lf 8043681238323460374586) (lf 4094009373) (lf 4094009373)) (node (lf 1126021967399051474) (lf 9002704739286475030540) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3260675) (lf 9224480013630762303526) (lf 3260675) (lf 3260675)))) (node (node (node (lf 110512261111943) (lf 3522871) (lf 110512261111943) (lf 110512261111943)) (node (lf 89462576903014139050622984) (lf 7600959361861928157208) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1468220762757857351) (lf 1157562552583929868) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15638241477) (lf 1099005861957632014) (lf 15638241477) (lf 15638241477))) (node (node (lf 113810124955783) (lf 3375473) (lf 113810124955783) (lf 113810124955783)) (node (lf 1433767) (lf 7527172387765978988572) (lf 1433767) (lf 1433767)) (node (lf 14027448519) (lf 1157533966220705818) (lf 14027448519) (lf 14027448519)) (node (lf 1974481) (lf 9002704744784033169430) (lf 1974481) (lf 1974481))) (node (node (lf 48929945346069) (lf 783713199668355102) (lf 48929945346069) (lf 48929945346069)) (node (lf 16577388695) (lf 9372026940224896368670) (lf 16577388695) (lf 16577388695)) (node (lf 65426781003799) (lf 5682272789415183171592) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827243499579) (lf 9224470999834437779482) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 52231030431771) (lf 8043492064049366286352) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341883) (lf 9372081008709192351820) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 9002893890470824935436) (lf 14832853205) (lf 14832853205)) (node (lf 3244303) (lf 9224317901636362715206) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1006739467) (lf 3342661) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160357) (lf 6198817663272125448220) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166964805) (lf 1098966829294845966) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 738675003700232212) (lf 16577781927) (lf 16577781927))) (node (node (lf 82208726765350394861289480) (lf 3342711) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 7583703081) (lf 9298140883638609985564) (lf 7583703081) (lf 7583703081)) (node (lf 14027448521) (lf 141302814769188) (lf 14027448521) (lf 14027448521)) (node (lf 134705544077493) (lf 7748515298953851863062) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 32437673631771) (lf 981884780365135907) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416639129) (lf 8043618180232095678508) (lf 12416639129) (lf 12416639129)) (node (lf 9076770979996205891734) (lf 7748380183268449107976) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020102025499227619388) (lf 1044943976207532068) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 270365) (lf 7379535378184181071888) (lf 270365) (lf 270365)) (node (lf 17114325151) (lf 10805583892) (lf 17114325151) (lf 17114325151)) (node (lf 6376054863) (lf 1098956382188765198) (lf 6376054863) (lf 6376054863)) (lf 3424537)))) (node (node (node (node (lf 13221568645) (lf 3195173) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 7895909108658213191704) (lf 99517413499013) (lf 99517413499013)) (node (lf 1515681) (lf 945844441561317384) (lf 1515681) (lf 1515681)) (node (lf 761937) (lf 7231862345302922264590) (lf 761937) (lf 761937))) (node (node (lf 95118293049477) (lf 3457357) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068316686594672459788) (lf 7379472334386467536924) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7181295693) (lf 141303619682324) (lf 7181295693) (lf 7181295693)) (node (lf 16980517037) (lf 127554489204756) (lf 16980517037) (lf 16980517037))) (node (node (lf 1243039678521868309) (lf 3359103) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12483739794) (lf 7379508364282998194206) (lf 12483739794) (lf 12483739794)) (node (lf 1744981) (lf 1157540566243360838) (lf 1744981) (lf 1744981)) (node (lf 136905775308983) (lf 9002749782979330211866) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 837756402579759250) (lf 1144052852273938467) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16845889723) (lf 9371900851529957670964) (lf 16845889723) (lf 16845889723)) (node (lf 1794139) (lf 747674506507747340) (lf 1794139) (lf 1794139)) (node (lf 1056889) (lf 1044943976341749798) (lf 1056889) (lf 1056889)))) (node (node (node (lf 22541666230281) (lf 3506477) (lf 22541666230281) (lf 22541666230281)) (node (lf 127004935774343) (lf 7379472332187444281368) (lf 127004935774343) (lf 127004935774343)) (node (lf 125907840344261) (lf 1157515273583230988) (lf 125907840344261) (lf 125907840344261)) (node (lf 1777825) (lf 1044942875219492878) (lf 1777825) (lf 1777825))) (node (node (lf 25840603750411) (lf 3440993) (lf 25840603750411) (lf 25840603750411)) (node (lf 26941189316623) (lf 7896026204447548293148) (lf 26941189316623) (lf 26941189316623)) (node (lf 5167947789) (lf 1098966829831716886) (lf 5167947789) (lf 5167947789)) (node (lf 17114652879) (lf 1126015363751493652) (lf 17114652879) (lf 17114652879))) (node (node (lf 118209782161559) (lf 954846689523687448) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499191) (lf 7600959365160463040542) (lf 1499191) (lf 1499191)) (node (lf 990910679573217476) (lf 137454523727905) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905775456441) (lf 7748524308352129875994) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85837127663781805736230924) (lf 6862891436130552741904) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107373) (lf 8043744288718243676218) (lf 12685107373) (lf 12685107373)) (node (lf 1126020867820241050) (lf 1044925282898968588) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3350935) (lf 9076689904751377694788) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110511187370117) (lf 3375425) (lf 110511187370117) (lf 110511187370117)) (node (lf 10920724719606218129416) (lf 8855337958876459368472) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 118211393167559) (lf 1157507577135939598) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876133) (lf 9224470993237368012814) (lf 1876133) (lf 1876133))) (node (node (lf 927828394321764486) (lf 3482023) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12819226791) (lf 9150485866255372320796) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 141302814687258) (lf 1712209) (lf 1712209)) (node (lf 68727597867093) (lf 7748371183765775745046) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84626873552489231146975240) (lf 954849988058570782) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3825655861) (lf 7379508369780556333096) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748167) (lf 9002686722688942260232) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067032763) (lf 7748380198661611896868) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 86441664234464075638292494) (lf 7822176171160722800656) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4228243487) (lf 9372081013107238862932) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 9002902897670079692812) (lf 14832804045) (lf 14832804045)) (node (lf 3457297) (lf 9224480031222948347974) (lf 3457297) (lf 3457297)))) (node (node (node (lf 122891) (lf 3260743) (lf 122891) (lf 122891)) (node (lf 8560118009301034123428) (lf 6862900449926877265948) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12101460473106039095364) (lf 88520752545812) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 136904835899561) (lf 945840589646282772) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 79724190736521) (lf 3449251) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879702673) (lf 9372080982320913285148) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 891803996489564198) (lf 16174948553) (lf 16174948553)) (node (lf 1117027413064843444) (lf 7748524306153106620438) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 32437673615371) (lf 981891933633462330) (lf 32437673615371) (lf 32437673615371)) (node (lf 16711622837) (lf 7379508373079091216430) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 9224254817156718952456) (lf 5973401625) (lf 5973401625)) (node (lf 16980599029) (lf 1044950573277397028) (lf 16980599029) (lf 16980599029))) (node (node (lf 1319069) (lf 7822320286348798918672) (lf 1319069) (lf 1319069)) (node (lf 499769) (lf 725156514947497992) (lf 499769) (lf 499769)) (node (lf 6375989279) (lf 7231799294908138962958) (lf 6375989279) (lf 6375989279)) (lf 3162395)))) (node (node (node (node (lf 882795696314450053) (lf 3162407) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1026915284316102788) (lf 6862900447727854010392) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 2105505) (lf 1098966828892192776) (lf 2105505) (lf 2105505)) (node (lf 106390194915959185433296928) (lf 9002749776382260445198) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 774704907479523460) (lf 3162451) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12684992677) (lf 6862972507520915324956) (lf 12684992677) (lf 12684992677)) (node (lf 7181279243) (lf 1157509776696098838) (lf 7181279243) (lf 7181279243)) (node (lf 16980222125) (lf 891820483057057812) (lf 16980222125) (lf 16980222125))) (node (node (lf 30238650343447) (lf 3539327) (lf 30238650343447) (lf 30238650343447)) (node (lf 64325524299797) (lf 6863008537417445982238) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327672045637) (lf 141302815047750) (lf 64327672045637) (lf 64327672045637)) (node (lf 1144050661371723958) (lf 7305658335394219212826) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 981886983952621714) (lf 6198790635077291409424) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16845856923) (lf 8043618185729653817398) (lf 16845856923) (lf 16845856923)) (node (lf 8255135827) (lf 6051207673089068548108) (lf 8255135827) (lf 8255135827)) (node (lf 2105593) (lf 1044950573411614758) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1188972293469110281) (lf 3440943) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1035923583082487942) (lf 7822230218754297856024) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 125907840311429) (lf 891801246301208588) (lf 125907840311429) (lf 125907840311429)) (node (lf 876579) (lf 1044943974731137038) (lf 876579) (lf 876579))) (node (node (lf 9961593105863934074890) (lf 3539297) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1360113478899384334) (lf 7527109337371195686940) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 990906280989720716) (lf 1125988427595989014) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 139654084739278) (lf 1108019656671526932) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 6715326495144419672198) (lf 878288799225069596) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437512784544570728486) (lf 8043735266125826129950) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1098999269854716100) (lf 7305550239107557474312) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9445854497302006923448) (lf 9224263834251578359834) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8117414157133615939724) (lf 8043483056850111528976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685058205) (lf 9150566947541339553850) (lf 12685058205) (lf 12685058205)) (node (lf 8389369947) (lf 7305658327697637818380) (lf 8389369947) (lf 8389369947)) (node (lf 3514795) (lf 9224317900536851087428) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261177481) (lf 3506497) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318121824393) (lf 8043699234030272217112) (lf 97318121824393) (lf 97318121824393)) (node (lf 127008023109831) (lf 747686058359308302) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908967) (lf 747680004065902612) (lf 1908967) (lf 1908967))) (node (node (lf 1187857) (lf 3195253) (lf 1187857) (lf 1187857)) (node (lf 3288719405) (lf 7822347314543632957468) (lf 3288719405) (lf 3288719405)) (node (lf 5436465169) (lf 1157562553523453978) (lf 5436465169) (lf 5436465169)) (node (lf 1675407239156768852) (lf 9224110709665224228886) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 101715094462601) (lf 1116979577059827742) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825639465) (lf 9371765736944066543656) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164807) (lf 1044919785072312328) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144052860663316666) (lf 9224119724561060380708) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 87421577519247) (lf 8043555114444149587984) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325103) (lf 9372081014206750490710) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 1126027459587686412) (lf 14832738461) (lf 14832738461)) (node (lf 3277077) (lf 9224480037820018114642) (lf 3277077) (lf 3277077)))) (node (node (node (lf 42333143965709) (lf 3408201) (lf 42333143965709) (lf 42333143965709)) (node (lf 8560118009301034107016) (lf 7822131141761518780444) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119310502125765) (lf 141298250317844) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789159081) (lf 1125984577425457172) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7674638256168252850312) (lf 3187075) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16174686381) (lf 7895963155152276619294) (lf 16174686381) (lf 16174686381)) (node (lf 50033618231379) (lf 141302814785574) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511223) (lf 1044950572337872918) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10404224882845128286218) (lf 1144026463994478627) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1531963) (lf 8855419035764380090414) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 9076689871766028861448) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711704186634616894) (lf 1099005863434027044) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 319523) (lf 9298059812248247402512) (lf 319523) (lf 319523)) (node (lf 1056817) (lf 88519813005320) (lf 1056817) (lf 1056817)) (node (lf 17114587355) (lf 9076473702282449567758) (lf 17114587355) (lf 17114587355)) (lf 3293467))))))
set_option maxRecDepth 524288 in
private def p33438 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f5442d80f30802281c1e880c71701438e3d0879f0432083c34650e18f8220c286fc635083e10640b290cb21bb041400850c98f3e1e7432c86f0a09715840a24bab8c9a2eaa81dc10300212eae3cf879d0de12ea621a853e974f0b3c1214ba388a610c45d0d00710e12e1e31a841f083205a204ec2f109d603d202cc79b0f3e2eac3ce8bad0c6a18bc02c86550c96194c69986d70a7e2e8a02cc79b0f3e2eac3d0879d0c6a18bc3508059013a15ec2bf8ba317422d7e21a853695770bc4523c4eb0d9527b61d68774813b01643d0879d0d421a8c3cd862f083e104c4f68a47157602740e04a478f361e7c5d587a117521e745d687910c6a107c20c85cd07661dd44b9890b07f60d9c1b487b916be291c46881690d9601842738ba093db1e6c3cf8bab0f3a2eb431a862f0daa1b5c81d497387661734398877512e323cc3dbc90d121501663d0879d0d421a8c3cd879f17562ea45d687910c5e107c209805916be0d9c17787b712e21cc447988f50f721eec48588d30d96185c275877513da0ecc04a90c892e31e6c3cf8bab12e618d420f84190aea15ec2bf8583174e2e8c5d08a470a1605a4865805700211ede3ce879b0f3e2eac5d6841908261b5436c8b8720520cd2102c43310de40e410640598f421e7435084b10d460a343cd897112e61e7c12280590de21bcc32485170a5e0c64107865f19de34343db820490db206c40ec8b110d901663cd80590f421e7435184190826412c86d8b868f6f20743db8432a0971e6c3cf8bab0f421e745d686d9209634ca02cc79b12e6016486bc6730c9101663cd89730f421e7435186a121ae1e7c5d58bad1a661b645c3810d00b1435e3cf879d0c7218d43788649086a19cc86b40598f421e7420e84190d46083c13f804f00b1436e1078334a1b31f043fa50d7891a1e7c3ce841d083219243798671041e09da86ac4350de1016602c8010a1a717341d981b490cb190443288ff118143463d0879d219f195c35150cd87320c5a865c635083e10640b2802302d143260e08aba873b0e740848316a18f01dc25548a58cb640423d7c003114a23343d750c58cce1afa861c79d0f361d72860c66908d142fe31c86350036004c249504f903e1f1647f87c4905320a48278452a17b00c423450bb8216004285cc321041942de3d0879d0d4142d633e8740a1670bec1078274953b42cc1d383a3153942ce54a83b1159511a62128468a14b13cc85250b18f361b02857c4ef0022427c211848ea15b102c31381e6831b063400850ab83ee06f2854c4270ad5429e28885b0943b02d40598a1ca14b10d424750a3846609d261ecc3b187a108263fc6270c5210825bec4350bae12fa51dcc7f18fa1082511ca23016228ea59bc85908012c3e59b80b501662c3a59bcb3701622df2850c423088d424e8498400a13f109422d8010a13b1f0445f509b8f7623d284cc90d10650c8e1e483229157243445548bb8f7e22ec30f50978762226284ac62309a922662e48297097220dc45e8898a127215c48bc919122d1fe63fc87e392021f8a847c5a11ef90c8e1d083570802423c191509184fa00cc248508f908a243442c508d830a228c3fdc8e90ff5422e3278446a1131a043a04c3785f60ef41078c35986e30d4210508783f241dc31a8420a10b192c3245083877a0bec210416183f205820f0c1f503c1420621a8492a0ff32046418420a0fb07d40fc8a1aa0f719ac324507983f2164c0b3507783f2059a83ac1f507c20782839c88d114541c63348648a0df199c32448239046152647487ce8a8715242a1861ea0db1e143338724a0d724644285069821a3a1a3c1c39b0515118e21284628beb1e4c2fa8782a0cf243440250658802235446b885ca0c7228c481c8e912054186150809ea0bf196c324489b9232226a82ed0250455416e4618640904b20943f2c8cd0fc941662d19042a0af18e420f841d012a03f281bc79d0f3640da43cc8b110f141563d587fa8f6f1edc43750538f6e20a2828c82908aa413e3db887a8f531ea443984548f9b24043e6504d83fe1e843cf86830d0a11ac1228451045621e44588826a097197c34150498f5e000a823c017002141160838010a087152c820c4550a0e40fe439890111412236474888ca07b10cc3d2c8650f4a1e8e3d18002a07714e45d150398f6e207281bc39b0eb940d6803889ea0531e843ce90289fff000c7ff820c8fbb23fc3ee503380e2068c0c1503180460042453c8b1114d231e4638640a05f190428288c7918e40b646688a4a0571e843cf879d0f362f9436c8be6a0530a8c351502789021a0a812c64110422404461502380360042810c113192d407e31a862f003a14fa80ec1a30235406e29786f0a033231c320481591fe205280bc1ff0f591f2647f87c89fe33fc444647ab91d21eaa80ac04b01fd404e07b802101b140463cf879d06621bca7f9cff3095d224645888908f5b12b444687ad201f1eac0014ff39fe62232806c4af20171154804cff51115401e47f8864a00b043418b4ff99ff220823d9c64111921ec63d987b10005400e0829001805200427ffc81511fe1e8a7fec02100213fee22a88731ff31ea43d3c7a700053fde4618ff5920221ca7f9c7ad118b23143204ff191d223127f7c90110413fb63d0879b059e1b027f5c1ff045d3fa61a6866f0e3d3f9e27382ef0d91) (ReplayFast.packedGroup 6 0x1e8484fc79b0d7d117600580050f421e6c3cf8627083e107420c840b006200b401981e904fa09d45a786630ca211743418bdd213e04845e880b318ad09563cd87a1140e002c002884f14d607c403d8b69006e0bb487f8cf104aa1eec3ea80f501de137c0558bd1213e440a12ac2ed006e1e6c3cf87a117ca0da42c181f10f221fbc41688f502b6047488882550e5e089437d9106a223002c00287a10f36189c20f840b213e00b45e88bfd03d202cc5a750ff8f361e845038b6905da213c53580370f3e2f941b4858303e201ec3c880210046009c01290ff01ea1f543dd87ef11ea44440ad50ff8f361e8431c90fea21f0cd429f8b9b02262f525c1c79b0f42281c0058005109e29ac31c86271706443c26f84e917a22f2484f911316d200dc600802109a9444e00287a10f36002c84f804f1412440c33980d10d812e0e3cd879f0f422f944278a6b06d2160c0f8879105c60bb41748b8116d22dcc1198b8302ba30043f98023004e1efc63c88fb2223441c37d872ea21f1e6c3d08a07000a1e7c5f2884f14d60da42c1807b0f3a2f9c31a862f083a10648868035007200dc5e48b69222209d45c18b730146443c36a86d717522f52887c79d0f361e845f383b104021e7c5f2884f14d60da42c1807b0f221cc447987b910660a3a5c1c035083210743cd87a1006e2da4888827504021e7c5f283690b061e745f38791221e42cc5cd86d917060c9a888c7a10f36189c20f840b005600bc1198c5303d22e040588b4ea21f1e743cd87a117ce18bc20f841908260ecc1d683a715e62e6c5e281bd216606240158233169e314c0588b80a21b07c40ae80f522171fbc47b87d4a21318e431a841d083209f42488cf0a20f1e843cd86350c4e1064205857106a62f74091805888c316945f0445d8f421e6c31c841f083a1184013845d17a203fc5e48a07007202cc5fe51058ca21a0a881c79b0f4218e420e841f01fe281c87fc62709be13545e8484fa19643f408290fe8f831f0442750ffa1fe1e843cd89950021440648c8846a1ff18d420f8419002605a287ec41f083218d40b250fb91f643e645e87f29a1f30842388d0ea1ef0ecc0db49ed8db227b287ac3630e613fc67f88d0ca1e71e843ce864b0d4543c630f90ef8fde23dc45b50ed8f7a1f5a875c80d03b543a648c880ca1cb057445781b691cf240447350d18cb61bca7f8cff11839433632d8220a12300ec60e502b8f3a1e6c31c863509262f2c01c8c1ca0431c045ee501f8f3e1e743cd8be90e022f7a237c79d0f36189c205841f03d22d4c3cf8be90f2218e431a848d18da343468f8cb51796074c237861f0e62426c45b4ff7818603143624ff188e2347a678c7a10f3e1a2c3cd8a6b16d22f2401e8c1c984b1e843cf86390c6a107420c8275091e19943414bcd861200425c7c6d920412e0e3988845121a23ca5bcc43310da082a5b6c53716ab04340084b518f421e7c33282670d092d16284819e96831f043ed4b1d806e3072589c1090021113e2278ff70c810c963dc884506492c2e3cf879d0de52c0e01480fe941318e431a841d0832013c84849e98c72107c20e805f0201278632f868493b723e4398498ba06e34e2460c8c10c8125fe3208ff1095508164c589e106321e743d086a7051a1e6c4bf879f179a2f3c4ed86d713d242dc325865519de081468649e98f3a1e8415186a693c31e743cd879f179a2f3c5c7898b0db2276e85b864b1a65262e3d0879d0ca61a82457c805121a1fb23b5c7bd11a91da636a83348d1b1e843cf8d3319e209c4345c68d0c861a2a10bc11d00b2047c064835b0f421e7c3ce879b0f2218bc20f8413042e1b543b48b53169e2d444b98731151623d40e087bb11a61b2c17582f1161602444e84769823a189c20f840b03ca169e08490cc8a171cc423d88f909b7235c4414217823a016408f80c90246189c20f840b0a16136c10b81e889b711ac3d0879f0f3a1e6c20c841316a62d445a086d7022630846998b1d0c961a341388334842f0474313841f08160794084811d00b2048c26d879f0f3610642098313066a085c00880210056303419d8c250e3e198460e44db8f3618d43138425084e15ac4c54217842e4342064c7a10f36189c20f840b09ce13a426d8b4f140e2f4406481e88a1718d4317853f084614e41ad87a10f3618e4313841f083a102c2d3876903d22d145a7850b05de0bc458189d101fe03f4009804900211da631a862f0a7e108c29c87a10f3618e420f841d0ed22d145a7850b05ca0bc458989d101860044811801702011da631a862f0a7e10a43d0879f0f3611ec44187bd11f21da45f282e505e22e0c0638a088ed318d431785390816189c20f81e5021614fc21187a10f361e4420c84130e621cbc37d876917ba40ac2b88b9b005a0cd480f80108ed31e743cd82e505d60bbc17887690db2282c0638b848ed31e6c20c84130ed2031c4f489e121b6276a3b4c79b0832104c5bc8b6d21b62d522d3c4290c4e107c20587690b4e07a23b4c7a10f361e445a7847b0d96220447b88d28b4f02ac27e842906b607c43d0879f0f3a1e6c3c88627083e102c0f2816b08f621f444088830f861eec3de88af0faa234c47c80f30d96281c5f38be517ba439406487310a121da43b58bd117c217a42d350e7883a106413b827d002a3ff2872c0ab06b607c43d0879b0f22)) (q (ReplayFast.packedGroup 6 0x4cc83b41898f361e843cf8be501a215fc5e4857517ba18443f680cd14d60d8c42c880f0f3a2f9c1d981ef009e1e446188133026e2d3c02c83d30802077417680e716d201845fc40e5916a203c3ce879b0f422f9c2e681ef009e1e7c5f287910c72107c20e870100b204c45a785f30c3e075c05580e501fa281a068c79b0f3e1e845f283630f3a2f9c36c879111e61cc2066c36303de160c0878158809f1e743cd87a117ce1e7c5f2807b109e29ac0f8858306d208dc5cd80cd0fae0334068879b0f4206245a7804f109e29ac0f889950c5e107c20981bd02d606346028011178a24240c783cd0f862f8440685ed03b130163ce879b0f422f9c3cf8be5046e2e6c36c83ad01a2013c4ca8791031a00445e2818f17c216fc3a48770971f07c42e6810f21ed03363d0879b109e29ac0c48b4f02422f7408e80d1019a013c4ca86350c4e30145aa856c846f1e6c3d080d1009e26544278a6b019a30140088105021a0c2411b8b8f00b130965aa8538980b1e7c3cd8fe897a307c48724b8f8f361e7c3d08be50c6a189c65e856d20412e063cf879d203523c6200815b10b6211e47b87ee81a31e6c3cf87a117ca213c53580190036034436a83690b061e4420e801308322e3c13f873111ea1eec42d88f10f86211c3268b0b03122d3c06682251702016408f83d3067903463ce879b0f422f9c3cf8be50c6a18bc20c841301a10626027879b0f42265437a8011003600644278a6b0f3a2f9c3cf8be50c6a18bc20c84130312034237ac627083e102c082810903c9062637a88a50daa013c3cd879f0f422f944278a6b06d2160c3ce87910c6a18bc313841f083a106420580070026006c5c7827f0c9a1cc43788c2511e623d429b87b90f76201442d8b81062e062482581e483131e6c3d0884f14d607c403d879d17ce05ac0c490d315e52e06066879b0f3e1e845f2884f14d60da40f8879d17ce1e441838231178a2e041d383cb08020b8c16f8a07011e2dca5c7c01b0026213c3d0879f0c7218d467890bf091e198c32686848deb2294027884f0f421e6c4ca879f0f3a18d4317841d08321bd4379864d0cb214dc0868011002642fc13f8cf090a3343c69047d795e6173408790f7115e05623dec85b080108ce610814d192d061e317841f0826061c0de40cd809e1e843cd8995046643743cd87a1109e29ac066804f132a08cc008879d17ce1e7c5f2862f083e104c11b8b9b0db21ef464b810f021206f457947bd909e03343cd87a114d6013c4ca8233002208dc3cf879d0c6a18bc37a86f30cb2043429b42378f421e6c313841f08160c24084805903ca047c5a742338f361e844278a6b0f3a2f9c3cf8be50c7218d4317841d0832104c00c8013003609d467890bf091e198c342864d01a314fc19a8bd5171e2e6a066c79b0f42265406886690466033422e8cb48467102c119804f0f421e6c62b8627083e07a45a7879f17ca213c53583690b0607c44ca8791006a004c0ad80110fda1fbc3dc87bb1066216c11b87d710a2100415487bc9707193c34148518f3a1e6c3d08be7075a0e9c5cd830b17891f5e0e58109193d1ef63cd87a116e6107420c82e716d243cc13b445d8ca2192214ac7a10f3619a436040d1809e1e6c3cf87a117ca213c53583690b0607c43ce8be7132a1e4431a862f01a200d4009815b00221fcc3df88fb0e621b5436b8bd504ab043429c42378f361e8403d879d17ce08041508b7307620a52068c79b0f42189c205841f046607a45a78c57195a329c4278639083a03fc88480cd01a2281c32882b50166197c826423385aa1e6c3d08b8101a202ac3cd879f0f422f944278a6b06d2160c0f8807b006a03dc0ad8a070fde0b8c3dd87d501dd034606682a1050d03366028ca70f421e6c20e841904ea328c1238b68809f1e6c3d0884f14d6013c7fb879b0f3e1e845f283690b061e4431c8627083e107420580ff0046009c012804b009207a43458b4f196a31b488381d1038a1bec66b872f11e21f0c428879d0f361e845f38399178a0e9c1c2404f8f361e844278a6b0f3e18d4317841908262e0c12a80cd009e0344138865f0d061934327910e81a31e6c3d08a0704aa03340278bc909d2009401a841d083209dc100879b0f42213c53581f100f61e745f382a116e60ec4174828f01ea20cc48687d2819b09543d0841d08320334067827d046608dc85840cf8f421e7c3cd841d0832197c341865121461b02066c25517061e6c3d08a070f3e2f944278a6b06d2160c0f8879d17ce1e44317841f0832104c88180ab005200ac0678bd109be11745c080cd169e17dc06883f505d22dcc8598b9b0db2043c3988af311e206f43e1816b21d503463cd879f0f422f944278a6b06d2160c0f8807b0f22106420580f10faa1ef43dd83d301a111763cd879f0f422f944278a6b06d2160c0f8807b0f22106420582e301e21f543de87bb07a2034647a80590e5e1bec1a940cfa20600ac05582550f361e844278a6b140e11745c1879f17ca0da42c181f100f61e745f387910c6a033c0688b4f17020f5c17187bd01e203bc30984e5029a08140ee90a5101a2f543e186d711e21cc23dec79b0f3e1e845f283690b0607c43ce8be70f2210643ea87d70f761ef447a885d0e62100436c83b1173642cc5b951038f361e844278a6b140e095422e8639141219cc31384d521ff) (ReplayFast.packedGroup 6 0x107420584130832033408e8059210e29ac31c841f009e0404503879d17ce032407286d70db22f545cd8b7d179233c401c8bf900fa436c5b940e581921e6c3d0841d0816104c20c80cd023a0164843823314d5032631c804f0c5e12fc32a879b0f3e1e845f2841d0816104c20c80cd023a01648438a6b06d2160c20f8101140e1e745f383b30b9a07bc3c886350c4e1b545c0877512161ee445a88f30e5a1bec2b68bdd0a9e154c6218c1901d6187a02cc79d0f361e845f3879f17ca1e4411b8a6b0b060da402c86d512e501660f7879d0f361e845f385cd076600d40eb8bd500b203240da823714d61e7c5f2858306d206cc0878b9b132a18d43178419082614e429f8335002e197408680e5040a04b422240e58f3a1e6c3d08be70b9a0ecc01a81d717aa016411b8a6b0f3e2f942c18369036618d43178539021e2e6c20c8413021a14fc00b833503de03240da804f132a18e420f841d086a03945038ffd01f903263cd87a1006a075c5ea823714d61e745f385cd076601643cf8be50b060da40d9810f1736033408e87910c6a18bc402880b0f721efc43f8913026a1b5429c853f08520c9c10284351792085c3b98307178a1d245f0850917ba0484064847a864f1e743cd87a117ce17341d9803503ae2f5402c823714d61e7c5f2858306d206cc31a862f026a1b540878b9b0832104c19a853f0cba12c485b413590161efc489879b0f4204d20d9c1ef03650166066811d0f421e6c31a8627083e1064205816b03ca2d3c0b78171178a01645f041d7819a04743ce879b0f422f9c1d985cd0f3e2f943c886350c5e189c20f841908161b5c2bd832702d607945a7817117c216d42d8874309fa1dc448787bb115a149c08881d6864f1e6c3cf87a117ca1e745f380cd023a0ecc2e68635083e10640eb857b03de0da408881b382ba22bc0d9428f8212067211bc0cd023a43f202cc05903af059453540598f361e842058627019a047420f81e5169e1e745f3879f17ca1e4431a862f0b060da4090811f17ba0164284856d0b661bec3a181d70db20c1c5cd41d7876617343b889710e5907561cd85b281a3142429b40cd8f3a1e6c3d08be7076617343cf8be50f22106420980cd0f72242c06889ed0eea1da45cd40d18f3a1e8432b86a10f421e6c3ce8be70f3e2f941d980cd0f72242c2e687910eea1b5c5ea86d501a218d43178ba88267411429b412d8f421e6c4ca807f140e012c00840d1819a1ee4485879d0f361e845f383b30b9a1e7c5f2879101a204b45ea412f8cba111a068c0d1002a1e6c3d08995025e07540998b9b021e437c53541d581a2005402787a10f3626543cf868b196a311c01181a32076335a099c0d1040203343dc88330f361e84107825d04e22dcc09988a50f421e6c4ca86350c5e14e408690e682671e743cd87a117ce0ecc0278639083e107407e8a0700fa0ba4147412f81a218e420e841f009e1e6c3d0879d17ce17340f780cd0f72201487b879f17ca0ecc4228201025e2e6c0728a0701fa1e6c3d080d1004200544ca8011020a31e2072c7a10f36037c03e80e516e504be36c8363064d039600a820f00ce432c03640d1819a1ee43cd87a103aa1b5407281330f361e8406687b9025e03445ea40e58f421e6c0978bd50c72107420f804f0202281c44a879d17ce173431a862f01ca14fc2148435040a01fc27284b883ab1e843cd80cd0f72242c09ac79d17ce0ecc2e687910ee903963cd87a1083e106431a816914d6043c5cd8639083a013c0808a07179233c4072820f00fa2dca099cbc90f361e8431c841d083e013c0808a070c6a10640b48c01007229aa097c79b0f42242c3ce8be7076617343cf8be50f2204b636b877481cb1e6c3d08639083a107c0278101140e18d420c8bf9007205a453540d18f361e8431c841d083e013c0808a07019a1ee4402879d17ce0ecc2e681ef0c5e189c0688435040a01fc0da816b206e313c2da846081a318d431788a50a7d03363ce879b0f422f9c1d981ef009e1e7c5f287910c7218d4317841f083a1fb447980cd17360344535858306d2056c0ac8035022204045ea8a07006e00e45b48bc901ca08041078b7300fa04b4099853e825b0ba42148435040a139444c40e58f221064209813481a318d420f841902ca23cc027879b0f3e1e845f287910c72107c20e80d117ba15d40968a070202016c02e8b690d160d9c6238c930e5e068c072412d8f361e7c3d08be501a22f740978367025a2da2097c79b0f4203345cd80d117ba1e6c3d0879111e61e7c5f285750c6a107c20c841302d204bc00a8135866a04ce36a8730825f1e6c3d0899521bd04b620f84190c6a05a4865879b0f3e1e845f28575116a1e745f385cd03de26543c8806100aa2f24274861f0be62d3c096801081a31e6c3d088590f3a2f9c1d981ef0f3e2f943c88133025e04dc09a8b4f00b20d741e984010f361e8440781ef009e1e7c31c8635083e107420c816901a2075c503805b01fa1a2c0558c93188e068c0ea41d78f421e6c4ca82ed16d2062602a801081a31e843cd805d00c2281c1768b68819b216440787ed0f3a1e6c3d08be7076607bc027879f17ca1e4431c841f083a0d8c0668a6b01a218442ba857f17ba2f2487e8133026e2d3c02c83d30802077405580fd140e06243d0879b0c6a10641fa82ed01c62da40ee8061169e))) (q (q (ReplayFast.packedGroup 6 0x23ec45e87f302b6047402b84890ca61e8420f86350c4e102c07b805f03d21a145a9866102420c9e2b88bde80af1e7402a879b1332015c11bd0df14d9015e09881ad0f3e1e745d5879b1796015401a86d517d2266402787910c6a18bc1b4850b08522db202ac1ad02621b543ce879b0f3e2fa402787a10f22015c5e5868b0afe01540288a6d14160da411b40578f3a1e6c36a879f17d2013c3c8805700a629b450583690b0608de39888f511ee075e4698aba835b18e431a81ad03ae03ac24741d78f3a1e6c3cf8be9083e106431a816914da160c1b486d50f221cc40f881d7035a23d447b88b7064e11bc11b8435179e013c271879d0f3626643c8841f0c5e189c209903b037a2bdc2e5861f0b622f8c2cd859d19a508de3ce879b133206b423787910daa107c20c863502d229b43cf8be903ae047411b86530c5e104c5eb844902222bdc2a981bc83af06b431c863503ae03ac247846f887243220ebc13103ae198c3cd879d0ca6266432441d7835a1e743cd879f083e106431a816914da04c432989990c72189c24783270ad61bcc23681d7179a2eb2236c79f0f36198438e41ad8f3e106409886530f42107434586830cca404413a41318f3a1e6c4cc841f0c6a18bc20c8413026206f40e081ad08da05a4536846f1796324c60e8039029a282c65a808d207511be3ce879b083e06b4209862f026207040de8999217e2c4a236c1ad082618bc20f8131038206f43ce879b1332004c58941ad882618bc20f8131037a194c36a879d0f361e7c5f4804f0f22189c205800b219629b40f88369035a00d40138023004207a45a9846d1796139c2858c93196a10a4090811f161611bc3948bdf175a14845eb8307168911b60d68023004e1e743cd86390c6a189c24683270ad61efa0d6c79b0f3a432c536841f0c7218d420e81ad179628242488b6b005a2c7407f8a0a82631e743cd841f0c72107409890cb14da14340d6846d179604045048a0b0a872c745b5450d8f3a1e6c3cf8be90262432c536836900162bdc36a804f0f22107c313840b006a009c011802103d22d4c2868bcb0a16324c65a8c6d0852044409081c50e522f5c5ef8cd70a120662286c6390c6a150c246446d8f361e7409890cb14da001420f86390c6a10740c481ad17961244422802d01fe02820d6c79b0f3a432c536818908521e7c5f483690daa013c3c8841f0c7210742858c93007205345058b03196906263ce879b083e18e431a841d092640ac5e58a0b1fe200b407f41318f361e744198b9d1332107c31c8635083a1064098818902d2124c5368bcb19261ca460e803d029a2dac65a827f020e085400841898f3a1e6c3cf8be90312160c1b4803502622bdc0f786d513321e4420f86270816324c3948731022223ec5eb88bd0fe6056c08e81ad00260044085850d03ca335c5f1817116a506b6365879d0f361e7c5f481890b060da401a8af703de1b543c8873111f622f43f9815b023a23d447b88b702621ca46868c93133218e431a862701d60394623848d1a3e042c0d68bcb08da187c237855121ce2f7c7f485708d971e743cd879f17d21b540c483690b061e4439888f511ee234c0988d0d009e18e431a8b6b05de03ac2468d1f179611b436547c3802600420c4c1310c7218d4402841f083218d43cd879d14da059409886d50f3e2fa402787911796139c2bf8729020e06245b582ef06ce1cc447a88f711a61b2a0c4c79b0f3a29b44cc81888e531e743cd86350c5e14dc3e18bd682631e6c3ce8af703de1b543cf8be9009e1e4420f8635083210a4193884f1796139c2bf8c931a52216401a850b08f60fcc1fd835d06ce0da443e888511022eb45b58a6d123222f447b805b02ca203447d87d51416047409b81310e5203d45ef8b530346151c0ec48598f3a1e6c6948c931332107c31c86350c5e189c20e841902d230745368039029a282c65a81012046040c2d88cd70b422f8a427c79b0f3a2bdc31c86350a8603ac24848458ca61e7c3ce90d48a871e743cd879f17d2150c395c36706d22dac0308a6c8a871e743cd879f17d21cac5368583090600d419381ef0daa013c3c886350c4e324c6948731022223d447d8bd711ee22f421a88b70fe62f3c0ad84e30b9604742a1856b17bd1cae2418035064e07bc32986d50f3a1e6c3cf8be9009e1e4402e8a0b05e213ac6948d1f108a1cac47a86f111ee10d43ea8bcf00fe03d2422c79d0f3618d431386fb0a9615a45ef450b89ce15fc28548338ca61e7c3ce83190de5202e14680a6900b03ac24647d7962606f23e1cc931a1a146c69447bf9a3e34a465a854d17bd1c8639081d68f77075c5d647b98c9a1da633086488af742445e542338b9a43dc11987748aeb15840a045538cb21e7c3ce81090de210f400844618f421e7435343278cb22e020ebc79d0f36407c0eb8bde846f07c41b4858302b243ec39842339226085e45e880a840b1e843cf86630d09075e0918cbc8367109483841358cb21922096c6530c91016602c8af1159a05ec545405980b22cd40b88bc281d71094329907081cb311c66b81a31925033683286ca8193120c033405982ea05bc5a6404f8f421e6c317841f0826013c02c81c115e50166027879b0f4218e420f841d0832104c20580cd023a01640809087140e29ac064820500fe2fe40a68c2c81931e6c3cf87a117ca) (ReplayFast.packedGroup 6 0x107c07f8a0b00c22bdc04c8635009e1e7c5f4807b083205a4536842901522f2c248864f012e1e845fe8c01016202cc02b8b8517a61aec34240a98b0613ac17881f3007203d423d87db10c6221a04cc79b0f3a107c20c863502d229b402a86390c5e123c29f8bcb17ae00e40888c00812f01543ce879b0c7218d400d8019091e03144288bca80c3011c3ce879b133201840088099012e017c5ba40618f3a1e6c0308bcb0c72107420f804b01fe282c023800700aa1e743cd8999083e18d431786270832104c0b481bd14da40ec085818f007214e42b58be318322f5c27f8bde80c3011c02586350c72123c00d805d8f3a1e6c4cc841f0c5e104c3eb405780aa1e743cd841908262bdc088810f17ae2e7421a8335041e02a2026c0550f3a1e6c20f862f0832104c0e0833515ee043c5ce404b8f3a1e6c3cf8be900961cac025804d00ae122c02e879b0f3a06b446a88d711f21e7c5f4879102662dac030827114da160c0628730835b013c3c886c8826709143d0879f0cbe192c342405f8f3a1e8414686a680bb00d402a879d0f361e7c5f4804f083e18e431a862f083a186430b84eb09c6282c5e780fd00be017404a809300f62dac5368b7515ee0d9c1d78bd1022204ca02bc04b009a013c3ce879b0f2218e431381ad0d92137402b41ad80960154699804d006a1e743cd879f17d2106420988d511b6235c4318831035a29b40308b6b06ce095c10081d399260cd41908b9c835b1fc447c8bf11a3e1e743cd879f17d21e4431a862706d2160c397815b0df6155408e8326809b013c3ce879b05de0bc45b5805f1415012e01a80550f3a1e6c3cf8be9009e1e445e584e70afe012c536804d1a66324c067847b110a22f446c86c91fce0bc45b5805b1415033e02a879d0f3618d431784290a4a04ca026c79b0f3a012c536879f17d22f2c2bf804f09ce01543d087910832104c345827100b60cd45058b9d05e20d8c32f86c90d06235432788d7018a276a025c04b023a1e743cd879f17d22f2c2bf804f09ce00d43d0879103e20da40ad87f30fea22f443188fb110e1cc423d8429009a1a2c13880c580aa1e743cd879f17d218d4317841908260cd429f8b9d0db62f5a026c79d0f361e7c5f4879106d22f2c2bf8035009604740f8815b009e139c3fa8863110e11e445f86390c4e31b4026861f0996015e26a8bd2809b013c3ce879b1796139c01a879f17d215fc08e81f106d2056c3fa8863110e11ec21487910fe622f447d873100aa18d4317851f0265012e3ce879b179600d402a841f0c4e102c0f48b5321fa29b40268d3318da012c65a404d8f361e7487e8a6d179600d43d0879f0d1609c402b879d0f361e7c5f4836900aa013c3c886350c5e10642098335173a01342858c970852044c09940578f361e7487e8a6d0c4e102c20f81e916a62f2c01a80550d1a328c0258c5c809b1e743cd86270816107c0f48b53064231e4629804b83a606b2023c0550f3a1e6c3cf8be9009e1e4420f86350c4e102c02b8bcb09ce15fc0628035004e008c0f48b53009634cc6368d1f196a074c0d68a6d008e01345058b6b05e20d9c36488d511ae23e4067872e835b07b43ce879b0f3e2fa42bf804f09ce01543c886350c5e189c1b4812117be15c437d872f11ea23e447d88f711ae22f445b88830fe6187c23d815d0a4610a4099c53f17ad012e3ce879b0c4e102c20f80c5004607a45a981ed004e00d4027879f00ae2f2c27387a10f22012c3458a0b009a0bc453686c90f3a1e6c3cf8be906d215fc02784e70f2218d431388d511b2235c45e88f90fe22214397815b08f2033e37d8555064d03163ce879b00ae2f2c20f86390c6a107420c80ff1416033c018816714da00e40628c1c819f1e743cd86390c4e033c6368d1f09aa131c5e940cf80ae03163d0879f019e1a2a02bc6390c4e015c22d84d480af1e6c3ce87a10c7218d45e980c500ae00c424881318cbe1afa02bc79d0f362f4c06280571416107c31a86270832102c0b381e914da2d4c0598bfd006e2dac504867321fd031602784dd0f361e7402b8a0b05e207cc3c8841f0c4e102c01a802303d22d4c05986c901e62364061c8bd0fb1015e20f8639083a405202ac79d0f361e7c5f4804f0f221b540988055219629b41b485830e6223d447b88d300ae04cc025c7a10f3e107c31c841d01fe012c024868a80af015c03d879d0f361e7c5f486d500aa432c53683690f22160c39888f511ee234c3ea81f1009e02ac04e8a0b018603145c28bd305ca1374364409d85e213ac0784057809e1e6c3ce805500ae282c17887910f3e2fa436a90cb14da0da42c1873111ea23dc4698a4680af107c31c841d0202008407e40558262194c36a879d0f361e7c5f487a10f22107c31a862f0c4e1064209840b035a00d45a88057091202740e08af703de015453683690b061cc447a88fb11ee22f446987f302b6047423789e90d0a19842b883530f7511be027879d0f361e44099cabb141501563ce879b0c5e107c09881ad00ae122c02a86530f3e266431a84190265027609881ad00ae122c02a86530f3a1e6c3cf8999083e18d43178419013a29b4099c16502661bc204ec07b035a00d436a879d0f361e7c5f4804f0f2207c41b485830e6223d447b87d508de0274505446f8f3a1e6c3cf8be90b060da40d6803503e21b5409887910e62)) (q (ReplayFast.packedGroup 6 0xda42c1861f21de0562025c02321b9011e20984190c5e18d420f879b0f3a266402a804b009a013c536853f00be011c5eb81c115ee04545ce8335002a437a027c04f008f011c0268021009601543ce879b1332017464b8011002a0312027c04b00aa1e743cd841f0c6a18bc209853f00be0182026c04b00aa1e743cd879f17d2107c31c86350c5e1074209805f0202282c0f9804d023a2e1c53683690b06013c47b87ef02b214fc030c1c100c101363cd879d0c72107420f805f0202282c0f9804b0f3e2fa43c886350832059c53683690b06013c47b88f50fde1cc40268bcb00723044067815c809b1e6c3ce841f083218d40b38a6d009e23dc3f78639083a017c0808a0b009640ac3cf8be90b060da40f987a1091e198c0498b6b0d0a00dc328804d02b9024e3cd879d0c72107420f805f0202282c02584190c6a059c536902b0cf218e431784bf216d013e3cd879d0c72107420f805f0202282c027879103ad017e11b804701561e743cd8999009e107c317841300be00d401080f70022282c05481f305e213ac0798af70fa206f40c68187031e24640b58bc716a62f8c40683cd0bda076a02fc79d0f36015431a804b0c5e14fc5eb8237008e266420f8639083205a4536805f15ee02a40888011190e3004016848f191611c45e5405f80aa1064209879b0f3a18d4025862f0a7e2f5c3cf8be906121b6c5ce841f02d229b404c8237008e01ec4cc8639037a0424008802d0312123c5e590e3012e2dd4505809300bd0c263cd879d083e106431a816914da0154025862f0a7e2f5c11b80471332104c6108c970222053457b8cb9037a0956014903a846f012c0098019013102a602580550f3a1e6c4cc86350c5e14fc5eb805d022208da02ec79d0f36015431a804b0c5e14fc5eb8c97190e14640868c8e8097012c02a879d0f361e7c5f4841f0c7218d4317841d0832104c00b801b003a0704080833502d22bdc5058b9d14da043c64b8c010db600e45eb84391795012e3ce879b13320174008879b0f3a107c20c8047005218d4010816714da00ac02581330c9e265c3d0879f081602a419b83530cc21a14341846d048a11ac2a0825506120814653814d18190c26656814d182909566418c8b040b20a411640a98f361e7420f8419008e00a431a802102ce29b402581330f3e2eb4390879f0f3618d431385710cc21c7a02ec05d009601543ce879b0f3e2fa420f8635083202a464b848b02d229b41028bd70db62e7418481050dea2eb463c811f16a50176005804b0f3a1e6c20f8635083202a4245816914da08145eb811100ba2bda054c04b0c9e01543ce879b133218d43178255088d012e649879b0f3a0c9c5eb80551a66012c02389990c7218d428e80a91a520074097810d002200842484327808e1e743cd8999040a02a4649801d0022008401490cb183a32d40a68a6c840b015431a862f04a9074e32a84468097011c3ce879b133200b40e9801103a61e743cd804b00aa266431a862f021a02a429c812e83a7007405441ad859a0a2a030cbd702222bda025c047005a120c054801d183a1e743cd8999083e18d420c8c9302d229b40a690dd1969011e0258061008e31b4099c7a10f3e198c072c4811705011e02a806118e2011c0624061808e012c03080e50912120404cc0550f3a1e6c20f86350c5e1064209833502d2031429f8b9d14da026464b40e5808e02a204cc11317ad01860238061013202a602a8d3319de1e743cd84190826074a04cc04f0f3a1e6c5e584e70f3e2fa42bf804b089611e444288bd11f6011c02a87a10f22106420986630d06193c19a80c521ea2e72030c79d0f362f2c20f8639083a00d407f8a0b01c2025a02bc6572051011e100804b008e01543ce879b0f3e26643d0841f0c7218d4317841d00ae282c07f801501521a3404c80610cc6441204ccc25025d015e025805500ae02643ce879b082618bc20f8057002a04cc0e08af701be011c4cc863508320194033816504e240ec0724133806a013c27582f103e6012c225879d0f361e7c5f4807b01ea1f6c431888702662f2c2bf84788267012c054c0550133120c2448d3300c3324c0678d0c80af012c02380550f3a1e6c4cc86350c5e018403d8019012e2f2c02b8c971926120429f8c8717ae14645aa8c8e80af1e743cd807b012e2f2c20f84190c6a05a453680df0096011c02a862f00ba2bdc0888bd70a7e120402b8542812f1e6c3ce841f083218d40b48a6d00aa1e7c5f4804f007202a461080cf180101863cd879d083e106431a816914da080402580550c5e104c0e0809715ee04440878bd7173a14fc32e806100fa01fc5ba8bcf041e10d45b582050af50186214879d0f361e7c5f4804f0832102c5fc80a9006e2f2c5b58435186e1182025c04700aa1e743cd8999083e18e431a862f083a1064209804b01fe282c030809902d207045368af7012e04446128bd6813301843cd879d0c72107420f804b01fe282c31a862f0832104c0b481c114da2bdc04c801d009a025e6168c0101c2314a030c04b008e1e743cd8999083e189c205806116a607a40f38097207501863ce879b00c22bdc03d8639083a107c02580ff14161e7c5f4804f0c6a10640b48a6d012e026421480a9179612443278133006e2dac339805718a6322c05880b3209a3fb4641413380961e6c3ce8639083a) (ReplayFast.packedGroup 6 0x18f2485c51d0a0524163268648920341cc25748ff8892145c28248f98066234a47bc33b025523d61b4868c91d711f423248e98cc6120423248e1848e0822469c66311a5237619d8fea91af204c20048d5a01212ba469c48108cd233625885170891232e2c487209193108c461c64f0c9122fe235851721412206440878090c7218c32048bda07e140a45cc14d02521f9482448618cba21821e3c5e1078e026245bc66b0592096411f48b5a00e10b2459c4c71ff522c62a5854f1da921f643e8464915b146428e8e82914b3d9c28d8e8a913b091410448998a8213042344897914e206a44ac2d9047d221e28d885e8113038480787cb01112216082834b062d04d6211813491071dac06248819176247243fc65d003a112243ec4c1095521ce084831490c7229c2814861803a088a42fc50310bb40d4219485b8906009c03247058efa1c1242cc105062d215e26084ae90ab16842834853898e1152428c0c50ed61f620f7c70b0a0e1df42cb876282cf07bc0b3418f89d2063a0e9c42303a501360f8804c846707bc119484f8f2a25ca425ca1d144506f62be81bc8193005c06440938f2a024a422c79713d921063cf90b490770dcc84148398f3e4222398c7970e611cbe3cb872e836b07bc0da41af83de06ba0d8c1ef036106de0f781b68eff1e4c3bf47818f261e02077c1f301dd1cb63cb872c8edf1e543b7420983fa0822105c1fd0415081e0fe820681eb07cc07a40f183e603c20aec1f102b905660f8815882af07c40ab415b83e2056a3b8c7950ee11dd63ca87748edb1e543b647738f2a1dca41ac863107120ce45e889c906322f44424813917a204a001c8550005200642a88008fd321543f447e190aa1f823ffc8b10ffd1f9e45887e6905b235c44b482991ae2102410c8d71069203647b88ac900b23dc44047fd91ee212a3fac90d10a51fce46688e08fdf23343fe47df919a1f7a3e5c8e90f951f1e48087c68fb723fc46e46419192190230fc8bf0c3d1f6645c861e8faf22dc30f47cf916a187a3dfc8b30c3d100642f84008f6b217420040038f6a000a3ddc7a1008e427a3d5c423204507660f681d883b707b40ed40f383e603ca116c1ff045908a60ff8228845707fc11541dd83da07720c3c5fd030d025e2138096825f007409740618846018202fc42300bd02760f9809c8f231e6455d478f83fa42e23bdc58d21491d061b990b289e713cc5be473f8032418239ec423211504060fd810081f707ec07d40f983f603e207fc1fb01fd1116211844481fb07ec07e41bb83ee06ea0dfc1f7037d07a60fa81e883cb07d40f244438846110a224c4230891144621385108a1f109c287444188461102233c42508cd119621284648a27109c2894515884e14520b4c1f902d1058e0fc816282cb07e40b2472b8f3e1d02394c79f0e7d1c863cf873c83c707d40f141e783ea079a37ac79b0f1d1bce3ce877a831307ec0c44295852a1372365c66b1fd91b26200885b0d7723dc416468d8802187c84e88608d17215c20046358802218c43046278cd2134c01684688b3703dc05145438a96150a2bfc919107508160ff82048af70b3401580dc8aa70e6414545438b3e4102291c0750f5d148615482888a3f0b3401582428a1b0e7c145450b884e192226ec0470f421e6c31c86270d7e1b0416a84d4845f194419a420d8aaa1152036c07500d9011e335865f19fe011c0ff84dd0cbe0ad4086850b05120c5c18a828d066e0c6411788211202205c02b820d19dd142e32187a10f3a0a0435144dd8cd21372273c8cd11d5138e0fe820c88c3233448240478cd219ac023445b816a02f44e6441f802e40c2023c667008e197c69a404789ba0ad432f804705120e6420f833709c6118468f84e719fd107e20f8461015642b4313865f0c6a15a422d81050286432c0a4445b88b6118467f8cb50676347c273c4c706cd011e26e865f0c6a189c2b4862f0502430c2d784e3008e34e2271c4e31a3d1376313846101561e843cd863909aa1b12230c66b08c111b60fe8b7888c319a481b84610cce11b223cc01d043d0d9e8288fea808f1e743cd8367008e2eec3a28bb888db0b54236828b07321e843cd865f0d8a130423c8d2719f2345c66781ff0b4601e43478ff288f3137423c84e31a6911e623c8cfe89c7152c69444dd9a7634bc66f85a1208511b6323810d08da1454317862705aa0a2c265c3990b6911b62a087a10f360b54362828b09820e642368d2719f2333c0ff868f00f216947f9446d88da11e4664868f00f21694806447988aa21cc48088c303fe1a3c320446f8d1e01e42d284ae88db341466f81ff00f23fea1b3c79d0f360d9c5db44618cbe31b222dc45b1a2e153c656445b8a96155465844478eaa418c28344398206077c0cf4413a04a08b2205c02903be03721b3cbd90e8e2f6a193c8cb0c810c260109046808f1d3c3a48046846f07fc82e41d7816602d458841c1961e27d2036c1c50182000c3d587ce80d701b4002806a837b07bc088836502b9063e01c82e900fa44320c6c3c30131062627d830501fd061e27684d482cf076c40689190fa2200c07883f90369033e27985d10c7903163cc86c881531e741bb86e70e7902660fb81c0812f043428a409387661dca030c6550889017e32a844880bb00a406a405583de0ebc03e81b6809f000c82a817e809b)))) (q (q (q (ReplayFast.packedGroup 6 0x544908010997307ec0fc87a11926300a65acc390f4230ba494c1fb03ee07fc0708929195a1e8463b81a3193932b666381a31901250e64f892303ee07ec39f8ca7196218dc0fa863b03f207fc65a8cc7190230e46528c5f195a068c0a080d7006a24cc4948921007200444a1801d08ae123a65acc8f19671e8462a4cb183ee07ec39f81f503f207fc4938cc7190230e40d18933127a05340e28cac924f07dc0fd873f03f2323c4938c93802a324a656c1f703fe331c6408c5f1816068c00a89211ff9329e0fd81f503ee07e40ff8ca7198e320461c81a3126624a449e8cad194a05340e28c0b0042317a656c00d000a00a40258c5f01c2302a653c1fb03ee00ac0178025124e315463b8c9d185e300c645c1a301c224a2493c1fb03f2322c63d8c0718b230cc0a680e1124d322e0fb81f9191630a45fd8c51034605344994c8b83ea07dc0e2893d19162fdc0d18bfe991707d40fc81c5126a322c0a68c2a9247327c0fa81f903fa07fc6718c7d1986248c015802f004a316c6508c09194707140a689349247328c0fe8c9f198607fc67181f50022323c3d0892318b607146504ca383fa327c6618c7d03fe338c20b81f503ee104420d840903f200146478c5b0f4232840e2893d126a068c0a68c35002630223d0c1f503f21e8264fc1f503ee325e1cc8196992709740314c8f83f607d46434c8b83f607d40e280e11255320e6418432990f0b3406a4c83a06a141263cc54d2081265e123822b132e207a638c6a30d4a0f04636c5dd0de53196167828a8fd304ac22a87e910f53176011903a98af199c3c2871c83270f84300819303c9166e07b80130b3602841e190aa98a7040417b8286989f0dc450e872b0e2a4212623c7171439310e2c48728986f1614284856c9863197c4824c2d877a0edc505856c984b041c2b1851090730dec41c4c21a1320a4a54bc60507d21c6437a45958b2a0df40b449dd952e01fc04189dc952f2a5c04089b896b30c1408045938b0e164c0a24a8d8b2a059233cc67921ad22be4578158945728ac5ac81111519051e328821c8287050c0058146983b191c322868498330b3c5eb4999897a266260ac28707be0a22608c65f0d9a1b0a5a9c5d10bae144a44cc6cd0d4903063e687e3018222640954047808e2d4a0dcc0470371033e02380ce9077011c41d463d808e18f2210c04708412e5614e82868f4b1e942184b3586fe0a2a557cb351695290e5ca8a4302222aba565c1711595303603787b091c71b8c28288a711c521b6218886d0415217e28c885e980b17e41ed868c90cb21942194a179502047c50b4c01922e1e025fecadd167605bc5d84b09821616b40cc4b0594e22c240ba8b0497f314242d84be981ee01925efc49d0f652eee1cf828896bb43b44044af983fa1eca432c1fd10c9104e0ff8412945b2be45ae812114592cd65e0816f15dd281e03a8bde9317158428a488b8b6a144a3fcc7cd017d1eee1cc82888f430d2c09f459b8026166a3cfc5a10a091e7603c84ae8f37146421846cb903a10c231cca07086118be15a828689bb071403a81850ff204aa0cfc1090732067a227c7451669107637e844e883300cc23342958542006410f413387b61e02064c6fb0efd015e2128648808f13743dd84d30982011c636805700ee33bc0fe80c90266262c4bf40c989ba1eec269804718da1b2c67f8057083a106413b8cef00ee130414a82b50f421e7432a90b70d4612c482b879b11163fbc1158bbb004e0322099c04717d23432023c13308d6011c3d0879f0c961a0a099c62f0c7204cc26e4bf18642082a31cc62f0c72011c09a46399a661eec02b8cef0c5e195485b84bd188e01cc3d0879d0d460a3425884c10f36222440a86388f3712ac254868f0b2e1e6c69c46398f1e324a317c7a10f3a18e43178bf10c961a8c5e486a097e3015c6778d0d17d210bc803898b03fa23025f4c7a10f3a12c425b86a70552311a4c5c68f13152f9e32a864886cf13041b34be5866e0c641894be3873e14823e1c0270f852f165e280c497c322f422a4bdf838a03025eec86d09c51e6e3ce879b0eb52f6e03a87b097b3009c2334bd785520a1a5eac6570c912f4e3db87ce811b065c04680d4979f167c283408980de02225e6c81717973fbc1164bc9855212fa5e3cff904592f163b5891a9787009411f497188a225c44384bbb983a091c67f4bb986e21ca25dbc5cf0b692eb600e8444975700cc1214ba987d6079a5cec58d0b0a118a5cdcc6318ca18f25c3c14b00d12e1665a8cb308412e0e3db8b369703145c2cb851296fb068c04587cb201d2de619d822c96eb150428b851096e719445b6c65f0c912dae26086c696d3109c85d4b5583ca03725a9c3bd05e610825a8c66908c92d3e6218c4108412d166698cd108412c7628c86e29617146474c4b03866e08b257bc4711abd23de2a788f695e7152c2294af1a1261e02566c37304f92aee198831286670ccc8664a8b8a0611ac2a0846694db00cc0168e1494d7403c48e888d10f9291e26788ea944716ec2194a1d86e21c82505c10d062928262178a0790da08224f6c2b51fd527a62a0845290fb11ac43e49db86f61c8226dc4db0fb125ce4b985129333006c2224997902a23824cac52f0a2225ce003844892e3401c217491d8f4a10ba48cd0730a092436798851d1ce506e60cc81f70372) (ReplayFast.packedGroup 6 0x102461a8c2b2186268c51090cb024a294c0688a51022a082c40d87b1015a42fc61450c38222043c43650bf800a323a827c1f503f22bf408f8a308f731ee46154b5b800a07ec0fa90c28f7307ec0fc87b900d62fdc5e38c3b0c6e105c3188409003e42fc5ad90c9188a194486a83530cc21a24399904ea1ab432486587b903f607e40358bc7003e30ec003800503ea05040688a510a4a0454869cc49066228f2068c6370c620342865c1f903ea288400381f7033229540b88c32a1931ee40fd81f900d62fdc61c8bc7003e42fc00380050c6e07d43188111021e053461781410a82432401b8b67040a14dc2b08c3ea19318dc0fd863113ee2794198853e96b707ec0fc8b5b148a00dc4f550bf978e30ec00380050c6e07d431881f9066e04fc617814d06260cc4827c53f1892149452847b9987200240038005082e07d4208841b03f230ac8278337027e30bc19d8c4b0626085413b87b90669413e122800503f607d40fc90bf1346288482790c3856a02c406a8c28a09f2f1c61d84170822106c204904f17ee005461a8229104e207c40e881508620454105504f808a413c11450bf848a2f1c61d8007000a18dc20b81f5082218c420d840903f20444087886d186a005410a8bf71716053429b8c2f028215042b08205187d1b2e01a8bc71876105c0fd81f7083607e44dc8a13006e2a4485c82b521760cdc1188275187208541148c2b154e209c08986caa17707e40fb8a1303ea29e40038005027e2acc08f8c2ea17307dc0fa8a7903f626e400280d5217e2a825e3c01700362fdc204841b082e104400e8c35178e091c85c8c38978f005c00d8bf7185642ec0a68bc6a17f02c46144bc7800a001c0fc81f5003630bc09f8337002e10a449087a1196a30f45e350bb802e006c5fb801d000a248420b81fb03ea106c0fc89a31462288413a80450f8e1e9c0568c87185142e600d8009188a199446150b7800e00140a68cb4987b001c002841703ea07dc208841b081207e461e801d003630d413a8c2b17ee30e41238a9115fa28c40b6814d021e30cc6178b57032e0c1c09f4c3d800e001431b841703ea07dc2088631083610240fc8c3d19ea303c00c8ce704ea32141238a9115fa28c40b6814d0222332c6548b67033203440a050b587161d72859c37306d60902858c0190566088a5fcc5cf0bf62fe2856c5a30a0d4296244802708c9428e6f181c51cdd26a64e6811f1351427e3258b6ca13b01a4031858709f218f22b9c3690b06056c88580f28adf15cc311856ea127109c21285870ad1424621284ef09a9422e25984b50fad42261b682f5046209f2396c3690e59421e30681e8a107008c0a45077821a420c18b907507c2079c2ae9076a10704341f38ca703ce41de3008514a0e7168c282506584860904189831707be0bd41b99063865e10822c6c58d0b0a119a2acc7250e3e156439542af85620ab421042ab85560abc21050358a0640d4218506185e6108282ec66f0c91415e3e2804286a300bc1a88242a0ab153428150518a4a10c408c904d8fc221ba825c4f901fd411e3328240a08b1784855503b86d6011a4b8c65d0441259e1508288929f124c233492f87de18340f3492d88e225c2495c92d12aa253c495492d92ce24b405e892e92cf02c44a78966a06f0b2c2104fed85423fb2815c2a3050d40a61b884209fdb3fb414347598bfe1d6437a50258c120fa437a50238c120f8c37a40cf8bf6033a810c4b7085d407e15186570d5140563038ba8929f02d4059894e9fdb0b4c144829580320a8414a8f671fda088a48cc63f0b4224643ce50118b3e1412806c6cd0d4540260028ff185120a1c10f82231fce0ed47f84fed876a3fb27fccc1508413fde33486c29fe30f7c7f6c2f508413fa643384309fcf088c1b9821e9ecf0a8400c829506e6088a745c5850ae134ee30381e6900320044494d39805619ac16c82429a6b175c31e45678ace0512699c03308d134be14f82889a3f0b3c68f4d29876a0a22693c379027d2eae3388baa99df167c6774cc9859a00ac3358cc90359348633289049a3f0a2c1db82869a2f0b0c17f82869a1f0b3c1434d0d87860a22682c30519ff2f5c07e4bc38cd62f0a364c1fd03fe00dc1b286c9049d2f0e1338bc299f319ac3634cf18eb22a5a067c587019d33be25790730a0d337e167823e99af148404c4cd386e204b43954ccf854e0e3e1c78288996319c40198cb0999308fc65ec28707ba32e61b68c8a996308fc1b6828b07ba324e649828a994f0f9c09d860703d1328e167866b194631941f081e9050e00bc121823f068e322a651c60b0c1a1b1a649c28719170bec1db842096bf0b3401589478cd608fa49ec525086124d6332868892671f84454492985320a1a493c02b190d248631b862903f607d40fb81f903fa07fc4908007001604240868105124e331c6408ce3194a1cfc61c81a3126624f40a68121038a302c4a38c5f00ca15ac22b80d6924f18dc20b81fb03ea07dc2088631083610240fc81fd191e24a44a1892718fa330c62d8c09038a019449e89350346044461a895716be02824a1cca11246300a494cc8f03f607dc0fe89291942327463b8c550e7e322c6174929991e07d40fc81fd124e31f46618ca318b5248e0fd81f9004a324a490c1fb03ee07fc64f89230e7e329c6588943196a24a465c8c0b195a)) (q (ReplayFast.packedGroup 6 0x1a3c2cb81f91442248405680b31fe502be00381f703ea026c63d8197033207e45098bc7190a18dc3148631191a14dc52885c70a3206c410b89130b5e1d0c3ab8a5907661dc204dc21500262f1c00286370c5207ec0fa863b0c6207e40578a21029e02b404d8c3d190e2e6a04dc1f903ea02bc51081f714262f1c10a814f02da0064003809b192e330a04dc1f903ea02bc51081f714262f1c10a814f02da004c003809b193e301a04dc1f903ea02bc51081f714262f1c10a814f02da02b400383870332065c3d285c7022a28f41838a4507a6026c1d782e9036a200c40490e921da076c30980f0813707e40fa80af144228f410a8019060e29141e98005000e2f1c19c81f71426053c0b680ad081228dc271809b102e29343e384e5008a059c12282470be617e45298a5b15a21d644d48cfc8f4b10c4433886f0f8e1f84022811905da0eac1018a37013629342e584e5036a2d74078438783f207d40578a2103ee284c5e38215029e05b4056800503f631641c387a50862219c3e38045048e321c66347a5800a07ec0fa81f9015e28840fb8a13178e08540a7816d015a316406a80d70b8e1e940da83af050228da3d2c1f9101243b404e86b514ad0e1e0fc81f5144207dc509800714920f341d287a50a2e171c28d81b519a2200c28890e920d60c5c0ed83870bf21d0c54b8a5a8f4b10c443787e102320c6418a414f83f207d451081f71426004c00c8007000a053c3dc8197149205bc3d247b9800a001c00c8013029e07e40fa8a2103ee284c00487b9033229540b887a5998624843d28aa68f73053c0fc81f71426248419c87b90f4b04543d247b9882e104420d81f9147a0cd418387b91942300c51882751a4209fa518c4170822106c20481f91462091c5c2904719491ee60fc8a4503ea2884490812514a61e8c3e288150f7209145538ad119c60cec67689a919e52b4611c8240954f24843d1881503f607dc48e84e3096227be14680a48f7301141058c08847318dc314866f0ce215c20a7c921181e339c0a78239067232a43d187c5008a09141238cf51a1619941208337117215042338d070aaa0d34688433983f207dc50981f5028204fc0688a51022a0c1c51e423983f207d451081f71426065c524816f1995053e0fc81f5144207dc509819914aa05c466540af842a004c00c8bc7000e00140fa81f9015e303c0a680371952050409f83370f421504607814d195218dc20b81f70c62106c67a8275040a2a4468381110ac214dc5b340af800a001c10a8019002608e40fa81f90f7200dc0a781110862219c7f78339180604fc19b89ef015e2a9c7f58c0a8673085400280070032004c11c87b9006e0ce460589ef154f07ec0fa8b1703ea07dc5534339829e001400382150032004c11c810f022210c4437903909c60ebc4338fef0f720bb401b836503ea07dc4f780af06722a9e03a8c97180d0ce65f581eb01de030c20083391fd502be0fd81f5056a02bc06a8bfa9353105c208866106260cd432687330d11053e0028007042a006400987b905da00dc1b28239178e105c0fa81f7081229e44d48aa718062d5c090814f06a627bc56986fb0e2e02b456b80ef0e5e426c3ea4aa7935218dc0fa81f70c6207e40a0854116b60c1c553811315a210c429b88670ac23fd42298c1296b707d40fb8a79032e2af4603817713dd2d5e0fb81f514f207ec4f780ad162f321c5fd49ef924207ec0fb80030f4624744378815096210c40528113051a138a4d4c1f703ea29e40fc813f1566047c60147b98472248420b81f503ee106c0fc90c31fd229e4548827504fe19943dc8231027e2acc08f87a3015a147c62a47b983ee07d453c81fb01aa2a840588bfb029a32ca11cc41703f607d40fb841b03f230240a68037194204fc11c8a79152209d411880d50d962a8211cc1f903ea30240a68ca1027e00dc20b81fb0836043c11c8b57162e09d411880d516ee1b2e0588c5a847307e40fa813f082e07dc20d87a1060e09d40cb8b6115fa05bc6614215978e105c0fd81f503ee104420d8409187608e436589c914f232d457e8c2b021e430c58b821518691b2e11c8bc71876001c490841703f607d40fb84110836102461587b906fe30dc0cb89b90d9630cc65a8bf702ee005485b87a28f7330ac11c81fb03ee1ee44dc89ef1352043c4f5830713c91ee66158239178e30ec20b8411083610245ad8cb5209e30e43dc90bb0d960cdc5fb8229002a207c85bcfe91869413e11c8cb518562f1c61d841703f6104420d840903f2413c5fb892300d630d486190b9046242ea827c225185642dc11c4fe9a00e20542188113041532d60fd81f9048a00dc0358bf6847307e40fb8239142530de00381f503ee0dfc0b78197186508e63dc89a903f229140fd89a303ea28845ad8a390472432c1128007000a18a43d08cb5069a312c8278c371fd1413e0fc8a5308ce155461f4fe983f607e43dc89a9148a268c0fa8a2116b628e4118806b178e30ec5288c2b0a4a0454869801e93531ee400380050c6e18a40fd81f503f20cdc09f8c2f1fd20914035824117ee19bc3388c4b0ae230fc2aa89a9006e294a7f4c005000e07e40fa8337027e30bc82787b9178e30ec85f825d042a2fdc615814d008a28f43e381151fd142fe002800703f207d419b813f185e1ee45e38c3b1242105c0fd84110836) (ReplayFast.packedGroup 6 0xbb401b84010672030c528477183ea05bc0fd89cf074a18dc0548a1d0cee2d2c36a8771122229663b587908e2318dc20b87110e5230c450e4a578ee22d2a52ac03909d2294e0ae8a51834603d219cc03705da0ce40ae4a4d8dd62b8a524c1f503ee05ec0ba8749151129160fd81f5138e0bc45974a3d83ea07dc5988171159109860fa81f704c128460fd81f5138e13ac26f8b2f0d622ca246bc1f503ee07e45088171143d221604e81a302b10e060fd81eb03ee07e45628aef15da26fc50c8aeb07020e0c3ca8369019b0bc427580cc8dd32bb40b78b488cef05bc2e68b4a8ad707d40fb81f9145205bc50c4559823e0d6c46b81dc872707d40fb874f0e8e2aba1c5c1f503ee1d14130cacb166508be1a6866b0f0a1c7c11783130016003c120864906f6194c130422f869a1e141c5866b0e3e0e7483683770ad615643ad83930bf608bc13086e90c92003421385b1048618c41648420845f0ddc2c4866b0482003432486e9045e1caa2b5c66b0f0a0d34836871f0b121b9c39582610482003484242618cd60d343c2871f20da1624395855907260e2c69c86771082098432490c5084231fc212863b09a915661a6871f0b120c4418b90050eba1d8c442800b001e1b9c2b582410c9219dc2ac438b871642d41e0831094770dac1a94a3993f221ec2284a3780161194234846b0a8240d2456d0a31cb9229645688a494631ebc2824a219a8e359c4858d6a94130e24144494f93ee253a2b5c5fb0ad506063fd818094030dd42c881688317062c2ea81be93ff04ec4fec60703c9040617e810093f701d400149f983fe000a4fbc46709de11a24f7d0ad0b4642324f5c7770ec1279637983bb065a282a4d4c48317b1268e44984ae85a3183437a42c585a20b14210493582120c541b58316915f195c804481787ba088c65c90cc901f10bc24b8450901b146c282412f884604ba401c7df10311f860098ffc8f73198446447a98eee194c3ae86b90c911e9633184810c9e1a1a377c00701410346318862901a213f40da85b08ddb1ea4450463983f607d449346198c3201bc03a8c328c3330a40388c588b5b0cc48664575856a2cd213bc06b00ca005413b45278a8205021c3c13f028600c42b4424d8052035a10ac54b0a9a32ea0ecc51b1905074631b81fb0c7607e4031806b002e12320dac109193d06c66668471180d0346068807900ee3164634810b193d06be238809a81a307ec0fa80d102cf0b5406a414f83ea07e4083857481a30014068814e82a30b54145414f83f607dc039807918660aa404f40d18016327a057c6370c5218ec3188b9b0a3631a204dc63703f607d40fb863103f200140038bc7042a0064009809b1372268c4e480af0222043c4fb89e50a7e1bac37686ef0daa27f44ff83690b060ecc2e6814f01a227ec0b881b5100e426c398414f83f607d44e481f9134607dc4dc84170822106c204814113f204846508c031952430c1228247170a24d465240af83f607d404d89c903f2268c0fb89b9042a004c00c8bc7000e001420b8411083610245ff8bef190a28ec057815101a2053c4fb8c770b8e15f409f81af03a2059c0ec8c7b0bf2065c0d88a0082cf07ec0fa89c903f2268c0fb89b903d605b40b38aa706ca09341d581590673211c3de41d1901e20448338847036e0fdc0ac41b18e321d620d7c3f107e622bc0db415183f607d44e481f7137206644fd817118f5053e0028417042a1044204841b003228ec0098bff01362f1c642814f048e41fc12681fb03ea27240fc89a302a2001c0578bef03ee26e40f580d113ee171c0d78aa7075606dc10b840103a20ce20d7c09b178e085400284170822102420d80191476004c5ff8c85029e091c83f82451922199411f807705b231420a7c1fb03ea27240fc89a3023e27ac20884170836102451d89d502ce09d411880d513c602dc62840af83f607d44e481f9134605044fc812118ed026e10a801300322f1c0038005082e104420d840901362ffc6428a3b015e00dc0a781b10c2e171c436863907560ba41c38167015a05b40788b5d035d0e1e5ff80370822105c20d8409147632140fa83868363001400382150032004c04d80af0362053e5ff8037082e07d40fb841b03f229e45488275029e08c409f8ab3023e31da0a7c1f703ea29e40fd80d5029e2a820d8c2150026026c5ff80af006e104420b80190836102451d8bc7190a001c00281f503620e1e57e827502ce07ec0fa80770673321c62841b1990a104420b841b081228ec0fd81f503ee059c056816d18a231ec0d880d5032e2024410833914120ebc1748292867307ec0fb84b1050202920b3c92103f607dc3d1891d102a12c44f78208815f085404d8bc7190a07e40fb8a1303ea2884057816d02de29240028167124207ec14080a5096224720b3c1f903ea28840fd80d51472053e0588c50815f07e40fb8a130822085420b80190836102404d8a3b00262ffc5e38005029e171c057414f83f207d45108c851242105c208841b081210c443390070f8e1e8c02280ad048e3144647907e815f07d40fb8007042a026c63d8199015e16b400c8417082218c40fc814f0daa0cd43798a3d0dba29620a7c09b03f207dc50981b1101243b4403880d100643a405784fd18f607d451080070a4e184430c814f03b60fd4078414f83ea07dc0cc85ad1936))) (q (q (ReplayFast.packedGroup 6 0x7ec4f881f91496066c31b841703d62b2c0c78bf30e5603345de88410cf62d8c0358037183d063e0cd8acb02b201340d481fb13e207e452581f5165a25dc0f581f70ca627ac61e80590f26063c5de82f1110a18d430a857d122a2ed43ba86e51781063e3298977186d056602681a903f627c40fc8a4b03ea2cb44bb819b03d607dc1fe835b06d20d8429a86e917121c4402c85f902b21b9c3758aaf176a17342be81110eea08cc489807d00fe22ec5b78bfd09d61a645de415983f2292c1b486e906b614d44bb8637189d01360fc8a4b12ee18dc36a804d06b60da429a8c4f0dd1013620886310daa01345e086f303f627c452c8b6f00fa0ba40d481f9149607d45968977033618dc20b81eb02b2069c088810f176a2e2429f8539066a19545b382010dd219243b182970f2e160c84c8b370d721aac0e783d710a22dfa0acc1fb13e229645b782e9035207e4525819b03d6056430d86150b0601543748217159610020acc1fb13e229645b7807d05d207e45258977033618dc0fa81f70c76063c5d781590c2e172c2e3910d17fa2ed401a8037086a2d8c33c849282b307ec4f881f9149629645b7818f175e01f417486d5035207d4596819b0c6e07ac02a8bd1100e085c01b884716c6056441c81c70dd21e5c200404d809a1ba436b8bb50db22e240fc8a4b06d22b440fd89f114b22dbc03e82e90daa06a40cd8637082e104431883350a7e080421a8297175e2acc41b404d8daa07ec4f88a5916de0ba40268bbd0f2a06a40fc8a4b033618dc20b81eb0e562b2c420867b16c62ebc1b28ab308012b4636a81fb13e229645b782e9009a2ef403e81f9149618dc20b81f71762029456886e90e56210433d8cb516c52b460fd89f109ca29645b7807d05d21b5431b8417082218c436c86d717122ed419a853f040210a484b4a598daa07ec4f88637082e10440db8aaf10120bb41788b63177a210437486d921b62e22404c1b7155e07ec4f881f5165a01345de86991762139403f880921da03c405880b315a120260fd89f1036e2abc0268bbd0d322ec403f81f91496105c2088809171e2e6c5c4404d8b9a1e540d481fb13e207e452581f5165a25dc0cd863703d607dc02684eb0dd22b2c3c888d911b61dac0618635177e0d6c5b1853510721c445d780590b0217e43ec41b7835207ec4f881f914961a5c34f8bbd176201fc2e58a59101206dc64f810f1711327e20b8411173529660fd8a5913e106a60cd83f9075e06a41d583b316de2f0434b8bbd193e07ec4f884eb01ea030c46c80c4993f2dbc5c481fb13e207e45258977082e106c01a803700722d8c5d78c97841e19e413f4c878eea13945e94c7f83ee07ec4df8ac503360ba41788a9b0d2e2baa61ec629081241bc37a4b778d2a0e2a53fc1f5033627ac53a876d02e2235c3728b2b022229fa3b6c19b14ea235c4f586d503ea07dc4a08b7700b21db437286e715862a940898a7f8b4a326a3b6c1f503ee29dc1ed85ed04c20e2c2df8a7f0ed929d64f586d5033607d40fb817502f624fc5bb80590e9e17ac1e78a7515120e9c3b78a7f9802242253ac1f503f207dc50686e50dce29fc53a8b478226326a575c1f503ee2bac0b78b46986f41bc5cf4bbf806e0d9407a81a90c692e7e31b84170d9a1ca25bbc62908121bd4386812c8dd3066c3748bbe96cf18dc04b8c4720092abe0cd81f503ee2aba58fc3cf0efd2bbe1518284956340744bdc7dd0f451ba60fa81f70dd114d60cd81f503ee2e7c58f81711561066e0fa81f7033614d42908c328fb71f6c37148df83ea07e40028007028114d6577863b0c6201ec46f8535097e108c61b453583ea07dc0cd8aef13d62ddc66c86370c62108c2138ccb0a6a12dc5b3897a986f1d843358bc78d3619225b3c52518f5277e0fd81f713be01fc54d48df95de237c58ec7850ec5237e0fa81f703362bbc4f58cd9082e104420d840903f2336c3b087630eca1df45e3833706a6041418a831916ce2d1458e88df11ce1c2c2a0854b028200c46664b1d963a2fbe66a8ccb17b3197c4644b6783ea07dc0cd842716cd2f1e20b841106220a245cdc2a306692dde0fa81f703362d9a5b0c2a305112bbe0fa81f7033633745b08aef16cd2d860fa81f703362d842128b67a13e33525b0c1f503ee066c66e868f05160b5462c85210c32248466684c71fe52d76366865f0d812d6e333812c96af157c28a4b4d85e20312577c4170822106c204842715dd214617884eb10a123d62c188f49693109c08690050c9214541a58238966b0cc429c4b33891e026a58bc64d0e661a0a3a4c64d0e661a12227c44f0e921d1c5a6444f889e2cb2577c59f16892bb60fb81f5127e07e450685770b062a043878a8695af19743244a53a1b22d045294ad387b60f5c02c86b316f52b465d986b516f504ce2fc8132910b221427582f10d1a10040d381ab018643e404e81c502b122161788884809b0bc42c1836907660134442c1cf039a072420080c321f22212026c3b30b9a13ac178858306d21a3430f81cb038e2d0404e81a300992b2e4bb81f5165a07dc1ed83d300b21c445cf4ab3a1f2030c2c08a54954f18dc0fa836506c22c0458d86eb1071295e31b841703ea247c48a877f0df61c8436a86e514ad1c3e31b84170e1e1ca4550cc310e41296e0fa895d03ee0f241e78b2314a31c4402c433986ca) (ReplayFast.packedGroup 6 0x2a606481a903ee013456281f515060f340fd89bf0c6e105c0f580f3018606ac0e486e90e4204cc05489eb15562fd41d08400839307dc0fd804d137e06a407980c301922b140fa8a83079a07e450c86370c52105c0f584090f2e0da42b98401023a047c09083a315722ba454d83530ada1a745a441ab83ee07ec02689bf035203cc3e8891701862b140fa8a83079a07e450c819b0df606ac3748573023e04840e48ab915d21dfc38c8058835703240fb804d158a07d454183cd129607ac09981d708020e8c1d08a9b15561a740d5818e83af07dc0268ac51296066c0fa87990f262bac02c869103571c34324413383f207dc0268a1912960d6c1b08ab915561c440c740c9835207dc0268ac5033607d45418177079a07ec4df8aaf0356183c2e485c517fa2b8c0eb821700b21d7c099833901e61f44119891701910ce60fc81f7143207ec4df892100722b5448e8297886a344a119c1ab03ae07dc0268ac5155e0e9c3ca81f515060f340fc8a190c6e105c0f587d301861edc200876f06d21b5439086e8826701340fb81f5150607ec4df80b315c202c4551819b042e01640d581d703522b1435a8133178a2baa10bc1f703ea013454181fb137e085c570823301621af45514233809a07dc10b8ae1155e06ac2e28ae303ea066c2e48bfd0c1e2b141d3879503522a0c1e681f9143207ec4df894b03d6156455c87110dd20da43da840121da204c07981dd006a00e40908ad515d2115c3bd421783ee013455781ab0b8a2b8c0fa819b0b922ff43078ac5074e1e540d48a83079a07e450c81fb137e252c0f580b30ab22ae438886e906d21ed487680f301e200e403d84f315a9075e55781f503ee013454181fb137e2b144a5819b0c5210243a187470ece03bc02c8ae10dea02cc333812d18de073e16a80da835707dc0268ac5155e0e9c3ca81a903ea2a0c1e681f9143207ec4df894b033607ac0d5874700b203bc57080b30bee156447a8ab90e221ba2077c7430c5210240fa81f703362abc0268ac50e8e016437a8667129618dc20b80ef025a0e040dbd09f0e5506ae0fb804d158a0e9c3ca81a903ea2a0c1e681f91432252c0cd8637082e07ac3b989091226245448b863506b60da41b08ab90dd22aac38880590bf21dfc45d86fb0afa293439041a983ee013456281f515060f340fc8a1903f626fc4a5819b0c6e07ac30e861709ca13ac26f8bfd15d62b8434c8695155e2a740778773122a18d41b2835b06d22a4c55c86e90cfa1ab466940ef833607d40fb874700ab1ac402c404d833624840fd81f5009a15ac0b789cf035206ac02a83f307060f2c52d86e90b0606dc55786770126243c4888915108e43b40e7815d14a6056c0d184df00da03ba0e7c19b009a05bc0fa81fb139e15ac0d481ab00aa0fcc1c181b70cee2abc049891315662ce4488876b07962c441e48b23006a00dc58090890cfe1e4457541b7833601342b5816f035206ac02a8a5b0dd2160c0fa81f7079e01641e58b1103f6273c1d281eb0d662bac27581b7160a1a7c59d807f0b96073c46c80c3117603c426486bd1679073e0fd81f50f22273a0dbc4eb00fa0a4c84c88d1018906ae0fd81f5033601340b789cf03ee1e643ca8aeb16961a5434b8b3b014a01fc5f641a983f607d40cd804d02de273c17182f116222bac35981fb03ea066c026816f139e0bc457581f705d22c1434c8b3b00fe1a5c557875f089e1484626405583ea066c026816f12ba0e942b581eb03ee104431880550c2218542bb857d0b0616045a18b3f0dd22ce43878aa700b218d452b874307261b94379405583ea066c026816f12ba15ac0fb805506b60da41b08b230dd22c6c3888059031e2abc33b83930126244c4848917035217c45a18717173e1dc457541a983f607d40cd804d02de273c0f588bb09d61dfc57586fb173d063e20886310dce05663b186f280ab07ec0fa819b009a05bc4e783a50ad607ac0fb87b50c6a2cdc2008821105a1dac48a90671566056419c818f00aa1a3433b85cb17fa1a540668aea80ab066c026816f03ea07ec4e783a50c1e03145758055155e1dcc22786b10d66075c59e405583f607d40cd804d02de273c1d2856b03ee1a5c34a8b05167601f414b8055218612e20c7c1eb009a0e9459b81590f6a1dac87681fb03ea066c0b789cf03ee03c403e807f160a2ff434c8b4d15d505660fd81f5033601340b789cf074a07dc27284eb17fa2bac34c8b0500fa3082026c19b03f607d40f581f703f225dc5968a4b13e206a40ac818f0dd21e5c2c181b70ca627ac61e805907b622145de804d17661ab4324404d83d6066c0fa8b2d03f627c40fc8a4b031e1ba43cb858302b206a40fb81b70ca625dc4f58c3d00b20f6c4428bbd0bf2013426f80b303560ba45b78697155e173445d89130ee906ae3da868d21da06ac07841b783f2292c0c786e90b061e5c0ac81a903f627c40fa8b2d12ee066c0f581b7177a0bc427588850396071c1eb83d30ae62dec29a8035006e00e45b18baf0cf242220dbc1f5165a066c0fb8ad3031e1ba43cb8159009a06a40fd89f103d607dc0db8635101224545b7807d1892029434a8aaf0b9a1dd20dbc1f91496063c37485830f2e01340d481fb13e207d4596819b03d607dc17482e316de2dec0db86990d662abc5d880590b9a1dd427285f917a5063e0ac804d0352)) (q (ReplayFast.packedGroup 6 0x137c55f8ac10d2a09840bb874500a905de0b881f703f626dc0f588d70bda05740ac84e5157e1a541308699153a00dc17680c90ee6071c487884702b505760fb85bf0b7a098434a8abe82b300dc17680e781ce187c5a080f2819307ec0fb89b703d6185c2728abf0d321a5454e82610c6a24543b9409383ea07ec4e3819b03ee032452282e905c62c145868699164e13943598092819301340fa81f714ee17040fd89c70152066c46b83690f2e07ac064805902ae024c27284eb09be2c9c5978b290d321a5435a8b0504c22c341d7877307b22e0a049c19b009a07d40fb805902ae17ac53b85c10152235c2c1879703d6104431888bb1226024c0ac826082af104431887430de60e2a077c1f503f6271c0f5867f01dd04ce01c84e901d3294c30f40c9809a07d40fb8a770b8207ec4e380a90336235c1b485830f2e07ac06480e90d9a03be4288b2e81d307d40fb8a7703f6271c31b81eb0c76033459786b114221acc59487bf0c3e2c3444d8b4121b2294c05a84cd14aa00d42258491164903360f588508193066c2ce804c815301340cd8637082e07ec0fa81eb03ee07e405481710b8205d44e38a1f12a62cc406680e910721cac4208b2501922cbc52285810f321e4446c8ab311760d6c2f58a510a6903a6026819b015205c40fa81751662254c2e081f70daa194c4f58c3d14fe016413085eb07160ecc3ba8909122e03a41fa878081d31b54054819b009a05d40b881f5166229fc13083b30b821dd4488876b1212245c0fb865313d6254c61e8059071617ac06681fb138e18dc20b80e907e61dfc37d87290cfa03240628b2e81d31b54054819b009a05d40b881f5166229fc13083b30b821dd448a891303ee194c4f58953187a01643c980cd03d618d407483d50a6903a60fa895303f2287c0fd89c70c6e105c5598b250d021ca438a8cd2819b01340cd80a902e207d40ba8b3112a607e450f81fb138e17040fb8afb006e033436a865313d630f453f805904c20e2c1d98775121e211c0de8b2b0dd62c540878c9a819b066c02680a902ea07d40b88b3112a618dc20b81b6819313ac2748b2f0cf62c92054c04d033618dc20b81fb03ee03a43b6872b0152032446b89b7019a03bc27584e9158e19ec55e40ef83f607dc4db8a8f006e0bb407780f2819b07ec0fb89b7151e00dc176836503ea29dc20b86370e5607ac20881c503961b3456387990f22033446c88db21f243840ab825704020c7419a8aa481df07ec0fb89b7151e00dc17681f514ee17b420b86370e5607ac31881f90faa030c5a0880511b20314563867b00d62af45f5858108f6187c21485bb0a7e2b0a064c4170c6e01343b6872b01921bec0cd81f503ee05ec49f80ef14de04cc3668a84826707d40fc81f7033601340bd8a0d03f626bc01b82ed06ca05f449081eb0f3213ac3c888cf11b2236c48b80c321c203d412b9049201e1f7c3e5813315da01643a78b1e826743e41b288bb02ba16f42dd901d0406022a054c19b009a03a431b876d03ea07dc054883902ee05ec49f813282ef24840fd81f503d607dc46b89b714ee2b1c55e81790bda1e6427587910b0200e446c8831117611ec2de85bb207904ce026819b124207ec0fa81eb03ee07e40be817b135e28345428a790f3213ac3c88581007223643b5883108f6000c43780ef0fb216f451140ef809a066c0fa81f70bd6179c02c870f150103a60fa81f7147a05ec54340c9809a18dc20b876d0e4102a60268637082e07dc0548ac90eda2102054c04d033618dc20b81f503ee05ec5438a75108101360cd8637082e07ec0fb804d12962b144df80a905d20bb41788a9b15262bac34980c90dd219f4837872881930134054819b03ee2b140fd89bf05e22bac06482e915361a4c1768a9305c62a8c1fd81f5150607e450c894b082e10242c180e902b6047408f812115722ba411883530e361922074c04d015231fc55781f703f626fc1748a9b03362b141788aeb0d322b742e484e507f20ffc0fa8a8303d61fb442387b70fae1dcc2fb80ef15c1039e0e281cd21e2056a064c1f703f626fc1768a9305c62a8c1748a9b03f2286420b841b006a00e407480e715aa19fc13f827d05660b6461440a983ea07dc0268a8303f228640fd89bf158a252c0cd84170836032405481c5016202cc5518ae10d7a04cc1fb83a307422a6c555818f0dd2160c0bb815b006a00dc01c8a93192e2b520bbc1f7009a02a40fa8a8303f626fc0588aa301662b8435e8ac5033601640bb81cd079a30043f5413383ea07dc0cd804d019202a454181fb137e02c455180b315c21af402c879302ee07340e28ac5079a07e450c8637082e07ac0d481ab0dd204cc34587bd122e211c3bf815b0df615f439086e515c506ae2c1836911e106a60bb81f7009a07d454181fb137e02a40588aa3033607340648ac5079a07e450c894b082e07ac20d8035006e00e45498ad503521ba43cb83690d16245c3c080590d7219e45ea827e82ef07dc02681f51506066c0648ac502ee252c49084110c6206aa054c0c903ee0134562819b03ea2a0c0bb894b1242104431880a903571d0c3798653187a01643a687b2815307e40fb804d143207ec4df80a9006e2a4c01c8ad5006a252c31b84170c76106c33c849104fa09fc3388bd4835307e40fb804d143218dc41c89eb0dce1b945558b4715c5) (q (ReplayFast.packedGroup 6 0x7d46514261859e33e2054c1050151095e1f389fe829f00c40a742358ce234ca119c6632149085e32b90b084070fbc16841d787de421a0e6c671083107262c48c46838f13ec5ac41bd8caa26620dbc10d0a2106ae1be8a8c83530f8c3ac419b8cba2eb20c7caf30a9622f20bec5970a8214520bdc2a3043a088c0038015050e422418941778482090c12d8259206d05d61c4832d062105961bc816482bb1094338864882b31b3434241578c5a18cc2778445088604ce32c853881eb0e2416240ef820a0c4a076c5b90c4216da074c51d205d039e335802f019b0b2412140c98aaa114a054c34f0625024e2e986f280b307c41b08b3680ab105c20d8673046a09f2026c1f503ee066c026805502ea05ec06680590152024c30786130bd229f40648a89074e1dcc488876b03ee07ec0fa89af0d622d3454240c983ea07dc0cd80cd00b2013402a817b02ea02a404985e914fa1adc49f86490d3a0a22054c1f503ee05d40bd893f082218c43a18a490de6194c61e409383ea07dc0cd80cd00b202a4026805502ea07e40bd8a0d0b0607ec4d7879703d6039c1f883cb14e603a40498a890ee6244c45d84eb0d662a12049c0a90f2e066c026805502ea05ec0fa81f903ee28342c180e707e2033402c83cb14e603a4064883507ea07ec4d781eb012629ec07780ed160903be040829281d307d40fb893f0b7e16f45448a7b0d722f1a073c1f503ee066c054804d00aa05d40fc817b141a160c0fd89af0f2e039c46d80e9160a0e8c17480c90c2e16fc2de8a8914f61a540628a84819324540fa81eb03ee187c3b980c9151103a60fb81fb03ea26bc0f580e90c3e13942758a7b0d322a12074c1f503ee03ba073c0a90336013402a817503ea07e40fb817b141a0da40fd89af0f2e07ac0748b0501ce03be2df85bd15121a7c53d40e7833607dc0fa804d00aa05ec0f580a90f2e05d40fd89af03f228341b480e9160a160c0738a8901db1a5c4288a8481d30e8c174863481cf02a40cd804d00aa05d40fa81f903ee05ec50683690b0607ec4d7879703d60e9c3b9863512260bc417488bb150a2c14272869914f50336054819b009a01540ba81f503f207dc0bd8a0d06d2160c0fd89af0f2e07ac3a785eb079e033454485bf074e1dcc4898915117618d427284eb05d229ec54286991609033602a83cf009a17ac3a780a9033605d40fa81f903ee05ec506836903f626bc3cb81eb019a16f453d86950d3e2a1458282f107462bc2066c19b009a01540ba817b01920f3c2f5874f015207d40fc81f7141a160c3cb81eb110103260fb81fb03ea26bc27284eb14f61a54542405581521e5c026819b03f607d40f581f711ae160c1b480550daa194c4f580c902e217044e38953187a01642f580cd007213a409980e711760fe417489130eea2c1434b8260819b01340fa81f70336015432989eb019205c44a98c3d00b217ac0fd89c70b821b5405488d70b061e5c49081eb164a033427288bb0b4a125424d88fb16521cb420e864908b23492066c04d033603240b881f503ee015432989eb12a630f402c85eb02e6170436a80a911ae0da42c18797164e03340738695109e0982073c1f503f6271c0f58b2f148a13ac07440cd83ea2c9c59281fb138e160c3cb89210c6e18ec01a803715f6247407780e7092623cc21a88ab1656044429440c980aa27ac0cd804d11ae24840fd81f503ee26dc53b8179019200e455e80cd0b7a16ec2cc8abf123a0a5c56140cd809a066c0fa81f714ee07ec4db88d700aa194c4f58941187a01641ed85ed0daa02a41b485830f2e07ac06680e711f623f445d863509ca13ac55f8ac70d321a5454e40e786d2160c39840cd83ee07ec4db819b009a235c0648039157a00dc54781f514ee015432989eb128230f402c83db0bda02a42c1879703d60bc417180ed158e2a7c3df867f220203d2064c1f503ee066c02a865313d6250461e8059009a29dc2f681fb136e1b5405488d706d2160c3cb81eb019a055c56380c907f20ba454a86990d2e2afc6438260819307dc0f588d703f626dc0fa8a770bda055c56383db01ce13940648b77157d055e17884eb01cd03360fb819b009a16fc2de8261157e024e34f828880ab07ec0fb804d0336024c0b889b711ae03342de85bb1586015401b8157151d01560cd804d012605c40fb81fb136e015456384eb05e202a446b83690b0605640e2815b11061fc20abc1f7157e25040fd89b70072055c33c8abc82b307ec0fb89b709d60bc407980c311b21e420abc1fb03ee26dc31b863b006a00e48408abc819b07ec0fb804d0336024c0b889b700aa2b1c2f680a911ae160c3cb80cc81eb01340cd80a911ae0da420b841b006a09f484482250a6a047c19e405583f607dc026819b012605c44db85ed0152235c1b485830f2e07d40f5815d00aa2a3c0ab861f0fb222ec5a0882d122605dc54a82e901ea2afc34a815904c22a743a2868d00b20f5c3598a9e82ef05740fb841708221a5c130884521b62a9207ac1fb03ee26dc31b863b05d2020407a84b9006a00e42148abd0cfe124a0acc15d03ee1a6434a8a9d0ee609820abc04d0336024c0b881f703f626dc05488d706d21e5c0fa84e509be2afc5608699152a1ac4174805907b6055c0644055833601340b8815d03f607dc4db85ed0152235c1b485830f2e07d40f5815909ca) (ReplayFast.packedGroup 6 0xc7c06b81db1a72037c8748f0d007e09243454163829a15340b1864f09d207fc42a88a10fc6049c0e1857b1eb113a62a685010a3a3dfa0b1c53b114a140449b89830b16058a0b2c1650e2e3c5a21bcd510a9a288445486551ab216846a38d6b0a3a14ec309898509d203b2033c6bd0c421894311859b00ce10dc325848c80cf03dc005800700cd1d3623884508e93192c75a47478c963f647dd832108e241423a2c28d0e630e6c144472d8a321c662d08079146105962a681648e2f147436444438b4201e428e8a308703053428e832120aa24cc08c41658b424102069c7170c1607941f080d30515019e1c0816500cd032e0848007055214845eb83890196110a38bc00b01ee059a38ac3210a4a0464388d04d08651c3e77f864f1ddd1c3629288648d7b002c35e46ed8a9a115220cc00706421062374c5190a363aba373c78f051a1b9616a82868d93153437690548d6f043432181ff0d6e3d5a35ec0f72026035c1f581e48d6f06b4186851e8b330b543c14093821a024c2cc86551c69166632980930b3219547194599812616640fe8109020a195471c8de71c0e37dc28e86b380f21ebc82a45018b42184c45485008127194c04946ad88622e84353c54d08a51a7e1a082428d030a945044443813e028c2ef90aa81ff03fc049868108851a5e2fe8bb68d03190c01990b3071e0cd22dbc4310a0611ac2a081cc888703fc0498443021a0c642cc85b70d2a07f4325869704162054460864b0d011a5e1238d408d2b19143e1469187220c5c1f2828a81273064049468586ee1caa308c1f703f6027a2eac5130a2a161429f44cb869a08f21c7c3bd1a51024e07f84430c22145c1c7810d0a22144c2fd82a90a420ed404984cb16a6175435380a7014a004c0c443f983da0fe2308c61101fe0c642cc864b09ca38ac2278d410d0207f4009841d1bd90e3e1c78335073612e61b590048887110c32584b91c8e192c2ce86818d1e13a472944b99c3e386c27484b88cff0f94023467d97ba10ca33dc87b08a503fe60c80fe8cf30f7433c46778c8619da33cc3df17550eee35380a70776411233bc5570b1a144233ac02f068e349c12046738c42188c29f46358f0a1d6a317c0250481187e32186bf0d221d6a30ec86f0861186e30081e28c2f144428a85cf0a7d18563f986e08be30b3c1c945eb859e1e0a2f4c5a10959171e03c87b2846f07f41939039048e23842e08236893b0434189445988e210c2226c54b10c50ffe3208327103a40bc219849d00050f3e40d820a81ff0ffc2cc83cf01fe145c2e384590bd6110c22685f11bfa041c2b08510889b166407f83ff079e171c22c85eb0886145c292844d0bd214442b08de08bef184c45488548be3192c0fe833b0c360c9c34785f681ff0ffc2cc83cf0c2203fc30b85b70852190c226864b0c2a1a3c30f861d020e00c42f885110b1a253a30fc5610c3b17b470046158c9618542b08dfa889b07f419d864b0c361134193461b83fa414c309822d048e35047068013004e2da230bc64b1ca1184e03c800281ff184c07f85410c2e185434784e91c99185e2a0854f0c86192c30a868f0c2e00c4233846b086221ac8168e5317c637b470685a11019185e2748e0081ff184c2a08e4b0c2a1a3c72c8521055203fc1cf886b1c2240b43cf461583fa190440e82a901fd184e309864b1c8d184e0fe857d10c518463258e3e8b7f190c2df460f98de149462844438886100472444438a32110a2f5ce410a4a37a22dfc4870cea18f42ff86be879f16641ff85bf079d17a60838de08b8f39542928df0879f16dc32585c71ca2192c1e78e47089b1a3c2f68e52879f07f4322864110ca2074448843108e2391c6a085e90a8215542268dfb020e0f3c28a85eb1c19171e32585c71ca117de2f68e568be3041c2e545ed8736282a2f5c5970f3917a6193864110f2115424c89f88bcf0a1c2e6c2b50455172e322801320611726009804a8b8f152c2e3857d83fa15f428145c78a9607f480c864110ca40b443c8501092a11522e2c24711c208ac2e0c28d0c5d16fe3258e4f0a4a37b222cc4591c5916ee2e7863c8b732c0c18945b78c9638aa2cec1fd10ca2f7c81740ff87fa190c2198431096211ac2338463000a009c26780ff014516663258e1c8b0341b41c7902918ad15f644f90070a5210ca2b9c0270912119a2b5c5a100f21eb229ec39910e514ee29e862b0a75132615a8bd687ff132432583fd1c8e31ac1ff455996d6115229ac9f9064d132627484c88a53126c24f8a3089d30e6c29044c9899213963258e4e899312e432585210a320e64264868f1ca513260fe9019205a394c8398e0c8973146470a8e2303fe11ee2cf868f205d11662928de4889f11c4123886c871f0a941c744438a4a37aa21ac8a920e51076292832120320c9c43287df207212c420cc11b0f1e068440544018a32146c6f743ff821a282c189839107120d1421043fd85360fee163828687f31e4c60243f580ee22ca1f9c1f30d910236002808c82f7195c0bd43f18cb6205a14ac3df05290fbe0fe87b082b3197c0ac415789da055a1e7c01318b90ece0808c52872732c45d5438b858624a21c1c4fb1a090e060098be886c319644ca43398cc22c5a18ec6610e9109ee015889484f309ec20a827885e30a8c45742d1820e262a159ccc91a710a5e08287a08527)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x95c329865705b21464200807900e6042441081090c96024c3218f391b5a032c51b440185b214640fe844285b3192c329810905b201e47a4425784ae14642008077045e194c32b84fd0852024c321844303fe20240848a370a761fcc7864443906e40f212bc6570ca610041178f5b03fe01dc21480030212229412b440180ee07f400188a908021464282903d09361672200c07705b307f4001864b0ca6042420e825781260b64200422f845e0424329865704ae110c28c874f0f3e227c803861a80cf024c70c80671b6612dc219461b844a10cc25b872d09d203fa221c257045e089432986570e8d095e11781090ca613f421482570c36146429d86e90c86110a374c657198617c230dc257045e0424329865709fa10a43218f170dd214ec221c7190fe628da12bc0ab045e0424329865709fa10a408e80931e223dc42d081c50a323a1429d861b088508be08486530cae08bc03c807700e613a4410422f84ae08bc08481fd0126000c3d89049207a1c6416c881b0fbe12c425b8da908321f4212bc1090ca6095c3b3822f03fa1ef23b3c22f03fa042404984018e3220b212bc07900ee13a4707422f9062146c28c81fd0212194c3b3822f04ae1002117c643001627ec454889310aa15042a784691d7e1304117846f1d8120de0018529064d1ba632985190a36024c3748c950be1186e4c2861b12ad20d62698a369063024c374c6530dd120b63298f3a904303fc6c5481786821082405c82704591fce08e80ab038a1fcc4ab480983fe07f47aa47f38c16078a3e8c1091ce91ef600182d88f6b1fbc0c241918016054416a84d303220372387c643001601dc53542d98c86002c454886f151610c212bc00b0c4e0b6469c84d304ae0372364c1790a0d17a600584d302a2189c16a80dd07c227f2049c657012515f603c85e881bf04343da409381be024c082864b0e1d037e04980df021a192c7bb40df8126037c2be851b0fd61fcc25b86c88afb192c7444093812615f43d0c10d0c961ef235bc10d0f4115f6049857d021204140fe864b1d9a110c3ec457d8c961d7a049c0930afa043432a864b1f7515f6049810d02121adc0fe87d50a4a192c7a080790ede41243d1903d0afa376235bc10d01261d222bec7df102a166a049c1fd03b615f4262810903fa112c3e886b7113e22a440a80030f1e01dc039828d01260a1c16a8d8a8afb15340fe857d0a021464403c51b0f9515f6084854d03fa1f443c0851d0afa128a402c51d0a09200e03c84c713f6268a395c3710e55116608284588fe7153442f47f1898e235442944a38a9a128a376c54110a5128e3208879114e1bb428384a30f65131632a84c48fdb153442a47eb8cae194c3258f7e8fb3194c3258f048faf194c3258fa48d93192c32986571b6e1b245eb84c705aa03fa3eac6530c963f623e9c64b1d991f463258e788f97194c3258eb88f3f14643cf47118e2240723e3c65b0cb23c3a3dfc37f02a11ef60828efe8f6b041476b47af8ca6195c7bc47a1820a39923cec6530c9637723c8c60b03c91e0632586531e911dfe6f584e91d291dd6084810d1b551dc678b865d1e6110de28d8519086d1dbe03881fd06422ac23b6c1fd07a51dae03880028ecf194c73d475f820a399a353c6a7207e41523acc1bb07723432109c6430016084a3a7c4e91c05107628d841c8e8f387c2748f5a8e5b36342748db08e2f146c28c8d9c81bf195c06f470f8cae3b62109c2cf050e084c11f46bd8ca63a6235bc51d20a91ab60848e768bef209c7f543bb855214845eb86b50775166e25884188af72f34105451f848a2e1a274c00b079d1316329864b1f8111660848ec8889f0ad446e4437820a39a220ec5191d710f4e0828e5c879f323c1c0c643059a147c13d8cbd03590c7e1228062863708fc121836d04fd037e32a864b1ec9024e04980df0ca6019a093c3ef079d019e08681050212019c32a812682c704644018bf0824f190c29d812702c607f418d8eaf1cea1cb474f431b8636192c79c431b83fa110c0b2c64b1fa1058e4528e851daa3c446b2814d0e3207fc49b8f5502c20de413d41279eda3aac77b8f371af23f347d881fd029a01e4190852501a725ec08c406782120414069806681bf024c08481050196019c06f8653021a0414084816303fa05947808ecb1cca354c03c87a3200e049c3874165821a058c0b286550e9205343a34165821a192c6c14163821a04248348f130d6e3de46b3861310de049c7b1864f1eed049e238893c81bf041408480930196019c3298109020a037c0fe812702c639a472d87190a3219547304163821204140b1865503fa05947678ec906421474238844f10da3b1c1228b5e82cb01e43d1900708863bcc238851b0861058e0fe8d570886353a093c1fd024e059432a81db1ce6058c73d41658a9a07f42fb8d44824f07f40b28381024e193c0ed8f48824f049c1c0854d03fa17dc79841658caa05920edc54d0bed05962a681fd000e05942808d611ab615f420e41658a3614746ba416388e21464356412788e2146c35640df82120414086843701be3b6c6508e5d1d8a147438c81ff05663b4a06fc54d01be39bc2d08507113e401c093864f1d11049e45284591d05037e2a6800b029a059426281631e2e3314660851d0a06228444f87c70fc61f7409381290232070c1e983370636) (ReplayFast.packedGroup 6 0x10dc618875e835b323c16681ad04f60a1c1cb826519150e063b2828d0d5104e6217854d08da146c09c863f0a52221a09cc42f08da146c35384710a9a0e0408e81a100ce13f421484e90ade218c00381ff03fa260c084853b089e357c78a81391e4513a60338863001e07fc084876920ba3c8a236c38100ce113c2f4442f870206843e8842f0c7e13a43d7442f83420e043e8851b00ce10bc291854f0a06229c32081fd021211b2291c1091e7910be0d083810fa2146c033800f0a464174217452383fe0ffa217c1091e3d0e0600780670702147c83d842f0a36076c0ff8e968a3f019c227c00f16d90e0621784fd034204740078067089e41742b7854d02d610a438c87e71306173c1c085b0889f10bc2a6811d034213f4214851f0ade113c4c1853b02520e6c3b7451f8a3e019c0078769089e07fc49086c91eb1147e0fe844f8d6610be22780670a3e058c0d08067085d147e28f844f00ce07f40b1812903423e6c1cd854f1d26054428d85231c4d113e186851b02520684033844f00ea0e6c0a88de8889f07fc00787b1104e41bc3c1844f1d61147e033800f20dd13a628d84a7093e1d3a272c3190235125639986f088db33343648f10888732943648ed2885f33dc3648f548703188c29b412980ce003c8378128861b07fc38c41298252019c0b1c00f20f504a623684fd034204142b7844303fe04a4758842f0b363b0c2a68494825307fc08281a10252398c0b183810a961252094c1ff021206840948e7f0fa21a3c25141298a9e0cec0ff810909fa03b40d0806709ca04a428b85190b5a209c47688dd0e120ad4393828b061a0c2c5d286f70b463b02094c1ff0016001c28188630d4e228423584710fc63fbc37481290a3e08b2272ceb3092b42b434788c68887042427e80ed020a15bc749844309d2186c74d854b0b421fb44c388c682631b34098446d8a36042423681ff0f6a125438c84e4892b07fc28d81a10f7a153424a47bd8e323cf23dac1ff0a3604140d087b50f7a152c24a47bd88f63bf23dac1ff0a36153c24ac8870a52218a236c10909fa03b428d81a1020a15bc24a8f2708da3e6c2a687e6892b041408487b509fa146c0d0856f092a042427e80ed020a3bac771859f0d1e152c4c3902e892b146c08481a10a9e140c45088a31fea22343de851b0a0640b408484fd01da125c24a87d28fcf16844c387188fa7261c80c47bd841a3c7c2378f9c8f6b146c443843310d640b43da854f1d8e41cc77547b59f5e41cc79345ad8b5a1ec23d7c0030a3622a44378327101a126c21947a183fe07f4786438d854e0e3414445238a46140a3bfc331042d1dd636686868b5b153c3f388a70b591dbe00787a905151d9e3bb86f881830714060474f90ba20323a4c14d02511d1e2d8804c8e730a8c687472d8d1e3df2388c68f1b091c3e0e281848dd31a3c6a646c9800e0a8c7f846b78a3240ba356c2a30445186e3478e9c8bd3042473c45ad8d9223da20cc075038a10648244487890e1ce4341459d80ea07143da90488b37041473544e9820a397a272c109020a3b42236c1051dd1110e0848e70885f042473e44198fca04aa1e9c0731b490eee0848f0c870304147364119829a0c6408c42d98e661c72117c5a5095903fe7f682a10c21034e06980fe84271be437883771885068633480670323003c324413984ba16b206fc66d0c91019e06f8067012604143258ef881bf019c09c80df02c704140848e5a81bf04e403386b701be07f432984370e3104e60338139020a04243e94139820a037c0fe806700f21f6429287bd0f41037e03380df0cae0f4a06fc06701be195c082813881bf019c32180df0a3628dc26089190e31037e32b80de8273042476240d38016134c16a862702720372033c65700cd032e0ff903c80cf034c0658067012604347b640d3821a032c03380d30cae41a2069c0d303fe032c03386430016001c32b81091e26184c3d7886f0a4a10cc21884b1096e11ac6da83bb08c9052e03f8aa881a7032c03380d30cae3d5a07fc1910bd1034e06982130196019c67585f081a7019c0498f9500ce024c06582131ed9032e069842f00ce032c084810d01fe01e403986ad1c161dd419085250296058c6ae40ff83fa001c3d887a310361f743a483210a4a10643c7901d207a046c325828d096206840538dd881a710bc03380cb021204340fe82010efe0c84292822f00f20c7c07f84e91b82052c0698d6e81ff1b5408680fe845f334470583811e41034e0a680d281ff03fc6c840cb83fa08bc03a87b11036032c0868067085e0b64146878f0e9110be08680670fa908be033810d0d5a042403b8419045d032e084810d00ce024c79b8eab00ea032c0fe87a30fba1ec440d80930a4a1dbc81e859b1ba5052e00380f7029612c415480a2863f12dc388414b8a4a0c8400580070e2a11b40a5831e82c7091c0a681628833149419081fd0f621e8c7ff903d10361f74258811b0832020c3ba44018ca6139216cc1fd00ea41243f781c505120a1c1bf82b5030a01b424a84a10e1d0596329816484af2074448887d085d08be3298f428197024c3298fcc80cf195c329822f04ae032c16c85190212100403c879f113e401c033859d03fe110a2cec643106a3852200c0930c863c4441a8e0285b3032c11786530cae10a47ad81ff0212229438c8f168197)) (q (ReplayFast.packedGroup 6 0x8c470a80e31b6102460fe8109020a07844ad816f1c06038c6d1405b83fa1014206837906e60db449d896b061e042408281e112b622b40878113129226142ed90aa80a3012449882e905462592024c0c5013a249449081ff026e263417582ef12ca258c028829f041e0844150896b01fa03e431686250092016c025826d04ba2c4c49d81e3084206fc4ad83e5129225bc087811f1cbd014606282811242014411882cb10760c42028c09d03fa07fc02880f904ea1d04048837912d6252449d810f1d0101460fe81ff1c2a0314492804900a2012c5898ed30f4207144ad83eb03c104de04e84fb01fa14840c48925013a13ec07e80130096031449081fd03fe0e641c48391050241d4210896512b60b9c4b1805b06da098c136893b12de047c76940c592d2031417282e3131a04dc49840c592d2075c04e892103fa07fc062893104a6256c05882bb107e1aec3fe81f307120e442108355057a25bc1b6836f12c624ec01b824e857b0d540ff833d067e049408f86fb130e24ec1be898f0dfe264c302875e853717845eb81be83e725a40ff81d7018a24c4129895b01620aec41e87f50afe067c0f9809d124225d4078894905f60af44c88795074e1a2c1aa829b08410bee1e18284853725a40eb825312b607fc062893101620aec41e87f512ea03c44a4857f033e07cc201829b12de21644ba82bd13221e541d3868b06ba0d6c4c781ab12750af62f08521037d0a6e4b481d7018a24c4129895b016207f40ff834915de3852129c96903ae0314498825305150a460ff840506aa078408e83430edd094e0eb809d124207fc1cc8389072241d421081e7023a0d541a1860b12de260419e80b5109a20a415d41d787b20f2c1eb899312ea256c1cc892e818b25a40ff80c5057904de04e86b0818b15fc467809d018a33fa078c16f074a0e12062c4d709f603144c6409d85ba103c163809d12620c1417e869301e2256c3b6892f0c161b12078c69312d207fc1eb82bd17ae25940fe883d213203c44a483af052103c64b281fd037e17844c883b1052102761638969081e0b740ff813712c60bec18189650d262634078895b01620f5c15d88430186027403d807d010225244be85df037d04de1638407026e094c0f081e903ae1a4c4c9829b0999094e20a813709be0b1c4b482dd03fa07fc4ad80b107ae0aec41f86bb04a5137e01b87af12750d961638282826f09141638969081e0b740fe81ff06ca137c70a829912ca1a4c078895b18c204da26fc2c712d202c44ad855301e10d96017834b047504de3b8813681e30b1c4b4840720ee24bc0f389930bca182c30384df1302261c0788948826f04740f981ff01620f5c15d8365108615fc49d88130d1607741ac85f312de04dc4c347af806a00ec83c89788ee30ec41d783a3932241144a4436583fa07fc01b836507e6093c1d483a3105625ac4ba9101060e1dbe19e896e89bf188420790aa899b103c31085e50c16181c4c08097130e1dbc0df894901e20b1c4b440f189be0b740fe81ff016a0f6415e88431052030c419891b01e213342fa807d0a96259414c8e1a8edf103c1cc810901320672223c4471ead1db620382f705fa079c349c399050518364c0862303fe183414986071326261c3498e2f098e38bc7cd8dc501c243040138d708d27249437d86fd0e06263c4b78a1d18622ee21c1c39b07320dfc0fe800103fe0e0c0e19077125e0a4c7ab86c70f423d7c4f786670cd23d74223c54b10110e0e0fe81ff0eda1a4c333838307220e64490800b050e111c1a6823d10760c4a3b6c1fd03fe1db401780231c2a0624495476d820a0e441c4892103fa07fc3558e1512560c140c4842102be0d0c09f469383fa07fc34983838d5638541c1892a8d6313ec67f46ab87220e244908d17102e16b2349c39107120e6449081fd050e0bfc21084470cd60e0c1308033068224ac3af8e19047a37d471086050aaa0de449c896d023e2562223c1fd03fe1e8470a8ed3038a24ac4aa8189004e131c40441c78d621df41cd837f03fa07fc31f82870d261d7c0d482030c0a037406d8627012e008401481c705423d7c7ae8f5711621684223469387220e24490828705fe108435886ab07360e641bf81fd000207fc3c583450eda0ca41bb8f5f0e46150434980dd038607944f785631ead1a4e006869320dd1db61c88399062603bc0058b548ebf0e441cd86f487e30fc418a40458f8a091c7f48044819f002c28880050cb2033a13dc64b04f51d6e32586cd0ea31a9435083c50bb21bca3a7c52f0a21033e06790a08d9301cc25b84ac8d67167c3478750819f11240678512888b428422285851a691a9e14687ba8c7301dc3f843f385da0fca046c0070119121e33184868c5f1f1c3b844958c9a12522f4c6570d9116b63358ba682b3192c0ac459b802e216a2b9c6630ae50ace31c82b2852f00bc14b453b8a3639d2291c2cf128d147e163842089d31ddc3ad446d85aa2f5c6df40ff803203fa1e7c02b079d099e33282670c5d06b601586650359113e15a84438982304221bc271002a088209cc8b5113d04a609481390a3e0c32217c7770d510c3608281091d9909ee366868282c707fc0fe81051da504a6094816304cb0a8c398416380ce058c132851b020a04e4033827b061a110a13dc2650a3607f438c426582721db409c800f0e32) (ReplayFast.packedGroup 6 0x1443a1813705a6016c144409da00a28ec505405b9242016c18a4051851602740fe81ff18ca24847af8051020a216418a83e506d605d6023873080a30a2c0288151013a07f40ff8c651c2a24840ba8f5b058e0b4c0c48317062a0dac831418983fa07fc769800f021a0eec7ab81c502523d4c32c813520de19a47ae856f0a9e25620bacc6500560a2c0288151013a07f40ff8e1503fa07fc7698921058e0b4c0ba8317062a0dac1a984210f0a0f0485a41758daa07f40ff810d02123a047ab851d0f4207144ab85cf0a72188c2d84161878a282209dc32906820c4209bc10901e7043407640f1818e3e347c8851d1d21031e0638b0b1d29031e292851b1f41027649080c5062a0c5c19483e50139031649085e880b740ec18b405986860dd409f405182a20a2c1f5802b0c0224845d48289126a011c29e40498c5615c2015c04902a20144015804900b60162061c38b0841016e1c8838912420d1402d409181aa1e4406c405987220e2402880491242016402dc2c51252108202cc39b00b225a402d83d907ae05d202dc02b06da258c02c896905c20dbc49d81f106e2263c3cb8355060e25ac1c48399009202ac0ff82bb00b615fc4c8868b05360eac4a4405180920b540158051060e25ac1c88389009202ac4908091069e0d14210828705ba24840fe81ff19160bf417f8963126226341af84df09d6093c07980c3105d02464b4802b00a20e441c48091009202ac49081fd03fe3d7414380c508420d4c17e805d0276025c4c38627088d03160fe81ff06aa0db44b182e1057e20fc35d8250813b011c144409185660122015c049056607fc06281fd005612747ab804900b21e0c7af853d01de0c443d08ed306fe024437d854f130e02ac0fe800103fe13f44f7856f038629b426980dc812325bc02c896907a200ac4b5835703fe03c419f405985aa0122015c0c512de01240fe81ff00560b346708ce500b225d480283c91eae02741b9809112c50276015804912420e3c162409183fa07fc02482cd19ca0c641ba832b12763d6c740851d11c614141d3889f07e61f74498811b018e067c4ad816f0f410166024892107120e6c04e80f505020d541ba832b06e6259449d896300b20b9c880868b07620ebc4c88091129103e61c8828a80570314024802b06e624841458391192500ae4b7896907a202ac0fe81ff12c60b841ac82bb107e1aec3fe824f067a00ac09b837501f104de08e803503fa07fc0b080f99d02053449d402b805608ea062c96f009202ac49081fd03fe03141968329058a25a41e880f9057620fc35d813712c60d64128417582ea256a09bc04912420cb419482c5041e0a1a07cc2e105be258c1078964818b25bc04e80f9107e031207cc0f9127625bc028809d073625ac1ab81ff0ffa0cfc37d813706fa0af44c7895b0dfe05d61018992826f25bc028809d03fe25ac1ab87fd067a047407c893b072205d44908421053204dc134816081f325bc028809d072225ac1ab8175009202ac49081ff03e203e4162842112d20b7414c82bb12ca04dc2bf83a906061a2c3cc898c81f325bc028809d12d60d5c02c80f1909a20a4062c049015607fc16a82c112d1027602483d105aa25a202cc391073207fc15e833d12b6047409181e50c0e261a028c1510093014402c817500b225bc0288049018a027449081ff01f225d41e48189065210841f583ed033e256c4c981ed0f26063449d835b023e03c419e418d8f2607b44b78975079207fc0c6898f06ba1bfc19f80f1909244043fa868b01e20e9c1d1418d90b206aa0c4c059062203e602c8051018a0274490839105021084194813704b60de449d809d12420e44210805100b203141408329026e09b44b58965073207fc32b829501f224c40dd894900fa043c6cb41378436038e003831280b30144062809d12420f940b1842106520db402c814712e9016604e80c507ca2484028816308420dc44c787970686038c4ad832906de24ec4b5804907420f3402c81370fea0e120b1c3891a5d04de4ad81ed018a0f940288049013a2484210835506520dc41b6896b131e016c4c88137028f0a040a3817a826f256c0cf897512ce05bc4a485e1037d038e1f2816303d207843108399033a0a244b3818c80a303140fe81ff00a20b3c70a405b83fa0eb436c8325166d014602882cf0189014602d80c5013a2484028895b01c625bc09b842102c60c5c1cc9015175224bc4c3860b132626041ea8703052217d43e0891e82c7042408281e0826f0e240718d0d12920a241c48975081a25bc0fe81ff19ca338402d8049018a248402382a512d60c3c6d8832303460eea071c05b013a24840fe81ff194e025c4c38f57026e10841c48d0d01c60a2209bc1fd03fe0d0c1a28ed30a9e3d72071c2a5051e031404e81e117520d3c312860b0c1a03f4498405180b6027449081fd03fe070c0cf87a1038a072c0b18ed300a20d0c210838912ea05bc4a483bf062901460fe81ff19ca338402d8049018a0274490896f00a20e241cd8281084225941aa82bd22021a2c1d483b1075e25ac4c88949065602462f086f280a307f40ff805080b703140fe81ff07220fac1f282cb033e256c70a87a1038a014642c8ed280930314169804912620bb44b180c505d22594140805100b625d404e892103fa07fc41d842107860a944a48091061e))) (q (q (ReplayFast.packedGroup 6 0x481742e380023fca170c00110c50b7e00087ac85bb00044bf42cd800222e2165c0010f4d0b0600087a2857f000480742bd8002412215dc001064d0a7e000901885370004460429580022312148c0010c810a3e000905a80070004001406d800201b2138c0011ff5013e000804e84db00045be424d83f607d412642618002167212ec4710461094e21482518c7618c45e4424f8736013211dc39b184d02260008088838307ec0fa81c081bf037c04e42318002247210ec6370c521bc428887130ae10846214863703f618ec0fc800b00ca018c13881a1091907fe00087b083fb000481e41f3983611c468d41c1961e07044f180bd139107060fd81f5038107c62cb837f009907b6018856683d3194421b40e384b60ca407182210c860904005831283cf180c2b641e58cde132a0f1c033059208fc1818ff683af1b0426886f48397162434241c7891a124400b805e8387008c09f41bf837e3f3c2d28f36837f16842cf8f3e8377195c10f41ab8cba087a0d4c2a10505067e14c8269043d0676606880a83270cc41f84099877e02620bac647001e003483241618da231c20a3c36b0e6219fc3c141198eee27ac3ae85ff0b9e16c207cc2d706a1034e069801081e7198c32440c5821a22e482483370fbe046418940c385a6147a02dc05b0b4216947df405b9e6a167c796400181e6016c000859707361d8c49080c3018a0c441f4828920c20a2a062c05b0f06030c02d80010b2e0e6c3b1892107da05d2061c0c300b600041cd893501f2051c06283290629051e0fe81ff0f4216847ab40f980b60e6c25c85ec81870b3c06140f380b600042cb839b02c21d82061c78300b7000449081fd00b6030c0798189032612748028391033a051c07c419d8cd603ca0c9c1fd0002016c06181890b2e043428a8a9701e60d341a58349068200ac2c28921028e09840bb860308420e24616828482ef19ac0bb418983123c6c2cf8f12831316948474185916215347b941779a2e1b020a3c2cf01e503e611e883b050d03ce061805b000207f40ff87a10b4a3d7a061c0010b2e24840cf80c301f203cc1f38553008e1eea061c109073200042cb819d033e016c49081fd03fe282c18783e70aa60a2417983c308420d047af859f1ead016e02d80c301f30e6449a40c380b60ca407c80c321a20dec1b880e30665030e02d80c3065200040ff814702760db424e8050828f016c06181470002165c0ff8051021a175209dc01d12e1030e061813a828f03e402d83290002165c0ff82a30cae407c10e85d704b6051a07cc05b0652103407c86f30546195c0bb825b043903e602d8329054605ec137804880b7248402d80f916c20e241c8842105320e2c0bb86f306620124135817a82ef00042cb81ff0bb2051e015805081f300042cb83990212067469785e119ad03ce08480010b2e067c1cc8921061e154c14483eb008d016e490805b05320a7c21082d301f1016e0b18921219e0a1c17c8ff880a301447d185a51e4101462cf85a11e5100ae086851280030004028839b07220e241cc802b124203b402d8421065212741b681472056000202dc00105320fea02cc5d10b690126198865b04390006015805107320e6c02d80f301da043421383910092079c0c481fd03fe38547af87a107120dfc490863f000206a40bb8185058e10841a1831300b20dd401881431012150431c418587061b120bbc1ff03fa3d7476981c512c2061419b835306e205da0c2c31312a21c0c37f895912be0ddc2c48aa118850006086892103fa00040ff863f0cce062c76981c5030a1ffc48387550efa431436382f908420d140d58312831704340c540f380a20e6402d804903120e6c1bf80f3005506361a78724831730942b1834f0152420c500814281e713040fe81ff1c2a1e84000863f176e03b42da81b70c5a12bc26a888f0ac21fbc3878ed280930b540c5818900b601441cd83990056064c07980dd005a03b40c686c7176e16d43338049036d0636015805107320e6c02d818901e61e840d481c70cce1b0a079c0f30319064e0c5818900b601441cd83990056041401480dd031b1304000863f09a620245db80ed0a2212bc2a0900a831701440c483990f420e441c4837f00562484000863f0386064c0c280290fde223c0c58343084203d40c68286831701441cd839900560b540c5849d01d906ae1bb871e83170c640ff81fd00a20e6c0c48f5f06fe18fc1cc87a10002070c0c287ff120e1d4c3fb87dd07220e240158921050e06ac210837706563d6c7408bd7031636c40d1901d0dae25320d5c05103120dfc31f83990f4200040e181850fde223c01581930052063617e885701b106260c68051072200ac49081a9059e19ac1a6823d0486002c0c48c92831b0b3c02883910712248433586c10d56345c0058421068208f40c4c373062505de26e81c512c21bf44af405b805617ec028805b0bfe17f40bb842704c207f40ff909f1eb105de086862307220e24490817706520cc421086170532007432e8189043d05de086862307220e24490849d054605dc1b6842103130bd418186c482ef087432d865d0c2d030e1c8838912420e2c210834107220e24490838b0842096c19480c30c860c4c0038220818724841c4817700160e441898329018504de2ff826080b701441cd839901da00aa028c02b0516) (ReplayFast.packedGroup 6 0x16cc1458315079b1ea419a42b987360ae46848c41096e08c215cc1b505720f1663d82b719950ae615c83b18b4612e215ccc9b1a260ade28d9034847706d46038c170972165c2d1823b009908160fa81f9020a00c40a0814f084a07ec31d8631049a017422b845f01360f2c140844d0c9210fc25f41d1820a00c41f441c18552184205ac1d1038207d40fc80b5066e050c2a0845305fa21ea0f7c1fb03ee30ac39f8c7c838307d40fc8105016a0cdc09f8029079a18dc3148387000a070c5fd829718be050c2a0845310e2205424e831903f607dc22d873f0c22137c62d40b5852e02d40e8856b18be0bf443d83b108a102d61ec81ef020a07d40fc82050a82237c0a18141005202d4634809701a20b2c7f78feb045a31ac15a8245048e316c3288221060e0a2a05ac20507b207441e6822710f611440e0843b098617bc0fc81f50c5207ec0f5840905fe209c7f5822d056a0adc15c80bd016a092c3c183c5133a1bd40d381a50aee27443c9868c83830f640e8822710f611442608075006a112c31b863b091e135c0e043678a2e06da113c07513f108161ec8205048e114c43d8367036a07ec0fb822718b61cfc30c89f888772f6464843d983de0f3422583d7084e10ec1ec452797b2123a1ecc44b079a07bc1eb8105052e07d40fc83d917f6302c27dc0290a4e0d9a1ecc427020a0a5c0fa81f9004605042a083d90026116c2b58c5e88b706d41b3861907a90f660fc81f5020a008c0a08541052e3ff41ec8c5e87af041431b862903ea07e42b483d7182d10ee08281f503f2089c2a088df028206dc0118bff052e302c0e8807508762fdc0ff81a3104e28e47f580b5056a0f1221dc1fb03ee02843088253181e10ec5b68c1a844f114c43d82fd03a307bc14b844b020a06d40fa81f9198e33442138227180e008c0e18141066e15041028245213e0742113c1ef036a3344213810503ea07e411385410286050419b802918b2116c41388790705116e14b81b5198e116c1164227844e06d414b8cc703de3344213820508b7091c66a8b731985089e0da8297198e0d9c62c845308b621d42a48871102a1f140f78cd1020a07d40fc8337093a04fc18c80050baa30cc0708043044e131c05f4367820a07d40fc836688b70a5c0da8cc7020a07d40fc845b18b20d9e0148367066e04fa22dc87b20a621c440a8297036a331c0fd81f70156186439f85c5198507be1e6844b020a0a5c0da86370c5207ec0fa81f703f213f42b4838702820cdc014802303de331c6038c5919b6152c579820510f6091c8298cc31fd61cfc22d8619147107be0fc81f5020a18dc2258629079a13f42b4814100520a5c0f7854b09f6340403a84e7898e28e20f7c1f903ea041431b844b0c520f3427e8569028200a41c38337052e114c43b887b205a139c82985c707361e0c0f782b51fd634021e6c105036a07d40fc86fb069e050c0e183170a820e6c2ce8877205a16e460383cd215a309a2dcc1f5031604142ce887b075e00a40da84170822106c20485b9168a0bf463445d7848e082a2dcc1f5031607e41a781430a82041418b839b0b3a21dc81685b910e220547fa887b075e00a400280a9063206d42e385d50c320b2a2eac1b503f607dc39f86111986137e14684de8b8f42b417e8c748b730a5c0da8cc719f642b4681459d83ea0d3c0fc89e902851616275822a8aff07ec0fb8013014115ae0fd81f505aa01722b3c5a10971158e27582288a73091c2074535999a14a664481a3187d147e67e824719d9140680e87dd058113ee639854b18cd13ae0ff882689bf091c10344dda05a0a7a26bc2b5099b07fc2fb4367805207ec0fa805d06ce035a265cff5051d06be31b863b089606ba25cc3f10a0d128e81987fb057d06be24781ae891b07ec0fa89d501662bf223dc1fb03f227d4527803716c90e860fd81f9074111360fd81f713ba2b3c4f9807d16e1111e0fa81f7033110de05f88230455106620b81f7083607e4112824704ea28aa13bc41703f6106c0fc802304ed103e5e582ca87ff1964211906e87f7303c67a85c519cd0fd6240873c87e7141406883f1800622a21f5c1fb03ee03840d189b487d3109400843e7955a044452043d983f607e40318065048a11ac10243d7804605021eac0030cf50f46001861c879b308c2b18c168797001c31481f503ee18c402681970b610f2625b835a875f07d40fc83ae878b07ec0fa81f7136602f44d743c38a9a155469540c597f6031462843c18aaa09c21ddc4c718e50ec62638c5e875f0d3c09f43ab848a083c2dc43a78c6e105c0fd81f70c76106c0fc827d0922304c4dc8a13006e2a421b3c2b506cd0e96228800310f50e8e44682be8743008c032438b99f61684663438583f607dc3774383898e11421bec62903ea07dc3188199032e0e7c2d74375882e104420d8409169e0224634435f83fe206a1aec07918f50d6e29281fc833b07ec0fc8231058211ac40a889d00d50006000819c86b3000460640c5800203121abc00108990d5600083fe86a300043b54345800214d219fc00108f50cf600085c68667000435b432780021062192c00110050c8e00084a2860b00047ff42ff80022f6a17ec00113f50bee000856a85f3000428042f380021c62177c0010c25076e00081da81d3000407442ed800214a2175c0010f650ba600083f485cb)) (q (ReplayFast.packedGroup 6 0x1c40aa80b519ee11c41608cf50f921f740cd812f0962145c0438039022d004600081b50c6e07ec31881f9002202bc6688043048a00ec01e8247198631ec0a98ccb0a6e146c4d34153800211ac31b863102762cd409740af806a00040da814f03622fba021c011006a000408281b50c6e18a40fa81f902a633340d88ccb19aa108c32780af00861da41c34043836a334419b834f045a336c413854b114e010a057c1b5015e33420a9c1b519a204140fa81f90062050409f8541066e08b441388a7008602be2cb804d0736167c66e4043836a141c6684011806a000408281f503f200440a78031027e0cdc02180b502aa054c01c80af143505560fd81f703f226c401c8a0e816b109414b8417083602d20a9c011029e010c0fa81f9020a00c409f8337084a00d414b841703f6106c05789c3016b09d413e866308b902be0b6840e808700040da862903f607d40fb863103f200ec01e899b133a05c40b789ab03aa2682008c001036a18a40fd81f503ee18c40fc8011008600ec125803d0492266c4ce817102de26ac4d0839b0b66062c3af89ad0bf20f6c0578ce90e7e14a2057c793000207ac238847508e602bc21d8c84815f069c0d2868c808700d40008297036a18a420b81fb03ea07dc31d841b03f202d413a873f015e00e40a98529008618640c381a30b0a30a415a84d51095054e00080af0072106c14b8417006a02d413a81fb03ee1cfc23581b502a611c4021861902a9061e61580e118a105560fc81f703ea28342c282c101621f746288c63022e145c0974153815e106c14b8417006a02d413a81fb03ee1cfc0fa8c3f00e203840ff8c67104e00a42e680d4815f106c14b8417006a02d413a81fb03ee1cfc000846b02aa054c6448c3f00e207fc16080af104e1f243ee81d1010e12c4116819b066e341c24e842b09c9054e20b8035052e106c05a815304e9055620d8297082e00d405a827503f607dc39f852902a707ec0fb873f036a010c30c84eb020a0eac2f340b58022000405a804503fe209c0a98ce908e233b45ec8ce682a718a431881b503f607d44e181f7136205bc4e9839b02e227642d981f9133e0004235873f0a5211c41168337028614244eb812f0222321205ac00103f607d40fb81f90072283c50d816d016a1cfc294816d0b0a010c0588c290346314205acce90b0a010c3654011806a000414b841703ee106c0fc8201048e09d400880d1008a00e450781731469011606881fb03ee26c40b989d88023091c0ff8010808704140fa81f909f5004608286370c5207d40fc881b104e08b41158337056a0a1c1468207063202a424e83868003041414b81b503ea07e402280b5029e00c40a085410002004430c8c6918b2317c4fc88a9097242b42cb824f18e9004605a8031084a01140828205002100060fa81f9020a02d4018813f066e05042a083af029e01140e08297036a02ac30c8043198e334466d8c3318f627e425c88a911de00042cb85030e12091c02685170a361474393830719b218bc37b4043808a06d4055861903f207d408280b5006205042a0814f0086323425c85970b4601341cd8c9a808701140da80ab0c3207d40fc8105016a00c409f8337028215040a78297082e104420d840900862d3c61c81ff0972209c7f585a3056a1e0c6264043838207d40fc8105006204fc0a083af029e06d431481fb03ee18c407081a3135e266c4dc82c102a6055422b87c50f9226ec0218085010e136417385b1009a26fc3af83070b7a27041f583a907f102d602280b5187e322414b80b5036a33340d18cf700e204140fd81f503f2061c633802900ba04fc15a83370999061e14b81c1006a02d41d3863703f607dc31d80e10a4e26e2022c1c1006a02d40828297036a07ec0fb873f008a333467b8ce9048e02bc0e88427047600440148c6700ea089c0c3423b80f618dc31d801b1665089e21381fb03ee1cfc67481050022184409e828d093a07be18c8304830f02ac0e081fb03ee1cfc05a8ce9052e33dc123841b082e00d413a88df012e06dc05081870ef6123423d41d1852e33dc0da8ccd020a18dc31481f503f215a41c38141066e00a41168c6705fe209a057c1b5199a04140fa81f9069e062c1d78143062e345401485410736319c692809b80ea0ec2022c105084a00c4008801b03f207d40a08541029e06d402283c519a101160fc81f5020a00c40a0807b084a004404d8457049a006c09f83370a82053c0fd81f70e7e070414b84170822106c204804518a241fc05781ee808b01146318cf519ce02be03a8538808b01146758c5b0a36140c03a83f0808b0744057851b00ea33ec02282c083a310c4437886b205a140c67d822718d1070605a81d10382237c009801b0a82304c5ff8c0f029e0adc60b41d1816a041414b86370c5207ec0fa81f903a230fc67b8c130046070c1d78141066e15a4213823b002e3ff40318c67048a000211dc0b5187e08ec05a839b1a4a04140fc81f503860dfc68386370c52008c1d781410ad2348c2a08337036a333464482b90a26145c218886710d2207447387fb05221c2c3a59032857306d466680710b2e128a11dc629187e06d4318804d0b6a341c0da8ccd00e212dc3988c89051a09b20e8c105036a18a420b81fb03ea104431881f9084a053c01881410a82074410286190476166c00a82b9009a) (q (ReplayFast.packedGroup 6 0x149418f80ac809f00dc3148631036a013c086830b0e8d013e00086d5082e00dc2088335009e31540558bd900d502ae00e813c80d700740fd81f5124e108c20b841b1ffa09f2027c00118ee01ac28e804f195d01ae01b831900d5013e36a8411006e105c2138335009e00042638cab0cd22f52027c0370632013c28b806b80de01aa042c4b703f9013e01b86d5082e104419a804f000207ec0fb81f918ee02144dd89a50222280a042c001010a31dc05581a3015b06d464e40ab809e07ec0fb89bd000231dc28e8525195e32a40db8457025d0216042863b015618a426a4085809e00040fd81f703f226ec4d28a03022231da027c06f006e0c64027851700d706d4000818718ed013e00080e118061b5420b803708220cd44918ca500de07ec0fc804f0b361b5420b803708220cd4097846b0002139c655404f800203846018c7700de07dc6548525009e000c437843300fe020454c404f800231dc29286d5082e00dc208833503f607e4107806b08d60f4201bc6d50002013c09d808518aa02b461780370cae1ab400086370c62005463b853f180603840b340378002328400080ad185e00dc09d804f0daa18dc0fb863118ee14fc190814b02cd02b60278037096200040428c5502761b5431b81fb03ea07dc31880a518ee14fc0ad828d02ce3284190878f1632206c05681fe82ab12dc61781538552029201bc13b0002013c65486d50c6e18c40fc8c770a7e059c0aa843304a621bc81c8153185e18440ad80131942300c1908bf1006e28fa0a9c001010a31540378002810b04ec000804f0daa18dc31d8631010a01ec63b853f02a612fc0aac1f703f22e3456c810f14b9054e00086d5009e04ec0428c770c6e18c429f816703ee01fc0408aa915320c841518ca0827700040278ca90a4a31da042c001185e31dc0ad8ca106420212058c2530c210216000804f0daa31dc31b86310a7e000410b8ca103f607d449382a9194a184400984191805013e00081fb03ee013c617801b097a0282027c073009d01560fa81f7032d013e0da8001009e31dc02a8517030d013e000804f18aa05546578c770642328424e810d027600742118001082e07ec0fa841b0812249c7fe83530f7209f2027c00102aa32bc63b80ab02a605bc1908ca11416127409d865d003a088c0ad837f066e09141468c2f036a32740d1800103fe0b0402788270f92021407080b1128608a4652416f8156054c02a8517000231dc0b78c2f036a061e2808c9c82df00040ad8ca1003602ac0a98305051a18420adc1f703f61cfa02ac00102aa32bc63b80550daa07dc505849d036e00ac0e4815b02de1b6c08a86dd15e905be0fb81f914861b5c1f3415b882218c43ab86f280ab000463b81f7030e07e451f81f5163205bc0b38155195e108c36a8a0b093a06dc0158cf1039203445cb8b930bf20f6c1b4858303ba2044423815b006a00dc01c82c114562e2c40a805517e22b5c6504187800205546578c770daa07dc31881f906423284505849d036e00ac0e481870316043c53286d914cd062e57286d915cd061e3ab89e482df000463b81f903f6059c0b78c030b36000465580ab0c5207dc31d81f909aa131c5308adf021e2e420b7c0ab000207ec0fb80e1185e006c0a982c1013e2054146878f0e7e32820b3c1fb03ee07e44f389bd021e269a0aac00118ee14740fa81f705e6327408481990b2e0fca0a9c00100ee31520a7c0011996318c1308ca8828717ac000841708120e6c39881b302860d4c3c2869d0eb9050e1cd804d036a18a431880430b6104f615181ba822f01cc0ff40b3801a0042057c39b062d010e1cd90048077003c213837d007900460fd81f502cd00060088105036a07d40fc8001069e062c1d781ed0286070c18b8c170052304c2a08c0707362fec61385a3098e4102000c1b500760e6c0268001007b18a431884270b6100060008011213e306a000c39b020a0c54000846b082e10441d08009002a0f343c1403b80220004235803b11be0e84613803d000211ac46f83a1002207e40fa8105028200a45fd80311826308c0da8c0703f6025c1eb85a320b2152c5a180b3140900f60da86290c6216d201dc011036a18dc31481fb03ee00ec00280310052008c09e856917f6301c613849d200a01d418c837f17fe00f45fb873f0c2230241468304807b2fec03a85a5094500ee2a0800108d600f401d80430742004c615404380222ffa01dc03b03ea07e4082813f066e00440218bf7015e07fc41380b589923faa057c011036a011603c8c06808700ec000846b052e105c0fd8411083610240fc83a100d609dc0048013002a091432f8905186a08b4624881f102a2fc201ec1f503f2041409f83370c52102437a800108d60a5c31b8417007a0e8413b80090cbe2414390827a807b00ec00881b5180e309c03881ff0596000c4138ff511523fac85682b5182e306c0a7865f0ab2304a01dc011000211ac14b8c0b074209dc004909e8023000414b81b50c5207ec0fa81f70c6207e40088cc7008600ec01e899b133a05c40b789ab015e2682021c00108360a5c20b8035008609d40aa81b50022331c6718c81016a00e40878045024d02d60008155052e06d4663862903ea18c40fc8a1b02e205bc51a8a2f015f0e6c2da4043852e06d40088cc7006a000423581fb03ee1cfc61c8c81195a) (ReplayFast.packedGroup 6 0x11420b8411013e04d4050c3350bd9027e31b84170076022c39484230002104420486430ce2037c1a98757093a406c19a408b8cc62322041c4230caa41ba03ec59918b101ee2cc8618808b00ec211804520dd01ae2cf84ac80ab01e403b8c58808b195401d403d8cc6000431b8629082e106c390856d0d1215cc0e68274807701ec068808b06ba01ac03d80d10116011401d86310c7600f425f815b0c6e015436a853f096200dc0fa81f90a4a053438a8a63144a05e4661407b80fa18dc31880550daa14fc01d806b0c7600f425f807b04a612c4314861106b607f45ff8519035e3234644802b028616d203ec055007618ec318803d097e12c40fa81f70116165c03e8197073e000c1ad889319361a3c256405580d600f401d82530c6218ec25f80550c22020c842812d1a61020e334823b213e07ca035c63b0c6200f425f806b007700ec0418597011601e4665403b8106165c01d808b807a18dc31481fb03ea07dc31d8631097e09440dc8007013d00ee04584c10106165c026803d0c5218ec3188ccb097e09442d280550076344c63184c71a0e19a4324869b0c3e18d43af408b807a18ec31884bf007a12c401b82510006224c255868f17ae344c15a85991776318c0368cca810700f4258808b1876028463182510076130405880d1010502c601b808b18760284631803d04a218440098c0f190a0534003803b098212c431b862903ea07dc31d81f9037228a450c8ccb02da0bbc44984a8814b0dfc18c8a0a8143022c61d8077014200640098ce707de206c4138c1907f5028601e82510116184461d408b8c6218ec01e807b097d020e1d184a880fb0654290403d807a029403e859918c501f6052839b009a165c01b803d036a332c052814300fa131c6834081806e0af43f7808280ff07ec0fb80a080fb09842ba806c807b07ec0fb803d00fa032c03e80a5082e07d40fb84110836102403f8b09070a02c203fc1f503ee2c241be407d80e612dc0528599007a029403e808100fe31ea040c0a5007a01f4001889306b601fc66c824f0c5218c42cb85b10952131c66686530cd2142a03fc07b03ea07dc5dd839f16120a340cb83cb011204a460b821101a901f60fa81f718b20e7c5848197025231a201ec0a5006e000420b81f503ee10240fc803d00e2166425b808100fa31440d1835b128a29ec50a8c6f0242047c82f8adb156a08e409d407d806e071403e82a300fd020e0e2817f03e2035a040c07105821f241a8886f0102314421981a30c1e022c14680b2810301c401b81f503ee071403e8a7b0112068c5ff819d18f901f60fd81f503ee020453d807d139502060fd81f503ee020c04089ae81ab33ac1ba819d182d02ce329842e807b02942cc803d006e03540598c2881ab07ec0fb8152816709842cb824e807b0dfc0fd81f702a601340b5803d213e3112052c1fb03ee02cc05280d502a604ba0aac5a518e904be01b81fb03ea31342d2826118520bbc449846f0982073a06ac0a503f607dc0da80cb82a630ca052c0730c5218c40da85b5014a02cc0fd81f5025e249c06a8cdd198e12dc34782df0b3e33440158517019503560da80a503ea18a431885b5006e07e425b80d5022234b42d0815482231a3c088415589722cec0908a5e82771c6c1a9412f896e105c208841b081204bc09d8cdd168a053e347859f05bd04ee09d814b806e052c06d8d2c829700dc2d08260827731d4634868f05f504be31486310b6a0352088c5a505bd036e2d2826081ab00ac28b81fc814b02cc0da80a51876332c0388d130c5207ec0fa86310b6a1694347804d029e000c15f88930ff612bc25681830982020c06d828113bd02960da8ccb1a2602cc31481fb03ea07dc31880a5014200142da85a5009a053c14080d48217153c25c407f83f607d40fb8b0714e201fc4e240b38c5218c41bf804d03ea07dc059810d032e16d206bc1c503020afa059c04d0c5207d40fb86310b6604240cb40b182522d3a056c68f19dd02ae2a684b8806f02ac0008037096207ec0fb8155195101ae00980b10afd01560048610807707ec0fa80d7000a184201bc03b000200dc65b862903f607d4318865300d632fc056810b18aa249c65280b3025e002c0168021022232ac60180d10b6a16bc25680551112223c1bf8649200e11843a98765043a145c2978ca908e210b2097c0010216004462a4111807600040058447193a01e480b410b800201ac03b8cbf015a00ec16f40ad8002165c2d2859f193a32bc085844680d7000401b8cb70ca600ec2cc8c5500d6431c26381b3195501ae000806b194202ac6548037196e1ddc3298889102a401c21985170df20c643a284e28157000420b8411083610245ec8b8480d7000401b8cb70eee194c151806b003a0cc4111403b800200dc65b841708121a3c65f86530076109c2858b5b0cd6013e1a9804280770004657804f195200ec28d8c7680d707ec0fb863b0c621cfc25f901e807700040278ca9195e1a3c65f859918aa00dc65b87770866219c7fa806b084a00ec6558635042a214a035c001006e32dc20b8411083610246188b84809f0004657868f197e166462a8037196e1ddc3298637082e108c09a8bd916b619a465d87291956152c37884c70a2e2f8201bc001082e07ec0fb84110daa00dc0278c2f0e7e0cd2027c00118ee00dc18c804f1952))))) (q (q (q (ReplayFast.packedGroup 6 0x464023411180f20442069c02d01a5061608e818481ab0ff406a422f80f208ba0a0c0330281078e33581e2842b197c10a41958a5e06520dac6570369059e0078166808b007402242758cd2291a0bbc2c302ed09a632f827a80b317f402c419f802a067a11cc4d30471073e2e881ce834f041c0d3404f820a013a07cc66b01f1098e159829281bf121406f41838cd6002c2d682cf1a1e08fc34f81830515097e21585c309b611da103c27f04f20db45d540fd8c06181436340b189ba141a032c0b100c903ee30186050d7d02c603f858b01fa03ec18080b0808f081c39886530eee1bc41bb83bd053a01f41cb875d05160fb402342538cda157c23142518bf615c431585b48087010c08f85ec849f0cac197807c818301d406040cb80fa032c134821a849b195c07f424b80e60212124c10904770e640b4404d85aa0a1c02680d8847300b45a84091804203dc048422b97ca082a114c073096e0b72113c0330ce208fa0c3c6630902193c34184870e6a163c0c34221884e41ba10ec21d1cd23bcc28d8f00843b087473285251ddd087628e85191cc1085e083802f069608161028312842b161c2c4827a842301cc16f420f80e60baa103c6530ecd08160bc900483f714bc2894179819a090c859817883f3169425782ef1125079e23381e708c9050e347814282df13440b741f78d1e131c0a141f58a320cfa0f9c5fb0b6907c6086800083db09ac10f40d780de035a071c34101c507ae319909483bb01dc0ff41d580e2128a0e9c51103a311a44fb85fd0b9e163403f41cf8bfa13b403f41cd85ea072620a8407013d0486301812081e71094079409587ba088c110836d0129070633082d883770fc428141b9873605a618a831706d60a2c0b48288836b0a8c09e8289050e088c7f382f502f106ae33481ab217a11fc2b2807e83632bdc79c41af85aa102a0d5c03108c9069e2b081a680ab015428a41a78a2a00c402a4133826614da0d2c34b175506761ce811f0a79066e17b904a83330c0c1b6807c832b19644b9419387da1bd20c5c5a50d1e0b8a0c3c64f07ea409c3d2800506f6232c469418387ba0252000c0011575060632286470d0e1a0c17a837b00f905fe03b82e2809b13d40264179876a0f7c03e41238cca0d2c32681230c9105d62658af2819f14bc06741738cbe192c3ba41718c0e070c2b7416f899e01fa0b6c8a51ec63de42928e8682d30f9402341418ce208d44fb85fd00fd035e0d180d6807305040a485910071059e049864882b73fac412812a82ab09ec8488c1082a7097c131807c8297144434b8514828f109c84241438b3e0b8a09dc4c717c104be0048648824b0c5c1898679076a01f2000c0010325048e000817481870004061412180021112067c001019d047e0008146821f00042f840f5800217a206fc0010b7d0356000858081a3000407a40cb80020aaa062c001055d02ce00082f08163000484e40a180020b1204fc001192502560008c8a811700041c940478002011a040c001107501fe000863c80fb000421040558002190c23485fd13ee144433b85ba809f0d3c18b404d812a0402022c2ad060606aa01ec433200e0a6a01dc14100730dbc0b44037898e431a008c65d08f100060da8037000218dc3148631008a00f42b8803b0b6a025c0088d23199a06fc68a80790215004601b86290c6200ec2da80450c6e000401e8571012e07ec0fa83c30022337466d8cd10b3e150c25c84c1039e0152008c6290c6200ec2da80450c6e000401e8571009a025c01b83c306fe052c027803d0c5218c401d85b5008a18dc00085710812013404b837f029600dc1e1841703f607d40fb81f902aa249c1a98011142e2ada008c03d0c5218c401d85b5008a18dc00085710812013404b837f02960554008802103f607d4493838b082e0d4c01b83c303f205cc0b880b11642289c4e680390676308a027c409007618a431885b5009a011431b8001007a15c401b841703f607d40fb81f914d22d0c574811f174a0d4c18389271732043c628403b8076013c00d84bd00fd01ee2aa82e8809f00f4022803700f6013c66d8ccd0aaa09c4263807c809f0004059807b008a105c20485990102022c0274081989631cc64c81a30101022e2cc807b016600dc04582cb1fea027c28b85550142248c42980c4814300ec059809f0a5e105c20880a0811701ec2cc808a816701ec04f8517007a011401b80b31a463454666854f05f102ce022803707860b2c15e8ff5205a140c429859918d1027e04f824e816300dc1e183d4813f00f40228637000218a42b8803b084600dc31880d1214e001c0e9846b0b32022c1658ff501920eec228408b807a333429a808118cd00f601d8423007a1974838403d83f200ec0fd859b008a000431b8629082e106c204808b0ada02c41a98275016600f404f8036816318a40008637008a022c2b681f9007607ec2cd841b0ce200cc47c80b0816718a400086370ada07e401d81fb0b36105c20d840906a609d4059803d8196193c331848111a600f4344800500160fd437583128197147c60d40b3806e07d40fc8a2c813f027c092812320f9027e01b81f503f228cc08f8afe8117027c086803b0c52105c208863101160cd4297888a811700ec04581f903f6166c0228001082e106c204849d06a619c401980b1859e0c6a04fc24f0076) (ReplayFast.packedGroup 6 0x247a281471e9500260048f23001200c60a38f2080130d74004833700623d1c7a0868f055a414c14788e7045900c61ae8233028e00c40868337051e3fbc21382110c9202d40bc436f8fc2383212bc02b04a206da119c1471e2900261ae80091e823c5401882bb20720a3c7f78427093a043418c86490422175c0b28d5f17ae172c0b8c2b506de3faa018c68f1e9900261ae8375028e3d1c34782ad2072414c0188f37051e239c034817100123b2a0b8c33b045901a614888911c16131c01b822909620e2a004c105005217146ae823300120c5c068815f04e601a40a28171212508ce08289050fc23d0c73b837d1b5500c6156905320721a3c0188ecb0676237410382b51aba2f5c1c2823280630a440188105070e382c03b8257072712c425b838b9b560aa405c4387884a17146ae82330fc20e1626082291b550df625b870c86eb051c789436f86763b321b5c427213d08b67f5822d056a09145ae81590efa1c9c38343699e92146419b839b03220c54290831902f212dc219867d10ce0a347f789ed05090d761ae836783220d841ae4211896e08445c088648323064408f43638a320bb21b0c00b023f0e6c08f831486ab0bb428d8e7c85db0d5417681fd094e320a1aec35b001e02ba1adc0af00161922103c2470825048632a82cf0cd600cc09081d7044e05dc103434d827e40540a240cd88460332170c54b05c10336066905c824b0d340924359891205ca183c24f06290b4600b842300950a4e28e832117e20a4c2bd88190e0218520d3c54f06761d244128b7881a303441c881a682330e6c08c42af848e0a3c14d8fef102a08b45f285d68073180401c41cf8c9a142a067c0cf060e0d8415781cf08d104562af855b0aae19642978195022a01fa0e9c10d0ac200c40e982d086a719cc5db4095893a0254505431f84d204c43938704816f0cec05b431b898e38420a4c71d0e561c92053c01b014d00ee01d8148861700740da43078a5e143a109c389018501a60118068832b196410985dd0ba6065208ac47d2142110400284ed11d5044e28b8319022a044c37b86f90b2a0f1c50742e185c222fc0ba430385462182180d06f1b890bfe29287db053505063378b570abe05042884139827214120b0c16115990be6292803c83db07b403e415582aa030c12dc73704e605620aacb5d0f161e34848815500fa0dec0b9425984b2096c03e42f7872201f2178c54b10a50b9e02983b285bf01e403b8d8a85bb0e241de828485b334ec0a242cd80160c9c0be82608103002c1c480808397072c38f4141806605020bcc16502f10b26347833c858b002c18a8317013a0dac201833482d30e6c0b442c3886215041b341a787122e5403e416580aa192c32a8dcd0586059428c82f3034d0b0e32581a70086377c03c868f15f10ade03e80c3172908fe03b84c7074908ee347834484630d3c39141e58a960a4445390ac83c70d340f2906f001a16b20ebca9704610666321807d03c60b2411f819903ad0796167800b069a0794189831706e60e4404f4231a04a11a20ddc54b0a3a06ea115c4c70a85069e0958dac82d3002c0b441798c8a190c3258bd51b6d05963258dd882b7056c259908b0f9e426c3db81650e5e0fdc1b187730dc5059637086df075a1dca0adc7950f2e1b7a02ac23b00aa10040ad8165098e01dc16587cd02f21e740d387d90992281a0d3c0550802056c0b28077000605e43ce800b0b960b0c15b415b82f21e7402a840100ee1fac0058695056e0fbc40d8827021e056a0bcc4c5096e08ac0bc8055080201dc0138033056e1f5c1ac881b034d05e626284b700aa100403b800b0c8605e40b2823103fa000c23585171126119426084a90b2e144c40387d482f3131425b8178845705940bcc055080201dc26284c705d207f4001817911261f5427f84a882f301dc00582e916ea07f202ac055079e1f5a02ac4c50016191402a82b70fc21e7425b8073057a07f43e587ef0a2e146c3ea85130b2e04ac3c087bf206501560bc8165005a01520d3c7eb048e002c470820b051a0c6414382b506260cdc2b140558f96131402a87d50a360bcc11d4055801601540d385410fb208ac03c823a84571fac123800b05820b3440a822a82f305e4161c4c508e221ec437880f05750afe1bf81688573206c41385c4856f194c3258d86847704ac3c04179a0a640e43f583cf02b717143eb412b801608ea092c1790625037601480dc817b109485440bb86da0dcc24e40b98c962262040c28501020c5205bc0b702b604ac3f487e501760af205bc0b710f6115405e80b9099902de82989f9016e3faa066c643069a00cc066800b024a42cc18942af88fe155c233400b8caa002a156c68f05750aae03b80791c090a5e34782ea85272fc444b890a8017192c005427d80ee0baa10cc06f0579030628e82f28127240440240678b422012005c27d06fe019c0498fb30c86003c005800705120a2c15a80d31c6e01dc08281091de23cbc10c8311066e03041654219851a0c6410c83051ec909f6033827d021a3eea13ec06704fa0424797427d8b42019c0498fb3020a3bc4007800701a6098471b427b8b3e02c20bcc179062d09de36989e082af01fc29b84bb0d9e1a820a0c5cf0b1a0502090c0330ce2005c4d4848302ae0484232415782ae23aa09dc5190275055632381548233)) (q (ReplayFast.packedGroup 6 0x173c06f40538086014a0a4c1490301014e334842517aa014a0a0c10d06c9015e2708056824b194c19540e58cc60392084c4f905cd0406337812481a701cc16f40cf8d1e08ba047c2010211015e2bc825e80a7109c086836b00ae092408a808f1f1e19a40e98149019e1924029837f0589023e7d4868f1c5601dc086866903a6014c1bf835b0a42370a02bc10d084e19c4019814100ad014e7728e2b01b63ea2016c669084a034c269823905aa00b436180d9050e13dc029808f020107be0e282c6807f053401f4109837207bc084817083df01e40f7436f8a2e0bcc0b842fb85f623341794369873e05c21b3c07909710d96039835a86c3129424f892c857307fc15c435d89620e021adc003112612dc3648b8103f90c26211830886ab10ac254434f8a9a0ba21a2c4a7094a410a1a0c6b90ec50cbe23581cc847b108c11e415b896a056a195c0470eee13cc350431b89960bc2188c19d02e10c3625e8bd70552081c129c6af0d49037e06f8252858f155419d87e8853f131c63c429d896223fa134c46b070507360b98269039a0dec667807d01861e245ae419b80f20d12051c19b01450a6e32a8440801b1984325800d0ed10a562d08324851f10943e1427b8c9e2db213bc39b053a0d920ecc4b703b1095e82b82c0847b040c20f41ef83fe209c1cd87310f060a3415a8feb066e07bc18842318aaa08c211ac3f10a0908c619d8326840b072c78a41f78cd23ce20f5c07305c507763358f2082e305c40dc811503963d0479c830d0a9a0ba42cc8e0c82e319a40044115839600240f5804303963d340b88f2f0d1e3c5408681dd022905c602181cb1e9a1a3c78a80090c8e199c3358f4b1e460ab4829810d055e08446af8dad17ae17240b841eb8cd63c8a0e8c66b0cd23c7a0e5c65f001106b60398da68333132c3a641878d1e0c8a0bfc27f04790556347827c824300cc09085ac8013081c0044147859e30445ae902318c903ee017834b0b5902f62a582e8806f153413d403180ee131c17140098012078c01b84fd006202f4799854b01f6016c79a8507023f1a3c26e40fb823e00c205ec1c1001202f47a8859f0d1e0acc708831b02fd02f62a582e9017a1a3c1598e12817b152c1488357114e146c0aa4031806e00c479580bd1e7e14ec19f40bd82520d9c05740a98d1e050c14884c1114e0a3c11a4037806e078c00440819fea1d3201bc0371e8200dc0408f4a813f098c66f80f9059e19d404f4081806e3cbc004803700863c5408682170102095c28b8f4d0d1e109c7668f390aaa2e8c14881b1042221e46d6885306dd020608680090086109c0198057840a19241a4834100660b3c66f8081033100de00480570062051c7968f470d1e3cdc148889107260acc01b405780ae051c0548f2c806f00dc70540a99e6e00240d68e0b098e0e4c1678bc3125a3572018c10f0013081c0348f1d030e3ca43478009006213f42cf80ed01520ccc79240a99e46072c78f8f29025a02a42cf8ec70a9a262410a80bd0d9a03ea0e5c0571e4500c603480311e45061e1ae818700d23c740e0c1290371061e03480431e410526067855f16ae14442958bb70bfe0522034c20700d105565e78e7e80d3061c797818700d205547a6868f0b3e0a7c816880d1cf1061e0aa806909fa00240c3805b1e6a1a3c0e081cb1e6107060e08f34839703a473941c98a8208c20c3c15500d200240e481870b3e1a3c14888a7101a072a0e4c38503831a3c1488295114e240c19f8bcf0a2e150424a81c10eca1df435940a98c9a1ccc054804f065e0cac1c880c300fa072413b41cb866639ea0c3c3631e9d02d603b81f680d301a405a41658d2201f2034c155001201a47a08155084e192478a8f4d0d1e002c21382af052208440b28d5f0fc2061a034c057028e3c4c79b81471e8e1a3c0b382af00d235740a8825b01a1015e32580568303157c04b81b702962edc0e88253173a1894013849282ab05540c08f2e834310941aa41818302047c7954181884a0a6c079400d825e00320aac1550342072c0c080470a2e0bb20c0c12906d202ba0aac0090342192c097908502520036667800d0c9603cc3c286cd02622d7416a82d3058e07ac0c08155215d072e78782ed0a2e14640238f16831b02a41a781cb031906860218f2d03423cdc08fc1fb0c8a059c08f41fb82ce06420d0c1a1084a047e08f835a8323064405741dd802e0a442118ffd030f077470640e58f4a03940c389da83e7152c25c4009840e00220cac52f0e9e07ec0ca81f286bb108c1aac64905370d841ad4115855e357a067c115019d081e2118be680130d740048f0f1e3a0d547978f351e661a3c14d82ad053e2054829902d040e356c1ba83871e55081e123820704162de419b831908b20c4a1aac009016b3cbc0a38f2c801300241aa835d001213f405a8f2900a21a3c14f902d101a39c205ac35d001202d41c2859f0d1e0a7c816880d1cea0e2e347822c870f152c5e743859cfe08ce28d82ec816b02d41ae800904663d34347859f053e40b4406829b200e109409482af1a8a009c1c2846b0f3604b473d4385851e119a119c2330b3e1a3c14f902d101a0dd46a2837d855a414c347829b102a17121bac573051f15045e74233884a0d8c4828f4e816b0d7400484fd031202d2116c54b04f502d678d868f053e40b44068e6e8013) (ReplayFast.packedGroup 6 0x22e0218659084e41bc0868bd90492065203ac077098e02fc21b8549048a21d413486868067010c029803302aa3dd2019c043013e109c347909f1f0500ae347817c804b00ac04581e3004900ae015803303c601d40578e1a80eb01d4019802b044a022c1178f6c8117078c057407583c600cc0158075015e3d8a03ac02b03c600cc03a80af01f63b5a03ac1e3015e00ac0f180331ef615540c18f1300ea0f541938471066e359c1338f768067078c2f5802b006638840c18e0301f637d42a78e230b4642b44508ff511ce022c82180c9098211ac18f8e1c811700cc01580fb1bea048c7104033805600cc04581830159022e7b985eb01523e22019c18309fa17ac015803301f60b3c04580bc806700ac16180750bd6062408540258056009470d85eb1c46167c34780331c32061c6fa8105069603e4073824f1bc603a470f4025805600cc0128f6d1ef617ac39680fb03063b5c0c485550c7100960c1802b006600947b980ad9e3201d426385eb01f602b2012c1830049026e7428f710b3e03a2012c4230cd6230c012802b0066026c2f5866b017a0414017834b01ce0904121827f06f20d3205eced504563b7a04dc0250bd600cc08e856f0056061433582c3031203b40e28b4303c210142038349013500ce07280cc8057078c124802b006502be0c1802b8bd600aa04dc2d702fd00ae3358217021a014c167802b04a2026c0db402b80a6025c07e802a8137052c04d409f821a05f204dc5cf026e16d2019c033013617ac72682ad05de060c705409b83c600cc04f85eb013602bc2638077044a3f7c0fc818303b902be34781e31fbd027e04d8033013e17ac03b84c701f6060c781818b0585027e03d809b8066043c2f581551f9d00ce05e80330136047c0d2838b02a5026e01981db03ad00ce05e8033013602bc72282391bd100ce04d81290066040433880bd037e057404f8dfe82bb06fc0bb809a815f06fc05e809b025205740578df8837f078c05e8123021e390a091c2250306097c03c81be8243427c78440bd83c604841a780bd023e03ec78581830d1e0a541614121817a026c09081e301f6043c77d412183c617ac03b82bd205a19ac11282630306097c07681c50b421e7c4ae8121015204b47ea40bd817a048a0ebc1830585048e04d82250bd603ec0c1825f03ce05dc0918efc82ef03ec2f582cf0cd61bec09484290066089c5d581d70d3e09141a4817700fa0e241428307051a082481c821d04ad079e03a81bf8b42042a0d2c0fb03c637fa0a9c0fb1c01047e0e0809b8136047c0a98e3503c6069407d8eee834b01ec7de40af869602ba0a9c11f0136054c2f58e3b0d1e0c8c07d8df682a7078c04d811f0bd6054c0c1c2cf0aa5054e02d82c305fa01d40f9889305c23f220a3c0711c0d047e08f809b044a0b3c2f5855303ba051c1648e4c828f03ec2f581e3028e3bfc17e887b1126131c170820d1fbd009601285ad0a46060c167834902a60e2416e8314823f078c04d82cf01f6154c16181a5023e076c6ff411f81f617ac5ec82fd1152047c8568fe2834b03ec2f580bd067a076c18b4121825a3f9208fc54d1e0d033606685eb0241026e04d810f03c638f42f58e451c860b3c07d85531bf238242a7811f2159026e087809b1f622f647e5412385fa0ab204dc1e3021e17ac0918fb71f72026c07d8eec8137153c167855301363caa091cbd901f60b3c2a9822505160dfc0df825f04c23be2072c0330cd6120447c88e9042a079c0d281230d6a0392056cf89015a3b72190c54d21590c5e3478e0080df01d40378da680bf006c25e875b00bd02b62a680ac82fb131c0be42ffa13e394a173c49707490b86263846e85bf169481942cd8d1e083a163cfcf02523ee212bc8a910de16da054c077015106ae037825682df05bc0d5425781c2095a14ec00b000e15f42d0829c858719ac00441dd83ba00220b4c07903e505760b4815c832f0bf421a416d82da0cfa050c5a103a902662d286c9100240ca044c06f01121704161408d884e400c08683990a7a077c49a8439032e16a404c83bf014202320dec40503790b1627883b282fb01dc174817d05c5060603b8180837b10541a1824e8147006c25e81bd0552028c5eb402b80563a2c04b424f849e0c4a161c0e10ff20b2a15fc01b05c10abe0dd8e8e851f01c415e406585820f5480382c2804f19a400b8483004e014c4d4806508c9097e0e8800880cb180c0f3863300c9053e25b814e8473146c19f422f80a6043c7ab40658b1618ac0324211811e3dda0d6c0790359074e19082fe80a700b402941939822064c09841b5896e04420d9c01503e1058677582611e51052604b8353036d037e00a81b480a710943348bd500a5036e0b0801080a7010c08680530cda037c06d805281bf09240a440db8abe0434212906f0492052c06f405380a608bc06d82ef055a394a06dc2490229014e02980698cd2081a029c66900a6089406d81b31f121a3c03441b381b606cc33481d300ee014c12f82971dbd036e33481d3045e08440d98f07049204540868239066e0c5c1bf80db1fc5084633481d3045e014c15f82110d1e3c22108c66903a63bc408682af042236841478d54857f06cc12fc33b047304341248115057e0b32034c2bb05fa0924034422f884a427a0c0c0731b19015602a864881bf002c5ab855f0a22))) (q (q (ReplayFast.packedGroup 6 0x3d2a02dc68f00d5013e238859f202204e411a88a109320202024c1df017d0116038826c80230994008402b8c92003c0c840158522229c17d88551d3e152c753401180220cc400a802b054603d40248a09062a09bc17b4015810a004606f82a30f76093400a80bb01a6004402780d3008a36ac73b8f4700ca3d0a027c04f05e6146428d8717036a3b02027c2331cfe053c6ca4045812e00ee175868f00dd004600a82a30f76093405d80d300760114041805b05461eec12680bb01a6195c00e8303009e0042041c24d01a6089405e805b80b60af481680950d1e3f1c0338ea8808b02ec01d82a30f7609340698657002a0894022801d0606004405e804f9fce0cb412280ad07222bbc15a8584808b016c73980831e6100ee00a82a30f76093406980b301ea011406080c500b6372c71a8ea11f7e029406b868f06fe3bbc171804f00750316151865706061b3463840c1844a02f414b8fbe817b195c15180db0605011632b82a3044a3cb4181801118e2011405e40bb85461b92052cdcb1e5a075475040979b3206d475b4095852207fc1728079121901be7ee83c91bb500ee26081310326080c3028623007500561248043002a007432e809506520cb40f8842705462f5463880450d5e01f41c88aee802b04340dc801480cb12dc34782f8802b0054029806f1e720054029806f1e7e1a3c79580c11b5212dc73a82f91e760cc45058163072200ac03e80bb05460122015c29904d6012200ac04300de04342138065002a3ff4073810d1e9a00ac706406580a6037403780cb0362030404b80851b5e01cc03240978daa05242a0845310e2401c49e90211b2901be021806f012e029406580c500e2014c25b80031126033c7e940c58182014c0428dd6814b025c06080531b923a7c7da8fb906620a3c50587ef06fe0b7a04bc05301963ecc75680c1012e01c41e4409780a63752037c04300de030408684270196025c00a8ffd036637741a8814910f61bb47274097819601bc04b80a5010a3ae2052c085018a02942388d86818b03046ee4097812e02147524097818a01c414782cb0fbe1fbc7fa80970a82214c7e282df06fe282c0a883311c7103160608dcf010b0cc40bd406f808601bc06080c501ce039403c8525047602146ef406f821a109c06280151ffa030403786d502921504174823b1c75039e086865103d2067c196832902c9031606080cb01ba04340dc80c501cb366c25b81111d79037606580c1021a06e40d6823b1f89032e2138b72818b01e4292823b00ca021406540a580e20a3c1ea87df0a82025e0d181b7012e145c2cb811b014a075200cc01902560e640b18f670b4e06a406283e500f9030600c810d01820a84143838f0652030a06ac2211fc503363c38088819711c469e40c98d1e358a04fc0c3013d031614c821f05ea0a0a060d0b105421a04328821b182a0a1c189836d0196422205fc0dd058a017204fc09f050d02f63668acc815f01dc0398d9280df01bc0a38d8e815b03140f640a9982218245ae40a78aa60e6415a8289051a265a04fc28b05320e5403e409b8caa0c32049cf57004b0acc01240898266055a02fc2d3054e0ada006c00d00be386c213909f1c39017e006809300be011c28b80891c32026c710818f065e387204dc00d0136385c049805f008e145c3bb87850c6a092c3ae8d8d072e0e7c5fc80d48137024c00686530112386402f813507fe0c3403a8e21030207ca049c00d1c3e024c1b18e16812700340448e191c3e108c32a906f061a38840c081bb1bc50226044805f801a378c02f82331c2d017e0068e2301261a3c02f83ff045a3882049c05f001a03ac70c405f801a388c6f18e1f0067147419f400d8066003402f8f6d0112017c019872d04f9017e006805f0126027c03b80031152026a04fcf751d0a092478881970a363d845ec8f6e8137011c28b82f30a0a3c442cb839f13d5024e075805f801a024c7b8805f033a3c440608e84812719a40d0805e811319a40d0408393f222a4402405f80be020c019816c81073e1c1b18f6a80bf055402f809f0cd23e1c03b8dbb1d1e0864001902d100a242c2a089a91ada0aec250849b0111017e0068f750d1e026a006c033004a003402f8f570152084432687770d9a1a8c15481250399017e006803300be067408c40758b2e16840b8839f0682143202fc05f098e01d4049904280bf199c263805f0e6602d41248189053e41040e48ede80bf02d47c1400d8066009402f800d1eae084432f864b03f5003602f81c100be020c00680a71ed1003633380ad02ce0a7c00687850cce063476c40ad8b2e16841b48b1c8107017c0418033084600947ab827b0421020e2118083014e195405640a780be152c05382f0815b2db47c040a790ee40b442a8310813f195400d84bd0a420aa422480a70d52176c1dc86f280bf00cc02f80830152027c263807702863e1c28c824905e63c6a04fc0b51ed5017e01980a900ea017c019809f0a9608ac09d8f6a81531cb4263807705c6024e124818880eb02d47c4405f8066009402f8f5f1eae08ac7ae405f8066131c03b805f1ef63e147c48e8d0b3e1a3c049405f80ee195404f80a90d9a017c056831b0cbe01dc2638db507823b5c0578553047a0ad46b380e100e902be0048189064902b6396868f055d02a67bb822b1f05027e7bc822b1f0d) (ReplayFast.packedGroup 6 0x37c0078023020a0924019404b8686057c0a28d3b027d00ee013868f0006037c007802b1c7600ec72682331be500ee21382fe804f1a3c00180df001e00ac21182ff0caa005c211868f0056009c02580670caa00ec1b580d48097108c090402785a2000a00bc68f00ca00ac0358f930caa000c00b842301be003c0318e31009641bc7758faf00f6009c7ce406b805601943478fa900ca00ac347861b06d608cc7d140638056019400180df001e1a3c5eb82b50a4238c4035852106fe2f5c71880850732018c028816080d7109c0298f9d098e0e642e4800900da3baa019c0330182057c1a181c307220b62019c28b0066018e011810502be0d0c1a6405f818200ce144805f05150086010828a800700ac00182490191000e019806b002a00ac34780790b42000c11a887b112621bc6c4864b00c60044007868f0056350c10380f31aee360440784c706a901ae01587108067018c008800f001a00ac213810d213e1a3c03c80330101002608a80150011018e032802b00c5019639c80248077155405b402196ba0f8c01082b6801f003c01d802b0dd1018e3478d728077003c0a8839105aa00ac06880210d1e3af2010c64b00ae1b34139808320dd003e347802b001e054416a86e506fe0e641468d6317ae019469e400f801600ac184802d02a20b54372837f07320e441468013001e109c08a806502f22db46ef400f805600940078fa300a2371c0ec8f92801f0054004803b001d004e0a8839107320b540108095002603dc048834302be018c1b980ee807700ac01d8fbf0142374201dc02b00f208cc7ed803b00de015a007c02b014a08cc065400b821a002c0078067802a1922032c1d509360112015c04303720054005802a80b7403463680b880af02a437a8b5c806f04b47d64033848e362200ac0330022015c006815106fe191c0358037002a02b43338249073608140c481d502d23e246dc81870036400c76e4057806602b401b801500d6199c32f86430492023c0088057000622a444980650b42019c0f98fe11fc61a3c05a8321053a394402d8f0680cb01941c38f4c80af004403c807300ca36b41a282be806f02b400a80370a9600cc0088057001a0544124839b040a06241b340578cbe0e2c0478ebc806f199c01980111d1a023c1248ec31cfa1a3c0cd40158cd200dc00a82491ce900560358033006e19a405686670c860044742808f1d6610a43478237002a005c6a54037806602b40358057006e023c334865f00ea1a3c7e940758c86197c334801704920bec79c40578cd6197c019801104f202b403586690c8600dc04780bb0162015c6c0859f0d1e03a4156833f1afa40e4089820a80af197c334806b015a00cc01b866700ea02c402b80bb034e0a4c7e88ef9020a016e0de80bc80af02ec04780891a3a34647e98e3f015e37542cf81ab000612e411a88930a8e015c02d40b18cbe19a4047864300363f4c34782fb049207da044c08f1b02055469f4075811e35fc1be8fd6806f00cc00886690cbe3dba019c03300ea00dc2cc800c80eb19ac32f866700d600dc056803301b6026c0448dc300e602c417480030a9622a47d58075100a3a6a058c06b0cd6197c04d86670112370c0588fab1c5e3a6c039835f0dcd02260358037015a00cc023808906dd02c605680db006600dc06e80b08113011c29987770a62022406685ab09d102c62a580750161037605680db0a9600cc01b834500ea12e206dc65f0cd219ac7cb40cf800e06e201bc6690cbe19ac7cb80ad00d6199c32f866b006e006c0678faf059a3712067c54b1f52370c2cf8073097100de056806b0cce197c33586470c863e9c7d4868f05f600dc7d48ee51e4608ac12a8e2a806719ac333866900d602b432f80df00660074181813d04ee2b32019c0cf00663e9474b851d067e3ebc0dd834506ad00ce7ce8e9300663e62067c01d000303d400040ad815a004432f8f77011e197c06740d7820a0202052c0111ec2023c7dc406b80d6029400886690cce197c7e18fb31eca023c7e280d704923cba06bcfbb018b1a3c0f2406b814a197c03580c5011e033e7ed82ad04920bbc7a040cb8d1e3f3a062c06b014a004432f8f7680d701ac333865f04663aea035c66900d6197c1198eac8177091c6bd406b825206e4124865f00d6152c05d8f4d068a159a060c38907220ada05dc68f00d70294008865f0c8e01ac047824907160cf47a6406b82ea11c4094820f00d502ce0088f6f011e3f4a052c6690cd602cc7c580a5017619ac334816b018204647ce40c18cd219ac32181b5022236fc2588bd70552094a059c65f0cd63e3c05681c10cce197c33580b2817b03440a840b381663e9a05dc24903a102ce1c58fa8815b19ac32f8f9e814b197c33580b3002202ec0568eb91d6a029474440ad8cbe02b47ec841d05d902b632f86430a4a02f404780ad1fb60ab4347903903a600f41ae878e817b1494008865f05da3dda05dc65f1f76197c3348fb30cbe199c33580b31f8602ec751865f0a3a3f0205dc35700223d94047868f1f8902ce0788f8f05da3e7a056c52505d9029604781f51d79025e28b8f99008e3e7204ac3fd0dca054415282f6810b14841098bd681071cdc60e4081881e2f94093406f800621ec3668339063a11ac1228451089e1612035c00d1ad21f846db405d85b60f8402e40658396)) (q (ReplayFast.packedGroup 6 0x2e0018d9700323a02001c2010006002600380088007067401a8201003601642cf8017003e008c01c8003000e003c004802b0082397c014800b1d2100ae26081af1cbd008e28c804e803f016401a801b006e167c100801b007605441cc800900b60314211805d0caa41bc6b84017802e006e00d802d0099006e00380568027014c009801b0116008402a8dbe8037004c0298f8b0036010c6df401b8026014c27e80550efe014400d800f00ee008a00dc05300263e2c009805302a20dfc0178e93049200ac78f804500b1004e00d80130492016a00dc08b006a009c81c804d0dca2f641468e970f1e0a8c7ac4013803e003c37282d50036197c0e780350066017c6a480131822365c260803e80bf009c81c828d0a4a1e3c01e84b7008d00ce00d801f001e0b5422180328037007c00786e50552006c08b8dc2808f0aa41518db08017002c023405d80160c2202dc0071e39016612480071e51015e1248f1e80ab0934002807900ee3c7c713812b0a7a0e640468935066a100c110809c80a3024c0298f54806300c4002404d803e003a025c4b7049a3702024c0071e41011e3d58d96806301e41e94003800600c2022c0030131010e00181408083000c0f5403f800608a201ec003007900ee00183328073000c0744037816a003a01ac035006e3e6401d8ee703b63e8408680388077041401cc2c903723eb201bc0531f42168401b8079009100de103865f1f4900d61248f248067000c0cc402780060aea011c00315f1007e001827c803b000c1ab400f9bca007c712800f1c52146c00e800f1c52007c712851b033a0bcc70240218006083a00fcbd91c55007619f8e308037000c148401780060c8a007c427213e38aa003c00306790016175800380ca003c2128005002e001c00180551f19000e0028003000e006c179801d033a3c7200ec00f084a005c02a401b801e109400b8055002e000c0038038801f001400b800f000e016c7c54005802e003c3478007000a3e541b1809705d9001600b8007000a192c7cf800706c608cc35e4005884a005c0334003802e003c347800700ca008c01984250cd2000c7c98363006d000e003800f00ca008c001868f005a008401a80a31b8e038474e8007001e019401180030d1e0014775802d004201dc16087c5029a00fc020824508d605cc00d401780a6109c007800700ca427c7cb400f801e01943478007002e13f400e805b1f25007600b8007000a00745f1824d02e2076c04d8ee0803b005c0038005003a3b846de854d00e609c425084b8803b195421184fd00cd005e3478007002e3e8c1b580070035005e00380431f1a109c84f8f8e800f001c01580110d1e3a3c00b8011000e1a3c015836b1f05005e0088007002e00ac39640178022001c006815106fe1b9415482d5005a00142a9820500f216840508db30156367a003c01700220182002c027000a001c008800900be0032003c007000b00740838427000a000c01a86e520020a8c154801e800f009c03282ab003a109c84f80051f1e019400e8053000e3e5a00ec02b003900e628b804701e100be016846c803b0194002801d0d1e00bc74e82331f2500be002868f004e004400482f300f200ec747851b1ed500760328027000600cc00880090e5a01e412380d6801f001c1b08002800f003c00140058056000c01a8005097a19542118027000e00a416a86e5009a02fc34c8059020a41bc8018203087a1b042898014800f001c0088005097a009c00680d30075001e0038005097a12c400e861b005e009c3478f28805f01c4001804503460b0414687c90dca021c0708020803b1a3c6e3401b8d1e3ea2003c0250caa007401782b104460ed41678aee800b19540028039019e1122002c03910fe009401386550892006c002829b02121d64003800d0096018c30d82bd205a015c011805304ea120423f80ed006601440b785e3100a1de47d24057807221fc32a844900360a6c0848007004a0034031802108d608fa003c6550892001c002829b0846054416a802d0dca0edc02e80d9056e13bc1a1906f0b26015c0e340638072009c43f80618012017e03c803a8087010c02dc42300ab00545f340398056081c00a86550a5e1d44295852d020e014c1038003006a197c367849100fe01842ae800500721452025c027000600d405180d280770ae4001402f805e22dc07c807d068e00ea024c0f1046900ee33580f904b20902013c049002e009c01d4049804e012401dc03b0019012601380250f760a34081838d033a154c1cc80c305aa0d0c010830f063201dc182403b8f760aa4001803505aa0122019c68f1f45009e15187ba80471a3c7ce40218d1e38c200bc0a70005003e23882e704b9000e01580030d1e005c007805f0042014c03480231f8a3f6c1198ebc804709cc1ac40218166017c206864b06d60084139817302b2122c39d837706e20b1c02d8281061d003e01d84c7004e005c347800301be003c015805f0066092400480231dea07bc7e4825b1f89008e2028023020a012a019c03b0d1e00ac019805504660d3c7364055849200cc00180df00be00ec00b868f0056002403580630a82000c06f8009006600ec03b80170d1e00ac213836b036e3c2469b851704620bf42a2855103fa3f8c472815b0cce0152035cf0304623f7c12d8fda80c70ba401d40338006) (q (ReplayFast.packedGroup 2 0x12401a80030026001c049802720723a54353878e800f000c009830b1f1a012c063803c8007002c001800d000e3c32006c00b001a19440038f22801b002c07f80308017008400180350036002c28e800d1b6208cc6de84230cba0074180400d806a002c28e8003001a0a845dd833f00b1003600680470dc9) (ReplayFast.packedGroup 1 0x8011000d0006002800118320acc68f802501a6038c04f40018006004c003865b00020054097400784920022001c0130006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33438 : (runProg 6 (evenMask 217) (s33438,get4 s33438 0) p33438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6669 := (m.poolC false [51, 60] [15] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h52 h57 h69 h74 h85 h89 h117 h118 h119 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s33438 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3449,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z883,Z4867,Z883,Z883⟩,⟨(R u32 Z1642 32),(R Z5964 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2431 112),Z7067,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z263,Z3654,Z263,Z263⟩,⟨(R u85 Z1070 85),Z5067,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1847,(R Z6182 u74 74),Z1847,Z1847⟩,⟨Z2674,(R Z7202 u74 74),Z2674,Z2674⟩⟩,⟨⟨Z405,Z3868,Z405,Z405⟩,⟨(R u96 Z1244 96),Z5203,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6442,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3009,Z7380,Z3009,Z3009⟩⟩,⟨⟨(R Z640 u9 9),Z4629,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1476,Z5583,Z1476,Z1476⟩,⟨(R u48 Z2260 48),Z6855,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3235 u55 55),(R Z7555 u52 52),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3500,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z933 u81 81),Z4927,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1658 96),Z6020,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2472 112),Z7093,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3699,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1127 85),Z5105,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1885 37),Z6238,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z7250 u74 74),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z519,Z3902,Z519,Z519⟩,⟨Z1327,Z5252,Z1327,Z1327⟩,⟨Z2154,Z6592,Z2154,Z2154⟩,⟨(R Z3048 u121 121),Z7416,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z671,Z4740,Z671,Z671⟩,⟨(R u32 Z1520 32),Z5671,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u37 Z2313 37),(R Z6926 u52 52),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7615,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3540,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R Z986 u81 81),Z4988,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1759,Z6074,Z1759,Z1759⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z7142,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨(R Z326 u3 3),Z3765,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R (R Z1174 u21 21) u55 55),Z5140,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨Z1977,Z6293,Z1977,Z1977⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z7291 u74 74),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z560,Z4148,Z560,Z560⟩,⟨(R u89 Z1388 89),Z5297,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2189,(R Z6742 u52 52),Z2189,Z2189⟩,⟨Z3104,(R Z7468 u52 52),Z3104,Z3104⟩⟩,⟨⟨(R Z723 u74 74),Z4767,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1558 96),Z5745,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2352 48),Z6964,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3339,(R Z7756 u52 52),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z187,Z3619,Z187,Z187⟩,⟨Z1022,Z5029,Z1022,Z1022⟩,⟨Z1809,Z6119,Z1809,Z1809⟩,⟨(R u113 Z2603 113),(R Z7178 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z354,Z3847,Z354,Z354⟩,⟨(R u32 Z1206 32),Z5167,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2041 48),Z6349,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7322,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4249,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1425 32),Z5363,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2230,Z6790,Z2230,Z2230⟩,⟨(R (R Z3156 u117 117) u121 121),Z7522,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z771,Z4812,Z771,Z771⟩,⟨(R u96 Z1601 96),Z5865,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),(R Z7037 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3420,(R Z7840 u52 52),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3455,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z906 u2 2) u50 50),Z4902,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1646 96),Z5974,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2435 112),Z7073,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R Z270 u2 2),Z3661,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5071,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1854,(R Z6198 u74 74),Z1854,Z1854⟩,⟨Z2678,(R (R Z7209 u52 52) u74 74),Z2678,Z2678⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3873,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u89 Z1283 89),Z5217,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2110,Z6542,Z2110,Z2110⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7387 u52 52),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z647,Z4676,Z647,Z647⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5603,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u112 Z2274 112),(R Z6873 u52 52),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u119 Z3252 119),Z7566,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3506,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z958 u51 51),Z4932,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1712,Z6030,Z1712,Z1712⟩,⟨(R u112 Z2476 112),Z7100,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z299,Z3706,Z299,Z299⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5120,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u37 (R Z1893 u33 33) 37),Z6254,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z7256 u74 74),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3977,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1335 89),Z5260,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2162,(R Z6632 u52 52),Z2162,Z2162⟩,⟨(R Z3073 u52 52),Z7422,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z679,Z4745,Z679,Z679⟩,⟨(R u32 Z1530 32),Z5704,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2328,Z6937,Z2328,Z2328⟩,⟨Z3320,(R Z7622 u52 52),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z173,Z3574,Z173,Z173⟩,⟨Z995,Z5002,Z995,Z995⟩,⟨Z1763,Z6090,Z1763,Z1763⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),Z7155,(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩⟩,⟨⟨Z335,Z3773,Z335,Z335⟩,⟨(R u119 Z1181 119),Z5145,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u37 Z1992 37),Z6300,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7297,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z564,Z4169,Z564,Z564⟩,⟨(R u89 Z1397 89),Z5304,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2202,(R Z6751 u74 74),Z2202,Z2202⟩,⟨Z3115,(R Z7476 u52 52),Z3115,Z3115⟩⟩,⟨⟨Z737,Z4774,Z737,Z737⟩,⟨(R u32 Z1573 32),Z5785,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2362 48),Z6992,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3372,Z7768,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z191,Z3635,Z191,Z191⟩,⟨Z1027,Z5042,Z1027,Z1027⟩,⟨Z1817,Z6142,Z1817,Z1817⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z7185 u74 74),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z365,Z3854,Z365,Z365⟩,⟨(R u32 Z1215 32),Z5178,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2048 48),Z6366,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2987,Z7330,Z2987,Z2987⟩⟩,⟨⟨(R Z617 u74 74),Z4401,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1432 32),Z5414,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2236,(R Z6800 u52 52),Z2236,Z2236⟩,⟨Z3165,Z7529,Z3165,Z3165⟩⟩,⟨⟨Z775,Z4837,Z775,Z775⟩,⟨(R u96 Z1605 96),Z5872,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2403 48),(R Z7044 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3463,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z921,Z4910,Z921,Z921⟩,⟨(R u96 Z1650 96),Z5992,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2457 48),Z7080,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z287,Z3668,Z287,Z287⟩,⟨(R (R Z1117 u21 21) u54 54),Z5078,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z1869,(R (R Z6210 u52 52) u74 74),Z1869,Z1869⟩,⟨(R u118 Z2771 118),(R Z7217 u74 74),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z472,Z3877,Z472,Z472⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5230,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R Z2133 u121 121),Z6562,(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨Z3032,Z7402,Z3032,Z3032⟩⟩,⟨⟨Z656,Z4701,Z656,Z656⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5625,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u112 Z2281 112),Z6894,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3264,Z7594,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3515,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z967,Z4942,Z967,Z967⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6040,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2480 112),Z7106,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z308,Z3756,Z308,Z308⟩,⟨(R u118 Z1139 118),Z5127,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1924,Z6268,Z1924,Z1924⟩,⟨(R u119 Z2821 119),(R Z7263 u74 74),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z544,Z4029,Z544,Z544⟩,⟨(R u89 Z1342 89),Z5265,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2176,(R Z6662 u52 52),Z2176,Z2176⟩,⟨(R Z3078 u52 52),Z7450,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z693,Z4752,Z693,Z693⟩,⟨(R u32 Z1534 32),Z5720,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2343 u101 101),Z6946,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3325,Z7734,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z179,Z3589,Z179,Z179⟩,⟨(R Z1011 u52 52),Z5014,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6102 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2552 113),(R Z7161 u52 52),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z345,Z3827,Z345,Z345⟩,⟨(R u85 Z1188 85),Z5150,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u119 Z2020 119),Z6322,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 (R u118 Z2870 118) 119),Z7305,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z573,Z4205,Z573,Z573⟩,⟨Z1403,Z5311,Z1403,Z1403⟩,⟨Z2207,Z6765,Z2207,Z2207⟩,⟨(R Z3126 u57 57),Z7488,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z741,Z4783,Z741,Z741⟩,⟨(R u32 Z1577 32),Z5834,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2376 112),Z7000,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3392,(R Z7784 u52 52),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3642,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1031,Z5058,Z1031,Z1031⟩,⟨Z1822,Z6160,Z1822,Z1822⟩,⟨(R u113 Z2617 113),(R Z7189 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z377,Z3858,Z377,Z377⟩,⟨(R u32 Z1221 32),Z5186,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),Z6392,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2993 u121 121),(R Z7356 u52 52),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z622,Z4509,Z622,Z622⟩,⟨(R u96 Z1446 96),Z5464,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2240,Z6816,Z2240,Z2240⟩,⟨Z3181,Z7536,Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4854,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1627 32),(R Z5930 u52 52),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2407 48),(R Z7051 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3493,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z927,Z4916,Z927,Z927⟩,⟨(R u96 Z1654 96),Z6004,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2465 48),Z7086,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z291,Z3677,Z291,Z291⟩,⟨(R u85 Z1122 85),Z5095,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1875 37),(R Z6226 u74 74),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u118 Z2776 118),(R Z7224 u74 74),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3881,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1307,Z5240,Z1307,Z1307⟩,⟨Z2144,(R Z6577 u52 52),Z2144,Z2144⟩,⟨Z3044,Z7409,Z3044,Z3044⟩⟩,⟨⟨(R Z666 u69 69),Z4732,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5638,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨Z2305,(R Z6910 u74 74),Z2305,Z2305⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7602,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z159,Z3534,Z159,Z159⟩,⟨Z980,Z4969,Z980,Z980⟩,⟨Z1753,Z6050,Z1753,Z1753⟩,⟨(R u112 Z2484 112),Z7134,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z315,Z3761,Z315,Z315⟩,⟨Z1165,Z5133,Z1165,Z1165⟩,⟨(R Z1950 u54 54),Z6284,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u119 Z2831 119),(R (R Z7280 u52 52) u74 74),(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z551,Z4097,Z551,Z551⟩,⟨Z1377,Z5272,Z1377,Z1377⟩,⟨(R Z2185 u74 74),(R Z6672 u52 52),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3092,(R Z7455 u52 52),Z3092,Z3092⟩⟩,⟨⟨Z706,Z4758,Z706,Z706⟩,⟨(R u96 Z1548 96),Z5741,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2347 u101 101),Z6957,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3331,Z7740,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z183,Z3615,Z183,Z183⟩,⟨Z1016,Z5019,Z1016,Z1016⟩,⟨Z1797,Z6110,Z1797,Z1797⟩,⟨(R u113 Z2556 113),Z7172,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z349 u69 69),Z3831,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u119 Z1193 119),Z5158,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2032 48),Z6338,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2959,(R Z7314 u52 52),Z2959,Z2959⟩⟩,⟨⟨Z588,Z4229,Z588,Z588⟩,⟨(R u32 Z1418 32),Z5345,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2223,Z6779,Z2223,Z2223⟩,⟨Z3147,(R Z7495 u52 52),Z3147,Z3147⟩⟩,⟨⟨Z747,Z4794,Z747,Z747⟩,⟨(R u32 Z1581 32),Z5855,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2386 112),(R Z7016 u52 52),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3397,(R Z7820 u52 52),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3649,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1038,Z5063,Z1038,Z1038⟩,⟨(R Z1843 u52 52),(R Z6172 u74 74),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2670,(R (R Z7196 u52 52) u74 74),Z2670,Z2670⟩⟩,⟨⟨Z400,Z3862,Z400,Z400⟩,⟨(R u96 Z1236 96),Z5196,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),Z6416,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2997 u121 121),(R Z7364 u52 52),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z633,Z4569,Z633,Z633⟩,⟨(R u96 Z1456 96),Z5520,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2253 48),Z6849,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u118 Z3201 118),Z7549,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4862,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1633 32),Z5956,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2411 48),Z7059,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3451,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z894,Z4876,Z894,Z894⟩,⟨(R u96 Z1643 96),Z5966,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2432 112),Z7068,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z267,Z3656,Z267,Z267⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5068,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1848,(R Z6184 u74 74),Z1848,Z1848⟩,⟨Z2675,(R Z7205 u74 74),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z443 65),Z3869,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1245 96),Z5207,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6446,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3018,Z7382,Z3018,Z3018⟩⟩,⟨⟨(R Z643 u9 9),Z4649,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1482,Z5585,Z1482,Z1482⟩,⟨(R u48 Z2261 48),(R Z6863 u52 52),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3236 u55 55),(R Z7556 u52 52),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3501,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z934 u81 81),Z4929,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6022,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2473 112),Z7094,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3701,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5110,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u37 Z1886 37),Z6240,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R (R Z7251 u52 52) u74 74),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z522,Z3906,Z522,Z522⟩,⟨(R Z1328 u25 25),Z5253,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2155,Z6594,Z2155,Z2155⟩,⟨(R Z3049 u121 121),(R Z7417 u52 52),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z676,Z4741,Z676,Z676⟩,⟨(R u32 Z1521 32),Z5692,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2314,Z6932,Z2314,Z2314⟩,⟨Z3317,Z7617,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3542,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z988 u81 81),Z4989,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1760,Z6076,Z1760,Z1760⟩,⟨(R u113 Z2506 113),Z7143,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z332,Z3767,Z332,Z332⟩,⟨(R u85 Z1175 85),Z5141,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1984,Z6294,Z1984,Z1984⟩,⟨(R u119 (R Z2836 u117 117) 119),(R Z7292 u74 74),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z561,Z4149,Z561,Z561⟩,⟨(R u89 Z1389 89),Z5298,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2193,Z6747,Z2193,Z2193⟩,⟨Z3105,Z7471,Z3105,Z3105⟩⟩,⟨⟨Z724,Z4768,Z724,Z724⟩,⟨(R u96 Z1559 96),Z5746,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2359 48),(R Z6965 u52 52),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3341,(R Z7757 u52 52),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z188,Z3620,Z188,Z188⟩,⟨Z1023,Z5037,Z1023,Z1023⟩,⟨Z1812,Z6130,Z1812,Z1812⟩,⟨(R u113 Z2604 113),(R Z7179 u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z356,Z3848,Z356,Z356⟩,⟨(R u32 Z1209 32),Z5173,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2044 48),Z6350,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7323,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z613 u74 74),Z4293,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1426 32),Z5368,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2231,Z6792,Z2231,Z2231⟩,⟨(R (R Z3157 u117 117) u121 121),Z7524,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z772,Z4816,Z772,Z772⟩,⟨(R u96 Z1602 96),Z5868,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2399,(R Z7039 u74 74),Z2399,Z2399⟩,⟨Z3424,(R Z7842 u52 52),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z907 u2 2) u50 50),Z4903,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1647 96),Z5978,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2436 112),Z7075,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R Z272 u2 2),Z3663,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5072,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1860,(R Z6200 u74 74),Z1860,Z1860⟩,⟨Z2679,(R Z7212 u74 74),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z450 65),Z3874,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u89 Z1286 89),Z5221,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2113,(R Z6546 u52 52),Z2113,Z2113⟩,⟨(R (R Z3025 u51 51) u57 57),Z7397,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z648,Z4692,Z648,Z648⟩,⟨(R u89 Z1499 89),Z5610,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2275 112),Z6886,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u119 Z3254 119),Z7588,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3508,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z959 u3 3) u51 51),Z4939,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1723,(R Z6034 u74 74),Z1723,Z1723⟩,⟨(R u112 Z2477 112),(R Z7101 u52 52),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z300,Z3708,Z300,Z300⟩,⟨Z1133,Z5122,Z1133,Z1133⟩,⟨(R u37 (R Z1894 u33 33) 37),Z6258,(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨(R u119 Z2818 119),(R Z7258 u74 74),(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3981,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1337 89),Z5261,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2164,Z6646,Z2164,Z2164⟩,⟨(R Z3074 u52 52),Z7444,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z680,Z4746,Z680,Z680⟩,⟨(R u32 Z1531 32),Z5706,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2337,Z6939,Z2337,Z2337⟩,⟨Z3321,Z7630,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z174,Z3575,Z174,Z174⟩,⟨Z997,Z5007,Z997,Z997⟩,⟨Z1765,Z6094,Z1765,Z1765⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7156,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z336,Z3774,Z336,Z336⟩,⟨(R u85 Z1185 85),Z5146,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1995,Z6310,Z1995,Z1995⟩,⟨(R (R Z2866 u52 52) u54 54),Z7300,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z565,Z4172,Z565,Z565⟩,⟨(R u89 Z1400 89),Z5305,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2203,(R Z6755 u74 74),Z2203,Z2203⟩,⟨Z3119,(R Z7477 u52 52),Z3119,Z3119⟩⟩,⟨⟨Z738,Z4775,Z738,Z738⟩,⟨(R u32 Z1574 32),Z5788,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2363 48),Z6994,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3375,(R Z7776 u52 52),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z192,Z3637,Z192,Z192⟩,⟨Z1028,Z5053,Z1028,Z1028⟩,⟨Z1818,(R Z6146 u52 52),Z1818,Z1818⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z7186 u74 74),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z366,Z3855,Z366,Z366⟩,⟨(R u32 Z1216 32),Z5183,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2050 48),Z6374,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2988,Z7331,Z2988,Z2988⟩⟩,⟨⟨Z618,Z4449,Z618,Z618⟩,⟨(R u96 Z1440 96),Z5417,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2237,Z6803,Z2237,Z2237⟩,⟨Z3177,Z7530,Z3177,Z3177⟩⟩,⟨⟨Z777,Z4839,Z777,Z777⟩,⟨(R u96 Z1606 96),Z5875,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2404 48),(R Z7046 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3465,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z922,Z4911,Z922,Z922⟩,⟨(R u96 Z1651 96),Z5994,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2458 48),Z7081,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z288,Z3670,Z288,Z288⟩,⟨(R (R Z1119 u21 21) u54 54),Z5083,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1870,(R (R Z6212 u52 52) u74 74),Z1870,Z1870⟩,⟨(R u118 Z2773 118),(R Z7218 u74 74),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z475,Z3878,Z475,Z475⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),Z5234,(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,⟨(R Z2134 u121 121),Z6566,(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨Z3033,Z7404,Z3033,Z3033⟩⟩,⟨⟨Z660,Z4705,Z660,Z660⟩,⟨(R u89 Z1505 89),Z5635,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2286 112),(R Z6895 u52 52),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7596,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3528,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z968,Z4946,Z968,Z968⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6042,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2481 112),Z7128,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z309,Z3758,Z309,Z309⟩,⟨(R u118 Z1140 118),Z5128,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u37 Z1925 37),(R Z6270 u52 52),(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨(R u119 Z2822 119),(R Z7264 u74 74),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z545,Z4049,Z545,Z545⟩,⟨Z1348,Z5266,Z1348,Z1348⟩,⟨Z2179,(R Z6664 u52 52),Z2179,Z2179⟩,⟨Z3080,Z7451,Z3080,Z3080⟩⟩,⟨⟨Z694,Z4754,Z694,Z694⟩,⟨(R u32 Z1535 32),Z5727,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2344,Z6950,Z2344,Z2344⟩,⟨Z3326,(R Z7735 u52 52),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z180,Z3591,Z180,Z180⟩,⟨(R Z1012 u52 52),Z5015,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6104 u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7162 u52 52),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z346,Z3828,Z346,Z346⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5151,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u119 Z2022 119),Z6324,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2873 119),Z7307,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z579,Z4212,Z579,Z579⟩,⟨Z1411,Z5312,Z1411,Z1411⟩,⟨Z2208,Z6772,Z2208,Z2208⟩,⟨(R Z3130 u57 57),Z7491,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z742,Z4788,Z742,Z742⟩,⟨(R u32 Z1578 32),Z5837,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2377 112),Z7002,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3393,(R Z7786 u52 52),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3644,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1035,Z5059,Z1035,Z1035⟩,⟨Z1825,Z6162,Z1825,Z1825⟩,⟨Z2664,(R Z7192 u74 74),Z2664,Z2664⟩⟩,⟨⟨Z378,Z3859,Z378,Z378⟩,⟨(R u96 Z1229 96),Z5189,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),Z6394,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2994 u121 121),Z7359,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z627,Z4512,Z627,Z627⟩,⟨(R u96 Z1450 96),Z5505,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2241,Z6817,Z2241,Z2241⟩,⟨(R Z3182 u54 54),Z7537,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4859,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1628 32),Z5943,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2408 48),(R Z7052 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3495,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z930 u81 81),Z4921,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1655 96),(R Z6006 u52 52),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2466 48),Z7088,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z292,Z3680,Z292,Z292⟩,⟨(R u85 Z1124 85),Z5097,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1879 37),(R Z6230 u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u118 Z2777 118),(R Z7225 u74 74),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3884,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1323,Z5242,Z1323,Z1323⟩,⟨Z2145,(R Z6578 u52 52),Z2145,Z2145⟩,⟨Z3045,Z7410,Z3045,Z3045⟩⟩,⟨⟨(R Z668 u69 69),Z4733,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5649,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u37 Z2306 37),(R (R Z6911 u52 52) u74 74),(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7603,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z160,Z3536,Z160,Z160⟩,⟨(R Z983 u81 81),Z4971,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1755,Z6062,Z1755,Z1755⟩,⟨(R u112 Z2485 112),Z7136,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z316,Z3762,Z316,Z316⟩,⟨(R Z1169 u21 21),Z5137,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u118 Z1962 118),Z6286,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u119 Z2832 119),(R (R Z7281 u52 52) u74 74),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z557,Z4101,Z557,Z557⟩,⟨Z1380,Z5280,Z1380,Z1380⟩,⟨(R Z2186 u74 74),Z6712,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3093,Z7458,Z3093,Z3093⟩⟩,⟨⟨(R Z718 u74 74),Z4760,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1549 96),Z5742,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2349 48),Z6958,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3333,(R Z7748 u52 52),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z184,Z3616,Z184,Z184⟩,⟨Z1017,Z5020,Z1017,Z1017⟩,⟨Z1798,Z6114,Z1798,Z1798⟩,⟨(R u113 Z2557 113),(R Z7173 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z350 u69 69),Z3832,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u119 Z1194 119),Z5159,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2035 48),Z6342,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2962,Z7317,Z2962,Z2962⟩⟩,⟨⟨Z590,Z4233,Z590,Z590⟩,⟨(R u32 Z1419 32),Z5353,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2226,Z6783,Z2226,Z2226⟩,⟨(R (R Z3152 u117 117) u121 121),Z7498,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z748,Z4798,Z748,Z748⟩,⟨(R u32 Z1582 32),Z5856,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2387 112),Z7021,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3399,(R Z7822 u52 52),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z247,Z3651,Z247,Z247⟩,⟨Z1039,Z5064,Z1039,Z1039⟩,⟨(R Z1844 u52 52),(R Z6174 u74 74),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2671,(R Z7199 u74 74),Z2671,Z2671⟩⟩,⟨⟨Z401,Z3863,Z401,Z401⟩,⟨(R u96 Z1238 96),Z5197,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),Z6422,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2999,Z7368,Z2999,Z2999⟩⟩,⟨⟨Z634,Z4596,Z634,Z634⟩,⟨(R u96 Z1457 96),Z5537,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2254 48),(R Z6850 u52 52),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3207,Z7550,Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4863,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1636 32),Z5958,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2428 112),(R Z7062 u52 52),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z904 u2 2),Z4889,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u96 Z1644 96),Z5968,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2433 112),Z7069,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R Z268 u2 2),Z3658,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5069,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1850,(R Z6194 u74 74),Z1850,Z1850⟩,⟨Z2676,(R Z7206 u74 74),Z2676,Z2676⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3870,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u96 Z1247 96),Z5211,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6448,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7385 u52 52),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z644 u9 9),Z4653,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R Z1487 u21 21) u25 25),Z5586,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u112 Z2269 112),Z6868,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u119 Z3248 119),Z7564,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3503,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z936,Z4930,Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6024,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2474 112),Z7097,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3703,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1129 85),Z5116,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1887 37),Z6242,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R Z7254 u74 74),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z531,Z3954,Z531,Z531⟩,⟨(R Z1329 u25 25),Z5258,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2156,Z6598,Z2156,Z2156⟩,⟨(R Z3051 u121 121),Z7420,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z677,Z4743,Z677,Z677⟩,⟨(R u32 Z1522 32),Z5693,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u37 Z2315 37),Z6933,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3318,(R Z7620 u52 52),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3564,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z989,Z4992,Z989,Z989⟩,⟨Z1761,(R Z6078 u52 52),Z1761,Z1761⟩,⟨(R u113 Z2509 113),Z7144,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z333,Z3769,Z333,Z333⟩,⟨(R u85 Z1177 85),Z5143,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1988 37),Z6295,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7293,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z562,Z4156,Z562,Z562⟩,⟨(R u89 Z1390 89),Z5302,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2198,(R Z6749 u74 74),Z2198,Z2198⟩,⟨Z3108,Z7472,Z3108,Z3108⟩⟩,⟨⟨Z735,Z4769,Z735,Z735⟩,⟨(R u96 Z1560 96),Z5749,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2360 48),Z6969,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3351,(R Z7758 u52 52),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z189,Z3632,Z189,Z189⟩,⟨Z1024,Z5039,Z1024,Z1024⟩,⟨Z1814,Z6132,Z1814,Z1814⟩,⟨(R u113 Z2605 113),(R Z7181 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z357,Z3849,Z357,Z357⟩,⟨(R u32 Z1210 32),Z5175,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2045 48),Z6351,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2984,(R Z7326 u52 52),Z2984,Z2984⟩⟩,⟨⟨(R Z614 u74 74),Z4349,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1430 32),Z5374,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2233,Z6797,Z2233,Z2233⟩,⟨Z3158,(R Z7525 u52 52),Z3158,Z3158⟩⟩,⟨⟨Z773,Z4828,Z773,Z773⟩,⟨(R u96 Z1603 96),Z5870,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2401,(R Z7040 u74 74),Z2401,Z2401⟩,⟨Z3427,Z7852,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z908 u2 2) u50 50),Z4904,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1648 96),Z5980,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2437 112),(R Z7076 u52 52),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z284,Z3665,Z284,Z284⟩,⟨Z1095,Z5075,Z1095,Z1095⟩,⟨Z1865,(R Z6206 u74 74),Z1865,Z1865⟩,⟨Z2680,(R Z7213 u74 74),Z2680,Z2680⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3875,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 Z1292 89),Z5224,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2116,(R Z6548 u52 52),Z2116,Z2116⟩,⟨Z3030,Z7398,Z3030,Z3030⟩⟩,⟨⟨Z650,Z4693,Z650,Z650⟩,⟨(R u85 Z1500 85),Z5618,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2279 112),Z6887,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u119 Z3255 119),Z7590,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3510,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z960 u3 3) u51 51),Z4940,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6036 u74 74),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2478 112),Z7104,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z302,Z3710,Z302,Z302⟩,⟨(R u118 Z1134 118),Z5124,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u37 (R Z1896 u33 33) 37),Z6260,(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨(R u119 Z2819 119),(R (R Z7259 u52 52) u74 74),(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z539,Z3993,Z539,Z539⟩,⟨(R u89 Z1338 89),Z5263,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2167,Z6650,Z2167,Z2167⟩,⟨Z3075,Z7446,Z3075,Z3075⟩⟩,⟨⟨Z689,Z4750,Z689,Z689⟩,⟨(R u32 Z1532 32),Z5707,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2340,(R Z6940 u52 52),Z2340,Z2340⟩,⟨Z3322,Z7631,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z175,Z3577,Z175,Z175⟩,⟨Z1001,Z5012,Z1001,Z1001⟩,⟨Z1770,Z6098,Z1770,Z1770⟩,⟨(R u113 Z2550 113),Z7157,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z343,Z3823,Z343,Z343⟩,⟨(R u85 Z1186 85),Z5147,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2002 u55 55),Z6314,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 (R u118 Z2867 118) 119),(R Z7301 u52 52),(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩⟩,⟨⟨Z567,Z4177,Z567,Z567⟩,⟨(R u89 Z1401 89),Z5306,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2204,(R Z6763 u74 74),Z2204,Z2204⟩,⟨Z3120,(R Z7478 u52 52),Z3120,Z3120⟩⟩,⟨⟨Z739,Z4778,Z739,Z739⟩,⟨(R u32 Z1575 32),Z5815,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),(R Z6995 u52 52),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3384,Z7779,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z193,Z3639,Z193,Z193⟩,⟨Z1029,Z5056,Z1029,Z1029⟩,⟨Z1819,(R Z6148 u52 52),Z1819,Z1819⟩,⟨(R u113 Z2615 113),(R Z7187 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z372,Z3856,Z372,Z372⟩,⟨(R u32 Z1218 32),Z5184,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2058 112),(R Z6378 u52 52),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2991,Z7353,Z2991,Z2991⟩⟩,⟨⟨Z620,Z4489,Z620,Z620⟩,⟨(R u96 Z1444 96),Z5430,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2238,Z6805,Z2238,Z2238⟩,⟨(R Z3179 u54 54),Z7532,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4848,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1607 96),Z5879,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2405 48),(R (R Z7047 u52 52) u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3488,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z923,Z4912,Z923,Z923⟩,⟨(R u96 Z1652 96),Z5996,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2461 48),Z7082,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z289,Z3672,Z289,Z289⟩,⟨(R (R Z1120 u21 21) u54 54),Z5091,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨(R u37 Z1873 37),(R Z6222 u74 74),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u118 Z2774 118),(R Z7220 u74 74),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z478,Z3879,Z478,Z478⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),Z5236,(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,⟨(R Z2135 u121 121),Z6574,(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨Z3034,(R Z7405 u52 52),Z3034,Z3034⟩⟩,⟨⟨Z663,Z4720,Z663,Z663⟩,⟨(R u85 Z1506 85),Z5636,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2287 112),(R Z6902 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7598,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z141,Z3531,Z141,Z141⟩,⟨Z971,Z4947,Z971,Z971⟩,⟨Z1749,Z6046,Z1749,Z1749⟩,⟨(R u112 Z2482 112),Z7130,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z310,Z3759,Z310,Z310⟩,⟨Z1148,Z5129,Z1148,Z1148⟩,⟨(R u37 Z1929 37),(R Z6272 u52 52),(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨(R u119 Z2823 119),(R (R Z7272 u52 52) u74 74),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z547,Z4053,Z547,Z547⟩,⟨(R Z1359 u74 74),Z5267,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2183,(R Z6668 u52 52),Z2183,Z2183⟩,⟨Z3086,Z7452,Z3086,Z3086⟩⟩,⟨⟨Z695,Z4755,Z695,Z695⟩,⟨(R u96 Z1546 96),Z5733,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2345 u101 101),Z6952,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3327,Z7738,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z181,Z3613,Z181,Z181⟩,⟨(R Z1014 u52 52),Z5016,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6106,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7170,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R Z347 u69 69),Z3829,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5152,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R Z2025 u101 101),(R Z6326 u52 52),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2946,Z7311,Z2946,Z2946⟩⟩,⟨⟨Z580,Z4221,Z580,Z580⟩,⟨Z1413,Z5339,Z1413,Z1413⟩,⟨Z2209,(R Z6773 u52 52),Z2209,Z2209⟩,⟨(R Z3131 u57 57),Z7492,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z745,Z4789,Z745,Z745⟩,⟨(R u32 Z1579 32),Z5849,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2378 112),(R Z7003 u52 52),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3394,Z7794,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3645,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1036,Z5060,Z1036,Z1036⟩,⟨Z1827,Z6166,Z1827,Z1827⟩,⟨Z2666,(R Z7193 u74 74),Z2666,Z2666⟩⟩,⟨⟨Z379,Z3860,Z379,Z379⟩,⟨(R u96 Z1232 96),Z5190,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),Z6410,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2995 u121 121),Z7361,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z628,Z4533,Z628,Z628⟩,⟨(R u96 Z1451 96),Z5508,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),Z6845,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3184 u54 54),Z7538,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4860,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1629 32),Z5951,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2409 48),Z7054,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3496,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z931 u81 81),Z4923,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1656 96),(R Z6008 u52 52),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2468 48),(R Z7089 u52 52),(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z293,Z3686,Z293,Z293⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5100,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u37 Z1880 37),Z6234,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u118 Z2778 118),(R Z7226 u74 74),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z512,Z3885,Z512,Z512⟩,⟨Z1324,Z5246,Z1324,Z1324⟩,⟨Z2146,(R Z6579 u52 52),Z2146,Z2146⟩,⟨(R Z3046 u121 121),Z7413,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4734,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u89 Z1511 89),Z5652,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u37 Z2310 37),(R Z6914 u74 74),(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7604,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z161,Z3538,Z161,Z161⟩,⟨(R Z984 u81 81),Z4981,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1756,Z6064,Z1756,Z1756⟩,⟨(R u112 Z2487 112),Z7138,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z320,Z3763,Z320,Z320⟩,⟨(R (R Z1170 u21 21) u55 55),Z5138,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u118 Z1969 118),Z6288,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u119 Z2833 119),(R (R Z7282 u52 52) u74 74),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z558,Z4121,Z558,Z558⟩,⟨(R Z1381 u25 25),Z5287,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R Z2187 u74 74),Z6730,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3101,Z7459,Z3101,Z3101⟩⟩,⟨⟨(R Z720 u74 74),Z4761,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1556 96),Z5743,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2350 48),Z6961,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3335,Z7752,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z185,Z3617,Z185,Z185⟩,⟨Z1018,Z5022,Z1018,Z1018⟩,⟨Z1800,Z6116,Z1800,Z1800⟩,⟨(R u113 Z2558 113),(R Z7174 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z352 u69 69),Z3842,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1201,Z5160,Z1201,Z1201⟩,⟨(R u48 Z2038 48),Z6346,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2965,Z7318,Z2965,Z2965⟩⟩,⟨⟨Z591,Z4236,Z591,Z591⟩,⟨(R u32 Z1420 32),Z5357,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2228,Z6786,Z2228,Z2228⟩,⟨(R (R Z3153 u117 117) u121 121),Z7499,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z749,Z4803,Z749,Z749⟩,⟨(R u96 Z1599 96),Z5859,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),(R Z7024 u52 52),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3412,Z7831,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z261,Z3652,Z261,Z261⟩,⟨Z1040,Z5065,Z1040,Z1040⟩,⟨Z1845,(R Z6178 u74 74),Z1845,Z1845⟩,⟨Z2672,(R Z7200 u74 74),Z2672,Z2672⟩⟩,⟨⟨Z403,Z3864,Z403,Z403⟩,⟨(R u96 Z1241 96),Z5198,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2083,(R Z6426 u52 52),Z2083,Z2083⟩,⟨Z3005,Z7369,Z3005,Z3005⟩⟩,⟨⟨Z638,Z4601,Z638,Z638⟩,⟨(R u96 Z1458 96),Z5543,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2255 48),Z6853,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3211,Z7551,Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4865,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1638 32),Z5960,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2429 112),Z7065,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3454,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z905 u50 50),Z4900,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1645 96),Z5970,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2434 112),Z7072,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R Z269 u2 2),Z3660,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5070,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1852,(R Z6196 u74 74),Z1852,Z1852⟩,⟨Z2677,(R Z7208 u74 74),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z447 65),Z3871,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u89 Z1281 89),Z5213,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6534,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7386 u52 52),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z645,Z4673,Z645,Z645⟩,⟨(R Z1489 u25 25),Z5597,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2273 112),(R Z6871 u52 52),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u119 Z3251 119),Z7565,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z941,Z4931,Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6026,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2475 112),Z7098,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3704,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5117,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u37 Z1891 37),Z6244,(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7255 u74 74),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3973,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1333,Z5259,Z1333,Z1333⟩,⟨Z2159,Z6600,Z2159,Z2159⟩,⟨Z3052,Z7421,Z3052,Z3052⟩⟩,⟨⟨Z678,Z4744,Z678,Z678⟩,⟨(R u32 Z1523 32),Z5697,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2318,Z6936,Z2318,Z2318⟩,⟨Z3319,(R Z7621 u52 52),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z172,Z3572,Z172,Z172⟩,⟨Z992,Z5001,Z992,Z992⟩,⟨Z1762,(R Z6080 u52 52),Z1762,Z1762⟩,⟨(R u113 Z2513 113),(R Z7152 u52 52),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z334,Z3771,Z334,Z334⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5144,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u37 Z1990 37),Z6298,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7294,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z563,Z4165,Z563,Z563⟩,⟨Z1394,Z5303,Z1394,Z1394⟩,⟨Z2201,(R Z6750 u74 74),Z2201,Z2201⟩,⟨Z3109,Z7473,Z3109,Z3109⟩⟩,⟨⟨Z736,Z4773,Z736,Z736⟩,⟨(R u96 Z1561 96),Z5752,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2361 48),Z6970,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3352,Z7767,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z190,Z3633,Z190,Z190⟩,⟨Z1025,Z5040,Z1025,Z1025⟩,⟨Z1815,Z6134,Z1815,Z1815⟩,⟨(R u119 (R u113 Z2612 113) 119),(R (R Z7182 u52 52) u74 74),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z359,Z3852,Z359,Z359⟩,⟨(R u32 Z1212 32),Z5176,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2047 48),Z6362,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2985,Z7329,Z2985,Z2985⟩⟩,⟨⟨Z616,Z4389,Z616,Z616⟩,⟨(R u32 Z1431 32),Z5375,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2235,Z6799,Z2235,Z2235⟩,⟨Z3164,Z7528,Z3164,Z3164⟩⟩,⟨⟨Z774,Z4831,Z774,Z774⟩,⟨(R u96 Z1604 96),Z5871,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2402 48),(R Z7043 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3462,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z920,Z4905,Z920,Z920⟩,⟨(R u96 Z1649 96),Z5990,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2456 48),Z7079,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z285,Z3666,Z285,Z285⟩,⟨(R Z1116 u21 21),Z5077,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1866,(R Z6208 u74 74),Z1866,Z1866⟩,⟨(R u49 (R u37 Z2698 37) 49),(R Z7214 u74 74),(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩⟩,⟨⟨Z471,Z3876,Z471,Z471⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5225,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R Z2130 u121 121),Z6560,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3031,Z7401,Z3031,Z3031⟩⟩,⟨⟨Z651,Z4697,Z651,Z651⟩,⟨(R u85 Z1501 85),Z5624,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2280 112),Z6891,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3260,(R Z7591 u52 52),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3514,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z962 u3 3) u51 51),Z4941,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6038,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2479 112),Z7105,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z303,Z3733,Z303,Z303⟩,⟨Z1138,Z5125,Z1138,Z1138⟩,⟨(R u37 (R Z1897 u33 33) 37),Z6266,(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨(R u119 Z2820 119),(R Z7262 u74 74),(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z542,Z4017,Z542,Z542⟩,⟨(R u89 Z1340 89),Z5264,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2170,Z6652,Z2170,Z2170⟩,⟨(R Z3077 u52 52),(R Z7447 u52 52),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z692,Z4751,Z692,Z692⟩,⟨(R u32 Z1533 32),Z5712,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2342 u101 101),Z6943,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3323,Z7632,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z177,Z3579,Z177,Z177⟩,⟨Z1010,Z5013,Z1010,Z1010⟩,⟨(R (R Z1786 u33 33) u51 51),Z6100,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2551 113),(R Z7160 u52 52),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z344,Z3826,Z344,Z344⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5148,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u119 Z2009 119),Z6316,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 (R u118 Z2869 118) 119),Z7304,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z569,Z4197,Z569,Z569⟩,⟨(R u89 Z1402 89),Z5309,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2205,Z6764,Z2205,Z2205⟩,⟨Z3121,Z7487,Z3121,Z3121⟩⟩,⟨⟨Z740,Z4779,Z740,Z740⟩,⟨(R u32 Z1576 32),Z5816,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2375 112),Z6998,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3385,Z7781,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3641,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1030,Z5057,Z1030,Z1030⟩,⟨Z1820,Z6158,Z1820,Z1820⟩,⟨(R u113 Z2616 113),(R Z7188 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z374,Z3857,Z374,Z374⟩,⟨(R u32 Z1219 32),Z5185,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2061 112),(R Z6380 u52 52),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2992,Z7355,Z2992,Z2992⟩⟩,⟨⟨Z621,Z4493,Z621,Z621⟩,⟨(R u96 Z1445 96),Z5459,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2239,Z6811,Z2239,Z2239⟩,⟨(R Z3180 u54 54),(R Z7533 u52 52),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4849,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1608 96),(R Z5887 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2406 48),(R Z7050 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3489,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,Z4915,Z926,Z926⟩,⟨(R u96 Z1653 96),Z6002,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2462 48),Z7085,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z290,Z3675,Z290,Z290⟩,⟨(R Z1121 u54 54),Z5092,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u37 Z1874 37),(R Z6224 u74 74),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u118 Z2775 118),(R (R Z7221 u52 52) u74 74),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3880,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),Z5237,(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,⟨Z2136,Z6576,Z2136,Z2136⟩,⟨Z3035,Z7408,Z3035,Z3035⟩⟩,⟨⟨(R Z665 u69 69),Z4729,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1507 85),Z5637,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2295,(R Z6904 u74 74),Z2295,Z2295⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7599 u52 52),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z158,Z3533,Z158,Z158⟩,⟨Z972,Z4956,Z972,Z972⟩,⟨Z1750,Z6048,Z1750,Z1750⟩,⟨(R u112 Z2483 112),(R Z7131 u52 52),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z314,Z3760,Z314,Z314⟩,⟨Z1154,Z5132,Z1154,Z1154⟩,⟨(R u37 Z1931 37),Z6282,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R u119 Z2830 119),(R Z7277 u74 74),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z548,Z4093,Z548,Z548⟩,⟨Z1360,Z5269,Z1360,Z1360⟩,⟨(R Z2184 u74 74),(R Z6669 u52 52),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3087,Z7454,Z3087,Z3087⟩⟩,⟨⟨Z697,Z4757,Z697,Z697⟩,⟨(R u96 Z1547 96),Z5738,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2346 u101 101),(R Z6953 u52 52),(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3328,Z7739,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z182,Z3614,Z182,Z182⟩,⟨(R Z1015 u52 52),Z5017,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1796,Z6108,Z1796,Z1796⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7171,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R Z348 u69 69),Z3830,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u119 Z1192 119),Z5154,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2030,(R Z6328 u52 52),Z2030,Z2030⟩,⟨Z2958,Z7313,Z2958,Z2958⟩⟩,⟨⟨Z586,Z4225,Z586,Z586⟩,⟨(R u32 Z1414 32),Z5342,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2217,Z6776,Z2217,Z2217⟩,⟨Z3141,Z7494,Z3141,Z3141⟩⟩,⟨⟨Z746,Z4792,Z746,Z746⟩,⟨(R u32 Z1580 32),Z5852,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2385 112),Z7006,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3395,Z7796,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3647,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1037,Z5062,Z1037,Z1037⟩,⟨(R Z1839 u52 52),(R Z6170 u74 74),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2669,(R Z7195 u74 74),Z2669,Z2669⟩⟩,⟨⟨Z380,Z3861,Z380,Z380⟩,⟨(R u96 Z1235 96),Z5192,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),Z6414,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2996 u121 121),Z7363,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z632,Z4536,Z632,Z632⟩,⟨(R u96 Z1452 96),Z5511,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),Z6847,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u118 Z3189 118),(R Z7546 u52 52),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4861,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1632 32),Z5954,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2410 48),Z7058,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3498,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z932 u81 81),Z4926,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1657 96),Z6018,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2471 48),Z7092,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z294 u69 69),Z3697,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1126 85),Z5104,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1881 37),Z6236,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u118 Z2780 118),(R Z7248 u74 74),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z518,Z3886,Z518,Z518⟩,⟨Z1326,Z5247,Z1326,Z1326⟩,⟨Z2153,(R Z6580 u52 52),Z2153,Z2153⟩,⟨(R Z3047 u121 121),Z7414,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4735,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1512 85),Z5658,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u37 Z2312 37),Z6918,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7612 u52 52),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3539,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z985 u81 81),Z4984,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1757,Z6066,Z1757,Z1757⟩,⟨(R u49 Z2501 49),(R Z7139 u52 52),(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨(R Z323 u3 3),Z3764,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R (R Z1171 u21 21) u55 55),Z5139,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨(R Z1972 u101 101),Z6290,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z7290 u74 74),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z559,Z4124,Z559,Z559⟩,⟨(R Z1382 u25 25),Z5293,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R Z2188 u74 74),Z6739,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3103,Z7460,Z3103,Z3103⟩⟩,⟨⟨Z721,Z4763,Z721,Z721⟩,⟨(R u96 Z1557 96),Z5744,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2351 48),Z6962,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3337,Z7753,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z186,Z3618,Z186,Z186⟩,⟨Z1021,Z5024,Z1021,Z1021⟩,⟨Z1808,Z6118,Z1808,Z1808⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z7175 u74 74),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z353,Z3843,Z353,Z353⟩,⟨(R u32 Z1203 32),Z5165,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2039 48),Z6348,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7319,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z599,Z4241,Z599,Z599⟩,⟨(R u32 Z1424 32),Z5362,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2229,(R Z6787 u52 52),Z2229,Z2229⟩,⟨(R Z3155 u117 117),Z7500,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z761,Z4808,Z761,Z761⟩,⟨(R u96 Z1600 96),Z5862,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),(R Z7026 u52 52),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3417,Z7832,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z262,Z3653,Z262,Z262⟩,⟨Z1041,Z5066,Z1041,Z1041⟩,⟨Z1846,(R Z6180 u74 74),Z1846,Z1846⟩,⟨Z2673,(R Z7201 u74 74),Z2673,Z2673⟩⟩,⟨⟨Z404,Z3866,Z404,Z404⟩,⟨(R u96 Z1242 96),Z5202,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2084,(R Z6428 u52 52),Z2084,Z2084⟩,⟨Z3006,(R Z7377 u52 52),Z3006,Z3006⟩⟩,⟨⟨(R Z639 u9 9),Z4617,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1466,Z5577,Z1466,Z1466⟩,⟨(R u48 Z2259 48),Z6854,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3234,(R Z7554 u52 52),Z3234,Z3234⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4866,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1640 32),(R Z5962 u74 74),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2430 112),Z7066,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3447⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33438 ok33438)
