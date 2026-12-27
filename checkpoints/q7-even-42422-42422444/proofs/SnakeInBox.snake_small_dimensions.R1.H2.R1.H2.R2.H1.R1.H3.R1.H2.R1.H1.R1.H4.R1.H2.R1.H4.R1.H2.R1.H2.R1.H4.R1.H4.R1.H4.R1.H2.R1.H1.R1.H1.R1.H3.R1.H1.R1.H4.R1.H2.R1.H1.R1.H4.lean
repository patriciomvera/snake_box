import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s30009 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 7896044219945569435678) (lf 1204363) (lf 1204363)) (node (lf 65424633258007) (lf 1157562552583929868) (lf 65424633258007) (lf 65424633258007)) (node (lf 51132995510293) (lf 7453376396575170412558) (lf 51132995510293) (lf 51132995510293)) (lf 1144050661371592886)) (node (node (lf 10035389090458612408334) (lf 9150503889449974857772) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12819292335) (lf 882796795087323174) (lf 12819292335) (lf 12819292335)) (node (lf 52232909905995) (lf 9003056024455457079316) (lf 52232909905995) (lf 52232909905995)) (lf 1056895)) (node (node (lf 85837127663781805736230924) (lf 9298122883533751631926) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 119310502125765) (lf 1157562556476244038) (lf 119310502125765) (lf 119310502125765)) (node (lf 1810641) (lf 7453367402570055188518) (lf 1810641) (lf 1810641)) (lf 3375473)) (node (node (lf 103365905588364) (lf 9298239989218691383372) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912858300559) (lf 1044912086343630860) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773255855) (lf 9002920942854914785348) (lf 140203773255855) (lf 140203773255855)) (lf 9371909838938003128336))) (node (node (node (lf 13423149200) (lf 9371765736944066543656) (lf 13423149200) (lf 13423149200)) (node (lf 8120639513) (lf 1157552657113350158) (lf 8120639513) (lf 8120639513)) (node (lf 134704470204565) (lf 9224416950041839468558) (lf 134704470204565) (lf 134704470204565)) (lf 9445854497302006923448)) (node (node (lf 99516071190675) (lf 7600869301964008489006) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548465) (lf 1157560355305472038) (lf 1548465) (lf 1548465)) (node (lf 16846119115) (lf 115454224252950) (lf 16846119115) (lf 16846119115)) (lf 3440913)) (node (node (lf 270353) (lf 8855364999165921312826) (lf 270353) (lf 270353)) (node (lf 1663051) (lf 1157555961688080488) (lf 1663051) (lf 1663051)) (node (lf 16443580645) (lf 9076707902657212792870) (lf 16443580645) (lf 16443580645)) (lf 3383707)) (node (node (lf 1071961176731410598) (lf 9372026969911710318676) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8781650092566125297806) (lf 8560199054298754662412) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153054011731804368) (lf 7748542346939895201862) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 7527046284777389129752))) (node (node (node (lf 41784394874893) (lf 8855364989270316662824) (lf 41784394874893) (lf 41784394874893)) (node (lf 11585104751533025091634) (lf 1157552657516003348) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 103367511432038939215052822) (lf 7231871355800711905300) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9372076526007534436538)) (node (node (lf 47832447049751) (lf 9298239972726016966702) (lf 47832447049751) (lf 47832447049751)) (node (lf 46184589230149) (lf 141303216980018) (lf 46184589230149) (lf 46184589230149)) (node (lf 16980353237) (lf 1044943972181000214) (lf 16980353237) (lf 16980353237)) (lf 3522857)) (node (node (lf 29689901285415) (lf 9372080998813587701818) (lf 29689901285415) (lf 29689901285415)) (node (lf 5436448843) (lf 7305550241306580729868) (lf 5436448843) (lf 5436448843)) (node (lf 136904835899593) (lf 1044942872669356082) (lf 136904835899593) (lf 136904835899593)) (lf 963882483530252364)) (node (node (lf 11879686313) (lf 9372081016405773746266) (lf 11879686313) (lf 11879686313)) (node (lf 16174948557) (lf 891790796242731022) (lf 16174948557) (lf 16174948557)) (node (lf 68177774944340) (lf 9224317903835385970762) (lf 68177774944340) (lf 68177774944340)) (lf 6715326497336932417564))) (node (node (node (lf 25840603766799) (lf 7600842279266732589100) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685058205) (lf 108862456250390) (lf 12685058205) (lf 12685058205)) (node (lf 8120901717) (lf 7305793440084505690132) (lf 8120901717) (lf 8120901717)) (lf 69827243663423)) (node (node (lf 14698373277) (lf 9298113875234985246772) (lf 14698373277) (lf 14698373277)) (node (lf 47284235075655) (lf 1098986072023400516) (lf 47284235075655) (lf 47284235075655)) (node (lf 14967038159) (lf 1071984262045827094) (lf 14967038159) (lf 14967038159)) (lf 3539273)) (node (node (lf 15637749927) (lf 9298239987019668127816) (lf 15637749927) (lf 15637749927)) (node (lf 936861435992506508) (lf 1044912086343401484) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8389238829) (lf 1044950569250865202) (lf 8389238829) (lf 8389238829)) (lf 7526983229984559317008)) (node (node (lf 11363716799950966136852) (lf 141296639590412) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 120410953375891) (lf 891790796242960398) (lf 120410953375891) (lf 120410953375891)) (lf 69827109511255) (lf 9298077833243826683932)))) (node (node (node (node (lf 188431) (lf 8855401012569777553438) (lf 188431) (lf 188431)) (node (lf 135802505322663) (lf 747686058359308302) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307530437) (lf 9076689875064563744782) (lf 119311307530437) (lf 119311307530437)) (lf 66528440295513)) (node (node (lf 14026940557) (lf 9371873825534146887724) (lf 14026940557) (lf 14026940557)) (node (lf 17114325167) (lf 891803994342080550) (lf 17114325167) (lf 17114325167)) (node (lf 12765696389844770185290) (lf 882796790993436694) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 2105599)) (node (node (lf 8117414157133615890572) (lf 9150666024534118629430) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14027399367) (lf 1157559258209747018) (lf 14027399367) (lf 14027399367)) (node (lf 2105561) (lf 9002893904764476096550) (lf 2105561) (lf 2105561)) (lf 3539313)) (node (node (lf 3154436111) (lf 9372081008709192351820) (lf 3154436111) (lf 3154436111)) (node (lf 131405532717255) (lf 7748515293456293724172) (lf 131405532717255) (lf 131405532717255)) (node (lf 1144046262788145326) (lf 8781596042767016542276) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 9298275985030361579536))) (node (node (node (lf 1155211) (lf 7527172394363048755240) (lf 1155211) (lf 1155211)) (node (lf 16711622839) (lf 1157559254183215118) (lf 16711622839) (lf 16711622839)) (node (lf 9002984002601856041108) (lf 747678904554274836) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 69827377979451)) (node (node (lf 117108525703317) (lf 8855274920576303972398) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515681) (lf 107760797122610) (lf 1515681) (lf 1515681)) (node (lf 8389369947) (lf 135247849472022) (lf 8389369947) (lf 8389369947)) (lf 3408153)) (node (node (lf 1319057) (lf 8043744288718243676218) (lf 1319057) (lf 1319057)) (node (lf 6040420427) (lf 1099009158747635745) (lf 6040420427) (lf 6040420427)) (node (lf 2007269) (lf 9076743931454231822374) (lf 2007269) (lf 2007269)) (lf 3539327)) (node (node (lf 1071961176664227982) (lf 9298140915524447191126) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465225) (lf 9003083041655174840332) (lf 5436465225) (lf 5436465225)) (node (lf 16577896691) (lf 8560235114981610897478) (lf 16577896691) (lf 16577896691)) (lf 9297978751853001097240))) (node (node (node (lf 112710479093899) (lf 8855401018067335692328) (lf 112710479093899) (lf 112710479093899)) (node (lf 4094124085) (lf 1157562553120800788) (lf 4094124085) (lf 4094124085)) (node (lf 135804653068499) (lf 8560036929110215540756) (lf 135804653068499) (lf 135804653068499)) (lf 8389615677)) (node (node (lf 48929945346069) (lf 9372080992216517935150) (lf 48929945346069) (lf 48929945346069)) (node (lf 117111747322053) (lf 891820489163980868) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353181) (lf 1126008766681628694) (lf 16980353181) (lf 16980353181)) (lf 3359035)) (node (node (lf 12215189671) (lf 9298077857433082495048) (lf 12215189671) (lf 12215189671)) (node (lf 5167996941) (lf 9002650696090946486284) (lf 5167996941) (lf 5167996941)) (node (lf 1117024664621449416) (lf 1126007667169984562) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 1135039060579942512)) (node (node (lf 16174686377) (lf 9372081032898448162936) (lf 16174686377) (lf 16174686377)) (node (lf 16174948497) (lf 1071934784021905422) (lf 16174948497) (lf 16174948497)) (node (lf 139104664576213) (lf 9003083080138081812562) (lf 139104664576213) (lf 139104664576213)) (lf 9371657643955939688476))) (node (node (node (lf 43433863667727) (lf 7822230229749414133804) (lf 43433863667727) (lf 43433863667727)) (node (lf 16980091037) (lf 115459526115350) (lf 16980091037) (lf 16980091037)) (node (lf 14564384981) (lf 8781532965983954173972) (lf 14564384981) (lf 14564384981)) (lf 115457138711704186634616894)) (node (node (lf 14698373259) (lf 9372026952319524274228) (lf 14698373259) (lf 14698373259)) (node (lf 117661167575234) (lf 1126007669787672644) (lf 117661167575234) (lf 117661167575234)) (node (lf 14966972575) (lf 1099009158747635734) (lf 14966972575) (lf 14966972575)) (lf 3359063)) (node (node (lf 1908905) (lf 9372081006510169096264) (lf 1908905) (lf 1908905)) (node (lf 1695823) (lf 7231871351402665394188) (lf 1695823) (lf 1695823)) (node (lf 8322121772) (lf 1099009158747635762) (lf 8322121772) (lf 8322121772)) (lf 7600833256674315042832)) (node (node (lf 16443220149) (lf 1157532865769537548) (lf 16443220149) (lf 16443220149)) (node (lf 8929206032956583854226) (lf 1071934784022134798) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 69277286588502) (lf 8855419025868775440412)))) (node (node (node (node (lf 581655) (lf 9372026940224896368670) (lf 581655) (lf 581655)) (node (lf 135252279746726) (lf 882794047180668942) (lf 135252279746726) (lf 135252279746726)) (node (lf 117112149942421) (lf 9076707889463073259534) (lf 117112149942421) (lf 117112149942421)) (lf 113643749955258445950943288)) (node (node (lf 1728659) (lf 9298122878036193493036) (lf 1728659) (lf 1728659)) (node (lf 516145) (lf 945847192018108454) (lf 516145) (lf 516145)) (node (lf 16846135515) (lf 1044926379994693654) (lf 16846135515) (lf 16846135515)) (lf 3416479)) (node (node (lf 10551960982613844549654) (lf 9372062982216054931510) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 128107132035269) (lf 1157552661676752978) (lf 128107132035269) (lf 128107132035269)) (node (lf 9445732885817342951584) (lf 7748524314949199642662) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3449251)) (node (node (lf 61026049777679) (lf 9150666037728258162766) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717199) (lf 9224254819355742208012) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211025) (lf 9003056050843736145988) (lf 7584211025) (lf 7584211025)) (lf 6715317487938654404632))) (node (node (node (lf 1663115) (lf 8043681228427855724584) (lf 1663115) (lf 1663115)) (node (lf 12416524441) (lf 88520618328084) (lf 12416524441) (lf 12416524441)) (node (lf 65426915254355) (lf 909808493555531796) (lf 65426915254355) (lf 65426915254355)) (lf 69277487677498)) (node (node (lf 954862087250813074) (lf 9371864819434403758126) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 2105505) (lf 111061479538738) (lf 2105505) (lf 2105505)) (node (lf 6241820701) (lf 945863679390810134) (lf 6241820701) (lf 6241820701)) (lf 3375389)) (node (node (lf 15369412781) (lf 8855419042361449857082) (lf 15369412781) (lf 15369412781)) (node (lf 113813212455051) (lf 1157562559160598638) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528037642281) (lf 9076870032243798425638) (lf 66528037642281) (lf 66528037642281)) (lf 963877533244899358)) (node (node (lf 3288703017) (lf 9372026971011221946454) (lf 3288703017) (lf 3288703017)) (node (lf 7583965257) (lf 7231790287708884205582) (lf 7583965257) (lf 7583965257)) (node (lf 16577880275) (lf 9224317901636362715206) (lf 16577880275) (lf 16577880275)) (lf 9298077831044803428376))) (node (node (node (lf 112711552868493) (lf 9298140890235679752232) (lf 112711552868493) (lf 112711552868493)) (node (lf 8389107765) (lf 141298384551958) (lf 8389107765) (lf 8389107765)) (node (lf 999917878962176198) (lf 9224119715764967358484) (lf 999917878962176198) (lf 999917878962176198)) (lf 139105067245789)) (node (node (lf 972878685320454292) (lf 7527172400960118521908) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 954875284611965122) (lf 945863684692525124) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6376087583) (lf 1098989367538040854) (lf 6376087583) (lf 6376087583)) (lf 3408193)) (node (node (lf 10920940896786848227366) (lf 7896161336625625464904) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 114912724082829) (lf 7231790286609372577804) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117024664621220008) (lf 1071965570347876402) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 6346364587667236257808)) (node (node (lf 3624304691) (lf 141303216980001) (lf 3624304691) (lf 3624304691)) (node (lf 5772050515) (lf 7231871352502177021966) (lf 5772050515) (lf 5772050515)) (lf 139104664461525) (lf 7822230220953321111580))) (node (node (node (lf 113811198713999) (lf 9297996777246626889772) (lf 113811198713999) (lf 113811198713999)) (node (lf 8523341883) (lf 130852689133590) (lf 8523341883) (lf 8523341883)) (node (lf 14564368585) (lf 7748524305053594992660) (lf 14564368585) (lf 14564368585)) (lf 140204578889951)) (node (node (lf 981886983952629898) (lf 8855337975369133785142) (lf 981886983952629898) (lf 981886983952629898)) (node (lf 48933166964805) (lf 945864782056669254) (lf 48933166964805) (lf 48933166964805)) (node (lf 729169) (lf 882796790993535014) (lf 729169) (lf 729169)) (lf 3490139)) (node (node (lf 475180) (lf 9150539935839179931724) (lf 475180) (lf 475180)) (node (lf 61028197556295) (lf 8781397853597086302220) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856700463) (lf 8560181070686570725444) (lf 62129856700463) (lf 62129856700463)) (lf 9371765723749927010320)) (node (node (lf 31339772796951) (lf 945844441829752844) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327403610195) (lf 7305793436785970806798) (lf 64327403610195) (lf 64327403610195)) (lf 69277219209270) (lf 9372026939125384740892)))) (node (node (node (node (lf 13490266257) (lf 7822230227550390878248) (lf 13490266257) (lf 13490266257)) (node (lf 8120639543) (lf 909815644944941070) (lf 8120639543) (lf 8120639543)) (node (lf 134704738771093) (lf 9224317870850037137422) (lf 134704738771093) (lf 134704738771093)) (lf 136905775554793)) (node (node (lf 46732801155093) (lf 9372026947921477763116) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564849) (lf 1157552658723962918) (lf 1564849) (lf 1564849)) (node (lf 16846151899) (lf 1125991174495322134) (lf 16846151899) (lf 16846151899)) (lf 3547567)) (node (node (lf 999903581619609742) (lf 8855355991966666555450) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 15638012101) (lf 1157559258746617938) (lf 15638012101) (lf 15638012101)) (node (lf 1990891) (lf 9076689888258703278118) (lf 1990891) (lf 1990891)) (lf 3391869)) (node (node (lf 131404458746023) (lf 9372062995410194464846) (lf 131404458746023) (lf 131404458746023)) (node (lf 131406606491791) (lf 8781541968785162420236) (lf 131406606491791) (lf 131406606491791)) (node (lf 7583965233) (lf 9076870048736472842308) (lf 7583965233) (lf 7583965233)) (lf 6862900447727854010392))) (node (node (node (lf 42334217707533) (lf 8855355982071061905448) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094124083) (lf 1157532866306408468) (lf 4094124083) (lf 4094124083)) (node (lf 47834326425623) (lf 1098959680723664916) (lf 47834326425623) (lf 47834326425623)) (lf 9372081034555501134010)) (node (node (lf 30238650343447) (lf 9150539919346505515054) (lf 30238650343447) (lf 30238650343447)) (node (lf 1663171) (lf 115457378631730) (lf 1663171) (lf 1663171)) (node (lf 14832853205) (lf 1107993268392067094) (lf 14832853205) (lf 14832853205)) (lf 3490077)) (node (node (lf 15302295724) (lf 9298239979323086733370) (lf 15302295724) (lf 15302295724)) (node (lf 8634004080183119200394) (lf 639588114377064460) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 65978214719528) (lf 9224480013630762303526) (lf 65978214719528) (lf 65978214719528)) (lf 963877534318641198)) (node (node (lf 11879702701) (lf 9298239996915272777818) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 9002677718788222386190) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867093) (lf 9224444002425929318470) (lf 68727597867093) (lf 68727597867093)) (lf 9372026936926361485336))) (node (node (node (lf 918828891648401546) (lf 9298275998224501112872) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12685107381) (lf 17247387670) (lf 12685107381) (lf 12685107381)) (node (lf 1108007568553951430) (lf 945837291111596052) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2089087)) (node (node (lf 12550643859) (lf 9371864822732938641460) (lf 12550643859) (lf 12550643859)) (node (lf 1630279) (lf 1071964470836232225) (lf 1630279) (lf 1630279)) (node (lf 8523603999) (lf 1071972167417741334) (lf 8523603999) (lf 8523603999)) (lf 3522881)) (node (node (lf 1384615) (lf 8855401035659521736776) (lf 1384615) (lf 1384615)) (node (lf 114912724033677) (lf 76969169567756) (lf 114912724033677) (lf 114912724033677)) (node (lf 137454927306954) (lf 945866977925742642) (lf 137454927306954) (lf 137454927306954)) (lf 6420169578360718196752)) (node (node (lf 64325255864371) (lf 725157614727577612) (lf 64325255864371) (lf 64325255864371)) (node (lf 118211795902611) (lf 8560036925811680657422) (lf 118211795902611) (lf 118211795902611)) (lf 9150688575524852891828) (lf 7527109337371195686940))) (node (node (node (lf 927837191354310794) (lf 9371846803936382615596) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8523341855) (lf 141303753916438) (lf 8523341855) (lf 8523341855)) (node (lf 14564270233) (lf 7748542319452104507412) (lf 14564270233) (lf 14564270233)) (lf 9445881521099733975230)) (node (node (lf 51129237020685) (lf 7896134305132256542774) (lf 51129237020685) (lf 51129237020685)) (node (lf 12101460473106039095364) (lf 1157559257941311558) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1827025) (lf 1044926379994791974) (lf 1827025) (lf 1827025)) (lf 3473761)) (node (node (lf 499757) (lf 8855419052257054507084) (lf 499757) (lf 499757)) (node (lf 61028197523471) (lf 882782497342373900) (lf 61028197523471) (lf 61028197523471)) (node (lf 61580100878382) (lf 9224263857341322543172) (lf 61580100878382) (lf 61580100878382)) (lf 9150503874056812068880)) (node (node (lf 34638307680279) (lf 1098966829160628236) (lf 34638307680279) (lf 34638307680279)) (node (lf 64327135158341) (lf 8781532962685419290638) (lf 64327135158341) (lf 64327135158341)) (lf 140204310192311) (lf 9371720695450234617886))))) (node (node (node (node (node (lf 1597579) (lf 7600977379558972555294) (lf 1597579) (lf 1597579)) (node (lf 65425170161703) (lf 725160913396727822) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327672045589) (lf 7748524301755060109326) (lf 64327672045589) (lf 64327672045589)) (lf 1144050111280234678)) (node (node (lf 10035389090458612408332) (lf 9298077842039919706156) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12819292319) (lf 1157532867514368038) (lf 12819292319) (lf 12819292319)) (node (lf 67626341195859) (lf 9003083046053221351444) (lf 67626341195859) (lf 67626341195859)) (lf 1056893)) (node (node (lf 10537312397) (lf 8855419040162426601526) (lf 10537312397) (lf 10537312397)) (node (lf 128106595147973) (lf 1157540566511796298) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105565) (lf 7748515307749944885286) (lf 2105565) (lf 2105565)) (lf 3457393)) (node (node (lf 1433647) (lf 9372026965513663807564) (lf 1433647) (lf 1433647)) (node (lf 131405666967751) (lf 1098955282677383180) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144046262788374734) (lf 9076707919149887209540) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 9150666003643397701648))) (node (node (node (lf 13423149208) (lf 8043618178033072422952) (lf 13423149208) (lf 13423149208)) (node (lf 12416639157) (lf 1071945231530573838) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834406084) (lf 9076870019049658892302) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445854496202495295672)) (node (node (lf 117108257235091) (lf 7896026214343152943150) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548449) (lf 1157562554328760358) (lf 1548449) (lf 1548449)) (node (lf 9224371956933029675210) (lf 127550328553494) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3457297)) (node (node (lf 1319071) (lf 9298086856935755857978) (lf 1319071) (lf 1319071)) (node (lf 50033081294923) (lf 1157559260223012968) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638241477) (lf 8560235097389424853030) (lf 15638241477) (lf 15638241477)) (lf 3408255)) (node (node (lf 1071953480082833550) (lf 9298276022413756923988) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8781650092566125265038) (lf 8781559983183671934988) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731804336) (lf 9002920943954426413126) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 9371720692151699734552))) (node (node (node (lf 86321394720907) (lf 9150512894450206359592) (lf 86321394720907) (lf 86321394720907)) (node (lf 16845873339) (lf 1157555956050935828) (lf 16845873339) (lf 16845873339)) (node (lf 119311441748167) (lf 7305658332095684329492) (lf 119311441748167) (lf 119311441748167)) (lf 2072701)) (node (node (lf 5838921751) (lf 9372026949020989390894) (lf 5838921751) (lf 5838921751)) (node (lf 5100863557) (lf 141303619682354) (lf 5100863557) (lf 5100863557)) (node (lf 14832803997) (lf 1071965570347876374) (lf 14832803997) (lf 14832803997)) (lf 3359023)) (node (node (lf 100617059377319) (lf 7896125307828606435400) (lf 100617059377319) (lf 100617059377319)) (node (lf 5167996997) (lf 7453124193896525578252) (lf 5167996997) (lf 5167996997)) (node (lf 136904835899561) (lf 1071964470836232242) (lf 136904835899561) (lf 136904835899561)) (lf 1144026468625399884)) (node (node (lf 11879686289) (lf 9298276037806919712880) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 909805195020648462) (lf 14027432081) (lf 14027432081)) (node (lf 68177774944308) (lf 9003056054142271029322) (lf 68177774944308) (lf 68177774944308)) (lf 7526983236581629083676))) (node (node (node (lf 43432789811215) (lf 8855220876281263800364) (lf 43432789811215) (lf 43432789811215)) (node (lf 16980091061) (lf 141300532297750) (lf 16980091061) (lf 16980091061)) (node (lf 5973385241) (lf 7453367392674450538516) (lf 5973385241) (lf 5973385241)) (lf 69826975227967)) (node (node (lf 12550660243) (lf 8855419039062914973748) (lf 12550660243) (lf 12550660243)) (node (lf 118211393167559) (lf 1098986069875916868) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587351) (lf 1099005860212703254) (lf 17114587351) (lf 17114587351)) (lf 3359055)) (node (node (lf 1450153) (lf 9372026963314640552008) (lf 1450153) (lf 1450153)) (node (lf 990906280989769868) (lf 1098955282677153804) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8322416716) (lf 1071972167417741362) (lf 8322416716) (lf 8322416716)) (lf 9371657637358869921808)) (node (node (lf 12416622741) (lf 747686058225090572) (lf 12416622741) (lf 12416622741)) (node (lf 8929206034056162730178) (lf 909805195020877838) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 69827109511223) (lf 9371864809538799108124)))) (node (node (node (node (lf 319503) (lf 9298122870339612098590) (lf 319503) (lf 319503)) (node (lf 104465954168998) (lf 1157516373229092878) (lf 104465954168998) (lf 104465954168998)) (node (lf 121510330785989) (lf 9224263827654508593166) (lf 121510330785989) (lf 121510330785989)) (lf 66528440295481)) (node (node (lf 7674638256168252850316) (lf 9371900847131911159852) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 17114325151) (lf 1157533967026012198) (lf 17114325151) (lf 17114325151)) (node (lf 138003542139091) (lf 891803990382395414) (lf 138003542139091) (lf 138003542139091)) (lf 2105597)) (node (node (lf 34636696838159) (lf 9298239977124063477814) (lf 34636696838159) (lf 34636696838159)) (node (lf 128107668906183) (lf 1157560357721391178) (lf 128107668906183) (lf 128107668906183)) (node (lf 1777825) (lf 9076680881059448520742) (lf 1777825) (lf 1777825)) (lf 3375481)) (node (node (lf 7449468967) (lf 8855392031758801862734) (lf 7449468967) (lf 7449468967)) (node (lf 113813078204559) (lf 8560172032700990390284) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144045712696787118) (lf 9002956971651933814852) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 9372080975723843518480))) (node (node (node (lf 13624254603) (lf 7600959370658021179432) (lf 13624254603) (lf 13624254603)) (node (lf 12416622761) (lf 1157560353694859278) (lf 12416622761) (lf 12416622761)) (node (lf 9003002017000365523092) (lf 81367216078868) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727731871803)) (node (node (lf 117110136316053) (lf 9297996778346138517550) (lf 117110136316053) (lf 117110136316053)) (node (lf 2105529) (lf 141300398063666) (lf 2105529) (lf 2105529)) (node (lf 6241869853) (lf 137447141163030) (lf 6241869853) (lf 6241869853)) (lf 3424537)) (node (node (lf 12148121769) (lf 8855401027962940342330) (lf 12148121769) (lf 12148121769)) (node (lf 6040436811) (lf 1099009159620100206) (lf 6040436811) (lf 6040436811)) (node (lf 1876165) (lf 8781695105466144456742) (lf 1876165) (lf 1876165)) (lf 963877532305375248)) (node (node (lf 3288719401) (lf 9371927891819419615318) (lf 3288719401) (lf 3288719401)) (node (lf 7583965263) (lf 9224470992137856385036) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 8781596043866528170054) (lf 16846332147) (lf 16846332147)) (lf 9371765728147973521432))) (node (node (node (lf 112711552835723) (lf 9150548923247225389096) (lf 112711552835723) (lf 112711552835723)) (node (lf 4094124077) (lf 91262015512598) (lf 4094124077) (lf 4094124077)) (node (lf 135804116164807) (lf 8781397857995132813332) (lf 135804116164807) (lf 135804116164807)) (lf 8389566557)) (node (node (lf 84628054252200188107210772) (lf 9371765743541136310324) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 125907840344261) (lf 1157533969039278148) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376087639) (lf 945866977925742614) (lf 6376087639) (lf 6376087639)) (lf 3391803)) (node (node (lf 12215238823) (lf 9371864833728054919240) (lf 12215238823) (lf 12215238823)) (node (lf 5436448837) (lf 9076437672385918910476) (lf 5436448837) (lf 5436448837)) (node (lf 1117024664621449384) (lf 909835981346619442) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 1144046259834699888)) (node (node (lf 16174686353) (lf 141300398063649) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 1098956382188781582) (lf 1728595) (lf 1728595)) (node (lf 134706483601589) (lf 9224471030620763357266) (lf 134706483601589) (lf 134706483601589)) (lf 9371720694350722990108))) (node (node (node (lf 96216999387275) (lf 9371756731943835041836) (lf 96216999387275) (lf 96216999387275)) (node (lf 4228341815) (lf 141301337702422) (lf 4228341815) (lf 4228341815)) (node (lf 14564384969) (lf 9076680871163843870740) (lf 14564384969) (lf 14564384969)) (lf 115457138711704186097745982)) (node (node (lf 837756402579685514) (lf 9372080995515052818484) (lf 837756402579685514) (lf 837756402579685514)) (node (lf 117661570228418) (lf 1157562556342026308) (lf 117661570228418) (lf 117661570228418)) (node (lf 17114587295) (lf 1108016358136594454) (lf 17114587295) (lf 17114587295)) (lf 3359067)) (node (node (lf 3959808045) (lf 8855365009061525962828) (lf 3959808045) (lf 3959808045)) (node (lf 44535523139655) (lf 7305658327697637818380) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 1108016358136594482) (lf 1957999) (lf 1957999)) (lf 9371720687753653223440)) (node (node (lf 16443154581) (lf 891801246301208588) (lf 16443154581) (lf 16443154581)) (node (lf 8929206034056095482002) (lf 1098956382189010958) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 69277286588470) (lf 9298140883638609985564)))) (node (node (node (node (lf 581671) (lf 9298275992726942973982) (lf 581671) (lf 581671)) (node (lf 1107989974287311014) (lf 1157532865903755278) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134704470319253) (lf 8560235084195285319694) (lf 134704470319253) (lf 134704470319253)) (lf 113643749955258445950812216)) (node (node (lf 1220629) (lf 9371909854331165917228) (lf 1220629) (lf 1220629)) (node (lf 96718788214909369626001440) (lf 1157540564095877158) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356819) (lf 1071947978161569814) (lf 138003676356819) (lf 138003676356819)) (lf 3449251)) (node (node (lf 10551960982613844549646) (lf 9372080996614564446262) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 14027399365) (lf 1071972170840522834) (lf 14027399365) (lf 14027399365)) (node (lf 1925349) (lf 8560181054193896308774) (lf 1925349) (lf 1925349)) (lf 3473785)) (node (node (lf 91277957943850287122137102) (lf 9298239990318203011150) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131406606491847) (lf 7453376395475658784780) (lf 131406606491847) (lf 131406606491847)) (node (lf 7584210993) (lf 9076843027138708570180) (lf 7584210993) (lf 7584210993)) (lf 7526974227183351070744))) (node (node (node (lf 1155085) (lf 9298059825442386935848) (lf 1155085) (lf 1155085)) (node (lf 16711622825) (lf 141297176461332) (lf 16711622825) (lf 16711622825)) (node (lf 48934106587159) (lf 945837291111366676) (lf 48934106587159) (lf 48934106587159)) (lf 139105067163835)) (node (node (lf 954862087519248530) (lf 8855364992568851546158) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9445588753034933305504) (lf 141300800766002) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369933) (lf 1044942872669356054) (lf 8389369933) (lf 8389369933)) (lf 3391773)) (node (node (lf 12081004712) (lf 9150566947541339553850) (lf 12081004712) (lf 12081004712)) (node (lf 129207314784459) (lf 1157560360539963508) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129453998121) (lf 9224443984833743274022) (lf 62129453998121) (lf 62129453998121)) (lf 954870334661230632)) (node (node (lf 3288670225) (lf 9298276023513268551766) (lf 3288670225) (lf 3288670225)) (node (lf 5436416017) (lf 7305577264003856629774) (lf 5436416017) (lf 5436416017)) (node (lf 16846315731) (lf 8781695123058330501190) (lf 16846315731) (lf 16846315731)) (lf 9371864807339775852568))) (node (node (node (lf 112711552966797) (lf 9371927866530652176424) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094009373) (lf 3355713558) (lf 4094009373) (lf 4094009373)) (node (lf 1108007568621101266) (lf 882786895388885012) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 139105067245757)) (node (node (lf 10671595667) (lf 7822338320538517733428) (lf 10671595667) (lf 10671595667)) (node (lf 1026932878649893058) (lf 945863682545041476) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6376054863) (lf 1107996566926999574) (lf 6376054863) (lf 6376054863)) (lf 3440961)) (node (node (lf 1333122668064800809) (lf 8855392028460266979400) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 121509793849541) (lf 7305577262904345001996) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846282987) (lf 1098987168514752562) (lf 16846282987) (lf 16846282987)) (lf 7526956208386795044880)) (node (node (lf 3892740147) (lf 141303619682337) (lf 3892740147) (lf 3892740147)) (node (lf 6040485971) (lf 7305658328797149446158) (lf 6040485971) (lf 6040485971)) (lf 9298276040563618513108) (lf 9297969746852769595420))) (node (node (node (lf 783713206245908618) (lf 9371783753541599313964) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4228309039) (lf 141303216979990) (lf 4228309039) (lf 4228309039)) (node (lf 16711885013) (lf 8781541973183208931348) (lf 16711885013) (lf 16711885013)) (lf 140204578889919)) (node (node (lf 981886983818330250) (lf 9150485880549023481910) (lf 981886983818330250) (lf 981886983818330250)) (node (lf 57729259987013) (lf 1157540566243360838) (lf 57729259987013) (lf 57729259987013)) (node (lf 106390194915959185433296928) (lf 891803990382493734) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3375457)) (node (node (lf 475182) (lf 9298113888429124780108) (lf 475182) (lf 475182)) (node (lf 43435743043599) (lf 9002758782482003574796) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826438094895) (lf 8781541999571487998020) (lf 69826438094895) (lf 69826438094895)) (lf 7527109330774125920272)) (node (node (lf 65424767508531) (lf 1157540562351046668) (lf 65424767508531) (lf 65424767508531)) (node (lf 48933972369429) (lf 7453367389375915655182) (lf 48933972369429) (lf 48933972369429)) (lf 136905775308983) (lf 9372062967922403770396)))) (node (node (node (node (lf 13490266265) (lf 7379517376979811090472) (lf 13490266265) (lf 13490266265)) (node (lf 8120639541) (lf 1157536164438687758) (lf 8120639541) (lf 8120639541)) (node (lf 134705007206597) (lf 8781695092272004923406) (lf 134705007206597) (lf 134705007206597)) (lf 136905775554777)) (node (node (lf 46732801187861) (lf 9298276000423524368428) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564833) (lf 1071947978161569825) (lf 1564833) (lf 1564833)) (node (lf 138003407855819) (lf 107756703334422) (lf 138003407855819) (lf 138003407855819)) (lf 3383707)) (node (node (lf 270367) (lf 9150503897146556252218) (lf 270367) (lf 270367)) (node (lf 15638077641) (lf 1157560358258262098) (lf 15638077641) (lf 15638077641)) (node (lf 1925315) (lf 9224263840848648126502) (lf 1925315) (lf 1925315)) (lf 3416479)) (node (node (lf 131403384938639) (lf 9372081009808703979598) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297862) (lf 9002902897670079692812) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991730552880) (lf 9224444001326417690692) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 9297870665461944008728))) (node (node (node (lf 42334217805837) (lf 9150503887250951602216) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228341811) (lf 1157533965818052628) (lf 4228341811) (lf 4228341811)) (node (lf 65426781003799) (lf 1107966880112623636) (lf 65426781003799) (lf 65426781003799)) (lf 9372081034555501002938)) (node (node (lf 47830836387863) (lf 9150548926545760272430) (lf 47830836387863) (lf 47830836387863)) (node (lf 1728707) (lf 141301337702450) (lf 1728707) (lf 1728707)) (node (lf 14832853197) (lf 1126007667169984534) (lf 14832853197) (lf 14832853197)) (lf 3359007)) (node (node (lf 1368103) (lf 9372026955618059157562) (lf 1368103) (lf 1368103)) (node (lf 8634058123378647646346) (lf 6124958620587021942796) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 61579698176040) (lf 891820483057057842) (lf 61579698176040) (lf 61579698176040)) (lf 963877534855512118)) (node (node (lf 11879702697) (lf 9372026973210245202010) (lf 11879702697) (lf 11879702697)) (node (lf 16174948559) (lf 747675606019391502) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867061) (lf 9076897071433748742214) (lf 68727597867061) (lf 68727597867061)) (lf 9298275989428408090648))) (node (node (node (lf 918828892453707914) (lf 9372062974519473537064) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12685107373) (lf 107762944606230) (lf 12685107373) (lf 12685107373)) (node (lf 5973401673) (lf 1044916484390141972) (lf 5973401673) (lf 5973401673)) (lf 69827243729007)) (node (node (lf 14698127507) (lf 8855364995867386429492) (lf 14698127507) (lf 14698127507)) (node (lf 47834058006599) (lf 1071964472111644740) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070935) (lf 1098993765584617494) (lf 14967070935) (lf 14967070935)) (lf 3547567)) (node (node (lf 15637749927) (lf 9150548940839411433544) (lf 15637749927) (lf 15637749927)) (node (lf 121509793800333) (lf 882782497342144524) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389533773) (lf 1044946171204288562) (lf 8389533773) (lf 8389533773)) (lf 7600761199080276983824)) (node (node (lf 64325524299827) (lf 1157503178955145228) (lf 64325524299827) (lf 64325524299827)) (node (lf 133605361361107) (lf 9002758783581515202574) (lf 133605361361107) (lf 133605361361107)) (lf 9298262528114529304756) (lf 9297996768450533867548))) (node (node (node (lf 1187857) (lf 7600977387255553949740) (lf 1187857) (lf 1187857)) (node (lf 12819325111) (lf 141304022384662) (lf 12819325111) (lf 12819325111)) (node (lf 16711884953) (lf 9002920916466635718676) (lf 16711884953) (lf 16711884953)) (lf 9445881521099197104318)) (node (node (lf 51131384569877) (lf 9150512902146787754038) (lf 51131384569877) (lf 51131384569877)) (node (lf 12101532535098593321030) (lf 1107994367903711265) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 2105567) (lf 1071947978161668134) (lf 2105567) (lf 2105567)) (lf 3490145)) (node (node (lf 368653) (lf 9150566957436944203852) (lf 368653) (lf 368653)) (node (lf 100949364644900102929432590) (lf 891789696731332620) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507191861423) (lf 7748542345840383574084) (lf 132507191861423) (lf 132507191861423)) (lf 9371864802941729341456)) (node (node (lf 65425170161715) (lf 1157559254048997388) (lf 65425170161715) (lf 65425170161715)) (node (lf 46734814781461) (lf 9002893891570336563214) (lf 46734814781461) (lf 46734814781461)) (lf 1144050661371822294) (lf 6863008537417445982238))))) (node (node (node (node (node (lf 1597587) (lf 8855355976573503766558) (lf 1597587) (lf 1597587)) (node (lf 65424633159703) (lf 88520215674894) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 8781541969884674048014) (lf 64327135043605) (lf 64327135043605)) (lf 2039929)) (node (node (lf 9731956877) (lf 9371864818334892130348) (lf 9731956877) (lf 9731956877)) (node (lf 17114325175) (lf 891803990382395425) (lf 17114325175) (lf 17114325175)) (node (lf 67626072694859) (lf 9224470996535902896148) (lf 67626072694859) (lf 67626072694859)) (lf 1056889)) (node (node (lf 12684861589) (lf 9150566945342316298294) (lf 12684861589) (lf 12684861589)) (node (lf 13490512069) (lf 1157552661139882058) (lf 13490512069) (lf 13490512069)) (node (lf 1810593) (lf 8560172046994641551398) (lf 1810593) (lf 1810593)) (lf 3482023)) (node (node (lf 3288719399) (lf 9298276018015710412876) (lf 3288719399) (lf 3288719399)) (node (lf 114912858267791) (lf 7305793435686459179020) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144046262788374702) (lf 9224281871739832057924) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 9298239956233342550032))) (node (node (node (lf 109962438312080) (lf 9297996775047603634216) (lf 109962438312080) (lf 109962438312080)) (node (lf 12416639145) (lf 1157555955648282638) (lf 12416639145) (lf 12416639145)) (node (lf 8117540287063797563540) (lf 9224470993237368012814) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2056315)) (node (node (lf 117108525670547) (lf 9150404811357684154414) (lf 117108525670547) (lf 117108525670547)) (node (lf 2105533) (lf 107756703334433) (lf 2105533) (lf 2105533)) (node (lf 6241869909) (lf 130849266090006) (lf 6241869909) (lf 6241869909)) (lf 3490065)) (node (node (lf 1319069) (lf 9371873833230728282170) (lf 1319069) (lf 1319069)) (node (lf 49483258363979) (lf 1157560359734657128) (lf 49483258363979) (lf 49483258363979)) (node (lf 1908965) (lf 8781596026274342125606) (lf 1908965) (lf 1908965)) (lf 3473791)) (node (node (lf 1071961176731410574) (lf 9372081013107238862932) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8781650092016033906830) (lf 9224281840953506480140) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731607728) (lf 9076707920249398837318) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 7527082313574408159256))) (node (node (node (lf 95117487743115) (lf 9298086847040151207976) (lf 95117487743115) (lf 95117487743115)) (node (lf 16845889723) (lf 1157559254585868308) (lf 16845889723) (lf 16845889723)) (node (lf 135804250415303) (lf 7453232284685629177876) (lf 135804250415303) (lf 135804250415303)) (lf 8389615733)) (node (node (lf 387339256781275159) (lf 9298276001523035996206) (lf 387339256781275159) (lf 387339256781275159)) (node (lf 5637734469) (lf 141303753916466) (lf 5637734469) (lf 5637734469)) (node (lf 16980353229) (lf 1098987168514752534) (lf 16980353229) (lf 16980353229)) (lf 3440943)) (node (node (lf 100067236446375) (lf 8855355999663247949896) (lf 100067236446375) (lf 100067236446375)) (node (lf 42336231399437) (lf 8559928838321111941132) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108474212521) (lf 1098986069003108402) (lf 128108474212521) (lf 128108474212521)) (lf 963883583041880142)) (node (node (lf 16174686381) (lf 9372063014101892137072) (lf 16174686381) (lf 16174686381)) (node (lf 16174948553) (lf 945833992576483342) (lf 16174948553) (lf 16174948553)) (node (lf 65978550091828) (lf 9224471026222716846154) (lf 65978550091828) (lf 65978550091828)) (lf 7600770212876601507868))) (node (node (node (lf 43433863553039) (lf 9297942734051098345516) (lf 43433863553039) (lf 43433863553039)) (node (lf 12684992669) (lf 111061479538710) (lf 12684992669) (lf 12684992669)) (node (lf 8120901705) (lf 7748515297854340235284) (lf 8120901705) (lf 8120901705)) (lf 115457138711704186634747998)) (node (node (lf 14698143891) (lf 9298140896832749518900) (lf 14698143891) (lf 14698143891)) (node (lf 963883583378350274) (lf 1157559257807093828) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14967038111) (lf 1108013059601661974) (lf 14967038111) (lf 14967038111)) (lf 3490127)) (node (node (lf 1515689) (lf 9298276015816687157320) (lf 1515689) (lf 1515689)) (node (lf 990904631520952460) (lf 1107962482066112524) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8322416684) (lf 1098993765584617522) (lf 8322416684) (lf 8322416684)) (lf 6420241635954756255760)) (node (node (lf 16443187381) (lf 88520081686540) (lf 16443187381) (lf 16443187381)) (node (lf 8043744303020015894674) (lf 945833992576712718) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 66528440148023) (lf 9371900838335818137628)))) (node (node (node (node (lf 581647) (lf 9150666011339979096094) (lf 581647) (lf 581647)) (node (lf 1107989974287311014) (lf 88520215904270) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 121510330785941) (lf 7748542316153569624078) (lf 121510330785941) (lf 121510330785941)) (lf 66528306077785)) (node (node (lf 1220755) (lf 8855401020266358947884) (lf 1220755) (lf 1220755)) (node (lf 9371806279240076607646) (lf 909818394999078950) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003542139083) (lf 909818389160312854) (lf 138003542139083) (lf 138003542139083)) (lf 2105593)) (node (node (lf 52228882882575) (lf 9372026953419035902006) (lf 52228882882575) (lf 52228882882575)) (node (lf 14564270279) (lf 1157562556744679498) (lf 14564270279) (lf 14564270279)) (node (lf 2105553) (lf 9224254833649393369126) (lf 2105553) (lf 2105553)) (lf 3408249)) (node (node (lf 7449600047) (lf 9150548944137946316878) (lf 7449600047) (lf 7449600047)) (node (lf 131406606491851) (lf 8781532961585907662860) (lf 131406606491851) (lf 131406606491851)) (node (lf 1974385) (lf 9224317900536851087428) (lf 1974385) (lf 1974385)) (lf 5829873772398985314328))) (node (node (node (lf 1171595) (lf 7822320299542938452008) (lf 1171595) (lf 1171595)) (node (lf 12416622745) (lf 1125988427059118094) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834291348) (lf 882786895388655636) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 69827243499579)) (node (node (lf 117110136348821) (lf 8855355985369596788782) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450145) (lf 108856349179937) (lf 1450145) (lf 1450145)) (node (lf 6241820749) (lf 891820483057057814) (lf 6241820749) (lf 6241820749)) (lf 3473689)) (node (node (lf 15369347241) (lf 9298122885732774887482) (lf 15369347241) (lf 15369347241)) (node (lf 120410416455883) (lf 1157559260625666158) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908841) (lf 9003056034351061729318) (lf 1908841) (lf 1908841)) (lf 954870333587488792)) (node (node (lf 3288719377) (lf 9150666042126304673878) (lf 3288719377) (lf 3288719377)) (node (lf 5436448841) (lf 6124985643284297842702) (lf 5436448841) (lf 5436448841)) (node (lf 16443662547) (lf 9002956972751445442630) (lf 16443662547) (lf 16443662547)) (lf 8855355973274968883224))) (node (node (node (lf 95118293082253) (lf 8855419032465845207080) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094124061) (lf 91270269943830) (lf 4094124061) (lf 4094124061)) (node (lf 135804653068487) (lf 9002758786880050085908) (lf 135804653068487) (lf 135804653068487)) (lf 8389566525)) (node (node (lf 10330573028833030774806) (lf 7822257255745224917044) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 125908377215173) (lf 1157536168062566468) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376087631) (lf 1044946171204288534) (lf 6376087631) (lf 6376087631)) (lf 3506491)) (node (node (lf 1384489) (lf 8855365006862502707272) (lf 1384489) (lf 1384489)) (node (lf 5167947789) (lf 6124985642184786214924) (lf 5167947789) (lf 5167947789)) (node (lf 1080992018976014504) (lf 945864778902454322) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 1144052856904466556)) (node (node (lf 32439284441139) (lf 141300800765985) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618231379) (lf 1107963581577740302) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 9003083092232709718120) (lf 139104933028069) (lf 139104933028069)) (lf 7527055294175667142684))) (node (node (node (lf 113809185431691) (lf 9371765739143089799212) (lf 113809185431691) (lf 113809185431691)) (node (lf 4228341807) (lf 141302814277654) (lf 4228341807) (lf 4228341807)) (node (lf 16711885015) (lf 9224254823753788719124) (lf 16711885015) (lf 16711885015)) (lf 115457138711701987074490430)) (node (node (lf 981871590655541386) (lf 8043618185729653817398) (lf 981871590655541386) (lf 981871590655541386)) (node (lf 1646665) (lf 1157536168196784198) (lf 1646665) (lf 1646665)) (node (lf 778273) (lf 1126034055449444374) (lf 778273) (lf 778273)) (lf 3391835)) (node (node (lf 3892690988) (lf 9298086866831360507980) (lf 3892690988) (lf 3892690988)) (node (lf 61028331806795) (lf 7748380185467472363532) (lf 61028331806795) (lf 61028331806795)) (node (lf 69826572574799) (lf 7453376426261984362564) (lf 69826572574799) (lf 69826572574799)) (lf 7527055287578597376016)) (node (node (lf 1098981675520925844) (lf 1157533965281181708) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1744981) (lf 1107963581577969678) (lf 1744981) (lf 1744981)) (lf 567519531733008438) (lf 9371927859933582409756)))) (node (node (node (node (lf 11342651537) (lf 9372080983420424912926) (lf 11342651537) (lf 11342651537)) (node (lf 135252682399910) (lf 891801246435426318) (lf 135252682399910) (lf 135252682399910)) (node (lf 134704738771141) (lf 8781596013080202592270) (lf 134704738771141) (lf 134704738771141)) (lf 113643749955258445145505848)) (node (node (lf 29139004497941) (lf 8855419034664868462636) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564861) (lf 1044926379994693665) (lf 1564861) (lf 1564861)) (node (lf 138003676356811) (lf 1098969576328445974) (lf 138003676356811) (lf 138003676356811)) (lf 3482023)) (node (node (lf 12819095695) (lf 9298059835337991585850) (lf 12819095695) (lf 12819095695)) (node (lf 128107668906181) (lf 1157555960211685458) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990885) (lf 8781541983078813581350) (lf 1990885) (lf 1990885)) (lf 3506553)) (node (node (lf 131403519221927) (lf 9372026966613175435342) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439662223) (lf 7748524300655548481548) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584161873) (lf 9224416979728653418564) (lf 7584161873) (lf 7584161873)) (lf 7895909108658213191704))) (node (node (node (lf 24740957921293) (lf 9371846801737359360040) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622809) (lf 88520618557460) (lf 16711622809) (lf 16711622809)) (node (lf 52232641470487) (lf 1044916484389912596) (lf 52232641470487) (lf 52232641470487)) (lf 140204578857179)) (node (node (lf 954862087519273109) (lf 9150512897748741242926) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1614019) (lf 115454224252961) (lf 1614019) (lf 1614019)) (node (lf 6241755165) (lf 1071964470836232214) (lf 6241755165) (lf 6241755165)) (lf 3440925)) (node (node (lf 15302230184) (lf 9371927876426256826426) (lf 15302230184) (lf 15302230184)) (node (lf 129207314800843) (lf 1157562559563251828) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500509225) (lf 9076897053841562697766) (lf 66527500509225) (lf 66527500509225)) (lf 954870334929666092)) (node (node (lf 7583703081) (lf 9372081014206750490710) (lf 7583703081) (lf 7583703081)) (node (lf 7583965201) (lf 7748299121773691174926) (lf 7583965201) (lf 7583965201)) (node (lf 1126035163149394130) (lf 9003056051943247773766) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 9298122867041077215256))) (node (node (node (lf 774704907479523466) (lf 9298239969427482083368) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8389107757) (lf 10804936726) (lf 8389107757) (lf 8389107757)) (node (lf 1108004270019068102) (lf 891794094777843732) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1153060609606779068)) (node (node (lf 12550660253) (lf 8855355988668131672116) (lf 12550660253) (lf 12550660253)) (node (lf 1026937276696404162) (lf 1157540566109143108) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8523604055) (lf 1126010965704917014) (lf 8523604055) (lf 8523604055)) (lf 3473729)) (node (node (lf 11879653543) (lf 9150539933640156676168) (lf 11879653543) (lf 11879653543)) (node (lf 112713566560397) (lf 9002677717688710758412) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 1107994367903711282) (lf 16040943819) (lf 16040943819)) (lf 9371630615761105649680)) (node (node (lf 3892756531) (lf 141303753916449) (lf 3892756531) (lf 3892756531)) (node (lf 6040502355) (lf 7453232281387094294542) (lf 6040502355) (lf 6040502355)) (lf 9298276040563618513076) (lf 7896026204447548293148))) (node (node (node (lf 927828394321764490) (lf 7527172396562072010796) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8523341879) (lf 134151224066070) (lf 8523341879) (lf 8523341879)) (node (lf 14564368537) (lf 9002902902068126203924) (lf 14564368537) (lf 14564368537)) (lf 140204578824415)) (node (node (lf 981886983952547978) (lf 9371846809433940754486) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 57729796874311) (lf 1157552660871446598) (lf 57729796874311) (lf 57729796874311)) (node (lf 1827037) (lf 909818389160411174) (lf 1827037) (lf 1827037)) (lf 3408225)) (node (node (lf 1417261) (lf 9371900864724097204300) (lf 1417261) (lf 1417261)) (node (lf 61029271330891) (lf 9076545758776975998988) (lf 61029271330891) (lf 61029271330891)) (node (lf 69276749652046) (lf 9002902928456405270596) (lf 69276749652046) (lf 69276749652046)) (lf 9371783738148436525072)) (node (node (lf 65424767508519) (lf 1157552656979132428) (lf 65424767508519) (lf 65424767508519)) (node (lf 51132995625029) (lf 7748515294555805351950) (lf 51132995625029) (lf 51132995625029)) (lf 140204310421719) (lf 9372080982320913285148)))) (node (node (node (node (lf 11275534480) (lf 8855256902879259574312) (lf 11275534480) (lf 11275534480)) (node (lf 3825541145) (lf 945844441963970574) (lf 3825541145) (lf 3825541145)) (node (lf 121510330671253) (lf 9003056021156922195982) (lf 121510330671253) (lf 121510330671253)) (lf 136905775456473)) (node (node (lf 46182978224149) (lf 9372062976718496792620) (lf 46182978224149) (lf 46182978224149)) (node (lf 2105535) (lf 1157555957258895398) (lf 2105535) (lf 2105535)) (node (lf 14698569931) (lf 108856349179926) (lf 14698569931) (lf 14698569931)) (lf 3375377)) (node (node (lf 270365) (lf 9298077849736501100602) (lf 270365) (lf 270365)) (node (lf 15638143177) (lf 1126015366369067090) (lf 15638143177) (lf 15638143177)) (node (lf 1990851) (lf 7748542329347709157414) (lf 1990851) (lf 1990851)) (lf 3506557)) (node (node (lf 131404458745999) (lf 9150666041026793046100) (lf 131404458745999) (lf 131404458745999)) (node (lf 8191291231262545068174) (lf 9076689873965052117004) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192074449) (lf 9224471022924181962820) (lf 132507192074449) (lf 132507192074449)) (lf 9371657641756916432920))) (node (node (node (lf 24191134990349) (lf 9298077839840896450600) (lf 24191134990349) (lf 24191134990349)) (node (lf 67624193450035) (lf 945844442366623764) (lf 67624193450035) (lf 67624193450035)) (node (lf 65427317907479) (lf 1125981278890541076) (lf 65427317907479) (lf 65427317907479)) (lf 9372081034554964132026)) (node (node (lf 3691192343) (lf 9371909855430677545006) (lf 3691192343) (lf 3691192343)) (node (lf 1613893) (lf 127550328553505) (lf 1613893) (lf 1613893)) (node (lf 16980353243) (lf 909835981346619414) (lf 16980353243) (lf 16980353243)) (lf 3457321)) (node (node (lf 30239724216359) (lf 9298276008120105762874) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 639588116256112652) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 65977744687144) (lf 909834881834975282) (lf 65977744687144) (lf 65977744687144)) (lf 1144021519950659638)) (node (node (lf 11879702673) (lf 9298276025712291807322) (lf 11879702673) (lf 11879702673)) (node (lf 14027448465) (lf 78068681195534) (lf 14027448465) (lf 14027448465)) (node (lf 66528305913909) (lf 9224471024023693590598) (lf 66528305913909) (lf 66528305913909)) (lf 9372080980121890029592))) (node (node (node (lf 918828892453732493) (lf 9372080988917983051816) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16980091067) (lf 141300398063638) (lf 16980091067) (lf 16980091067)) (node (lf 8120901719) (lf 1071938082557018132) (lf 8120901719) (lf 8120901719)) (lf 69827243728991)) (node (node (lf 12550643851) (lf 8855392017465150701620) (lf 12550643851) (lf 12550643851)) (node (lf 5302198343) (lf 1157555959272161348) (lf 5302198343) (lf 5302198343)) (node (lf 14967070927) (lf 1108000964973576214) (lf 14967070927) (lf 14967070927)) (lf 3457353)) (node (node (lf 11879653543) (lf 8855419050058031251528) (lf 11879653543) (lf 11879653543)) (node (lf 990906280989769924) (lf 891789696731103244) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8389533741) (lf 1098989367538040882) (lf 8389533741) (lf 8389533741)) (lf 9371648630159615164432)) (node (node (lf 64324987412501) (lf 725160913262510092) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410819158163) (lf 9224119712466432475150) (lf 120410819158163) (lf 120410819158163)) (lf 9298276040562678857908) (lf 9371783744745506291740))) (node (node (node (lf 10035244966473436872716) (lf 7822338316140471222316) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 12819325103) (lf 141298384650278) (lf 12819325103) (lf 12819325103)) (node (lf 1794139) (lf 8560235087493820203028) (lf 1794139) (lf 1794139)) (lf 9445881518900173848766)) (node (node (lf 10478164998020239958036) (lf 9371900852629469298742) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12101532535098593321028) (lf 1107994368642302022) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1826977) (lf 1098969576328544294) (lf 1826977) (lf 1826977)) (lf 3514795)) (node (node (lf 11879686285) (lf 9371927886321861476428) (lf 11879686285) (lf 11879686285)) (node (lf 114912858300615) (lf 909804095509250060) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203773485263) (lf 8560199085085080240196) (lf 140203773485263) (lf 140203773485263)) (lf 8855391997673941401616)) (node (node (lf 30239992635415) (lf 1157560353560641548) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135158293) (lf 9076680867865308987406) (lf 64327135158293) (lf 64327135158293)) (lf 1144050661371822262) (lf 8855256897381701435422))))) (node (node (node (node (node (lf 13020315786) (lf 9371864810638310735902) (lf 13020315786) (lf 13020315786)) (node (lf 135802102669479) (lf 141296773808142) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400518164) (lf 9002902898769591320590) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 66528440393833)) (node (node (lf 97316511015053) (lf 8855364991469339918380) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819226783) (lf 891803996489564198) (lf 12819226783) (lf 12819226783)) (node (lf 12765696389844770185298) (lf 91262820859926) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 1056881)) (node (node (lf 14832345229) (lf 9298140897932261146678) (lf 14832345229) (lf 14832345229)) (node (lf 128107132035271) (lf 1157555959674814538) (lf 128107132035271) (lf 128107132035271)) (node (lf 1777873) (lf 8781532975879558823974) (lf 1777873) (lf 1777873)) (lf 3506545)) (node (node (lf 7449485359) (lf 9372062994310682837068) (lf 7449485359) (lf 7449485359)) (node (lf 122609439695047) (lf 7453367388276404027404) (lf 122609439695047) (lf 122609439695047)) (node (lf 1080995317913600174) (lf 8560235113882099269700) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 9372026932528314974224))) (node (node (node (lf 9597722763) (lf 9371783751342576058408) (lf 9597722763) (lf 9597722763)) (node (lf 12416639129) (lf 1098966829294845966) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406036) (lf 9224480000436622770190) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 69827377979483)) (node (node (lf 117110136283283) (lf 9297978763947629002798) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515697) (lf 107762944606258) (lf 1515697) (lf 1515697)) (node (lf 6241869901) (lf 134148203626518) (lf 6241869901) (lf 6241869901)) (lf 3522833)) (node (node (lf 1319065) (lf 8855392020763685584954) (lf 1319065) (lf 1319065)) (node (lf 5235114059) (lf 1157562558757945448) (lf 5235114059) (lf 5235114059)) (node (lf 16443547845) (lf 9002956955159259398182) (lf 16443547845) (lf 16443547845)) (lf 3506559)) (node (node (lf 8781505959783715618958) (lf 8855419057754612645974) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465229) (lf 8781695091172493295628) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011328954544) (lf 9224281872839343685702) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 7896026202248525037592))) (node (node (node (lf 112709673787531) (lf 9298113868637915480104) (lf 112709673787531) (lf 112709673787531)) (node (lf 137451705696443) (lf 1157560354097512468) (lf 137451705696443) (lf 137451705696443)) (node (lf 122609976631495) (lf 7748380189865518874644) (lf 122609976631495) (lf 122609976631495)) (lf 8389615709)) (node (node (lf 31337759301653) (lf 9372062977818008420398) (lf 31337759301653) (lf 31337759301653)) (node (lf 5637767237) (lf 141304022384690) (lf 5637767237) (lf 5637767237)) (node (lf 14832738461) (lf 1107994367903711254) (lf 14832738461) (lf 14832738461)) (lf 3391797)) (node (node (lf 11678318759) (lf 9150503904843137646664) (lf 11678318759) (lf 11678318759)) (node (lf 6241755211) (lf 8781289767206029213708) (lf 6241755211) (lf 6241755211)) (node (lf 132506789159081) (lf 1107993268392067122) (lf 132506789159081) (lf 132506789159081)) (lf 1117009268907638868)) (node (node (lf 11879653521) (lf 9372081028500401651824) (lf 11879653521) (lf 11879653521)) (node (lf 14027399313) (lf 1044913185855029262) (lf 14027399313) (lf 14027399313)) (node (lf 68177573347380) (lf 8781695129655400267858) (lf 68177573347380) (lf 68177573347380)) (lf 7895918118056491204636))) (node (node (node (lf 5301985295) (lf 9371729710346070769708) (lf 5301985295) (lf 5301985295)) (node (lf 16980091053) (lf 141300800765974) (lf 16980091053) (lf 16980091053)) (node (lf 8120901657) (lf 8560172037099036901396) (lf 8120901657) (lf 8120901657)) (lf 115457138711704186634747966)) (node (node (lf 14698373267) (lf 9298239976024551850036) (lf 14698373267) (lf 14698373267)) (node (lf 113263121064130) (lf 1157560357318737988) (lf 113263121064130) (lf 113263121064130)) (node (lf 17114587343) (lf 1126027458379579414) (lf 17114587343) (lf 17114587343)) (lf 3391829)) (node (node (lf 15637881001) (lf 9372062992111659581512) (lf 15637881001) (lf 15637881001)) (node (lf 990906280989720716) (lf 747674507313201164) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7516815404) (lf 1071984262045827122) (lf 7516815404) (lf 7516815404)) (lf 7527046280379342618640)) (node (node (lf 12685058197) (lf 882794047046451212) (lf 12685058197) (lf 12685058197)) (node (lf 8929188018558074372242) (lf 1044913185855258638) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 69826975031351) (lf 8855401011470265925660)))) (node (node (node (node (lf 319511) (lf 9298239963929923944478) (lf 319511) (lf 319511)) (node (lf 135252682408119) (lf 141296774037518) (lf 135252682408119) (lf 135252682408119)) (node (lf 134704470319301) (lf 9002920913168100835342) (lf 134704470319301) (lf 134704470319301)) (lf 66528305946681)) (node (node (lf 14161191059) (lf 9150548925446248644652) (lf 14161191059) (lf 14161191059)) (node (lf 516153) (lf 1157536166049300518) (lf 516153) (lf 516153)) (node (lf 14832853195) (lf 945847186716147734) (lf 14832853195) (lf 14832853195)) (lf 2105585)) (node (node (lf 52231030431767) (lf 9298276005921082507318) (lf 52231030431767) (lf 52231030431767)) (node (lf 15638012103) (lf 1044950573076250706) (lf 15638012103) (lf 15638012103)) (node (lf 1712289) (lf 7453376409769309945894) (lf 1712289) (lf 1712289)) (lf 3424633)) (node (node (lf 7449468943) (lf 9371909873022863589454) (lf 7449468943) (lf 7449468943)) (node (lf 122609439694991) (lf 9002893890470824935436) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584211049) (lf 8781695121958818873412) (lf 7584211049) (lf 7584211049)) (lf 6346382606463792283672))) (node (node (node (lf 13624270987) (lf 7896107275837910876200) (lf 13624270987) (lf 13624270987)) (node (lf 16711622837) (lf 1157562552718147598) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 891794094777614356) (lf 1761367) (lf 1761367)) (lf 68177976049722)) (node (node (lf 810733705035423890) (lf 9298077843139431333934) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 2105521) (lf 141300532297778) (lf 2105521) (lf 2105521)) (node (lf 8389369941) (lf 909834881834975254) (lf 8389369941) (lf 8389369941)) (lf 3490073)) (node (node (lf 15369412777) (lf 9371909862027747311674) (lf 15369412777) (lf 15369412777)) (node (lf 129206509478091) (lf 1157560360137310318) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642313) (lf 9003083055948826001446) (lf 66528037642313) (lf 66528037642313)) (lf 963877532842246168)) (node (node (lf 7583703087) (lf 9298239994716249522262) (lf 7583703087) (lf 7583703087)) (node (lf 7583965261) (lf 666610813532012558) (lf 7583965261) (lf 7583965261)) (node (lf 16846348531) (lf 9076743949046417866822) (lf 16846348531) (lf 16846348531)) (lf 9150503878454858579992))) (node (node (node (lf 112710479126669) (lf 9150566937645734903848) (lf 112710479126669) (lf 112710479126669)) (node (lf 8389107771) (lf 91268122460182) (lf 8389107771) (lf 8389107771)) (node (lf 9076798002144061571270) (lf 9076545763175022510100) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 114852675792889672658288700)) (node (node (lf 10330573028833030774804) (lf 9297996781644673400884) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8412670172896167502018) (lf 945863679390810145) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523604059) (lf 1071967769371164694) (lf 8523604059) (lf 8523604059)) (lf 3375425)) (node (node (lf 1333096279248805926) (lf 9150512912042392404040) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 114912724082885) (lf 666609714020384780) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117020815994978472) (lf 1044943972181000242) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 5756068777307456864272)) (node (node (lf 31889461510195) (lf 141302814277665) (lf 31889461510195) (lf 31889461510195)) (node (lf 49483795300435) (lf 1125977980355657742) (lf 49483795300435) (lf 49483795300435)) (lf 139104933028021) (lf 7600842270470639566876))) (node (node (node (lf 113810124972175) (lf 7527109346167288709164) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228341791) (lf 130849265950742) (lf 4228341791) (lf 4228341791)) (node (lf 14564384921) (lf 7453376399873705295892) (lf 14564384921) (lf 14564384921)) (lf 140204578889967)) (node (node (lf 981886983952629906) (lf 9297996782744185028662) (lf 981886983952629906) (lf 981886983952629906)) (node (lf 44535120453701) (lf 945864778902454305) (lf 44535120453701) (lf 44535120453701)) (node (lf 761937) (lf 1126035154961088534) (lf 761937) (lf 761937)) (lf 3473755)) (node (node (lf 376876) (lf 8855392030659290234956) (lf 376876) (lf 376876)) (node (lf 52232104534087) (lf 8560036924712169029644) (lf 52232104534087) (lf 52232104534087)) (node (lf 69826572574767) (lf 7748524331441874059332) (lf 69826572574767) (lf 69826572574767)) (lf 7822230214356251344912)) (node (node (lf 1499191) (lf 1157536164304470028) (lf 1499191) (lf 1499191)) (node (lf 48933972369477) (lf 1125977980355887118) (lf 48933972369477) (lf 48933972369477)) (lf 65978684325942) (lf 9298239962830412316700)))) (node (node (node (node (lf 13490135185) (lf 7600842277067709333544) (lf 13490135185) (lf 13490135185)) (node (lf 1515577) (lf 1157533965415399438) (lf 1515577) (lf 1515577)) (node (lf 119311307415701) (lf 9002956941965119864846) (lf 119311307415701) (lf 119311307415701)) (lf 113643749955257345633878072)) (node (node (lf 46731190542357) (lf 9150666019036560490540) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564857) (lf 1044926381672955942) (lf 1564857) (lf 1564857)) (node (lf 14967070923) (lf 1107976775717404694) (lf 14967070923) (lf 14967070923)) (lf 3514795)) (node (node (lf 14966579343) (lf 9371846811632964010042) (lf 14966579343) (lf 14966579343)) (node (lf 14564270277) (lf 1098993768604794962) (lf 14564270277) (lf 14564270277)) (node (lf 1876163) (lf 9002902911963730853926) (lf 1876163) (lf 1876163)) (lf 3375485)) (node (node (lf 131403519221903) (lf 9298276019115222040654) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405532684431) (lf 8560181039900245147660) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584161841) (lf 9003083072441500418116) (lf 7584161841) (lf 7584161841)) (lf 9371648634557661675544))) (node (node (node (lf 42333143965709) (lf 7822338313941447966760) (lf 42333143965709) (lf 42333143965709)) (node (lf 1531963) (lf 882794047583322132) (lf 1531963) (lf 1531963)) (node (lf 65426781003847) (lf 1071938082556788756) (lf 65426781003847) (lf 65426781003847)) (lf 9372081034555501134042)) (node (node (lf 2080579607) (lf 9298086850338686091310) (lf 2080579607) (lf 2080579607)) (node (lf 1630403) (lf 115459526115378) (lf 1630403) (lf 1630403)) (node (lf 8389369885) (lf 1098986069003108374) (lf 8389369885) (lf 8389369885)) (lf 3473693)) (node (node (lf 15302295720) (lf 9150666026733141884986) (lf 15302295720) (lf 15302295720)) (node (lf 8043708269824413548682) (lf 1157562559697469558) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 65978214719560) (lf 9224471006431507546150) (lf 65978214719560) (lf 65978214719560)) (lf 954870335063883822)) (node (node (lf 7583703057) (lf 9150666044325327929434) (lf 7583703057) (lf 7583703057)) (node (lf 14027448525) (lf 8559955861018387841038) (lf 14027448525) (lf 14027448525)) (node (lf 2007157) (lf 9003083073541012045894) (lf 2007157) (lf 2007157)) (lf 9150666008041444212760))) (node (node (node (lf 918820095555379338) (lf 9372026945722454507560) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8389107741) (lf 8657453078) (lf 8389107741) (lf 8389107741)) (node (lf 1108007568621101254) (lf 909808493555761172) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 1153060609204125884)) (node (node (lf 14698143901) (lf 9150503893848021368884) (lf 14698143901) (lf 14698143901)) (node (lf 1026937276964839618) (lf 1157552660737228868) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8523604047) (lf 1044950569250865174) (lf 8523604047) (lf 8523604047)) (lf 3506497)) (node (node (lf 12416524455) (lf 9298113886230101524552) (lf 12416524455) (lf 12416524455)) (node (lf 121509793849485) (lf 747674506507763724) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846250187) (lf 1126008766681628722) (lf 16846250187) (lf 16846250187)) (lf 5829873768000938803216)) (node (node (lf 1482805) (lf 141304022384673) (lf 1482805) (lf 1482805)) (node (lf 120410953392339) (lf 7748380186566983991310) (lf 120410953392339) (lf 120410953392339)) (lf 9298276040563618382004) (lf 9371765730346996776988))) (node (node (node (lf 927837190414786698) (lf 7896107278036934131756) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8523341871) (lf 141303619682326) (lf 8523341871) (lf 8523341871)) (node (lf 16711885001) (lf 9076689878363098628116) (lf 16711885001) (lf 16711885001)) (lf 140204578824383)) (node (node (lf 1286173) (lf 9371864823832450269238) (lf 1286173) (lf 1286173)) (node (lf 57730333745221) (lf 1157555959406379078) (lf 57730333745221) (lf 57730333745221)) (node (lf 1827033) (lf 945847186716246054) (lf 1827033) (lf 1827033)) (lf 3440993)) (node (node (lf 401453) (lf 8855401037858544992332) (lf 401453) (lf 401453)) (node (lf 61028197556239) (lf 9224119711366920847372) (lf 61028197556239) (lf 61028197556239)) (node (lf 69276749652014) (lf 9076689904751377694788) (lf 69276749652014) (lf 69276749652014)) (lf 7600977371862391160848)) (node (node (lf 65424767508503) (lf 1157555955514064908) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327672045651) (lf 8560172033800502018062) (lf 64327672045651) (lf 64327672045651)) (lf 135805995245751) (lf 7527046288075924013086)))) (node (node (node (node (lf 13423018128) (lf 9150404808059149271080) (lf 13423018128) (lf 13423018128)) (node (lf 8120639529) (lf 1157540562485264398) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206549) (lf 9076842997451894620174) (lf 134705007206549) (lf 134705007206549)) (lf 9445854497302812229816)) (node (node (lf 46182978256917) (lf 9372080991117006307372) (lf 46182978256917) (lf 46182978256917)) (node (lf 1548473) (lf 1157559255793827878) (lf 1548473) (lf 1548473)) (node (lf 16846119123) (lf 111055640870934) (lf 16846119123) (lf 16846119123)) (lf 3408145)) (node (node (lf 270361) (lf 9371864826031473524794) (lf 270361) (lf 270361)) (node (lf 8560262142083443769540) (lf 1157562557281550418) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 133056612303042) (lf 8781559997477323096102) (lf 133056612303042) (lf 133056612303042)) (lf 3359103)) (node (node (lf 855780697969049742) (lf 9298239993616737894484) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8781587041621250719886) (lf 9224263826554996965388) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192074417) (lf 9224480030123436720196) (lf 132507192074417) (lf 132507192074417)) (lf 7527028270378879615000))) (node (node (node (lf 41784394776589) (lf 9371864816135868874792) (lf 41784394776589) (lf 41784394776589)) (node (lf 8254873651) (lf 1157540562887917588) (lf 8254873651) (lf 8254873651)) (node (lf 65426780905495) (lf 747678905359712276) (lf 65426780905495) (lf 65426780905495)) (lf 9298289549712696230074)) (node (node (lf 47832447000599) (lf 9150666020136072118318) (lf 47832447000599) (lf 47832447000599)) (node (lf 46734412161093) (lf 141302814277682) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 945864778902454294) (lf 14832804045) (lf 14832804045)) (lf 3506473)) (node (node (lf 3691372583) (lf 9372062984415078187066) (lf 3691372583) (lf 3691372583)) (node (lf 1679437) (lf 7231763265011608305676) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 945863679390810162) (lf 132506789388489) (lf 132506789388489)) (lf 954870335869190202)) (node (node (lf 16174686383) (lf 9372063002007264231514) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 882783596853772302) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 9002956974950468698186) (lf 68727329169461) (lf 68727329169461)) (lf 6346391615862070296604))) (node (node (node (lf 1171471) (lf 7527055302971760164908) (lf 1171471) (lf 1171471)) (node (lf 12685058221) (lf 108856349040662) (lf 12685058221) (lf 12685058221)) (node (lf 5973385289) (lf 1098959680723894292) (lf 5973385289) (lf 5973385289)) (lf 69827243663455)) (node (node (lf 14698127499) (lf 9150539922645040398388) (lf 14698127499) (lf 14698127499)) (node (lf 5839069255) (lf 1098986069003108385) (lf 5839069255) (lf 5839069255)) (node (lf 14967070879) (lf 1126015363751493654) (lf 14967070879) (lf 14967070879)) (lf 3490121)) (node (node (lf 12416524455) (lf 9150666034429723279432) (lf 12416524455) (lf 12416524455)) (node (lf 8117504253868195217548) (lf 945832893064855564) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7583932461) (lf 1126010965704917042) (lf 7583932461) (lf 7583932461)) (lf 6346391609265000529936)) (node (node (lf 11363716799950966136882) (lf 88520081457164) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 133605361377491) (lf 882783596854001678) (lf 133605361377491) (lf 133605361377491)) (lf 2023543) (lf 9371846795140289593372))) (node (node (node (lf 82209907429036952849072140) (lf 7896125292435443646508) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819325087) (lf 882796790993436705) (lf 12819325087) (lf 12819325087)) (node (lf 51133398278219) (lf 8781695095570539806740) (lf 51133398278219) (lf 51133398278219)) (lf 2105473)) (node (node (lf 10478164998020239958028) (lf 8855401025763917086774) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 114912455614661) (lf 1157560357452955718) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810649) (lf 7305793449980110340134) (lf 1810649) (lf 1810649)) (lf 3539297)) (node (node (lf 12684992653) (lf 9150666036628746534988) (lf 12684992653) (lf 12684992653)) (node (lf 131405666967755) (lf 945832893065084940) (lf 131405666967755) (lf 131405666967755)) (node (lf 131407411798191) (lf 8781560013969997512772) (lf 131407411798191) (lf 131407411798191)) (lf 9371900831738748370960)) (node (node (lf 65424633258023) (lf 1125988426924900364) (lf 65424633258023) (lf 65424633258023)) (node (lf 48933972254741) (lf 9224254820455253835790) (lf 48933972254741) (lf 48933972254741)) (lf 1117028513516011702) (lf 9297978755151535980574))))))
set_option maxRecDepth 524288 in
private def p30009 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa4c02f810b0232201a760c467019d3afe46c812b1d7b15744424eb38a4a3ac6347868d02b6152a757c1690a953ab615282af0d121a3c4c1868b131215740c088849d5707442f283d09d2f16b458886890e8607ac52085cb1d7225d41fd8ad69ca720fc298854b1645386e048842692273a0448f4911819e2436359871b0d5123f634a870291eb011400348cb855e0a94003812b004201140c0486d8d1e1a342a5801b0a912086347868d16461f5e0b485508f571a3434485fc8ee3185c17e87130bbb1c1436e45d78bba14542eb473d8d1e1a2c3448913121a386c344868f121a1a2c4898ead0d121cf43d5811f0d1e2434410803300a601443eb8771036e3aac34f86910d663aca410c6890d1a2444345891310da16ec465873d0f560884347890d1d2e23d42978465076214342818367057a04ac17e88210dc206d40a988f78d321b02436c6890d1a244439e87ab04421a3c4868e9711ea14bc23283b10d16244c33f850d0a06185c2ad871311ee1a5436e82fd11fa0af41b3473d8e7a1a24347890d0d1a244474b88f50a5e119434589130cfe3abc43680930156232c128821b0c2e1c343488e529d5f1cf4344868d12221a2c48985bb119602ac43648fd80661a24347890d0d1a244474b88f50a5e11941d8867f0442185c387869311fa047c35087d7009a1dc40db808291fb00cc344868f121a1a344888e9711ea14bc232868b12263abc2ad877100a223da436c50905620aac068473d8d121a3c486868d12223a5c47a852f0d16244c39e88fd0b7221b416a8e4f0a4e2c8a436c68911fa140c28686890d16244c347890d1d2e23d42ad88f706ce00cc1ae802b0d1a2444297873d0a120ac4155855d10da014402987710fae3ac4110821b0f56232c00380a101a13ae629382d69d6b00ac0034eaf8d161a244898257096e048434689110cfe3aba758c68b0d12244c12b84b702421a34488867f0b721184757c6171d721c3274bc6890d1e243434589131d5a1a24347890d0d1a24447578531104200643b8801b0f563ac475a8e969d7700c40034eb58d121a3c48683b5023e1a2c489803301061a7c34886b31d661f5c0298e1a9d671a2c3448913096e095c07f4eaf8d121a3c486868b12261434281855d0ab621b447b8eb31d6a3abc1b3803300a2014c3b887d7024206dc25b82571d561a7c75cc6910d6603fa759c6890d1a3acc4884eb78096001a75ac6890d1a244447e84610d16244c2dc867f0c2e1c4c34a86bd0e1e1a4c350868f121a156c47b855d10da14342818eb11d560d9c16583191646054c2ee812b10413aae01980510ee204847554eb3843e0884410801b0f553ac60da81b7104200643b84eaf8d121a3c486868b12260b24756c55b11ed3aae1da80829d531c34753c71b0e313a962a48b229d4716b428f4ea1948e181c5204e9f957e08fc5934e9d966a08fc5614e9b9c7e1c3274cc50305620a9404681089d2f1a24347890d0d16244c15782a50aba06044364e958122001a749cb0106e22cc24bdc68f0d1a25ec2ad89b69d23091c07a4e698d1e1a343448e690b053a3e1a283289d1b0244745c02d000d3a260ba816e9d0f1a2427385109d0b1a1422e84cb09e53a0e15b82ea9cc313ec3448e609d03037406c80069cff00a402c4e7d89e619a472886f29cf70aec2284e538d8e0782124c21b0d0a09243168e529cf3149409b4e778372060273ac029000d03c6238842681df03c400080ee8b4f1a3c1e285a693d3279c4f482b29ce71a3c2d34e71897212ec16b4e6f865a0e72736c6d1052539ae2c785789cd314642fd4e67856a0b52729c6691ca60a4a732c5a90bf9398e15b80069cc30e741d185550b09397e2ac851e9cbb00a402a4e5b8b5e17ea72cc6990dfd395e349870e8df713cc359871b0de91a5e34b86fb09e5395627b839c9ca71b3c728c7210e3d393e29182d49c9b16bc28f4e4b8a560d72724c52b0a3d10d621a843309e5391e33786028d931c843644e458aa6147a721c2b705c919b6340866c9c831a0c25b829302021b4471fc71b0d6538f6343859b05261c0c38286d49c771a0c34385649c7313cc37587210de538de294851e8dd31c8437446e38e421b8a71ac1eb027138ce347868b0d12266c2b78992915f1a2c43288ae9c630abc14e8555034138be28682b1055e01440454e2d8b62380a715c18902e53886347868d1c4138a61b9832a9c4f0bb417982d315cd38962d585d29c471a3c34685330a6a2422710c5330a6a26b270fc5531c3b1a3c344858294b3081452c4e1b8aba21b270cc33f058d385e15c835505ad38561fc83d29c27029c0034e11885e0f52707c18b02dd38361fc82c69c1717841ea4e0996660fe45734e0780262bb2702cb2f06e22bfa701c68d0d120aac14e8e01841617f26ffc099148937f61a483289bf707f453c4df9811e001a6fbc1ff03a937d6346868b0826174a6f9c1dd03a537c601380769bdf0cfc1944ded8bce231a6f0c5e513312196347868b1bc221926f5c343065137a63468689089617ea6f3c027010a01da6f2cb2f03fe2b026f1ca171bbe27b26f0c68f0d16157c2b088c090cb21942ad88629bbf146c6eec027000d2286346868b114222d42dd88b69bb711442fd4dd9801e004c5314dd7803e02141b14dd5831629ca6e9c18b02e537460c58b209b9f143428482e3063d) (q (ReplayFast.packedGroup 6 0x2b6344868f1da6215c11e8811042604ec34689c51d8e1ee41108467023e0aac15281ed0126033c76b86ad015a1a5444c86bd0362053a38ccec7004502b6109868f0d1205242ef8093047a204434689c51d8e1ee4233811f0d16271c3a5867f026202b405d89b10bee147c38c89a10b723b0a38cc2130d1e1a240a3809310ae1a344e28ec70f72088423380330e96029c38c80070afe011402589950f0e03541d381b31d9d02b634586890d1e271c53b864b01593b5e155829d041e1cf405c8a7714da181c53c4ed5841e177c7614ed382b2084a732c68d0d12399274dc68d0d16103c369c5ad0ba51aae14980cd0da61c44355423d85560a7411e820f00521a24347874b1d36001a766c68d0d1614242818699084a175a74dc6890d1e1d2c01488c30bbe1a344e28ec70f720884233811f00661a2c4e3867f01a602443f88699096e095c2db80ff1d36184a11ec0290d121a3c76387b90e961a3411e85fd0b5216c434c88c3811a001a34cc68b0d121a3c4e3868d138a142428182ab054a07b42138698847b1cf401486890d1e1d2c11e80068f571fc425b809512c62434065423d8d121a3434789c50a1213ec11e85e513620244229423d8d121a3c76387b90a1213ec0488a7908a63b4a109c6890d1e3b1c3dc874b05560a944618029000e023411e81ed0d1e1a3434586890a1213ec155829d0a52084c10585d30e7a02fc4d883d90f56114a11ec68f0d1a1a2c34488e9047a14a410985d4847b1a2c344868f138e1a344e285bb0479084e34786890a1213ec155829d0b5216b410984531d993b4e05f89b08d33268434c88e89da3148c2a448c39da2294434786891da6281c76a88c31baa0e5c2c44ed594a23b4c50386890d1e1d2c157829d03420e5c17385831c620c14533850d0a0629741ae834301a93b4e3478689055e0a7402f8189033e230a768cdd914a1398634786890a1a39842c44ecf823e033c04186ab0e221a82766c9b1017e1cf2056c0930d121a3434789c51d8e1ee41108467023e00cc34589c714ee032c2dc85bb0d5226844748691015a1acc4b187f09d971a2c344868f138e1a344e285b90b76268405588e89d93063c54e4ec78d1e1a243a58029000e0ac41558509011a034237dc11d09a21bec07f4ec58a1a140c018835e9d87088430980cf0e2a3afe37e86ae9d7b0bcc573843715a93aae74b8ea505e637466e88a989d4b2a2c0c58af69d2f2b740c58a829ca700bc0034e418d1e1a240cd85849bff2bd45828371164137ee0468e8a92c7095c08048858d1e1a241d783a7132908f65618a9f05560a7453b820b0479201e3478689100e14bc44248078d1e1a244038962930f1a5435149838e421aea4bec50909f6023c2284413882625d6345868d03d6175a4a5c0cf121a040248fc1ef0be1104e46c84130b96244e0ac883e8fc71a3434485a90bf61dee21783d08827104c06a87e30e7a244c2d4850909f61dea489c7e30e7a104c06a850909f61eac3bdc4530ef52366346868b03d614a42ea47e385560a74105477b8e861a3c34686890fc51b46347868b0d121b443bd89c6916312141ea48858a6a215a41fc529026d20d657383431615201e29888348fc71ecc2ad89c50bca26c23d9c68d0d161a244e485e513690bc6345868909f60a741588119102a1a344e4867f0a1a142418f8a2115ae2bd45368969021a0bc427986171cae1bda3bdc55f113d1b4634786890da11d0e5628dfb15411b462ad856111311b1e155829d041d1a662dd8dfe8d270c64169423d83fa1cf20f0c6990d4d0356344868b13121a3c4c18ebd03c20354346868f0262152c3468689130e1a3c4c180d5107e14c411e8abf0d120a9414e8b27048e08fc48f423d8d1a1a244c3868f1306035441f8531047a078474b81310e86147c2a98b211d12060c368423d83c204c475681d70d1a1a244c3868f1306035441f85310e861a2c4c4823d0b7225d434986450c9a2c9c36388b10e32154c28f85af0b662afc5928eab16211c6615782ab054a0a740d28027000e029c0f646c78d1a1a244c3868f1306035441f853103061b1c2a98b210da3062c0a38a988d8f060c3468689130e1a3c4c180d5107e14c44e781e1036a087c75680330d16262415582a50b0a2c840f6818d012602b472087e28d3f18e411b81708d271a340f081310d1e03542a5423d83c204c43468689130e1a3c4c180d51ca507863468689130e1a3c4c180d5107e14c4345898911b204dc2dd85290a4a2c8a06ac6890e861a344c3868b13121a3c4c1867f01aa252c232852f0aba2214095812d11b20b4c2dd82510436185c38686910d8e07840498ea503bf1a3434585090a0617542eb85ad08490356344868b13121a3c4c18ebf0d12006c3d980190ef61a344c3868b131216ec3468689130e086c345898904a21a3c4c181b702423ab43a1867f05560a74233869f012a1f8c01486d10d221b1c38c81df01aa0a4c36986930e1e184c2ef8e81123e0734107873c81ab1a2434589890cfe244c40380d501ae247c4be823d0952193a489c6890e8609bc48946d18d1a1a244c3821b0d162624128868f130606dc09087430cfe1b441498e81000e247c069826f100d1a7e3468689130e119c10d868b131209443478983076a06dc0908ead006619fc27d82b1053a078436386910d3e1aa4368807f0196) (ReplayFast.packedGroup 6 0x1a2c344868d139202b433f850909f618443de8467086a14c442e80190f1606dc1da89a10c26177c22789b5087a262416489a5012e28fc4ba8a3a887b047425a803701061a9c35186db0e0a1bfc35684f3087a03324d0c0ad076a06dc34586890d1a2724233811d0e1e1c5438886fd0d421abc04180cf006e025c4c482c9134910d634586890d1a272430887bd08ce0c143d9811d082616dc056867f0a1213ec5208b110c2e025c3878715134a1c4437e82c90dee1abc4c480cd075e12d421a899588a226d2308c3050f66047429485b70d161a2434689c9015a19fc00b801b0f1621740db83b50a622c4457a8975164a18442d4870f0ba61c4416486a1131200dc04149758d161a2428484fb0bbe10dc22789b48e971a2c34487f50a52104c2db868d139202b433f81d70436077c15e874b0f7a1dc44ba89688ee30ec429784650ee125d600d883e8e9714a4346868b03ae17542d4841303be1ecc2eb8689139202b404a8a410a5e25a4164874b1311258e0148e9492971a2c34480ad0abe2622488ca4115ae0fec5884857962229b421c89b488271bec42b84130a1a140c4ba842106cd2216050800690af1a24345841300961c663a688c28df714a471a469b8d161a2434689c90a1213ec155829d08a6083c4da873d0bca030453c46998052230a348c2b70d32230c281850d0d22221434a82b70e321cf4155829d10ae083c2d486fb0d1a1a242fd85270d16174c164869b065e0d8a474c0ad0d161a242ae80350fe9226615b830505a5221634888848e331a4438c88858f661a5442bc50d104f140c1b347b38a4e3a6a38cc1ef1cca0ac4155850901a21a4405684fb08a6209c3d9855d0d1a1a2444e88930bca1c623d9c68b0d121ecc38c89b4904f02b434586890f4615743de48118b521f8c1f685d28fe31c7435cc6fd0d711ee62d4851e8f570c14011474b815a1a2c344850909f60ac4155829d08a60344107855b0e7a1ecc4da87bd0e3302fc53c46fb8a1a140c37d851e8e1b149c28f46fb8a4e0d9a373c2ab01a2007a359c0ad0d1a1a2449f8531104d1aa62c780ac8d230abc152818089972a6459281ff157d032e182801e815b02b4344868f01961fc474c874b080f1a6400340cb819602b428685030d660d8c75640cb8d161a2434789c704ae12dc34689c50a120ac415580cb1342132c3dc80d1011a101a265c461023a088404b86a8880f1a243478031080d032e3478689099626ec01880cb0d22127434786890e96142428184fb05620aac14e808d01ca0344212842710221ee429380b901761cf44d8820f08a217dc28f830506660b4a35ec1810d291a6e28484fb05ce1142265c0310d121a3c3a5850909f60ac414e869b099a13442658995102226c408c838b1d2a114234dc68b0d121a3c4e386bd127618ac34d46bd8d7a1b46152829d048d1a6e190868b0d121a3c4e38257096e047434689c50cfe0aac15284890dd61a6c358871701fa193c04985b70b7607b447446bd88fa0c84065868b0d121a3c4e38257096e047428484fb05620aac14e86250aae122431b86eb0b5e16cc34d820f08a61ac439e89b101fa02fc04980d10f711aa648880fc8d231a2434784078e96001a128c257096e193c75486128197094406586910dce1a2c344868f138e12dc056868d138a143428186bd06ce0af416489a10b72118435484068d7b0354359c0ad055e0a940c086d08d53025c35442d58a560b5234cc50d0a060abc152803103020d8c34ac6d101a90946344868f04a21a6434a88e9012a1aa63dc82b10556024c28480d08d331a3c344868d138a201c2a88a6c8d2b1a24347812b1132032c34886b30d161a2434789c704ae12dc08e817b01fd094606586910d661a2c344868f138e095c25b823d823a03f2065c6890d1e047434689c50d52032c3dc846704420332065c6890d1e032c474850905620aac0688ecb03d629da051c50905620aac05180d081971a24346868f138a1aa406587b90a120ac415580d10d161a2434789c70d1a27142dd81d7015a1d2c53b85d7082610840518ec5000d032e10d811d08ce025406540ad8d161a2434789c70d1a27140198ec70f72047c2338221015a23a434a87ab0d2a1a24347823d10223b1c3dc811f0e9600a47408251000e24ec38b80db04de1a6c4dd86bb09a20442128c68b0d121a3c4e3868d138a02b447485bb04a21d2c33f80291d02001c49d80db137612a4315864e8d2b1a2c344868f138e1a344e280ad11d216ec11e88111d8e1ee4110846700661d2c33f82ab053a02ec05c89b10e7a083c2ef85f70c261c3434886b30d2a1fc40148103000e024434c8ecd0a4e175234ac11f096e02544b142139d422912056c2131d6602b22e5c6ad0e0a1af2056c6951da63b1c00e80ad010a149c74d8ed30d121a3c3a58135009a38bc3f880d51d72172c34586890d1e271c12b84b7047a2044109868d138a3b1c3dc846700661d2c33f850309f60abc14e81470a3e06942aa85530afe128c44286fb13751a5676987190d121a3c109868d138a3b1c3dc822108ce00cc34589c70e9614342848503055e0a7418f801d010a05240a380ad0b6e1a542948135008a01340d280070fe212dc12b8787012e26842e584250a3e0f642bf8e828f0f047c4a546958d121a3434789c51d8e1ee4233811f0cfe0aac14e80931da9))) (q (q (ReplayFast.packedGroup 6 0x24c34689c9015a19fc0c8856b0b361c0c38487050db61ab4360815310ba006c3de82211d81054e10f81528323010c158830f055e0a740c88159034a051a0c8cb2114421a2c34482af053a064454c42b180860b6407c868b0d121a344e480ad0cfe0abc14e8969076214bc23282fb10421b7c37e87070e1e2884158878b004206dc0ac859b153215ac0c8c1910ee10ac6387868b0d1225a4109874d05621434157808b080e100429582d505a6011c0288e1302711006056868b0d121a344e4852f01f214242818ad7084610044d244078d161a24109874d011e39d2200c0ad0d161a2434689c90a5e1d3415f83f913122c440238df88427010c07c868b0d121a344e4874d015a0ac428682af05560a94109878b011610044b4852f1042101c29582d300a2104e0f68138880303e434586890d1a27240568305061e0064203885d0a622c8a109c04301f21a2c344868d139202b415885090a060a9410981090fea1004182830f085a101c4d28b23148a27ec04d8531006a23ac42e812b113d1006158807b0a121b9a109c0ad076a06dc090804305b21a2c344868d139200cc04186a70d461b6c38286ff0dc21ab410989690a5e119417d4213808603e434586890d1a2724056867f0562142428184fb053a0c14187842d134a1184109840714522c8c572853108022174279801b0f7a088420980cc880f1a2c344868d139203e42848503085a269415582a5080716f417ec1ed11d5084e5228a3904260fe451f81a78b6237a207dc3550056015a04ac467076a06dc090852f01060bf435386db0dc1010e34586890d1a27243a680ad0562142427d829d008614bc298896910ba06d400d80190f7a1e2c08f822108ce0ed404a80831d9e1a9435386a30dfa1b6c38286d70dfe1ab40668119102a02ec4da845112c61a2c34484fb053a0ac408c8815012619fc28182a513b60424085810d0fea0a4c07d84f2812b1a2434580ad0d1a2724021852f12d214c442e80190f16006c3de850d0a1214b418f82b10a060a9401981a7012604243fa8035012a227c09588ea834f00cc34586890d1a272407c874d04a61fd44748037113e262409582c911d6069c4d285bd1489094e74c8406834f02c474c80b480871a2c344868d1392100c21e8403036a185418c84ef0d121a2c021878b0242069c37e86a50102020c12987090db61b040a9816910b9094e01980ad0d161a2433f850d0a06166c37b89b11595069e344868b00861e2c2018615063213bc0da868d139202b433f86bf0e0e166c2b581a70276058442e8151843e0542021c4030c2a0c640da868b0d121a344e482b10a1a0abc0458019002e21743de821f023e119c2588043134a252c44f804d0fea025c06786af0dfa1afc0a940438d121a2c25889890d1a2724233803301f21d342848503085a108c049808f000e010c02287f5113e12d4129878689631a2c344868d1392119c01980f90e9a1424281804700a2013c003889f0fea094c25889a5085a023c21144b1812e12c43c344ef81f21a2c344868d139202b4158850d0a12140c15784f109de0ed41d7878b1312022c00c801700a2013c019885d0f7a227c3fa821f04a61e1c04b870a8c2b100c0da80ad0d161a2433f82b10a1a142427d82af14420c7c57a86f70c2a166c1da83ab075e1e2c4cd898901160d541ce46158d161a2438187050c2a1ef4158850905561b7406846158d5a1c4c4e78af50d161a2434689c90cfe142427d822108ce185406685df087e1a420dac0ad0d161a240da81b710ba00643c546f78d161a2428684fb0ad60de41d1899a834f143427d82af053a069a201c68b0d1225a407c82b109f60a7408c88150dee1ef43878b231442100c536470f8d1e1a343eb4403821a100a37bc2b10d1e1a3428482ab01a21f5c36ec68b0d1213ec3a6850d14422bd4046800700621d2a201c11b0d161a2434689c908ca02b429783b101f219fc284850309f6088405d89b508ae177c30a870f0e261c5438887050dfa1bdc36e86af09e60bf40678403057a1c2e049842d1349069e1d181a70e151dc60d388c88e972c141ce837313351c2e3458689133602b446485710d161a244cd868f119216240328a248d3706dc1da807e88270464086881481f303e4294868d0d1e104c385869b02d20072385c0f90a5221b234dc0190a951a4622b89b482231a3408844358b5217ea209c68d01f214a4088c68f0a9103e615284130a060ac407c8109005214a42db868b0d121a344e4874d015a19fc28484fb0556001c740809101a6036c4a088151382034434d826f023613443de85df0b52088423386130ba61c2c2128721057a1aec3b8811112d202ec182899485e32bd45368439162103e621a86890d161d2c475868d13921d34056850d0a1203e4297853112d2217418f80190d2239d4000812b00a903e63458689086a104c3a6897512c61a2c344868d1392268411087f5023a16dc209843512ea2b5c520874d0a1a142434889f5063e2bd404880f912d20bbc74582f093630d341b3898893431a2c34484130c230ac428482ab0c2125d634586890a12140c2128911134910d6344868b082616dc34689c9015a19fc158850905560af421a89690ee20884308c0d10f7910d6344868b0fea1a2c344868d139210d421ec21f0442217400d87bc886b0c143d984130b6e) (ReplayFast.packedGroup 6 0x16341b485868db30a4c2798e590db123ce2f883d50cb211f4479471f8cb211f424086410cd608dc38f81710e4205e4367c6cf05251b6e14986db0db123e6013808500b123ce2a9863d0c861594478c58d0b090bae15b82ea91db16342c342eb872e0baa475c08500e91a960ea86a507a90e96242832a873f163c68941a9874a13e41cf41a383460a640d4476d8eda10f415848e99bca2a72361c7210d8523261a18aca917b00440068a0691770034507489f8d1a1a242fe81ef113d22d60068a2e915311f4195476d90aa1a34344876c8d53196c35448a3903a0dc450d489f83aa18b41ea485d9c5a2172436c0ad0d1e1a2c436487b8c8a2c8a436c9210c52264a431caf715fe2bd458088530cb602b2430c68b0d1212842d7863690bb1a34344850909f60aac14e820b10b7114430046e78b7e26ca166c50d0a120b3418f46c18dce1b0242bc50d0a120b2c18f474b8e962a8a42ac68d0d1221546f0873c90ab17842f388fa90a7163c57b484f8c0e17ba426c6450b811b7634786dd109a14d4298894c909b1a3c34689910a66253a373c6e70d5d212e24e833c90931a2c344849b0c6d1b9e2f386e6902f1a3c3468817116a14c4459476d8eda263a421c70b165d1b76347868d0db920c62508636903f2c0440f8b369037206c550482195ea2c9421b8b108f0f1a343c3481d9042207457b482f8a622c9a3c3c787109e14bc418482b8d1e1a2c459855d116d209e0c48ec890372a2c21b8a928d5f1a34357881a90430ddc1bc8aec903f10dc58f470b95ee10dc58a46af8d1a1c2c71086ae903b0dcc583474389f6142422b868d15ee2c8456e82f30e86206e385895b0a6220ba40ac68d0d1202b44df853110a5201e28184fb0122128a349c6930c5a1a2c39e86930c52241a3fac29d055608345988a9d165e2b0458381ff0fea024458a47f58e7a1a342428e0b12091f5e347868b015a26e431489308f7b11f41ea478b8c8a18ba353c68b0d121a9c316892f0c4e24b2318c65b0c611a56585865b0d291a9e34586890d4e24a23c3c68f0d1a25744db853510991d2e56381fd14f51d0e597843f14e51c46388874b15fd1c463a187108eef1c0c3004771933222d42b789908edb23e42f1898c8e9b1a3c34689ad0bc623fa3a5caf30876298a3a1c437087e29aa385c68f0e151c660c181728e270da40c185888def1bdc5288743040229f2351c68f0d1a1a2c3514711963610e453c470f95ea0044536470b909238844ac46c18d1a1a2405688070d8214cc4b347079602004453d4705887a1a3c34489210ade2492381c1ef03a91b9e347868d0dce388c478853111e51bde3a181ff14b11b9e347868d103a207c297881a8dc322a431488c08dbf189c19546dd9082210c297882a8d831a34344880710b51af60fe81d485631a3434482b10d7a178c2f088a28d7b1a2434682b10e7a179445e46bb965e062c55046af8a5e212a356cb3316361ecc57346a7935218a44d546a58bce18c2351c9c310aa14d44b046938d161cf4476862711dd18b6316862b00851a4602b80d300e518560098aa28c23218c2b688608b971a242e588888ba306240b745cb8a1a0c8428183630d1e21ec44388610ade12d22e4c55d1239166e19f832689e3381c54744ef85e60b0a268c17b13ed12d61a489f689630d24500443d8ae615c405644078eda1ddc03487608807056454e40e98d161a2431c80e90c6d100606a868f0d1625ac2b6887b0aba25b217ec5c90ba2147a17dc1c301150ac64528ded117509be2bb85310bd5094e1db8e6e84270efc25d8510836b1a1c2cd4111878e022a084c125021103f60e1818081f3148c3494081844e0202067c46b09c20ee42884099823a093407e408188de0342021c0cf0102010c013868b0d121c62040c043004e017c34586890e9a02b404280070f16026409081b7076a02043fa869d1d02034c06d8721128220544e086bb04de13440894099813203e434586890a12140c21689a50222025c30841118d161a2407c85090132140c21689a50d1a272415582a508062912067c2af054a1af428688270133026418c80990a46044204cc04300be03e434586890d1a272405682ab054a084c4d2846104a614bc298896910ba006400d81b50f161ef409083b50102088435187050d5a033c049809905f9094e12982b10d161a243a68af505f62904200800685f71a243458213134a1a344e480f9164616f447582ab054a024c0f6421385620bec10982530d161a243a6800684272bd4345868904262904200c08f12fa215a109c0f916461a2c34482ab054a024c10942fb84a6010c02f80f90d161a2434689c90e9a02b428485030a5e14c44b4885d059200640da801b1312001c3c587bd075e0484110846701021a9c35186db0e0a1bfc35680cf0126109c1ec83dd136a27042538e8485631a2c344830501f21d34284850304a60b5400388c31c35094e0168042842707b455f81dd11d50646347868d06063b420a9ca291442181c51540438426024c34586890d1a272405682b1036a010c00c801710ba1ef4298821f02a6047c23385cb019d010e1588043060a13bc0da821301261a2c344868d139202b43c581910a62217400d87bd0442119c76780330d161a243a6850d0a06094c1b387f5006e26220c8c6890d161e2c09082b100860c1427781b50426)) (q (ReplayFast.packedGroup 6 0x31fa768cead034a0a04767c15902913b362948ecb9d8e3b260ba89689d8f2914756c159028d29461a18e0c92230fb41e848f394a22a5c4888a510aa623cc0ba8e0707a2066c7628ead064e0d0c6b8800d17ed3ab676383f91d5a35c2763cdb506e63072762c52b12d3056409a49118aa624c4002870d14a225a44884ead86e62fda121c2431d593aa62d585530c8218fc33b8653056539be0f28157107d24462a98931000a000c3868529138a0f2c47981751c0e0f441ea86fb026a04e40c1819908fa24440ab81e902e60acc11b812301e925a621b8d711d5225a2528ce6f14a13b0e19383691ce13b060ee81d09d7314ac09c4e6f887610bc7418369064e0cfc1a18e6f19653ab612282b29d530d241a18b97136a35c2750c47b01613a6e0f3813894a327141e585df14a239c274ac32706560d1c1a084810db129462f2836914a20c9a742c14b028e055c1074e718aa63a0c173846b0b4e114c33a858294a30adc19f83431cde36445278a509cdf14ac44c49c5832a2712732c52b1cb30d6c16b4e4f82b238de0eb81329c6b05644dd4e3386860fe41604e2f83ae074a716c3d103a20fb4711c1d70bb138862f485390cb216342af8e1b9146160a703c14b028e07bc2f886590b1616146fcc3bb1bd137d62f781ef0292053429e853905da157c6f6c8a305cd13b62f885ef0d0209c430582410d921b2c367872309da19aa6f4c1c91ce537961a183fb058d247e32c891e91e317ac29c865911e1378663a8699173523ce0b8816f046e060c4798cf983de052a54bc4370876330254ac34312d325a4163496d865610bc4b64a9388fa18fa536c19b028d298e17682c294b30e5c17348fb82de0c9c2b3818311f529461a4834317161a646334a4f87fa0f42525c14b148b060c0b74a3b83de28e60b981830295283e17689cf86d20b9a476c16f0ace060c47649c9867e0fb416849c787f60f424e2c15d028d27061a183269377060c0a349b5805226ae15a80068e1b0ad42d5870c8bcb154c15b89308b3317942cc49a584b606024bec3f907a11c7e31285ef0bd207ec0f9871e9097165c0bb85668bcb25f467d897d0bca0f441f68c93040207442f781d70c0a181c4258d2e93131a5c393497d8bca26244be8cf3132b0044643497d8bca26242a982b712622654193836919fa181c4be899985da0b9a4cac33f06860f441f6897519e1262631283d107aa0fb423e848108fe26544d283271312181c1f885ef0bd208040fd86810cd6322c525872706d61a5a4c4c3d507a20fb423e8995134a0c9c1b4847f0902154c4d5836b131232541008998931316ac29489891363074c0b881d702ea04e24c4c3d508fa08dc11c823b0e3618fc320820103e6190c32c8a4f149626224d5cc8b1a2e08042d581d5135308dc38d49a5867e0d0c4ba89a199fe266e0088c88932b0fb42a982b71262265419383691332080464a860707f225f464482ed05a926662a981d50be208dc32c863d0b06190c2c68562932b0cfc1a18975191234244c7c201109d26360f785ee9313158c2f485970c121b624bec5e90a6e19642c6858292eb14ac16b45e588761794649496d86d23a0a2f2c43b0bca321a4b4c3cd0651252e303890587fa17122f2c553087610dc217896903aa05cc2f2818319160adc482893106d232544a5832692d3154c21d8437046e322c15b8931192a181c4b4894b867e0d0c644852b05ae0b4c1f682ed129525a6194847d079a17042e28643039a18f432c85ea92cf0d0c163495d82f60d242b4495b8c0e252e2e0855b0a6d228e1b483268b3333e42cc894b07a20f542408a97152a18940ea81fb03e605c40e9817702f2228c36d85e90e5219aa4a7c2e1064e0bb419f82d28b33252c1ea847f090211f41e88599040232424a5c43b192125062df81d2926316ac71b492f8052023408180f28bdb0d241934599847208ec11b8d2b0aa62a5c54a862503a2228c2f686590cd6190431e87270e5216ac3218d2d03b20fc436d869702ee16642b248a383ae0fb430285bd1a5a212e2d585290bb11d361a182c28e4319642f4471b8be20f5432c847d0c811a0e23e88fe849309c412442518d06094237fc56b11451bf6018884a8df31d3405646178d0a185a07fc11d01fd040608e81008cd31a04334466b8d0219aa332c6810cc9199e340866680fb048403e46138d0a184a041c121010501fe090807e819b047c066464f8d06193a378c6fd0de11b9637e86e48ddb1c6c37646cb8e361b2a375c7210dd513ce37f84f28deb1be427946f38dea13ca36bc6f309e50a4e36b82928dab1b541494861856a3772089c11b02251a6e2ab886084a7137412942fb82520bea088c129022112ae090869a813312ac04c4929856a39c2492c2b51c9d248621e8e3285a70ad4169408b8252022a19cc2b90671046609181188b4b1a3c2d245a38d1e168a2d0c68f0b410b4615a82d085af0ad416b43e785760f9a1f2c2bb07c90f8e15d83e2859f0ad416742e9856e0ba2173c2b705cd0fa615d83e887d70aec1f5433d85720cf2068c12701a1241e2d68df4866f0ae419b433b85720cea32bc68b0cad188e34686228cfb1a2433e46218d1a188230fc68d0c3d19ee344867a8cf31a2433c46558d16195207cc2b501f102060938080920b154c172c2b70b0e0b942c682ed0a6d23fe321863e91f7) (ReplayFast.packedGroup 6 0xca41b4847d0b0e162c2cf859d0cea322c22c843b138e310c4618f8f06c21d027c2c02d056a1c344618f851a2d3c0e1a18f0319fd3e460468c429f1f1494497824302ce3e360f181369f17059c0f2c1e5107d3e261f68f8788fa0f4a17dc2b50e1a345c17d86991f0b322c7bd8c4285f7017c292816901f20c64010813507860bea625c08d18953e0e0468c4c9f030d241a18b691bba2f427bfc40512cd3df60468c4119123dee21d8a4e9ef305ec01f4f778a4a05a4187854c9eeb0f447b9c2ed085e0ba27b8c3270abe15e27b7c3690ae63db6741842f0be13dae30489990a6d3da61768f2e9ecf34447b2c011191d3d8e1a18f469ec30fb44b34f5f8b660fa41f3844309253d761c18f1e84bb190431b825d0cad3d6e13186569eb308a430f4f5785e61d327aac677041d3d4e74182e906d20bb4193855f0a6d3d4644c8305067e37b27a7c011196123c63038215828e052c0a681ef11e1084610a829704213d162d98f449e9b11f46f74f4b846e37da7a4c55302f60d2447d4f47865211f47a2c3e907da0b1a206c08f081a0fa20fbc52703ed3d0e194833f05ad3d060098d6e8927122c24985109307340c0c48bf483ef103c16b41138b660faa063c20103a903161a083471e6205dc0bc855f1e2a17741e883d507e60c8c36b86d90af2260c0fb80c7031e044c0624f3f83ae074279ec371064d3cee1dd85a49e6305bc0b88183046e052c0f785f10cb215cc2b78f3106553ce60a68f2e9e6f0da478183269e6b05840a3491f865205bc0b8856908fa060c11b86430296247c31d4f338aa61c32798c47d0c76190c2b24f2f8b1e14ea796c237125d3cae0768125020e1442794c67507393c9e1f683d29e4b0bb41604f238b1e15dc19481730ac6196423e82370c8618ea790c3051ccd3c7e17f82e69e3b0c0c1734f1b8ac615dc31ec6430cb218ee31e85190c753c66291830305ce0da478883269e2f063c0b74f1589020dd419542f98b1e12cc2ee817702f20d1c17c45dd831a198c2bb44b38b1e05c40b785650ace09b40c384b3049e0be61a086d90dea182c2ee82f90a6d3c4e21b843b19153c4619f88989e1f0dc41704f0d864e15c42b34f0b861e0b9a784c58b08d619d42294f07840607d436c4f05861e0ba2781c33f01f13c0618182e8934327044d04eff86460f5277ec33f1df70fb416b4ef98a4624941698469097e1442365c6cb1cd93bde18282e89deb05ec1a48eef1b9b11f4194498d8c4a373476f8607109607344c64edf9b6e13bc6cb41cd82f217bc2f481ef0d0209d4335814b02921c8c3948183029a1b2c0b98539048215740f981cd0db6170c594498d82de159c76f81830a5e26340a54dcd8c4a3732779c5ef0bd21a0413a89890cd53bc61a48343171a35cc1ea832305c20bb40068bf902b23bb60428020952b10dc54a8d729dd70cfc191897507da0f3a276c8f3079a256c7758ec50652120423f84ed0a563b242b38edf0a5e14cc77644ed8c4a16ac2764eef82e215a411b88fe89db14ac2764eed856a14f4176891192220b52775c4370876330a04cc6f31c7e0262774c3431dcf0c9c772c3691beb0b9c176874c92b7256c77082b70c4a3b8c1948327090211fc1b482e705da3b9476f817b1bea181c6cb8ba9138e1a646414ee58c4a256c7708ee31b9b16ac29484ed9b9a13b2771c2b706920d1c1a18341171a2b6456d8699196a31a41e883d51a860fcc24082010dae17c40ea8e5104e219aa770c42f08763a0c1b48327068632d276fc84b1c7605bc0b885670ad2060c1368595049e051c0a6853d1dbb181c304860b16521b624adc95b1d8a3b6e1938ed986d238b618282e689db212c0b781710306052c0f785ef0c0a38b42b4824f09d93b1619f891112e9256e218843b085e3a0c1b4832712260ba4176895a922714ac0ba89131d2b053409a495b9c7605bc0b8818304da051c0a6853d0a76182c2cb895a94df29c4288495b86d2329453782391d290f364798553079a381c0c1816f02e605ec11b895b0aa63b6430381751c0e066c63f8dcd1d8a0d0c4e3832908fa3b6c00185170a3a0014079863f099204e413086569db737840068bb90d322d2276cc5ef1c4207bc0a681489d8b35d40068bfa9b9b05d4294896898ff05d4762495b8aa6381c0c1817302de177c6fa86850c0e1824305817902ee27141e5895b18fe0d0c7614c7f8bca27141e58adf1a8a39c411d83691d29256e0ba83cb0a5604d40a68ec312270cfc2af82d305da14ea476c52b067e25d416983ed05da256a1e6cc7f087610dc2a989131b663b4c1948327079a0da4476817502f637345cd86071c9e171276bc1590265373666286070b8a075c09c85171b993b4e1a18cac9b6710ec21b8553056a14ac6d98329064e0f341b48dcd11da05d40bd81391736075c768c6070b89373634c8cc5185e327430381dd0b8936ce295833f12ea0b4c1f682ed12b63312489c9c50aa639bc4898329064e11f41b48e1d14c2090c75449138aa639bc38689c506862b2c564891298ff10ec21785e505d23a0c176836906560c9c1e6834312b60c1465b48f391e631fc6e68db29227244c0ac81e9028e052414082b29b9b00446704c7f91e63b4c7668dcd1da231fc0aa8ba7028e3b560bd8a449da710ec6704ed19b9a0adc7698ed098ff0adc34c8c7e9da700b44618c7f949e)))) (q (q (q (ReplayFast.packedGroup 6 0x2b66303853c8e3f2b6456d8d971a863bc4303871f06513b0e28a851313510c2e6b98f2d17320d0c6e6892e85f70bec00982151bc20c2a738c1751c0f05a4292813485f7085417d8de18a4a260e0b7890582ea05a409a42fb93060bec2a982151e3a381c0b781731e9205d411b8e37065211f4482814d0282003c0ff8c9c920b24146f281350266145428b81d70c7e190c6f083f90b8d24166b88b851aea181c497813318c2075c4824e3782ea0d0c2b0855f1ae235d430385390b86053471b4e07842a0bec4c18f1d0bbe05bc0b98f4900163b1479b81bb1d86177c1a18e071ce13cde0bc81750aa63cdc193832906d211f42408e83085e1b3428a81348d9b08dc31286410c7e196432185f10ac6080c0ff83ab04820dec37286cc9e6f05d41a185611c6e3cdc7a5c1ff03a13cde6a28d411e53181c2e14f1d8a52179478cc3cd029a05bc0a0817503fe1bec62a8de51a7536ce0ff814093070bec10a8f930aa61c344c1814d02de05040ff8d4f1aa636cc537c6071c41260e29583cd9d1204d217dc2150bbe0c2c2928a6f05f60f344c14f0382f605ba4c1c9831e0633fc0b983291e92379411b847d16d624bc6214983856e17947748f4913050bee53785250bbe0bec1e6c15b03320f340a44a6f8aa63cd417d8a6f15162a1c7818cff13820da42c383291e9237942cf847d16d63e3c62142fb8aa63c6417d4eeb86920d0c5bc4de987f23132674c34906862da21e6c1370446083a1c2cc8907f23252185c3cd0b310b9623a80d0842b0c2c1728215070a060c79a8d251223004c6d546c5838a16921c2c183070a004c79a8f64870b060c79a8d110312300c1c28d6f13820da47a486179bce2e521c2cf4913190c2e0c182151e6a0b94185838500263cd40088c92870b1c8468a430b8306085479a82e506160e140098437001a154c29681830a8e0da42c586590be217a413982190e820d0c47d817707a2064c1f783f90d8a395c30b474199e2080464445479382266a1c2c2e5042a0c2c0c183850a8e3d242a98de9005a1d041b48e1d0b0e01e42cf8123001e32b45ae83431bca0ca4617847d1f1d1d064e08f088a8f3cd43a08bd2870b0c2c7a481831e6a154c02f81891cc22a1c67f8f0316d627046f2832906d2310c23e85870b3e3e3a185c5530a4a060c15a830b086e253c1b48eeb0b0e23ec0ba81350a8e2442185c5530e1a3d240c18f3505f6062415a830b1e6e33a2185cb41070a301c34c8a4f17650bee17d8f8517a508561728183061608547a58f491e3a004c7568f289e3b060c5ca8d6f13820da47568f1c9e97371c6d58f571b1138e671c84869e53340c7ab8d229e3b34440c48de718053be625486d8842b0b9418582151b56004466c42159e922634008818319ae08540098c8e842b154c15a82151262181c66d498d8aa60ad45ca8699197e31c46a6820103a207743868dac86173c741858f291df223cc7788329090211fc4c64f2d9ae637946394f299e3a0c2c54a4f1d861613b477cc59900261c860078cc286170c2c1e6859903063be40098f491e1227041b4800f0e413c260078cac9e0311f47964ef99e920c2c1e685990312004c6f4cb4117e20d0c6f28329176611f44978f4b17c10c2e1e6830b0b31081610281ff194533a600780130e43379c5ae4385886e10ec5e0430b8a560ad42a9818306420c2c1c283690b0e33a416a82d3097e0f041b18e73039637c21c2c327067e25d41f68553056a24c41e88db3152d0c2e295855303060c8418582d3067e0c9c7ca88fb06d20d640ba85871bd204d2185c55319d2161c2c283b91e510b960c182e51e6a0c2c7848b13162a34940c48c150e423c747808303070a0e5477c4f099e32154c0c18f0903123ba42ef8f7b17e93c2679a85251a060d0c4e088fb06d205d42c382e70a8e04d2185c18305ca3cd43128f091e323e640c4830a9bab0eec173430b9e32177c7708ee3064e0da41738e8305da0c2c3a68dd517f13e667748d069e13060c79a8f1914de062478c8ec59e923ba42f285530bbe3c24703c2b7072e3b12537c2b70aa617942ef8f49130627041b48f08930734245b480291efa001a172ca6f05ca3e4c390cee91b110b960c185df0aa61794703813b03123e647bd89831826305c4e0860706d20b942c5842f0e413e662958f99067e0b4c6748587072e304c4768c169c0f17942a98fa31f3e0d0c4e0836905ce3a0c2c3858b05da10bc2c68659058217a470385630b72349a7d1c5e50aa6177c2958f99067e0b4c67485850cee3a147d0cd2711da348a7cfcd031b0e23c46c54a6f9f3e29bc4adc95b11e53e7e1e68a6f94de16627cec32707a20da4721c42f1c853e4e7c98eda9f3710bc7414ce98a56169c0e481c5026929be0c48a6f1dd2060c31285df1f362fe40168ee11dc60c9c1b482e71d0601e42358ce89f370adc2ef85e51ef63d247624f7b8aa60e5c784c2e71e123a0a762cb3f17f61a645df8f7b176129be0c18f9b14de3b6a6eac02d00f233a6272845294df0cfc4ba83ed031229bc1e8843b19d223b46704a6f8a560cfc16982ff060225d4762841b085e10ec7418bc9072a37545374f9b8aa63e4c7ccc52b064e23ec1b4817505ce161c09a8f978392169a7cac55303123d2447d8b3d02d637da7c9c52b1e211d0668885531f0a33fc0168f03150e2a2c19085df064e) (ReplayFast.packedGroup 6 0x5a41878f77026a0b9c0e28f3a835f073429682fb042a0f2c31281f3035e002c13186cd168d07ce0f9852d079618940d7867483e714940ad8f35029207cc09a41af82f60d2419381af06510eae381814886f705ec0b841af899a05bc2b48567095206bc1d58487036a23f437741f3850206e413181a4839b07cc0e6430b8e06052a136c09107d107ce1a18329081a08520e6c2fb042a07340b8817503e6350c17d852b026a0564652800f19f507ce0b8817b03e61b345c641f382e205d42958e2f0271073618582fb039a350c18581f3065211f4295823705f60854136816f02ea04e404885b307d2044c205840f085e3d6c31d86590bd2181c6b4426d864e0ca4266847d109608dc17d821502d609b471d85690ace190c254824f0b2a18ec32c80910b660fa4089840f085e3b742f441f386160bec10a833f11da25d42078d68839b0bec10a81cd093e024413186cd02262fe45c6842f02f60d240b7891f0312341a0e6c2fb042a14ac1bd884b064e0ca423e84cd03e61b8c0b7817b0b66189404886cd07d2044c207842f1752181c0e646e3865211f411b85df030605ac0a3814b0ad2055c321863b050a083a0f9c84b047608e411b83cb03e605d40bd816b026a05346d986758d9a2dc20f9c47d0c4a38ec2b48643095218ec24386590dd61bc438b864f0c0e17ac0ff81f315360a4a1bdc33f069223b44ba840f0d9a2ea2185c30b05f608541bd816e86170bec10a830b02e20dee0bd86cd174d0c2e0b582fb042a127c04882630d9a044c60d8ba7085e06241a4891f1a550bee10a85b30576154c17d85250a3d0bee185821506f605cc11b85530b660bec1a1832908fa190431f86590c86158c04885b302260fa421783ed0bd214bc16042fb8576154c49882371e920bec33a8607093e16cc320863f0cb2190c2f485c1085e0fb41f146758d9a2e3a1bdc6750616085417d85530b6605bc0b98f4902ee08dc4ad834313820ca423e84cd0c7e190c2b183ab036a1c04371801300160dea33ac30b042a0bec38f8343138205cc1948f4908fa0da42a983430b6608dc31f86430ac616342c3867506e623ca33ac2370576154c49885b30d9a2e5c5b7819b0332127c04886410c7e044c1f486750886130408c8657085a0414077471f842a0bec7a4895a86170854185871e93e305d474a498d802634ea185c30b06860ca4206c47d01223d12185c30b0312103247dc01317e1103617d8f49081923c60048c8886173d240c1830b1d5a258a372c98d19e1103613186cd167d0c2e0c182fb061610347a485530dca27041b986cd173623c45b546e59e921b340068b84881b3d2417d85530b663ab44f88343138223ec194836902ea11f470e858b0b0e3a0c17386e50cea110c2d383c502660a8415382ad081927c63668b68931b1d040ea496384c61b3459d471f842a1c7c0c48f4911e7098c3668b448e3f08542a982fb03060c2c38f8f490bbe23cc0a3814b02ae258c0b581ef0aa626344e083691eaa162a4c6c1d51a81258e47d834312b71b345c548f39a0a344c5b789c106e60da45ec85871be20f240438e728e3f3ab46828d2d068627041b4858b0b0e3a0c17386590b1a10bc17685630bd216e4160440d8a2210340f646e58b0e3e5c17346cd8576258a185c553057624c217dc5530b660aec724426385763a3210ac21505f6098c1858de11b8d0fbe12f81b905650c2e13182fb061634940078cd88617098c17d821502de05cc11b817518fe36241a1832908fa056409a81330a26145429481d70c7e37243218f2884c708546f0826305f60854185816f02ee05e41f7814d0282002c009800f040607d4658834313820ca41618369099a0bb41d482e706f62bbc57886e505250fbe17d830b04c608540b9823702de05d42a9813502660fbc28a852903ae3d041a1832908fa18fc32186cd1e52004c6d646cd802636a21f7c5e502ea154c2ef8135026614542cc86590cea0fbc4e083691d0613b6173846b08a50fbe6c38d8b0c0e3d4c21785e886170fbc0a6826305f608541858013001e05040ff8cbf1db6244c6b043ef8a5604d40ba830a84c708546f083ef05f60854131814d02de056427645819dd2361a276cd231a060d0c4e0836909da13bc68844ed8aa617947418d27085e29ba131c3ef05f608540b7817302ea08dc2a981350266145429481d709da27140a38149033606640f7822304c6166432c85810bd6181c6c58c171b5a170e1b989c08b33190431c84bd1eb5160632c85811ed9098e6c38b0f16220d0c159832904c62a4a276cd231a4e340c30383430b861a0c19443ef8a5608544c182fb061605ec1f7898d0a5605d409a85530e1a05642958175026a05346918d271f42181c1938e2105b614f21f7c52b02ea04d42f2815907dd0fd64f989f105650fbe7d08eda861708540b742fb842a0bec2cc84ed061605bc0bc817702ea04d409c800f029a05040ff86cd196a0d0c4e082c705860ca41fc83ef07ea0ea42408b2916563c1a366c1eb1a86379462e430b8b3213b40b7817b002605cc11b830b02f2189428985151dc23b8c194832708fa120400586cc8b3314ac276800f02de05d409a814d1b663292276cde109d90f3629283cc89db166427688f312b605bc0b9817502ee05ec11b830b12d22a5428985150a523b0c0f78149029a1c7c1a182f31dbe)) (q (ReplayFast.packedGroup 6 0x39d404546ef840a2aca29ecf730a790f361e6868f0d1a1a243b846e594ce003c54746e38ada2302367c62d02e11b2e30385ea8d932a8c59b81ff158d1a1e58883f9164519f61fc8405147d19d6018833c8c2f17dc3634611861e15222eecb1b0cb62c7a2c0cb270cb62c922b9c02d00ed15c60c7818b141509ae347868904d5151e23e82370c75100e3038afe879b10f4347868d0d1222fc2b688c6873f2c1457682f315990dd65808aeb05e62c9a17cc56d115909ae122861110cd099615782ab054a0a744fa89ed05e627a2122c43d0d1e1a24443856f111109060098402840b08fc0ea41f584ca06020c3c58f0acd031606281af081a021c0c381f5031608541b8826317e107d667f837103ea0852101ca11142614420c3c1af0ad607340d78087018a07d40b9823702de05ec0ba85b3030e256c2c785770cb2080c0a681350266144c2948598840705042f18538830f06bc04380c503ea103468281871e4507d6206818b030e3c340b586e4830f0aec0488f80818b03146f081af018a14ac0b78175026a05340c38141040a244c7914187818a06bc0b7817b042a0ddc4b1808682af16cc24f826c818b021c0d7818f03160314786817b12c505563038538818b0d244b14087818a021c0a2c15b1e6a060c1e64087818a14940d78087028a27041b4837102aa062c4c141559bea3442043c0c50a4a260c0a28343035e0ca423e89c106e20da46f2840d018a060c0c58f0d087a05ec7728a8717a62dac6218df1010e3e3a0a2c0c50a4a260c0d780c5028a15ac0c5815506e233fc3a08f6e82ab07342a38cfe818b05140d780c502ae061c1a189c106e2055479181f482ab27041b88369068610340c18f0d02f6055430b8c0283eb16046d4418782ae06bc0a280c51b0e2b4c567858f1c6a15e4791836906e20dd417c8f6b1add055e0d78145018a10340ab840d1b0e340c5fa818b1e4605bc19f834902ea23e45c44157868627041b481571e46348c0078cd682af0d0c0c1818b1e1a2f5c0bd8de716d905567b7818319f103160a28187073e06bc06286751c6a3dc41b88203068634ea062c1af0c4a07d40bb8179018a05cc7b8823706d23a0c2178eff06523c8c23e8f1b0d0e15b42f885e904d608641208abd0d9503160fa817b056e06bc206856b0bbe060c0b581470296055c0aa86ef0b46230c1078245050a031419385730ae224ea062c1af0686326c5528aa918a610ec062439f830e05142ee839f1d9219d21cfc1af0a5219d41cf8f7106e238dc7918a971ae225f46da4675835e05bc7988f0d086e10ec76945dd830e05142ee8ec903e917760d7856b0bbe144c28a81f5073e05cc7b8823706d23a0c21783d50e3611f40f786410296138c144867c873f060c0b5830a83eb06bc0b78f311e1a10bc21d83431d060ba41b482ed0dc632ca0c3c187035e05141cf818b02de3dc41b881f50cea3c642ee4675835e05bc7b883710a52177671b82039e46353a0fac1af031605bc7b8836902e608dc0bc817702ea18942ee8135001e05340a0820303ea09043648a5314ae1b3a2eec5130a2a3a0c173842f08d617743de86408bbb177c218c4e308a50e7e0d7839f13420dc4679439f835e103416c82b7073e10c40bd86ef118633c46f28c3e873f27046784187835e05140c3839f03163d2c0b78db303ae05d40a68132873f06bc78a86750e2e0534380837106da344c67f8a8515120e7c2188f2f0a720d0c2b185dd02ee05e417b860b1df20ca2380cf150a8e23b233ac1af081a144c28a85170a523bd4380837119fe2dac6f286991885061e0d781450e0605340c382b705b206bc78a840d0e3e23b4218817502f604e40eb81d103a608040b58675011a1d046f28c288ceb001c7c080291e4619d2218cf1502de38ec7868343064629fc68283d508620be2476c9c1064e29fc5408d050b1e3cbc29c846505f11c7e15b85290e020da474182e7085e0bb41e88f2f1a0a0fe46964703835e1c0c0c58f4b02de075c0ba81328e0706bc0a287030e2f04d409b817503ae05bc0e88f0d06861d02381c2b7035e10340a285df0a261454294870106d23a0c173842f08d60f5423e83231dde05d4229813309ea138c7ad86368e0327041938d091efa3e02378c281041d063617682e8828b14ac0d78145120a14ac0b7818303163c3479a833f12ea0b4c1f683031ece3c4c1e84187831636ca0a2c1af028a061c2958175026a05340bc8177031a2ae46b08ab50b1e244c29c85dd0ac60c9c194860b0c1212a41ba836d0db106362958175026a05340bc8177056a3c540c6858f1e5e244c29c85dd0ac60bb419383290d0a182c30484a905aa0dc41b683ed0db23e74556418d856a328c21d83d107da0b541768f0f060a353a0c3c145035e18940b8816f031a061c786852b067e0b4c176897507da0d1c71d86f11ac22ad42c788ed0a6e1594305824f09651bc61e883d308760c8c3718ca28ddf00a40168b3c828b06bc295814502ea121c09c813503ae07440ff820102b23242259c64f1d4e39b20a2c1af02de3c3419f897507da062c0c1852b057a22642598f6702b2051409b86eb83de3cfa259ce3b1e2a0f4421b843108762a5c52f84b28dc7163c29b85e10ae919d60168b44890f14ac0ba891302723c8c0eb816b03a510361bb82fb831e08567b8816e83e707bc0a441cd8a4a) (ReplayFast.packedGroup 6 0xcfc1d682d3051e0f6c0bb817b02a60d0c1a389e906560da426b84f303c20b9c5658e290106080c042878482a714b4176833f05a61a3c34589b9073e2b3415f899f05d210bc1eb815316050ec607082ed0a5a143427d83b1067e158416983db07be19743368acd069a27bc17482e7085e054c58185b3034e147c41a85530c0e0e84584802712aa377a336c34302de0cac389843d15b919761cf834315960cac389843586e22b721efc68b0d12146c28e869e87b72c341a18aea87630ca40708b0d0a5e0bb4286850307620d7473383ed07b62c243d983d316050f6e1f6868d0d1216dc30385bb161616bc2fd842f07b60f3c58143db8d1e0aac15283d7082207b447143b181c22c3429782ed0a5a1a3c346868b12f20b4c1cf8acd05d210bc0a98b030b66069c1eb85d3102a2c2a0a9c68d0d160f3c3a083ed1c4a2c22070c2ed0d1e1a34345850d0a0613ec31283b1015a054c313864501c20f7c21a835d12f2128c1ed83290da62c221edc68f0a1a140c1ae84fb12f2128c056868d0d120fb41ed88250bf625dc2f082c715cd10d6733866d0cba0fb415e87b3086a10bc1e78329160510d6056868f0d1a1a244d385e1086a0f4c356466d8c4a140c27d84a30f6619761948b0887bf1a3c346850d0a0626dc4bf880706c626d41ae40e182a60ec405686290c4a1a3c34680e10da224da10dc65b1659038617683b1067e054c16980ad01c2135c10d80ad0dbe2b3210dc52d05da0ec419f815305a602b4070865d106a1914346868b0a12140c1a1834d073e2c244f782b7034e16a401485d311861092070c2ed067e054c169828f08ca0eb4323867f0de6038471f821a851f272c1a189cc8437140c31284fb05da0ec405681530c4e191c324821b09461914296868d0d160a3c1a1839f161216b42e9882505d10a3e28184fb094602b4347868d0d161a245668ae5069216b42e980ff104a17ec3f385e11069086e19f868f0fd20b4c07f834d06922b32070c1530c8e119433f83ad0d2e14d42b0833f0c8a0ec405686270c4a0bb434785090a0613ec10d80e109460b4c41a85e108a6269a070c153067e0ec4056862705da1a3c14780e105a620d42f186c712050a3e19f81530c8a0ec405686270c521894176868f0d1a1a2c3eb82d3106a178449583df104a174c49382bf15c9086e38a8727015a189428184fb0bbe184c147821b0cda15ac3c384a3057616c472f47878d1e1e1c44a812b11c5054e1d886250d1e1a2c28184fb054a0a740a984a3137218b4407c24712711fce71f80fe8e931a3c34584fb015a1a344e18509106a178422989ae82a71a2c346868f0762270c3a482ed0a5a1fcc0a9851f0b5a158c19f82d3106a181c584834315c9054e28c868b0d1e0ec431281530aff1b4449c41538d161a3c1d887490a3e18942ac852d05da1a344e187f309f60a7431689b9100e158c2b2833f02ea242c17482e7104a0e5c2bf85d302321c044578153101e01843c2490b85da1a8c36682630d161a3434789c3015a1434157829d1cc2022c0cf8785028600e448585e313f91fce345868f0e921894176868d0d121434284850309f6069c2d885fb0a3e1b4449c862d1372201c41285631cce267c15f839f15960d2471482651bbe080a1d8c3b10fe614bc2c7855d0c8a156c4b186290c4e26f431282a5053a091c312868d0a1a140c27d891b12660d743d984a292c71894286850309f60a9414e80d506ba26f43d982470946258a4dec6cf165917a632d85e88fe70ec4297862505da1a34345850d0a0613ec3f9858f0abe26141ae8e67137e128c4de8485113a2c524dfc3ed0a1a140c345868d130a0d743d985c1113a2cb24bdca9f001628a244ec68f0d120c9c19483690c5a1c642c447f38b1e15a419f834305a62b74367c6cf0e271a3c344816f0e260caa1d8c52f0c4a0bb4296868d0d16143428182a5053a0ec41cf8acd06ba0adc17487f3130a0afc4d18825137a18b4123893c8fe71894346868b0aba19142ad888116120354313897b100e209446585d68763273429783b10c4a0bb434686890cfe143428184fb14a6157432386490c8a156c5098b09113a03543d98e6706c62c0c25183ed0066014c4df87f3090603fc1e88e3f08b61bca529c52f0c4a0bb4346868b0a0613ec73383ed0b822c243d984a3137a18b4169833f0ad205d409c81d703a62aca509c6270c8a2c243d98b031e4e399a4f9c23f02e5268628484fb0b6616bc22949838d161a24454863690b30bb4346868b0d4614cc297885892ab1a3434585090a0617542e98e1307b21092416c68f0d1a2554416853112a521460a185fc904b140c27d83d70945208e3f18b1e902b181c58446b390461acc316881490471a3c346868b104618b43138939127a14c441248238d161f5c499853110a218a441149338d1a1a2c4de86291265258e3468689137e18b449f495b855e0a740a481a0922f142427d8452922b18b43458689122e189c48a493b8722003450f491f96420bcc57b49058d1e1a24157829d0342067c1c8858291fb2c9c4248b110d0e0f443468689085e396c41048f38c0e17a2424c5b3109123b61ea8b10918f1a3c34483890b05219e19f82c2902f051c55047718a12140c1eb84228e830fe41e7471f86ee205a38bc62d02e51b86347868b0dc11c0e21e856f10d91c0615b850d055e))) (q (q (ReplayFast.packedGroup 6 0x1ecc1ae831f07ba1a9e2af856112c10f76347868b128a15744a442038d1a03840a981cf07ba1a2428484fb1bb603840a981cf07ba1a3434582030ba5121e21b83d084070f741f6852d0d1e1a2c286850909f61a9c1cd82030ab2163c2438993129a158418f82c912d5156658a884307a1121e284850306e22abc24388d90849080e28184fb054a0a7425182470ab2218c1b882028d4f1a3c344850309f60a9414e86a706d2162470e81830aa6128c1238173102a18b444e88178abe1f5a40acb1f103e0f42353c5590aa6260a2acc4fb0a12113c347868b054a0a7412383270abe158419589af127218b440f43dd8d1e1a2c344850909f60a9414e85190b5216ac2d6844f048e0f742c1858506d2060c193832b02e6157c2b0862d103e26ba1eec50309f6128c296850d0736218c101858f06e23c3c436881e840713ec284844f0405073e34786890a1a142428184fb054a0a740e785190b5216ac2d6844f0946091c0b781830b0a0e6c356820390861a9c59841cf82a61a3434585d3039e0aec3d9851f0d161a2428684fb02de05c40c1823704060e6c2ac86ad0c762b741ee8f6284071a3c34485530d9e16241ed88a2839f1a3434585d307da054c070868f0d12073c367816f02e21c4c0c1823708fa162431d836916020c9c17083db0406207a0e7c68d0d16174c1f6815301c2143427d839b0d5a2c540b88237039e2b743f3c3430581073e346868b0ba60fb434482b50a3e15640e783d28d5b05bc122c2af054a060c12281811d5a379c2b845ef825620a2278c183031617ba232c5e105c10f7e5838b0d0ab2196c322851f161616a4584415395da004453340e18d1e1a2428684fb018a03840a985530b0a160c0c18369073a390435684f082a70314157829d02a6143427d839b08ca0f340d280e105da14b4347868d0a061f9c1cf8aed0b1e399c4c883ed07be0b6c1b183d1135a21841ec8b028fcf0f340c1868f0d1a1a2c2c789c31e4615840b744658a1a031427d839b01c20bb4296850315ee247c5838add05a60d8c23281af165d11963468689055e0a742d785fd001a28946f380850342050c01040e1818a0384176852d0a1a140c58683750fce399c1f682d308ca0d8a3f4c4cf1de51196580832705b60f443668b1e818b0bb407080c508c91f9e19f82d307b51e1656381d114f6075c346868b027a2cd42eb85d507da16a432ec3d108762cda09ec1d7158e0adc15782a503ba292409c86990301031617680c50d1e1a242a9858505d210bc70e8369030604f4254c6ad0cba2c0a062c0c50f0a0bb4173836913823d4456e40c582a60bb42c789cf018a39ac29c8183029a051c0c5868d0d120aac14e84a915411e161768153160e273c2c78e6b0a72060c0c5814d0bdf051c547413d8b661e1c0a982ed0f0a03140d78b06818b163c4e782e91cd614e42178183029a17bc0a3813d151e270406247858b661e1c0d387850b1e2cba3c3c2b71c891e1615b85b3034e054c17685390a3e05342a98b2f139e39ac0c1818b102d1bfe4138a248da7060c356c68b0d1205cc2a3832a8d3f08042f7465d8d161a240b983d78a8e0f520e7c47d0c75054e0e7815301c20bb4232868d0d120aac14e83d7095316bc70043d78a1a142427d82e707ae0e84174826308a5119658682e706d20c9c21ac33f11320f6a1ebc68f0d120abc14e83970aa6067c2c242f5804e06020e7c2ed02a60adc17483ad02b204d409b814911960284040415385da1a34344850909f6073c17a85af0bfa17ec0a9845110ba241c04083ac82a70bd434481cf0b5e1a342fd850909f6114417a83d702a6055a1ebcaf9002229da0a9c1cf0d121a3417a85af0bf60f64345815308fa18dc2a982ed07ae2bb457b843508ca0c9c16988c888cb0c8c21e8f22886b2bb42868503067e0d8c1938033103a378a1ebc50d09f60bd4344868b02a611f40e785af0c6e154c1cd85350a5e0bb4296868f0a060abc14e82f307ae2c1c1ef83631bbe286c0d286ff0807063c45943d78d1e1a2c1eb84030646264c42085bb0ac2236c095888688071a3c4b582d308690f5e2868503067e0d8c1ae800d1e7a0ec64308a2485eb073c29680e105da1a34344850d0a062c341ba8b01056a399c1f682d3067e0d8c17a85b10a3e17ec1ec800d1bbe28ba17acb01163e0c9c16d83d084071ecc41141cf8a5e02b407082ed0a5a073c1ba8b371cce181c2f083ed166a1ecc1e88b1e839f054c23e852f015a1a3c34586890c7608dc0e785190a3a16ac10182f516160ec47138583067e228a17ac6070bc609960ea8ac28407100c57c41cf8d16054c23e86890c7608dc29780ad0d1a18dc2a983b10c0e178c1018af90baa075c0e78aae8407154c1d882f505e614bc305850d09f60e6c345815308fa1a2431d823708ca0bb429685090a060f5c006817102e60b4c0bd81830406379c13243df85da0b4c1cf43d7815a133c33f850d0a060cfc1b183d7139a2c1c2b1884b0ace198c25482550db10f5e006832702e60dc40c18de714490ec628684fb073614bc0568153099e1194070868f0d1619fc4ea8b0b15fe2cbc70282f5132612a42bc869704ee1c9c33443ad82b2008a147c2af053a06843478ae5153e2cb41a1818b1159054e29780ad08ca0384176868f0d1619fc28685090a0613ec15782ab054a0a741d885630aca) (ReplayFast.packedGroup 6 0x16140bb89a3133e0bbc48281b502b204ec384884711ee05421fac68d0d12142427d8dda8697144c34786890a5a0d2c1fa85830b0a0da428989050a5a0afc2cd850d0a12140c295852908460c7c232815910b1119602185150d1a1a2c344896512ae11942988e0910a220ca1fac2bf02f2166c345850d0a12140c295852915ba108c18f8b2d123e0fe44ab434b8a5a144c347868b0d12143428483f50b0a2304295834b0ac60c7c75586a687eb144c482834b8a5a1434284852b063e056435142bf8b36144c0bc8b15118e2bcc344868f1276160a0bcc59b0c2a05e440081790b360afc2c7852516210afe0bc859b0a522c6435681750d1e1a2c2848503055e0aac152829d0ac60cfc0bd83f5005614ac02d842315aa040c33e899e82f314a430a86ad0f321b742c785630a2a1ef4344868d0bf610bc44f80ad0cc2197c2cd868b0d1a1a3c4e185090a0614ac211899f02ee05e455584ad08c219fc1fc834b057e274c36c821f0a751ef63cc86150dba163c056865b0b361a3c34585090a0614a429584231c12267a3ccc6150dba163c056865b0c8a1e642948b328f33163c05686270f791b7629286dc8dc7010c347868b0dc622da36ec6150a2a1a3434486dd0b6e1b4c32d8b250bf610bc44f8abe8dbb14a459146ad8c2a1e6436e86150b361e64056858f0086191440a85150d121a3435685fb085e148444f8ac2902b2c442908b188f33166c30a87990a4a2c442c78565100319142948b188ff7040c04680b28f331ab43cc86150f7a189c2b447bd8a2a1a243468e110bf51e6628a86890d1a1ab42fd842f0a260cfc3de871780620cea356c6150d5a1c4c32d8529166619142928b250b1e1592389c0ad0ab6010a356c6ad0cb6149436ec5290da5175e0eb83ed0bad1b4e05680430b1e21ea356c187164a15a42908645166518562cd85150a261a2c34486150c6e1b4c3568b368da71454344868d0bf610bc30a859b0d121a2c28a85130c6e2c7c295852915d625f459a46ad963e1a3c34685090a0614ac294852515d6108c59a8b2707f2163c303899c8c2b1ab423e859b0c2a2c7c59b83d5087629ea356c47d0b36145434686890bf610bc34d83d5163d01e601780788c2b145428985ef8d161a2441845cb88760f522e4c18f02e5166e2cd851310920a9414e8031093a0244748459b89f60a741318118880728bc515865b015a010c2c786451442148451444018062127419d436f90021fec05f879886d700ac1aa8338859b157c2e442418ad6143428184fb06420e6c12082cd06e2392c29588c90d590b362b583210482143427d839b0b1e14b4347868d0d16264c4c885b90b76262c46d82cd025e1b72101c2af054a06042e5882b02f6063c4fb41cf855e0a940c0837709a21d9c032885e82a71a3c3448153039e080c120836f0802166c2c1855306d60cfc20188b50d1e1a242c482af053a067c76486ce86d71a2434785830aa616240c185ef001a0dac51745ef8d121a3c2c185530b12060c0cd836b0c29166e1b7820302a6073c28684fb06d20e742cd8403804e0ad428182d705a6021402b8007014a098c078440184060dbc12081530a1a13ec2f7833f08020da41ce802708060214580805902ea1b3a200c68f0d12160c2a98401160117be12081530d1e1a242f785830aa6227458045ef9146054a201c68f0d12100a1b7c2410406054c1b78369064e151e34786890692100450084038aa61b4c2c2436f8d1e1a242c485830306154c1b784b10803244c367436f9e0628041b5c717065109160bd88828483151c0a9850d0a0613ec1cd824106c60914356834913d9091615782a503020dac1b8824508010dae15782a503021a34345867f13ee12d44e8832702f603541b5836f1106100c44042418a1a13ec1cd8547040609040a944038c8a192c303860d13121992120c68f055e0a742f7833f0482214c57b8713142e06941bb84028e27009c042807500ae0ec6069886084830cfc122824106e62894013808500ea015c06983b084831a3434587130ab6265c298824110891c4e347868d0d161a244c889930c0e19145978b310b5e17ec217894e848b1a3c34582448d5b1a3c345885315ee26044b58645087a3c8c74945ef855e0a742f78af7064e0ddc50b8de703423b2435645ef855e0a7479e832706e628946f3818303423b240b7454782a6073c2f7850d02a6073c57c868f0d1613ec19f834913f6151c1cd8b2d048b163c1b889930ac20914735454795f21a2c344856b001a28a4013808500b205d44de81710e26151c59a45ef95f21a3c344832706d20dc4596889d0b06154c59a420382a6073c070852d0d1e1a3428685090a060d7418f8203085e17bc5728343128a03544a3858f0bc22cb459988a31cd117be286850306ba1424296831f0bde1a9c34586890cda11f40b882370c5a18ec1ed420381c21434281835d0a1214b418f81cf02a6080c40a85ef06862b2c40e86a78d1e1a2c353481d8cda0c8c17045ef8d1e1a3434589451292251c1ee85bb0a6221d42f788d0902b1424286852d063e0abc1528ae506860f7443a86cd0301080e284850d0a5a0c7c27d820315ca0d0c228894284071424286852d063e080c5798e331595080e17082030e9a2b52101c68d0d160f541e88323129216e44a341cf81c214b4347868b0a1a142428181cf0406)) (q (ReplayFast.packedGroup 6 0x12143668ad484d7054428b88071ce909562ae886882f303a407385230d12144c34780a50b060da41a4854713e903a634485130d1e386c05240e7855e0aac152829d06920d0c4f440a58a1a054428a85130d161a2427d80e90742029431b86390a2e00b40738006814b1454344868d014a142428681790a8a14ac18f80e905c617ec0a8836904d6056414e812d0596145c155828f000e1b4440387f5041a095437b83270d2612c2147c50d09f600b41d040e982f202940ac82af053a068400c85730a12143405281790a8a14ac18f8e8302b2145c28a828f000e0afc28a851301d10afe13580a502f2054409781590a520afc157829d034204b416582c1080615c412a8377114225ea160c0a50a560bb40a88b0715ba12d416142bf82f214540ac8e02851f1a34344850909f60aac14e80911c02114a135c179014a006409682cb1cfd095634a8b0c814b05e40968151014a2c1c0bc814d0a1a140c27d852b0a521494725812f159a2c24582858f06960d344f7853b073e0b9c47c83a0843f143427d82af053a0e840d2826a814b149405241b58ada0c9a052c52902f2054428685030a56392c09780a516422c8c56b8343057e03541a5821f058102960bc812f0a1a05442818e4b025a14ac14780a515ba0d0c1a582410a5e06d2120c68d0d1626142ae8880814b0a3c0bc812f0a1a05442818e4b025a14ac28b868f0d1a1a2c28484fb055e0aac152829d0b1e090417383a106960d0c1a4825513d2239c4e180270b7a001c02d899f014a10b21a5c68f0d1a1a2c4c0897f0b762352147c50d02a2140c725852b02f22cb42c78159051d0b2e0a8850d0a060b2c1ae42c186da16020d8c3f9058905e60a885250a5214ac0bc81b1160a163c160832d960a2c24566868f0d1a1a2c28685090a06270c3518607063e2c2c0d38b0308460fe44cf42c182a214ac566850d0a06392c2948b090a4a2c142c782c10a2a144c34586890ac219145868639046e13c40b642c18d1e1a34196897f107216e429a82c0836314340a885031c961494294852b02f21454289868f0d1a1a2c34481b116462b5c1a180d5057e087c592865b164e18dc1b6898112fe0d2c2f0877112ed0db6344868b0a2a144c31b847d0ada0c9215fc1510a4a37fc193421f8a2a1a2434685fb085e14ac2928ad70a52069c588868707a106c6294852b02a21a3c346868b0a0613ec2c781b106862b9412082551386181c41a81a7043e2b5457584a3090a26e212ac3430a5614a457281510a2a144c34586890ac219141ed863708fa19b210fc6890d16144c28a863708fa1a342fd81a7085e0f5456a41b18b1e02b428681510a06392c29285290a561454347868d0d1219fc284832d12fe20e410f8535128a0c7c15f89d306ea25bc23084af03622ccc30985fb0e2a373c4b584d706da1a5a0d8c21f0cb6198c0c38255036212ca1bacae507da0b0215fc68f0d1a25fc28485030c0e0d2c2dc8423034e0b04573417982a21454289868d0d161a242868503160e05e459082bf165e17ec29585291c962b745968343065a191459886370c721dc411b834b0aba05c21a5c68f0d1a25fc2dc896e865b1a3c346868b130220f4298898485df00a4081805a857f14ac0bc8b2102a22c1c347868d0d1614342818add06ba0d0c2948b2d0c0e261441d897f0aba14cc44082c1026216fc46b41b587ba21d20bcc52315ba1a3c346855105da05443a68b0682a3054415f81790b361454289868b0d121424281852b0a5214940968423036a0bbc31b869b08fa0cb456e8e1516590cb6286850909f6231c18f844f065a1c44357432d91fa2b5a0dac51302f20afc0a8852b0a52149409685030a12166c21185150d1e1a2428684fb036a231c2c18391063e0fd422787110d5e22f457a42ef8a1a14245988aeb166a2c9c46383f9063e0dd441641b58d1e1a343458add165a2c841fc8645133e268c298884682a314ac2898151118e05e415f81b50a522b744be8b2c836b05e42898151118e0afc2cd85150d1a1a242848503055e0a7421785fb165e3a0c1c58a25034a14ac294852515ba108c5968b2107f2181c7568827117105462cd851507ea1c4415f81510a2a144c347868902f22bdc2c281830d1605cc11b86390a5614a45808acb15f218b43a04151857e05e428a85130d1e1a3434481b50b0a05442fd869b085e2b0444f8b3082a305e4289868f0d1206d42c2859b02a20afc28484fb089e210c177888d0ab621fc19685230a422b747068b2c865b1a34447868f111a2c8442b852f10ed0bbe347850d0a1215742958525063e2b7448f8958836b054415f859b0a2a1a3c28685090a060fd452281b5086e157429585290a4a0c7c2118e0910423af44a941b5948a13ec284859b0a2a0fd42278151057e1a3c286850302f615742b08977036a27f41aa85290a4a0c7c57384231c122c941798950836b0544522855d0d1e13ec284859b0a2a144c48283f5089e15844bb80ad0d161a2437c8143036a160c1c8832d0c6e269c0068627145d06d60bc850d0a1213441aa8525063e1d0a0a8c1790b36144c347868902a20bbc0da858485df1a2c152829d05de1a6c5608247166208fc43842ef8d16142427d844f108622420daca4502a305e42cd85130d1e1a3434586890a1a1424281834b0a5614a42928ad7063e108c590868712ae) (ReplayFast.packedGroup 6 0x1a2c3f784fb053a04640168049051e054c15582a5032202a407280e3011a024408687eb0fb6042c4eb8b27163e133c2ef82cb0b2e09240f687d2812b025412b81de812b13ec14e8119005a0a3c04a810083bf0a3c27d829d023200b4080c0a905560a9404680d30122043458f810b059607b4080410b958e2c7c28484fb05560a741078453166e080421d87d4820314242818427166a16e42dd87d0812b13ec14e8119005a054c15b85090556025446180d0812b12dc27d829d023200b414780e9014a1a3c346850d0a0602541b181010b72193c38e86b9047a03fc04b809b06921eb43d2855d0f4204ac054854b0f3e0434417410189f60a7408c802d012a04040ef850d0a060d8c016828f02a60adc074800704c60434258810b0a12140c59a84270b76234a085c0a50215077e27d829d023200b4080828f05560a940548263021a2c7c0f682cb0cb9043e003810d8d161a2407280e30c75042e44c81de8203054c053c2b71185025625b80f709f60a7408c802d051e054c15b803301fe1adc35c89870e3a193c2db85b90b76230c27d829d023200b40a9868f0a1a140c15582a5012a016c1ae805500de0b9c16481ed04aa237204ac4fb053a046404a80a68153398c0a940a789f60a7408c802d0147021402b40958066017c34785090a060aac15280510146024404a81ed084e12ac46e40a38a1a140c430835c812b142428182ab054a02440f684270edd012627d829d0086028c0248119012a095c05340958a1a140c06a836300be0d7415e8033015a010c2ae828f02a60adc074868b0d1219fc05480530f2e042c201811f08ce03940718091076a025425587ed0c760fd40f08b1f090213ca054c68907621f2a053c50d0a0603541b180a900be00cc02180ad051e054c07b84b701fe1adc35c89870e3a12ac32785b70b720404028806f1f36029a080c6890a12140c3bf86cd084d02a6286850301aa0d8c0a982b70d31028e286850301aa0d741b18033015a010c2ae828f02a60adc05286890a120aac06883050126399c05180a90156042c12b84b702021ae438e864f0b763adc435410b9d6e1f2a024c50d0a0603541b18033015a010c2ae828f0d1219fc024810f0f3a1e5c3d1811b04ae12dc07f80510d6e1ae471f8755130e1c740db83b50956193c085810d0526183c379410f8012043a201c7cb00a21d721fac4b7095e1f7c16487e4821f0124286850301aa0d8c01980ad00861574344810f0ff21f240288257096e1d8c1efc0ff0956261c35b410f88ce088408f850d0a0603541b18033015a010c33f80b901761cf4053805107be06dc1da84ab0d42261c72b810f0be2184a087c64d0c961b5408786f487bf119c110850d0a0603541b180330086054c34487810eba185c12b84b701fe1b1c35a85df034e395c30983df0b720f42053c50d0a0603541b18033015a010c2ae828f02a60adc34485090f96224c12b84b701fe1adc35c89870e3a12ac327876b0b6e16e42dd8047111621ac00383d9014e109a024c50d0a0603541ae82bd06c600cc05680430aba054c052868d0d161a240248053009e1fe43d1876b017202ec04a873d112621e430b82e30592174c44480751116018c2dc8a2884a30884233825087bf054c286850301aa0d740c880ad051e029458f8b110f0e0f762c78b14873f12141924375814a1a3c346861081ab1c4c06a428f8d1a1a3c052828f0a920c3c0a9434b913220d2196ca410d160aac1528abf05962c8c0f6864503ba2392192c34b06490b2e052868d0d162042160c0a51df50a3e14782c1014a0384312815305961b4418289148657029444c42cb8a1a140c1ae828f058218b405280e10c4a1a2c0b882cb029a14ec36882cc85970a3c160847d0c4a1b4435942c181d2189428184fb0596128c160832b0d9a039a195c2cb0c4a054c07482c106560da47418825067e029416b42cb81d20ca4165832d01d10db6195834b86d23844741432d857e19b411b88168597054c0528f1105830ca407442bf82e21584317428f851e0da415f8e2d02a50afe15f80e91bd62b5a15fc0e9090a18b4588837b0d9a27d2147c0e9064e0cac1a4848513ea1b3458841539bb202940a9870f1d6603a4052868f0d1a152417683190e9a2a0a135c5710dfd03a605286e501d2054c7598b0481d30294286850309f609ac0748acd060a22641738e6706c60e8404288610146007a074c0e9051e2c22074c2bd04d62c1c0748b050b1e02b405280e1056e1a3434582c507da174c15f85ab07bd0afe345868d0d1e1434281835d130202941f685d30b5a16a43a4428f857a09ac58380e9160a163c05280e10b6e0b1479785370b720534196426b8d1e1a2413585850aa62c34372814b03de1bba135c0a503060a3c3c3826a851f03a40c1868f0d1214642c18369051e2c2c15f85b3160612a421d8a66857f2c14346868b054a0a7458682bf160616b45848ab3048e181c322823f12790afe5868b050dca140c27d83cb094605cc11b81590d650a3e0c1815104d72acc4f98b0c82a302942d7878681d33acc37240a582a203a405286890a261a3c345851504d618e45868585030627cc559426b8d12144c11b868f014a05e638c858481d314ac07481510a261a2434780a50b060da428a898307b605e4135868b0e261b7c14789b90abe1b3a147c34302f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25629b82ed05ce273c03fc38b1cd6063c517406f867a3a0c23e8e1080930a3c0248a7b00de02a4024815301d2143428184fb055e0a9414e8029005a0d8c4f0818102321c045038349021501be02480e9014a1434284850300de0d8c4f0834901220234535809505ae109c165807e812b01245198a6b01aa1a342848503084a29744e383fb085e25c404a85e114f1020e1fe83d280ff021c53c406f809203a40a982b70d9a1a645358a33010e29e404a82cb085e293c53b4049851e054c15b80e90d1e1a34345867f0a12140c27d82af05560a9402480830e260d041a3806f012e26cc4e1855f1136060405f881302361b3434c845301a2177c03f80c508c603244d18a3f0fc6109a05fc0bf0d161a340248097055e0a94041868f1386157c44d8181005204340544097817e01bc074808306860cfc0248153056e0294347868d055e0a942ad8561135a225c4d081810f0e147c7bb889915ae2b74070809712be009c0428ddf05c6015c0698074818b136413c8e7c817f0784041407f8d1e1a3434587b70ab61eea037c0830e2601bc2f385df00921a3434582ab053a01fc2ad820f121d01fe041871300de179c2ef80490d1e1a34155829d041e2422037c42f01060cfc1478153014a01bc219807f034e0d2a03fcb1f012a2c6a037c28f085e02fc0a98e8301061c4c26a80e9068e0d241a080490d1a1a2c33f850d09f61a5c37a8727130e1994334856b052209e413b83a100be01fc037855b118a01c43c4406f8d1e1a34406806f0f0502fe4eb809513a902ee58a843b165d025634686891cb5020e04180e9012a0c9a04bc56b0092143427d82af053a0e840d283cc812b1434281835d1db2054a041c153014a2264024868f0d1a25fc04180d501d202540da80e902a62b740d7815115cd0256024868f0d1a25fc12082af054a020c0c080d502a603a4052850909f60254531854905d2251c0628b2102a21b3422940958ada2702041c0490a1a140c04a835d012e1a3c346897f04820a3c575868b130a03540a989d7055e0a940c080330da2246c127827101060c3c59340838d1a1434281835d0d1e25fc06a828f01d219fc2c785970b2a02ec3928729130e1b6c04187790032005c41d821d0f5d02ee33584d71381025e1478153014a1a3c3468549128e0314593409582a603a46f6830502a5013e20282c68093025402780df039e039c04a804f01be043c0e780e902a60adc346868905560a7434c8087009205442d785fd0bf6082c217813b017602fc17382ed11d6025c0a68f2f081a054c1878a20817f142415580d102a6143427d82e301c60e8205dcb1514860b2c5278b2c8093142415580d10092025402780df021e073c019828f0d1613ec14e845301ba083c4ea8a47017609d410c80bf043e080c3da80b91015087e3e380b90f29080e147868f0cfe095c25b80ff0d621ae472882930cd2199c26c8593101102fe13a84d5018202fc334879b0f1a1c8c12b84b70fe502ee0878033009e0254024828f0d16080c22e84d5048a087c3ff80bb0f5109163e080bb0f21087e147868f0cfe095c25b80ff0d6238fc72886f30cd2199413c85910ff9080e48087d50f4e293c12841cf839e02a2087c04f01be02a404a810f039f201c36880ee821f0abc152818101be02a405282ab011a043c2d58412821f02940a9804f01be1434281836301520254073808d055e0a940c0868d0d161424155813903da174c44c842481cf024424f80ec81bf02540a980a5000200a4087802d0e02039c2d9878701be073a073c04901d2039c0e788a31c3d073e15782a50302143427d829d074206940e789db144a05ec10f41cf8a1a140c1b180e9039e080a073c2af054a0604286850306c6054c07484fb053a0d244ed808713fa05441d081a50406091425a40df8a1a140c1b1815301d2029444c80e681bb03a40438b1a812f0abc14e81a50a1a13ec1d080e9014a1a3c346854b028e2a6450585710e3d013e027809701be0372122c43d10ca091206ec68b0d12037431d42458d1e10f417c4097809e054c15b868b0d12025c740863a812f054c15b80db000d013e04b82450aba15840ba8095021e02a404685090556034474c868f0492013c40280b70f59092604a810f0152023428482ab01a2054c28685031cfe032c1ae4245851e025408780a901222c7c0468a491d320914029828f02a603a405288991bca2baa122c5090556025408780a9011a03440f08e9902a6143428181df06ba013c06541e1851e054c052843483bf1fdc05b87a0821f0a3c074850d0a060abc1528029005a06041b1808b09622804517810b82f604063fb876700c60c9a04bc049051e03a4345850d0a060abc1528097015200a40c083630962091450040978d16142428182ab054a02340488a49163e2b1c04b82cb166a07b421381dd07fa238204bcb1f0d16142427d82ab053a114c59b820f0876178c480409582a60adc27d829d023200b404a80d3000d025627d829d023200b40a982b7118602540a984fb053a046428482ab01a20c1428685031bae025a071c085003d025e0a9832b012b038c04a84fb053a0464016828f0d161434284850305560d74054808d012204340688a49084a0f6c3d8809712e5038e04a84fb053a0464016828f02a60adc345850d0a06038c1ae87e1021e0f6a071c0950d1e) (ReplayFast.packedGroup 6 0xed40ea80c50c12182c0fd84830db1014e05d80ad0b1e03840298e9f00fe3acc0c5823f14f9014e03f80bb008602b407086470c92157406a82a5053a091c34482af10e606040288053031e00cc3ba83df0fb9038605d8043015a15740b740df88fa0da419e40c180fe02ec02180e9015a03042ae86d302de062c7598a9e818302ec021864500fd02ee0648081017616a403f80c10c8a2b0c31386290d1a1a241ea842f0eed0306060842f01be01fc31683d501910306024808101be00c4060851901c23a7c2c785630aca0cfc19c836902d639aa070c0bb0d121a34300829d05563acc10540df81820a9414e80810176091c06483cb00920294347868d0d160abc49c856f0ada163c4558923034206941c580df0bee050c496854b05e1037e34686890a1213ec42d40c1854a0a7404080bb048e16a4064807f0d1a1a2c5968ac10c8a08fc49e868d0d1207540f7860103a610bc2de83d08177030459780df0bc602ec03f81d501c1037e05d868d0d160a9414e824701be24f205dc07f01822cbc064862d0c52382c06483cb0d1a1a2c48b89b3017629ca06fc0c1019201fc31380c4818301fc32d80e1047e03040c1818b06162a82060c04901920f2c27d807f01be189c152829d0cb6042c599824701c208fc08787d700620ae43478509055604ac0ba86fb000e114c1078a7901a20754072892b01820dba095c07f01c2046e11f816c821f15742b7816c81bf01fc070823f054a0a74123868f0d160abc06f410b81920f2c04085b70b69037e49c856f01be068445540c9810201fc08580c90b5a16c4087821b1665043e0858081019216c403f80e1047e0a9414e82470d1e1a343458645127a24e4087811b165e181c590411b8b1e1602070c0e11581043e152829d0102032412385b102161a3c34582af055624e475981a1041a22ac477856f11d10326085807f01021a3c34582af054a0a7458a80c90b522c641238abb0c8a08fc49c856f07ba22ac5888eb30341042e085810d814a1a3c3468eae8217020403f810b16422c442d686d2821702b4040807f07ba16b402180ad0b1e03a63228b2c81c3196c56240c98bba2c52062cb2f0d4a2b02040c0490572029428f80810092155403f80c50c8a2cb4560868d014a1a2c2ea81d701ba01fa062c0810092155403f8ac1047e0a9414e8247018a18bc345807f047e21c4346893d0d1e24e402180490aaa2744052867f08fa133c064891d094e0ebc07086b30b2e04ac2ea88cf02da2cb40ec81db04ee183436c40e18d161a3c49c8043009215544e880a50d1a2c842a58eb3025638c454e85d5119e22ac0c28b2d03b2076c13b8e3c81930cfc2b440c580920294347868b02ea03142aa8ac1047e13440648939059a0cbc4b4868b0092155471888ab1bce09aa064c0490d1e15742b080ad1232189c19987d6818b012415c80a50a3d020602482b9014a147c03f80810c5a0124152829d018a189c05680d50aba0cbc123870502d9031603f80810c5a15ac02482af053a032407081a1018a0cbc457817502d90386064807f010218b4347868b01c2037c2bf40e180fe020431680a50d1e1a343458689054a0a742fe81ef048e22ac49c81430b1e152c0ea8abe81bf010c2c78eb30b01032603f8043010218b4347868b054a0a742b7880e818b2484371408180fe020432280430cb60a9414e82470d1a1a243c5823f158a17ec2fe842f018a163c2b78abf014a1a3c346854b029a01fc11f81ef02823acc53e40c580fe012415c80a50fae127428f8abb06661d041e782c115550206152829d048e01fc052868d0d161a2404085fb018a17540eb80c9158a037611f81d281931a2434685fb0ad6012415c80a5055e0aac14e86a90cb60354064820d03421db4197851e8193012415c80a50d12147c1998935047e3acc55f4081814a1a343458081018a174c2ea83ed03ae01fc06f80dd047e032206ec50909f62b1455586a90f66037455f40df80fe0294347868d019208fc56286a90cb62afc3898f250a9103760c8844e819301fc31881d31589031603f8b331d3a18c2040c68d0d1217f40f780811d3a0992040c68d0d1217f414e82ab04161a34052868b0ba60fb434485fd085e0a9414e824700fe012415c851f0102069c0628335066603543818eb311da163c3708143026a05d40b6807f047e0f4455d40c58fae163c46c8eb3065a2c42040c0a50a1a142427d8451120e1ecc0408eb1063e0eb205fc0490aaa231a04bc53b13e2159a03fc07f0e0d02561aa80f880ff01fc1ba8b2680ff0254024807f0aaa2cc42c780ad0a320294346868b158e025c59b86070bc62cd479f85d4812b012403f85551662163c04a4097958e01fc28c80a50d1a1a240d385fd163e07bc1658b35027a074203fc049014a231c598858f00fe069c58f82cb017e075c04b8539029a04da05fcac7034e2c7c02488c70d1a1a24157829d03a207bc30080310e9610bc0a583d5034a11f4054c38b0679025e59a868f0d16142428185bb0b7a15942b1899f1226108a03fcac70092231c598858f015a2cdc03f80970bc2178c05f80a9163d02fe02482b9014a3a8a054c68d0d160f442eb81d0812f01fc02488c71662163c15c80a5055e0a7428f85ad0a6e2c7c17682e70f0a0e2c0f786c9034a052a03fc049118e2cc415c80a50a3e16d437e836900fd)) (q (ReplayFast.packedGroup 6 0xce425ac1b7067912ce5da8405182d12c61ab8112895f144c25444ad9f0e0cf2255c3f907f62ee2254c3d308b30b1c23e833f0675047e08f8458817700a405d42a582b20a92159c16d056509462958250836b0bfc0da424f849e0ce205fc0ef017d118e1db84628267089409940d980020362249c5531c990d2e25b834a88db149c2108e66875f154c1d74365805e0d920a0c02b0281089e11380d0821b155c086436f8b5e391a095c5af0255033e1e280ce861700bc1b7428b85160c2a064c235019109c615a8270821711b408540d5846a0352241c52b05a511ce003801f011a119611880d088c7140428383b905a60b44293842688c306e40cf445d845a02ac0f6445988ce0884355445580560cea1dac3910769113e32d85f0887b08fc0b84435806a1f62077c123024a03ba219c50f0a0a0ae415a835c884b148430c85488827148430c854a8807121419443f786ee0c9a1fac50f0a0a1c341ae43f1886e293a090c2f900a5026e04d82c6823b1dec741403d823a048401e43ef831e15e21efc4150836014a1eec2e907723a0a1edc33b076e0cf21ebc3ed01650f3e15c80910dfa12741e6c51907d5036606c805a82830d5419b41138aae0972060c3b70b6603042d9811302820fa21dec3fb07a50ed62aa833c85ab0ad416a43b18a1e14141ae8129024a015a1d7c66f0b050eb60fe8a0486eb04a4091807486df04a40918365871601d21b0c6450ad10d2e12b864e868f148430c854e865f0da403a4275877a09d2099c2a7053e088c0c08132865b116427b845486570adc15c83b907390c2e275811885f311c423482e885e305f40bf804885c300bc1c5833884a30adc171825105a612fc16a40e19d06161c2c4855301c10b362d38dd51ce50b2e2aa839106710b0621c83d0856705644b48ead138a04dc0cc82a500850ac61dd85a0855f04dc4b481490502088c02142ab8a5604da152c28f003a04441d6429d897a1952149ced70523088c767428f844e052213cc5290f7109de23b85fa84eb06f4038808a84e311dc23982d484d7160c132c58b04ab06fc739425180de138416a846900a5093e295897506760b4c23884dd09720ee4029424985ce3a0c0dbc4db036d09161a282c2848719142e34241890a0f4a10fc165026908760b281368437056410542198336052a109c4bf00a5082e09a825f026d080e12c813883f70d94280836083c317f4301846d0c45076e273867a83b30bcc16241cf8936044a0dbc46b00fd06d61a9830100a5069e13f81188323070412d8048830b1014162417985c60e720b6c129024e056400e4155848e03aa0a9c3c50b41054628983051132399c17482e706b60edc0a0c469027b1384029412b8cde17ea087c5850b1637e40a3410d89360cea085c5f31eb103a6236862081c3138c14285f90cf1035623d80d0819f14fc73940c988f6188a060c4bb097e0fa2021c04307dd02fe0218ea88177010c79540ad80863d7a052c04309250206021824280ff010c109406f8086033a029c0430a21012615980438086014c2d5806f014a1a3c346807f00923abc59140498086014c2d580ad00de2cb40248557030e0cfc38b80490942010a03fc2ab054a010c02985ab02ea0294037817b13f604e40f6804900560ae4461406f80de0124021869b0d8d01be056868f0d1a01fc05f80c10c0e01bc2c78155117e05344ad406f817e030430380bb01020124021855710921a6c05686250a1213ec4e8806f089e156438583f107ee1be447983d50b2a1fa205dc0ad0092010c2ab869b0d1e1a3448288bf01762292060c0490086155c34d80ad165e39ac1b484a10ce902fe0c180c1029602fa060c183029602b402480430aae09ac01780c107160316250833c8183020402480430aae212434d80ad0a1213ec2278ea5086e1be442780bb8b1e23a203fc0490086155c424869b015a0294347868d00fe02ec1358dd10a920bb40608a9d087a0314545881b05c1031605680810092010c2ab826b017e030454e843d005e06441c58e97067a215423e87408183012401780ad0086155c250818b00260cf41c58af6817f02b402480430d361aea05dc07f0092010c34d80a50d1e1a3405d8eaf164901fe04080490086155c424869b0d161a2428484fb1d662afc037844f10420f5c03f406f815a020402480430aae0abc14e814b034a00bc1c5806e81770124021855710921a6c040868b0a1213ec48282b1085e113c05d8abf1532132c1e88f4b0b7e229a05dc081014a1a3c346854b032205344be8aab1b662a0a056c04900861a2c34485570d1e02b2040c0430092155c347868b0d120204056c585030605cc11b84a10c75020602480430aae21240408af309f6142434d844f00a616ac58c8b1b021a2c44303868f0d1a0aac14e8b1507ba14e429b89ad029a0bb416d86c11cd626ec10640818092010c2ab884900a616ac58c869b163604345888607017e2c541ee853705da0b9c4e7838b1cd6063c50f407f8d1a1a2c0e983d10b7a1b9a029c0490086155c2f7404380a601fc11f8049010214640218e1d0722231c45d8aae80a7020428c868f0d1205e4021405180a20082021c08100fe1a34344867f055e0a9414e80c9017602b402180c10b52091c02989d1165e2b0406a855d0c92191c11f8df7127e21cc54e818100a23acc3ba8b21036e) (ReplayFast.packedGroup 6 0x3b9a085c52102150e5622683951d050bde17b83ff0589191e124800917ad18066df8249182d169e1a282c688e711cc01044af889a0e4c74143f189420cea05ec1dd013a02f40e840df81be379425783f101be036c2dc8d4a8b130d340bd818687e3162406f426784ce18e206fc08d0c0212bc06f42498a26000433e40df8a52317c51a83f901be2ebc124896707e1092628980010491037e2948c5f07f2149462d85130002294462b85a718ba063c1e980df1cd5180606d84af0a1916461e580868b03053430081468217042c7824573801e33d2286c08d18a912be2578de50a1a12bc32383cb12ce0fe4046852906860024255800f189a3ab42ae8019030608fc6418f231909143604684af0a52036c2c8896680330e5c0cd8a6d0ae6006417344af8a2600042c083f9095e0b1c19f83bd08fa0cec06d85b90a1a37cc11f8da689f70fe427d44af895e16041fc84fb01b60234637456d888a15b22d3c5250a2600041c484cf0cf20b9c14d82ad0616169c0cf85868ceb181c21d869e895f16041fc84ae8b03036c29485811b4616e42948581011a31ea2c0c6750b7219d42c083690a52149406d8db50012301c1c88db71cd6060c0c58ead1a2d19d633a85290a26000433d867d8616092233dc009011a2ee233cc00102da133a33ac52901b619b60468c748b730fec7ba85b88cd700245ea4669867e061a333c3690c01076e2ff828503b5175e22282e884930b841c5824881b7036c008852b0bad19960468c2a8b47168c0a981cb0392008232ec2290c45175e2eb8c9a8c93024465044f19942023c61543f1811a315a06dc52b01b61924008866281b714ac06d80110c92145432e861507fa0774041850d07e20f442e281d1090a13c46cf40db8a56036a286c1dd07fa145428980830a1a37ca06dc0db0c9200446574663812232c2330ccb1011e30b232fc08d185119760468c2c8cab2f6c2938bd08c9f02340488c468c9b0234631464b8a523342324c0110baf036c3258649080a259c31b85d70a4a3332324c64b0022192417985b90c53024431446498c96004406d864901223794314464b8022036c30786171eae191a0c9c6c30325192629285291b85191e528808d0a4a14a4640463b8122335a31bc091199518c616e82c28c5b02340488c788c4b023461a4617811a30c2307c0910c2d06160088c8c81b7024431280110026036c0c2862d0a56183a312c1850c4a004429281d919ad18b62958b888c5314a466d46278a5214ac6c5462581b606140088b5e8c2f023461946158a5614a465b461388fa184633786408b2714ac5bc41858a5606142c980110a56004c307cf0303063ab4644459381b600445ad4185811a061400885250b26182e1fd82df858a0b7c1e84593869a164a0c2c52b0a52149400881848c130d341634601830639aa2fbc01d0222008a2f9c00d177d165e0e28e728b2b0fec1fc8b5488ab14ac5fb418581b611545ad818516c511560088b6083b30d34277418587f2076206dc52b01b5038e238847501c5036e048818501b63d3a0c2c091001a165429280db011a115417981850b2d115604680db0a26304c63e8405010a386422a45958a52036c2ca45f18022329a2f3c0111929178e302863f0bfe367a2b1c00d00262f42286c237095b11f447f85c681b714ac28680db0a2600042928529095a004465a8cb3196e163c1fe83d308fa0cf419d8369067e15d42b186590c8a12c465d44ad8a52143406d8513000200340088cb7177e0ff41c884ac8a1b14ac06d8005000200444618c2c8953021400e40db8b12036a0d8c0010951036e2f180010a2606c419c833f067a003400885290a4a179c286852900022ee42f88c83030e05d406d8055810a01522f8c529002631342f7c15914d9179e2868ce2836306c42f1c001000a230a0d8c00d0bc60bcc0d883690a522ee41c88c831cd63cbc0c1814d028e004c62645e38022149461a45e18a2609aa286c3f90a191776531801e8baf0fec0ec45bb83ba027222ac00108aa036c02b45b987f60b122dac08501c6119623280208b4313d4280839a8b3706fc00e4597802230ca2cac01119b50996289866f04ca0eba2c9c4ef186916461fc83fb18e916261fd84ae8b030fec286c0010a2612b2257c001095d136e26d850c8aff004c5e041bf81a211e4010410b9e1605840a38149021606fa02cc1c5039601622bdc30f004515c611786228adf049409480548a770a4402444b38a2a14ea1abc2890bf90d461a88356895712ac25945618a2a15822b6c30d05d1158622182f907cd157e10081d08abb28ec0ea455b86863cf209ec33d07b604f22acc4f509ee10b22a5c66f0c6d151e11f8bce8a8b05840a442e3824e049405741bf85c606fc1718551077615ec2d241bf837e154229fc011179514ee33785fc8a6b14542ff85fd08de138c22841f383e6074222cc51308b2020a299c30905cd14be22182e88a2312e425f833a8a1b13545e9437f80560dfc1a883388a13145c00344fb8ef613ea124c2490679030624d810d01820cf2281c00f177913fe25c805289f70634162442b97aa003c5e14429885613fc21444f3890a37aa278c42f03de13ae30285fe89b7004c26c44b18056145428984b106750d5e1ab805289b300445dd44d7837a015226ac00f178113460078bc4899f0e24265c2e71d06))) (q (q (ReplayFast.packedGroup 6 0x334a061c09d000a030c24981b1064a15ec30586170ab60aba2bdc097036218a41928de5197914360068bba864b0c94268c1b1013a18940d88097002618a21f8c33d0c6a160a0d8c01103610e7e2ab83f0818b155c06241b1873e06c4007809709a23794687439f812e1a6a0d8c1b1012e1434192c0c30aae15ea0d8c0c30aae15ec0618557012e02740d883f90cda16ac1928697087608044d480c6864b001472640c381860c941cf80970c163322192c0110186025c00784d11a35030e04b80c30cca327432f83fb013a00046f28c9f0af614642aa83d107a610bc21b847d058e0b14654833f05da0bcc19b8ca303b60c94302884d194d199611f809d1361030e00880c3012e02740078ecb19e5030e32f83fb01860f4232fc6a10d46199411f820503de004c51c865e8d4b0f042d246a380221a8604b86290d3702740078ecb1f2116960e485a48187030c1024697811a31da349c5550f711a2e0078c9c8c9f004464f427584ea0082323c557126118b611f84850d491896765865e88831ba422045f5890a25b445845d3847e15722dcc30906ba041c72e457b87f606c22b9c573193d14ee1c58e82816b02d4518448f97ba002464c43b1801232521cfc08d1879076e0ed85fa864b1864212854f03923cea183c00b175d08660468c3a813f18147114097813e086404b839e8443155c19e40978b7213442bd865f013a025c1d8838b1d0610bc1e88001013a197c1f683f91f0602341c582e71d0608842ab8c4918a20c1c05e8c4e860f0e2c17383071d06088428c846b06160e5430c80530ba6123c2628336812f000400283cb064a312c2c7809706d20e2c04683ef17590ec604680091759025e1738e8305da10bc04b83b107a90e7e04f8219013a16e429d8ecb013a02841a1839f068602740468c490b1e27041b4862c8af7023461f439f9896259c1fc8f830bca02341cf8c508a7716e404e8ecb011a3112268c09d1d9512d62c780968433027c1e5809d0276086400784b509a200140008325055d134625a84d1023a0e2432344d180020e2c18584cf055e04761fd811c896b027400284b509a2147c2ab85b90cca062c29d44d1813a16e4332818b09a216bc29dc00b0a8e05ca268c00b02de05d409c81d71e962f3225ac00107160b9c74182ed085e0f5423e8867066d0ec623e833f066d0c961c48555099e3a0c28f829b055a13f4285830b033e114c2fa858a853b155c726422186160e2c25a82e08433003c04f85b90c2e0d0c09d821907f2088414e8325090a0234268429d868602742f2829d055f023461b429d83163c8c05086248433003c04f85b912ce185a0e6c00b1785056e0468a3c813f027c048821902b60274050415b813a14ea04fc09f0c1d02860b4830f0142193c2bd40a182d239e4050857a813f024410c809d0002056c0e6809f055e0a7453484ce853b027410c809102b6027c15e80010c760a7464742af9b8e2c4c1578d24813f07340ad80910432027c31d800b07622f12343c00b181907360ad8091043215ac0e68cd682b7024410c86870d161a4c0078093013a00040ad84cf06161a560048a1c82b7056c69246938002371c58784ce8d17003c345809d00020af414e8d2500120ec45eb468b813a003c29d4687843202442b5809d001e073429dcb0f0a76348a33ec35100a6123c19b464f81aa153a0adc15b055e052409b813504160a6c28782a903da1b14209820e8a77086c756815912d2052409b81b9050214ea307c00f0c1d0ec61cb8f0a855f3cd40ad82ae84870774121429d82b60ec2148c2910085086610c8091053a183c007864e8c5b266404b44d198a2003c61e42198432024414ec09d02b204dc09a8149028e19f414882810d1508663438091000208642b584cf0aaa18b4185800b143908663438091013a000414e8d25191e00245eb838b05ce0bb416182c5067e0fb420282e1066e349c28c855704310a7614e84d08d1f002c5e2429d813a00041c582e705da0b0c162833f07da101417083370a32155c007809f19b608662c78f2f0a6e0534302820b053a174a070c3970336038410c468d83d204e21d8c137026a082c0a48147052206e40c0828107620bc2345cab7008514e60a686050a71176e007864881d3176c2e9822f01d11a265eb8009191d134600584d08d0f024404e8ee91996003c7658d1c899f1554267467d826e1bac0a4445983060bb479c8146817b0804102409d81b602f404e84590c530234617445981b602f404e84fb07f600042948cc51bca116465e44fb812232fa17bc00b17c109360058c06823f002c600409d817a047c04e80bd0b721922110c08d1871027605e809d023f183c294808d09f630e207fc685023d02762dc80bd0a4a18ec04e8628813f024466c409d83ba10146f9809f013a0bdc16385c50b8e093425b8221069a033448680fe8cf3112c174464780162f22316c0011522133c69246018016303a2f0c25903d901c60388e82817b003c04880bc899718245bd4431831e39aa06fc5e104ca10c205ec67d1dd219f406f86470cfa037c00485290c02132c6ac862d080a02f2265c0df001214942898001049219e450e8c13182a132c1b48e351cd5191e3238d1c8cfb037c06d867d1a2119fe7448ed68cfb037c06d85291b5a35340468c7103e707740ac81f28cf7283c79743ff868a) (ReplayFast.packedGroup 6 0x19601a806e80a700d40294049806a0122025c0351d0613741ee83e70ac213fa01dc02f076900d601a816d086500e62d983e2806b00d40948127019500de289866f0966050c2c24035807200d401b850f0a0a012c1b3403986ba00d201bc03501de0d7201ac0b500ca0c7c03280e700ca02d40948125024e055402e80fb13ce02dc01a8039006e00ec3a840398252049409380350f1e00e43a740fb80ca04a4092805d0202279a032c065073e03ea080c123020100d609281270f2604a409387a1006a1d4a091c129024604940b087c3006a1d820b0c1290246049401d80390ead03ee07d80b5001e05b454640fb825204940aa805d016a003c0b089e3068a05ec07d41618252049c00f8ee902c1056e01782ca820304a409181250fee1efc01b875e81f702d4091812703bd03be05a831f01cf02d4185832e80cb0194285850502b610b415182a903da03bc08086b10536091c091812501d61abc073802901f627744fc89e705ea27fa0adc0ef02021ac4151829b048e048c09280eb0d5e039c01482e303ae03ec06e89fe81df0404151829b048e2a9c077847d0d5e1acc5588e8f13c90406032809105460a6c123850b055214142118101011a07b40ad8ae115d22b4451b823f07fa0ab20adc0c3162e2c740ad82f5847e1014156c1dd1199019603286b1075a00040948123055a0a6c09382f5061601cc03a83910342058400f432f80222b2217ac0b505ea0c7e0048a1085eb02d4061869482030bd4553406585460a6c12380b50246049403280eb0d5e039c01481010d6e03ee0aa80b501f6002451640fb8252049411f80fb142228641a2886f086a1dca080c0b500122762025c02b00950196294800109fa0a8c14d824701de0f8418f85ad057602d4156851f0aaa0cd40c083751d060694080806500222852080c0b5002227aa05ac101067e0d7c18f89df065e02d453a8101067e0d7c0fb8a690a4e0b5c1f6831f13be0a8c14d83d308fa03bc123839f069229921afc6af14ca040419f8129024a055402e834913bd0cbe1a68a5a8203040450286bb083a296a080c10114ca0c2c2ee4101816a29d409481250642055435a810100ba0fd42a9856f004e1ab2080c32f0d821ad41908155016a29d409481230a1e141450286ad0aa61c341af8100865f04a40918327005a0cba360c17b13bd1ad6151829b1b9a091c07740b58d6a02d407d8a0514aa023436082371c5d1ad62db82a9016a0a8c0f646af8246049401886b501d902d605a8a0501f705b435740b581f6296c05a82c701f6296c1a686c2816b03ec52d8125024e0fb420280b48d87277c07d8a5b004e012a07dc6c301f6277a360c123024a1b02361c03305460ab42958181027103ee092812901f614ac0aa81388d8300b407546bb824e04a4065800d14c117760b685dc8d73173431146b7801228322eeca6100262932219c4330bb9101e19f848285eb030c55b40658252048c09282f5080e019442f80350f990196030806510051ad624e84a10d611ace23e812902460494151829b005203ac12384a102aa2ac46f7805c809704a4092856f0096015a073c02d01cd058628581290a1e049c0b046b182460494151829b075a091c01880ea85eb04a409182f50d621acc01d875f00d21d92359c129024604943ac80690ead1ac609181250072018c01b87be85eb1ac401b82f48d6304a4092876900761d6a0aac16d02a91ab63568a6489fb039c1d6415582aa13f42eeca870022293227ec1550867004c0078a6085eb048c09287cf00c21f120aac6af05ea05521d6c4fd0546141414d8247094603ba17ac2a3055a039c014818082ab055417a84330d6228643588a1d141a282415b88c314061acc1b483ad0bba0752359ce83085e22c45278a2d0bca289a358c12902460e5c03a44338252048c156829b0342288c016807282ab00b421940e782460494151829b0122039c0aa42f585460ab435982f50d611ace35782ad053615ac0d08129024601cc219431f82520494000805682c300740b0831e8d6310cc357c00b0d5d0d76287850506b91abe0048a4c8a9716bc2a54433940a003c504404b809610cc15e850b0252143c0938007003e00740b48097063d1ab653883f71409177611b88a901dd107609481270bb9105e20b841d00a50abe29282ae8d5712fc21346a98a46153a0e1c5250d510096295816303860092237c46f01a11aa673c8191027111be237847507cd02ae23a80aa8d4f11a42608052894f0ae475d44898646129c37986ed09111a8e29581348993132432b41cb8792072a0fac1c103e9070e0e181348213098408440ab81560342090c121074504f6288813c8d431a846818d0907fa3102350c6a11bd2311a350c40507f6349a276c4ed0659072e0e5808a8d3716b41f4413d88d204f22a5c5530a9519b63368e668d2f3a842ec467d87b63a1c19e427f848e09fc076466d85ae06dc1f44665845e153a109ce6705a611a4109465f86aa0b4a312c1eb107d182e1c580c48b0700a433e429d85720a72060c55701810a9615382a4873f00c41cf40c5806203121bfc55506fd114e08180ea83930adc6ee40e181c229b40e482cc81bf114c27c80de8af7030c00344d1818606c212ac3af0b160f0412a4325878a1b12157c169026d06c615c8e52818713440d883250af6030c1fd8de5090e)) (q (ReplayFast.packedGroup 6 0x752063c09d01b63184000812318c61a4c28a8513012230b4632843b0402031c4588691846e1a42349c09d18a51a4638d8c6c8cfb00245d84619813a003c61645a5813a036c65645498a4a146229ec00917a1146604e8cb30a9202746a0808d18ce14f4659851902ea074400781ef1496341228cc09d01b635c41248d7d011a319c0488d870b4a2e2c28c85b707fa10a41a4817b03f621f228cc09d0a31169604e80db1ae209246be8d410b4a02446c3823f1b2a16446c985b9800a000447c80850ada16e423945eb801e32ca2d2c09d1966169404e855d1a8116960078d048a9300245fb453d83ba14662948d9089a7002465940ef85ce144c0008e83067a03bc19c44b78a523602058c08d016111e62a786a50a9110b623c842d17a111e60c4818f1a0d10ce303853d109d05e627081788833106434b44058b6e1012150c02b0541095e048867c847b095c11e43c5860a0f120c8c49503210efe15c8692856717bc15940af811a02ba19ac5b3077d089611983348143149405040cb844a032a0e2c4bb086504f6048813c819f071406743f18aaa0fc2212c5ff09c617f21e0c2d30782109430c84f90b4a1aa222dc0e50281110627084e30b1510fe1dd858a885b062c5fc44058c220ff42028d3e87b305ec707434b8722031216dc4d305b508f61a584b704790ab615683d91a3210e469443d9887610fc688438583fe17aa1adc01313290b6e22d82db0752110436b404384fa010a17accbf001a2f1216ac00f197d09e618b82d508ea007a0edc42d05d102ae1a4818680a3063c4f94047870a01446ee8bbb08f23224023800d191501460288479191101460238c8b00a20b542958e17191a25d419f800d1776399418988a30d3501461f680511922322c06d80010156323436682f506aa197c6478c93015a0bb42c785190aae0f441e9842f055a11f429b81410c0a076a055c3ed0d9a323c0558487192d014607c83191c0e05a402840ab81b600041c282411932124c6498371081a0c9c10a8bbb067e060c0428690808f14ac1c2830511323c8405b865f067e0d6c64680470156325c2b682791dee0f641e2842681571b34647808708063262023c52b1e42226418280071d6e011c75c821f0156007a23cc6af191a0e143598c8b001a3d5c5dd8c91004e02141578169003a3bb4442822d08f20342359c3850d63025c73a46af80560e1400380c30d5b024464743858576323c15a8c89056e322c16f82b519120adc64582b9191a0e145ab8631868a18c419343858576323c15a8c8907f630a41c283ed03d61fea353cf4d05dd1a8e295809d1b11125e24b81408d3700b4042831700ea045c02946958206397233ec49d0062100419b8519070e0df41f483eb034e11a42618052880f0bb420343d78002070e29381c281ef010416380f707ad19e63368c39196e0fec66d466d8c5e30cc2028cb08c5f0ff41fc8c2c870b0e14647462b801e340230fc00f177d184662c8c5f07f2314a2eec4f90a0e11422dfc34f00a50a862ab836b0cbe385c1dc82a08b07103c34d457786fa3c7a090c38706fa0482057c103015d15be01780c08a870fac1f48535888e143e20580528a170ee41e380748783399c21283c10201141632185530b5e19bc2a5863908fa08dc4a083d289ff0e0419c40358b6600d21c9c02b05e90aa61c982a8878b3bdc1e282e689fb082c0c0430f829204dc0a3830f026903260648534850b0664087828502950bee1b982fa899f16cc15d8e4489672ff45f9859117e912261bb8e6a88f733740438cca886b141c72a40a9805e02a2198c2d106620b9a1f3c44b05f30fac1f38e8307ba137425c82f900a510ce26e83b700a510b6270816086070c0c33c441d8056030220bc52b1d9510462318f1e859307747a542a18aae0404164849506750a5614a82a1033d0fd604b81c8878b13841e243e18556008c05582d487bf081c10480fa84ab19bc2a98254878b0b4c73383b702a9039e17382e9076e039a0d3c0ed034e03ca15fc23f057d04f628a849d07d61454289849d006204f41f4404b8a2a012c1f543bf89360fa21dac66f0aa61612148c55705210eb614a82a1034906e673b81b9052a06921d3c1bd01150dd626e83a086bf102c4ba435d8a2a0fa2065c27b01950c5618a892486a308fc6bc43358a861ae211ac47b046a187a12cc25904fa0122197c1d307a616fc317431f828e052415586a3061f0a040b6430b82f62574315817085eb1554178c35501590b8e23b83b900a50b2e2268e82855b322c64b8437191d0aa61c1805285470efc173423d8fe208f214dc00b17bd0a46246833a84a306e40d0424f899a0e9c244424785420a9c0f64035811e104401a4045808a00720afc58f0aed05760ae815f0091084e2d785530c21077e27082d3076e05820e1c5ad081e00d20dbc2b71c0e14940b480a111ea00861878020806b00d41f341b587720f141d7419186fe12340294035806a19b20b6c0350521058601a821282ab00d420b4151806a1a9a09ec0350279050e01a867c825300d40e14121806a0482093c0350b05030601a80c0824b00d41a84123806a133a080c03507bd03ee01a82f081df00d40db40e7806a0942065c035032102de01a8150816b00d40da40ad806a093a021c0350085029601a80ac810300d4052407f806a0202037c03500fd) (ReplayFast.packedGroup 6 0x34f21e6c5fb0cba180a1c0c091079a1002087c381021d13fe03984e90735095e018849d04ae0cda213c4f509ee109a275c1dd01b9132600c82d2897719146af4081810200e212fc4bb097e0f92123c24704be0602262c40f0b5a0f8a25bceb9043e1782256c4690a1d12462c78b9688ef07044d2446b80ca197a22cc12f02a5095e1c582568817149c2d680e9098a07da1aec40b06ba0bfe2058e58859f0bfc16783b71e3d114e189805288a3006473342a18a4e0a82227c3530b7d05460a8863e87e7352432d8d4287bf00bc27f43b1860a11b2091c031024505b60b6846087130d0c2b44383998a0fe465f436f8b56194c2ea436b9cce1aac16943019a1a121468142e38cb6057a16fc00916790b360058b3e8097006402542cb803206c2158c00f16b90a3e00c850884d3006413441118046007403581bd022103060188091018109de01884a101e909a6225804a84bb0fe416f4259856e39ea127c22b04b10926235845083e705740a341cd8a523a8a0dac02908a5054e15c8eb482971454289825c825f00641aa8898825b00640008e170cbe0dac2888471021f0e3c029410781aa006400082e7059602d40298929066d0066295801881df0c0429740e186aa056a06fc00f1981036e00781cc81b30ec45ed40d58602175a067c231051d031e0e881ef029605240c1814d0cf639aa04ec3d113920c9a038c5150a2612b41e9406784d2132201bc15305620b9a00cc019006e002403383cb019d019e2a4809d01b2019c00c88f1006d019e1b78019006e002403380d500e20274331852d018e32d41c48caf01be32e406d85150cde043c222827705d1037e2c880db874a32ea06ac07101aa060c0a580c7003200dc04e8e8301b6002465a40db8a26162c22085f909d9019e1b480d50032019c01b40d5803200dc00485a505ce3a0c235809d193614b40638cb513e632ec08780de818f031c00c80370012033e04e8662818f031c2a480710796035404680cf0cda0b8a067c54900e2006401b809d0b1e033c2bc836906ee03bc25b40d58032002401b40cf8032063c01b40c7803200dc0058019006e02744784071803200dc04e80db001232b200cc36f0032027406d85291aea01c4292851901c21454289812d036901c606d8019013a02446b74019819e027404680910a92031c0838019025e1a8c65a80d50cea366475681590ada05241138a4f003a10bc038412f820e02340638091019e027409781f30c4d04be294808d018e033c04e85490a2614540708107025a0b8c1f98ae315be0db42428d9d1d5a060c735824f1e4504b60ee8ec107fa020c0e98ed103de0f4412085c70b8a11f411b842f0c86178a06ac5291b2d033e06c809d019e024468140cf813a038406c80db19fe149428c808d1912031c1e5852908521a84684810703ba19d4685812f064215b42dc80850b6a04b409880cf003a206446e80d50a62237a097c5250a520c840fd8ce911a6091c09782cd106e15b44b785710a6225c206cc249013a03641c1800f0c290e0e04e866303fa3b040da42c986d2062c10a4249801e027428a8c9b0c2a0234063862f1d82077416483d103de171465c842f09d5038604e8383049203846bf809d1a7a32bc2a480911af619342948d8107fa3b0417181fd1a0103861c18249013a32bc2a4852d01c218aa1d5c00f195d0e0e04e80db1ada027406d85251ae214a46ba808d018e041c0ee80dd1af203141cf834b06d20cfc6b98e6b030e05ac6f940378a920dbc06d809d17e2000401b8bf301de048c1b48bf90a522fec0468091018e2fd41fe8e6b05c610b201bc09d07062fe42948036870715ac06d809d17e214542898383085a05cc0af89f3046e19645ff80910c822fd423e836c8707036c04e8bf1011a02440638bf505c60ff42948bfa806f02745fd809d0a5a02340488bbf018e2fd433a8bfd013a036c5f8800102462fcc1fe856d01063b04120847d03fa2ffc01b8bd086df02740838bdf0012326a171c3d1085e0ba474182ed06d216047974107813a041c114c0cb19e106d604680c6820f027406d8d3b049234f42a480191a86041c5bc80ab82f602aa083c09d01b634ec1248d3d1936024469f81b5020e351a112c3df029106d62e584850b223522083c09d0a92036c69d80191a8600140008395010a15b4239830900a6041c72e805702ea19a206cc09d0197003c64d40c7813a314c04e80c718d6036c63080cb18d203643308c6508960bac33e40d9813a036c63080cb18d2031c63584af01b23a0c17481b518da0dbc09584770452150417186230b9a12442a541b5813a032c63480db18c2036474183690002048c1d28c6281b3027406d8c610002032c634812318c6031c635842f088a30b42a4852d01b2310408788b118d9043e25780370922014c1c181b505cd00de33785130426152c0878237032a0eac1668225006d036604e80db18c200040658c690246318c0638c6b0a2a144c0fe820503aa31b411b861306d9032e04e80cb01223192065c09d0c3231042a4809d01b631842c7844f18c60db423e848518da032c1b4832305ce116479140cb813a113c63185150a260c9c10a85ed0aea0cfc0c18b510cb2052c0a3864101960362227c09d01b63184077824906d20fbc5d840c7813a031c63486930a2a144c0488c2d18ca10ec100844f0d22)))) (q (q (q (ReplayFast.packedGroup 6 0x3cbc29b84b51be61df40f881f90c1a0d0411c81b30db1035e2da808505da3cbc0a680d685d70adc6fd8bd105d20adc34c8b69006a0c046fe42e98926103468342d1851e342c01a8d030b220c042e58c8885471214747428f9d96042e15b82e902160a8c77484fe84cb1404451826482170a3c774801902163ab40c18f03056e39d413a83090ada0b64168855d02f208fc5c842e985d20a3e016828e85d300640258ee9056e39d467480351a16021c180832885a315e42068b3e859f0ffc5b6427584ea0b9a151c0191d1509d6756815904e907160e28bd484d33b2c680425f846e1af212bc39705d507d635e8cca83e700d42df41cb93e604fc10241a79d9633c20bcc2b70b5e124c2f2866f04ca05e41e64195801e33520b1cd091d82310204fc20103a2027c34f412182c604d206bc1e50b35017606b805c81df05347b4403584c600d2067c17b1d8d02ee00c8eca806b00d4091849d04ae024405d83cf04be04841f240bb806a00c40488257093a110c22381a7098e014c1be82a2806b03bc01a8195182202ec0778035032a033c608419581de00d40f9842a81df00240778035032a02ec6694195801203bc01a800b191a051418f80e7039633340a682ed15b23342077c00b03ea00d4134803501de0652134cd0105d234820fac035038a07ce2ef804a838b002464641958012334a067c0cf07cd06360078cb482a316c428f40d5801e32ea067c09717e502ee2d8844b056e0c0c16783e7003203541ee8e830a3e06341e6404b8096011676581591d5a0a3c0a48281041e0a4c0678044809705641528ead0de2052201ac035009602847748bbe816702cc052c13703ea04e2036c1e31cf100d600580348097003c01a4039809206540f940358ac203bc2b0806d0042029401a8be71dd22f7c18f80e704d205341768f2f17d100d676680a5064200d40258ee900720c7c073814d05da3cbc0d78c22807300e42178bfd177e263c5fd404b814a15ac2a984cf050a0064025853d088e04640d78ead0552060c280848b1e0602ec5a54035814a16cc1e58c1f178e307410081d11d8205445fb84550069054604b82f9085e1a7c2de8966814b105c16880a5082e07140048ee9196a3ab40c18488814b16cc2a984cf0032012c29e844705521574280848b046e054405241c5838a0af400485d6838b07142b58009035e3392168c0090bc509a62678f5d0032012c20480a4838b134c0048464807316cc74183dd05f20e841ba808f0ab200e2036c56101de01b20c6c4e70afa0e82077c2691d9501b62b080210bc217e4219806d03963ba45ef406d88662fb45f78beb00da3ba45f48bdf1eba03bc16c85411dee0c1428a801905ce10242a181c505a101b6303865b0bd201b4217818d15b110ce76685d3184a309c5e78201131e10cc0e8842f029a075c02581368bf317842b080211842174c5f345e18ac200242f084170bc73ba464d45e18ac23ba400485d3082e32ea2ebc417196511962328ce08ac3158477480a117a115860048ee91912028629581de8043028415b8021000d12de29584b68a6b0af42eb4409881214d200dc01b0c490e0624e838086bf0d4c1af41cd857607320dac08d036905e61dc81788a7b00642b0424f8376093a27fc53d191113b66748328888300b473142eb8aa60bac2c584410cde13b2236c32306d9118e0098da08827118c27f434788da0f4a192c347064a104a2ebc611080a0fec6b245d580260f8a2e8ccc70926330a2e6c02d1355028e0168103014516fe0078cb0887308dc3414437886e10e465c45b9801e331a290c0130d150f062908319078116960098d4a8b03004c62a4579971a15246b94035982600d45db4233846617f22bac7fb1f1224ba1e4c3c900ad099e2a985af0cde099c1e24551801a2f922a4c0291cc515065f081df17bd12f60078ca2887f154c337843f07690f8e0078cbc84b3138412c43c58cde16bc2a9821304df18e425e8656825709bc09540b1878a02c20a1c00f167104362d9849b0aae000400c810d067a050c1a983e300ca399a299c01305a90b7e0098d4c83b70b7c5ac40b5873e03141c380b5076e00640ed45038016140a037c30d00dd0ce60bd85d0852300ac2ab829106720cf424a8124852300ac1c7810f024a0a42298c37f04c912b60ad839104a9073e0058b3c828716cc1a784bf0936073c0008142839f126c2c181cf095a14be271811287bf002c30f412d86aa0f7c096451980323772288c1ff181113560d884530991131600584d488db0fb47a1444d87f6169a210c3770749104615a85270f71102e1b88214813b3bdc182842f05ce0da404e42e9812e0f9a137c6050b8108d62018efd0481077e77b830503be0b9a0e5c235059d06de1a28f46828f16cc7b140e781ce120a036c14d028e05240c181ef04dd006e0f5846d003601b2058c30505d21044226816080db1084058402182d23c2c0db8f77004201b40e5431b863616742a842cf898a07dc07781c51d0508d622584470886149c207840b059e014a011c023046a153a1f3c5b107cd0aa602982a90a6511961bb89c086633c8418280190662398a229c31708a5007e232801e86c711d428841438b660d9c1b1840f0812155c0a181128a2311c400f4117822e01d2287c23f1c5514260058bbe87770eec2c24407830e101c797440181ba) (ReplayFast.packedGroup 6 0x152c12a83af04d6019c1e440ed8186067c076412b825636847a48b94825704a40958f491735065e02184ad072e35b47a48b8501da145c28c412b87f204aa0adc01300b20e5c0ad8f0909a20b520adc15b0026065a0cfc5171bb9065e126800f197a330c0c5833a82b70e5c009805902b6065c268838e832f35cc1ec8b8482b70e5c0218013071e003c08f812902b60d1414782c682b72e5c0cf8b988253368c1328b92823f35c46b68d7301562e12076c66f0b5e04a411b815a80b3004c02183970276047c15c80ed0cde124c0ea819700560dfc2588531076a016473940ed823e0e5c07641d58016301c6018bf104ca2d020cfc34303163c8a02cc25300b1065e14a83c504fa00a4081846109ae067a0adc1d303aa075c0f7813704660782082c26f0c8101b66dd8b9d04ca36ba021c04302d21892021c06d0a4a0e5c19185530702010c15c802f02b60e4401d851f091a18d41f8858b0b3e16740ce8367009203ec74d40438646004c127829b072e0c8c0098381049e15ac1e0804303fe07440eb82ae8087030c0368da51bd611f401689c106d208840ce819700860412110c5530b0e162c2cf8677044104160828048878335b40d78d76849f01b4292812900860ed42cf807e825319bc2d785530b32099c09c404380da149413e8129049e010c09a432380261c847388e0e849b0e5c78440ed8aae0234250839f006203141ed83a309d213d4076810306cd047e1cb811f002609340058c0314a22fc208fc013023d0856791821506460d1a1d8cd51092635521d5c04b1a950e8600982f6872f02841c082b51bf50bc601582f0871f36ac1ec8b94871b002c5a083d91809039627b80e485e3155c1784383876a10fc2cb41138b5e13d424a867102250e0600984c485eb003c17a437d80260dd602583e2862b004c5cf4311862a120c4ba831102a9029609c82ab014a11dc079436f82d20c641f0436d846202ba1b1c00f19bd0d760098da68683004c6d141678a5608d20a1c1df0285041e2bb8106825301b409440db8642036a058c035016101b60b3806c867b1214197433b9bd63c040b9412b87a21414217812a862b0d3c1a98155062a014a17ec2bb0926154c24d833502960bf42a54083890a020a186c4df0945052e33785b302960fa2184c62106dd0646015855703220cec19e838d02490c0e18a844e8297152c260814a8603149c2078e1685f336c40618d78827b0d5424e813d01220e041ae846b02810bae04b8152814f00c405342e98642012a172c12300950b460ee894a859f2f940618bde859b300c0618bf085970fec6d542a980122d0207bc34501ed01e603c81b0853736840438dae851f0e0c6564221809201fc082c10501e5039624a8220800307cc00c865f1c2e11c4000841b0202043c22d850a80f3066c01d839101ca01e213ac64f1a9509a6042859a825b358469f81d916fd04362b78557025a04320efc2cb03bd071e00c8234828700c415c8577060a11640038451099200640a180d701160dac0e384750f5504761c5811c84cb0fe43044221805e043c110425782f63c5a121c17b087908f632285648473024424e858283f30ff412141f3871e125a07cc523063203e41e084790c3a0daa0f8c379086107161bc83ee834f0fe42d34037864200da025c04b034e15cc0d3804b056e3b2c7568019030639d47818b7c834f028406d804b034e032c06185da834f036c02582b7000e069c73a802d07fe073a0d3c2b7000e00b414d40db8142012c06d81c50032030c0d341c581b6012c15b81f11cea07140258ecb04ea14a4176824514a22e0a0f8c2b719e239d47568ed516f107161ff8b6681b7012c01a80db1a7d05e67818b7e81b7012c01a82b707fe1ac45bf404b814200dc0258179006e012c15b8007005a036a0bcc0970755012e01b804b056e07c4003802d0389012e01b81f3056e07c4003802d1cea00847568183009605e47818ba082f33ab40c182b703e239d40038f031d5a0c34184802d0042157411f8ba502f22e8c0dc8e4f018d07ce0f882b71cea09d464682b7000e00b433541f18032025c13441b3847a010201bc0a1006d058e34781fd0016081460c414386c611ca06bc3050762105400f83c301160a9c0e382e50f5500de06b83ff006d02ce0f580b2806f035c01b800b056e025c003802d1cea050a06bc03701ae058c0f9410b8396042a0b1c5f501a9042e0058bfe81af00dc06b810b006e0adc0f9800f02c6124c65a818b042a11b479141638016003c65c8f4b03ae04dc09c814d02ea36cc7078183006a2efc12b8cb4821700dc01a82b7003239d408580211b0e2e2c2c8817b0692364c707856d1b1e12bc13282a882170adc00c8e75006e00d42948007005a042c0b181b3067202ac4ae8bfb0a0a2fe20d9c2b7003239d41664163801612ca085cb8906722fd206bc0210bd500de085828f006e058c1ff82b7012e39d406b81b316ee121427641b3856e124c15b896707f60ffc5b88b4d081a37ec59d416381ae058c15b80971cea0ffc5ba862d16ed058e15b80971cea0ffc2c88b7481af00d415b80971cea0b3a01bc28f02160b4406b80370042341206bc03506020db468140378a5a0bac620856d006a340c53f8a81056e124c1748d0717a200dc644858f06da11fc24080ab16d216d404280d705da342421486a102c6)) (q (ReplayFast.packedGroup 6 0x381a037c557071602a4170847d092a01bc72183d4818b05a470382af0416032c07e822d037d02660b4807b864a381a033c0fd0b3500f601e806700f6012a033c03d00ce01ee00c84a680cf00f400785290a56010c03d81cb0a56006428a801300ce047c5cf81b71af101ee00c851700f62d7c0098b85172616544b3407b8016004c003802d02a22fc201ec043007a01ec01a8143009501ee04c8131007a004c005839f06a60cfc062800f16ba2f04087827900f63de207fc0ff0b89026e009800f008630ba04cc00f00160264131857e813300f40988013001e2d7400782b5008632f40438cc70ba2124c07c80ab198100f601e809b0132012c007860b0a11026e04c800f039632ea04cc03d0096025c253403d80263c2400982b1007a0106007800b04c62f0201ec00f007a01040078cbd068a02640eb81d1027e3c0a04cc043027205d470782c7059631ca01ec131001e26c401e8041894e00fe06184fa807b08dc007804302fe058c0ff81d103ae042c09c8175197a00f41a28327048a3a3c1638041007e0ecc266845f094a026c04c417f842611f47478da1077a31ba0b1cdaf18ee11346d2415180160bd40cb844d176504c60098109801e072c66440f383ae0372052c23901220d7c018849d014a091c08484b701e504a66c68d8b09d63192083c38b020e06c203bc12307160d9403b828704a1042e3408685070a2bf207bc555015d03b601a83a081ab14440e840c99eae2f1a021c0130086098c06440cb826a082c07e801c8193010c01a84c4815f0aec0a8406d806a1482021c0af046602bc03680930322032403680af0086025c0d88162819314cc057c0af072e032c057806d00860e5c085808d036102be03680af018606c428140af818601b40d88043011f003c00581cb179d01b6021806d0df6023c29481a702ea07ac0b88237011a1fec0e081b5083e0c32047c08f001602bc5f2812905bd02be03686fb02ea10f40218363011f02bc03686fb02ea023c24280c9087a012c747801316f50326047806d0df605d41cb843d00962632047c06d015e010c04780c300960c5437d817503d603da047c013011d02be03686fb02ea0654005843d17c604a413a406d808601b406a80c9015e35646e0823f03e90326064804301aa01b4057c397003202bc0f3813103c5032602180d5019237146ae820503fa192a064c04301aa01b40648019072e0fe411080af03ae079c2e381c1097611f407640af8ff602bc23a8423097212fc0e0817f05dd0326292801900860e5c69e8d85047e143c1028df717e607bc6c181c9033e032405740d581aa075403681a7008637ac23e808d0381090611f89b083c71a9c0e041d583aa1a1c094846283ab03540ea84f301aa01b40f1860107ea0d020f1c0d5018601b41fc81a70086078a0eac2410086002c60c801303a9090606a8195008629440078cec844315241ae4195808606520f1c3d308fa0706081802904fe24ba0d3c1e702fe04e206ac1a700da0354119839700161214201833f044207040f1836d026d08ce1cb85be84430afc6a241c181da2f7c3c58237036a0bbc08a80fa81ab010c1cb80d4834f01b41cb80431b0a36040058bf3033e04e40ba8361067e028a0cfc1d70801051e185832881db08fc197406d828e004c036804b1aa501b6009814701da01b41d581a700962dea0a3c0ed0086004c0cf81470396372a0a3c0430382051c1a284030086012c6de41c18096368a0cfc0ed0026067c02181c083ab04a46d841c18396012c6d8419f80860fe41ba81a70482012c5cf41978016012c600414783962eaa076c397002603b40258d3a81db004c1cb80ed009635d2076c39701da012c6b740ed811e08fc19e8397009635b2047c3970086012c6bc40438086023c0a3833507da15bc20e803501da004c0058609168103b60218147011e15bc01a839701d906267158196828f06240098043072e023c08f8067028e010c047803505760e5c00581979bba2fc208fc0350a4a019c0a38b851e92047a033c00f00cd06260c484cf008506260098043006a003c24f8cc3006a374c11b892f04c60e32033c0351979010e0338043012606240c8c00f001613c40d88be48313019c021801300db012c6a6406780da019c02180c30882030c005815b809615240918b3d07b22fa2094c2b71bf501b609480670186010c0ad8013005a001c28d851d00da05d40bd8b7b010a1a520adc01317c20ce40c4833b16f504ae0068be8825304a403380c30362010c2d2412980860e82076c00b11f5029e69e81231a85019e0218397019501665ef83390b25010e02180a70096010e00980590df618940e0817503d614a42d580430126019c707800f0c52330c20c80ed0322060414f830881db016437d8175002609340078e0f1986154c2d58cbd00db0e246f5843902e1019e37d8175001e383c661816f03060e0a02cc01300860164033806d1b5e023425380871b4101b6061806d03fe002c7a58df703ae08dc076812b180e15d40d88087025104ae1fc86071c2a1b2c2e0847d0c7903b66da82650aea2e5a036c0c31b7601b41fc8e1512fa03b40a98da481db11f457e8afb06861f9c193847f05b6097c4974067872e35bc6b88d751aee19d4656405980260164021815b0aa619bc25681970256009c0768da1068637ac193847d06d2) (ReplayFast.packedGroup 6 0x2d5a04cc035191e14a4023806d1912030c2534077893616cc01a83eb066a11a422b84f50a5d01761ca80290a760e2c22282e7024e04941e3850b066e01dc02e408f89b22f4a020c00d008101fe03984e90736141c1dc801e809f147414b8281050e0a24027807503c2180c30d825880e30a9c0dd826880df00d401b8d1c8087061468740418012322a01ec011193100ee0068d16805700ec010802a80770e0401d802b1f16010c062402b80820ae401d8647007a023c015403d8076010401e806f071602140408de7050e0d92037c041057200ec323804104c600ac15c803d1bba00ec29480710026072c17c402b897a01fc29080350056002c167815a8057148401a803d0082048c03f832100560fd46a380a71a7e062c0af806f07e5020602d852901f61a34024407f808200f403f801308b2353a03fc03d00821164020803b0a5200f470b83ed060200ac150839300fe062c0098d5505c6355a03fcd6b1ac6121c6a8402b8276010401e803b00fe00ac29480b102a6025c1ef402b82a600ac1c5808500ea01dc069805480ff01fc020803d01020bc4060800b00260b340a9408180fe023c290407f807a010401d805b0b5214a404082910c36038c2ec81e900920a643398557094201fc320408184c600ec2948041007a01c415c8ddd0a4202040c5801313e60be2040c041007614a41df803d04c601c415c8ddd031a030c488407186aa385c20d81f309a900f602080fd024601c4021803d169e0f6462e4071807a010407e80710102002c04c809702150266020832107b2029a040c041006a2de45bf811d039d01c601d8529008201b644c8f2103be035a029c34f02020c0a020c04b0136012c020404f85020d5a020c5d5007601040278f8b0a42010c00982af0132075c00580c501a9013e020803b009e16ac2a9852901fa3e2c7038169055e05d40be80fb0cee05c411b80bf0c7219442e7854f06360c7424c8052808301b4009807100260102036c06d01fa013c009808105aa037c01d8529001e0642036c03b01fa004c03684c4810304ec01d80a50a52103c73381f706b20f5c17f85ab00b60c5c229808109c2138c22480e909ca084432981cd009218cc14688eb034502962b581af0076154c20885b88107021401384131bcd01c6021800f0369013e00981090026355c0388d4d090a00ec29483471bca013a038c01304c60bda036c08504f2009c15a806d08e60c4c22981011cc901b601480850732045a02dc16503c901660b482af063219941b7404f85d234ea01dc0710076006402781530079013e01d801900e2054c01d801900e206c4027804300b214d4009800b02b6132a02cc03b003201c40d880ec809f14ac02c403b80e200ec027803d00b6020c0a9405b8026013c01e803b00e201b4021802b001e30b41aa82f100b5020e061860e80db010c007813d1859013e01d804318be013c629801318aa00d404b8c5904ca2d3c0e48306809f00ec0218071002631540918c5d03163c0c22c8b4e807701c4027803d0076004c021800b01060304007806d09560b1c19f839e8107002c0078083179607742a381d28107003c036c3f5007e06c201dc121002601c4052804f007a0bc4021800f001601b401d8071014a013c01e82f1196a062c7078dd3049608ec65b81dd07fa16ec04180fe8077048c01d8bf0814b01c4027803d0026048405b80a5001e01b4065818b02e608fc65d40b78056010c1aa805b9c2e0e4c05680f1084e04c428084c30282016c0ba80b70726003c08d40b7816e0e8a08dc38b1986062c08d8cc8824301c40608071009e00f40098035027a35d41a88df280db002c03681208197365c0fc8d9a814b010c007800b025200ec5ff81f917f500ee01d847d02c101b60078662809f004c036804f014a01c415e82eb0195013e05280710086013c29a80130996025c005810b8362056a027c0a5006a004c5bd8d53069a013a052c071008602940858d451a7e10141e8800b085e2f7c29d898c821701c4085802b014a010c1aa8e17072602b407884c300b605d400980b702fd042e05280710642042c5bc817b0026383c0538d3a8217010c038802501f9029601a80a5131a04f403840a5806a263403880430149020e0bb816e80e30df40b18043032e020c28b80190a56012c6ee81950026042c00c8517031235bc6ba8c61046e0d440ee83fd00e10656021800b0329020e0cb80830096010c0078013036b32fc6178de51959020e0258163032e020c005800f136208fc0098bc1056a010c0428ddd04f2332427d836b0b220c646638cc109260646661818b0429015601380548107010c041804b03221602041c08300960e82041c2b5032e058c021804b1bba004c0418087033e0b241d840839aa635346ab808318a9067e04280271bce01d40c180d302de05d472e419782c600d415d83cb0026002c00784fb1bba2f020cacbdf175e3dfc5f541918026354c7bf8d3a82ff383c6a84163809603f20b0c67907a503160b4852504d203120a8c14d080d051e33981e0827f1774124816082630ccc49480f185a603c416b408b84e215c2012c52b0aee0c140ef8f2106d609e423a8025011504860d88bf4823f0d240a3410f84fa0122085c00b180e30047bf8bb28093012407d812081fb00f429040cb9a763534061800b03622f82054c16909fa))) (q (q (ReplayFast.packedGroup 6 0x66c04d8e8480fb01d4039802f193e32842c88ca880eb00bc00c8075003201f41208cde80fb01cc0178019010201f41208cd480fb051400c807f038e33bc0468c3d05a233b4737807100fa00345e7804f803e013a040c081191901ce0178073082e3234647808182ce326203fccd702ce339a03eccbf02ce332203acc9f194208d46554073800a0064249802f082e019c046807301f23242039cc8d1926102c0c182fb17760b64055808316ad01c6017804a80cf0264643406581ce03bc18f404f8032086c00c896902b2019a017c0bb005600bc032804f0122030c04b84fb19be0e7c015833f0d5a0514277863a809f030c324802b0d5a006411f804e80d300ac04c4065817600ac6444063994200d464e401f815a056400f4037933600dc67f406199ee030c678405f8b5e08240a3405b9852016c1ff8b4c80b7025c0e4803880b300440158c2880af00d402ac02b082e33ca027c1d303ae02b2026c091038501260158cf2808f02340148014805b310c1e58de519fe0ad429585911a32124c6458d15064200e401689ab01f2344c0558b6b0106199c0cf4033806634bc2f38d170246010c0238ee91a11011e2f38d17006634bc1828a5901b100ee048849f015d00ce019803b008e010c0248025031e342401a8d270186054c7818b728093342401a84d11a4d011e17480328077325401d85e71a2e14ac02380430c1600e2023c0351a4e1644026403b8076011c693403b8076009469b80490086013c68480c305460e945b983710392345a027c0490086059c69b4049809200ec0128c95009e041c04a404f89a23422024cd351a6e325405e8cfc807700ec69b804f009234240618f1702f6054c5b940499a6e005c024804f8842010a026c0b11a690126696818f1cd63c5c1bc804908b2345a01dcd27006a00ea024c17b16e5011e01a80338bce345a011cf170049007e0608268802f14ac02c40038006377200ac0070007145c15a82bb011e00ac0018297042e05940528f8d043e016c10e84a908521a84117816d0e6e1cb439987470356119c0a786bf1d7e00e4066400380560aec04782b70a360ae4024804f065a0ab4019802500060a2c1438015035213a403a4015856e146c15c87450b160312001c02b0576023c0198025056e013c156832d0092011c002851700061cc400b874500d2018c39c872b01a60a0439d80b90e5e005409a804d01d5005e01982b700060ae421a8017073a0cac04483b7003e040c02b4017856e0ae4019843503520aec027832d011e00ac1568731004a012414c8047000a145c001851b09f2137427380f501a609ec39c85850e76018405c872b0e5e005c00a80d10c4a008c7394033809200140018033033a0a1c13e807100aa137407a4055856e0aec047802b009e0ab41968047010a012405f873b00660a1c39880b90e5e067403882b90736141c1db80a301a100ce0428049017e017c15b82bb011e00ac02782ad065a00cc6f3873900fa15ac064807e809f01240018055010a013c08a8072809f01540428049017e147415b800305720674144804f00e2180c0b485a100ca3bb203ac3bb07390156047802b0072011a024c51700560aec04782b5010203ec02480d500aa04e40f3829508521a8439b873f02d61cd202ac51701f6012402a813880e3021428b80031bce01d40388287034e012206ac51701f6080c02440d38a2e023c14a810e80fb0aec15b832d055a1cac39d81ad00fa09cc0c9869c80ff0adc15c81a9010a000c03f4071811e000c0428de700ea0a1c03881a08197004468840c9810a0adc00182b91bce01cc274839b076e028a062c0c51a1e0ddc68a40c586f20dcc68f40c1845a08ac254405584c2015205fc00305020a0c039409d9a0634441798d22811f145c76540398012003c012403182b2089476b402580622f440128bd506860c9c161836905da0b741738bd28063009426c809d17a5009601880bf17a200e415e84d917a6030422c8025011e1954036402588b216dc01240c19c5a02742bb838702aa0cc204ecbd5007202745eb40bf857200e42bd8bd6811f023c0158bdb063e00ac0ac8bda811f02fc0478b48817f14fc6038035182e2fec0618548811f14fc6038035182e2fec06183ff094e303a01cc035011d00760158035011e3b2c2958019003a107401c852b0032007420e852500222efc00880c9178500e62d9803517e23d8c600401d9d5a14a428985b300720eb40dc80bf034a05740de8ed7003a11740ab40bf851209f4082403982b200644e285b3054a17dc01c846e816f00642948076815f154c0a580ae815b056409b40a5845a08c409b409b83323cd414240958022345a021c04b008500e67658ead033214a40ac81490072079c76b825b04ce083a029c00d09b100be64380990a1a00bc0298c91012a3264178855716ae02b40bd833f030e0d2c649409580a63244295823f01ba0dec0eb8b570556038432f814d1ed2324a029c52b00a6325c14e809b1931014e04c82d90bbe014c64c8243012a2d5a029c02f021a155c64782ad015a0d4c072831100a630a45278c948133322c0258c8b0132048c64980a519320bc43058b5704ae2eea04ccc8b016e323405f8099192902fe6448c8d006a323c061826502a62d5a05bc3210096322a052cc8b047e012c1bd845916ad026e11f804706f6) (ReplayFast.packedGroup 6 0x564312403d8056002c0218d4b00773b3c0f78ead030600f2005c00b007600240138ecb0a523ab4767818303de00f45bd8d3b1a9a09946a9403b882e002e00c800a802f059c00b40358a520142007cb93172a059c5cf400980e21b3400785ef00120174008805e801300ec0044013808a0132007c041006a00ec00980490a8a0174007401380260102024c04902d200d2024c049006a01040158525057604dc09a820b0446015c03d820d0532014c0c04057806a149402481370446082c0f68041007600ac02e804716cd01060208049828a00d602480350076015a01ac049007600d415d802d001301841e5800900c500d601d8049006a34ec5bd8d510b12353a024c04904c601a4033841700762f7c0f88d4080d300ec131812a80cf00ec0334053805a014a033c06900ce359c15d802d17ce009c2068d5a80d30174033803b1701019e02e86cd00ce1454765803b00562d9a033c6cd00ba0aec0068f5700ce0bcc16283ed093a09b2033c0011685017e01d8b5880bb033c024c03b06b5010601d8048801f00340078b668077010401d404d82b23ab40a481330de100f60e881d70cfd00ee01d8019006a019c02682a900790136013803b80e2019c01d80350d9a105c5c2403b80761b34033803517322e4c15e80710576051400081a916820ddc02f85a300b900ee026807100ce00d40ac8ead0bde05240cc81ef0d9a0a94102820f00762e7a033c0cf00e1013e1218da68083004401ec03d0b5a14a403a8035009e01a46618cbd0aaa0aec28f403d806a013c03a8069198632f401e80f7198e0104664820501ba07fc0eb80ad00cd00f603a8035009e01a46618cbd005600f403385d3199100f601e80b680eb013c01a8069197a00640138bc104ae2d72034c04f04c601a4006802b178600945df8027028a2ce40ec8bc680d3098c015852b001a3b2c012404f80e23b2c0388069009e14947ab855b19c200342f78bc680d301a40158c89009e01ce0068039004901a602782bb082e00340008bbe809f00d4034852b195a145402786cd16b901a6765806880e300d4131800a809b00ac038807300e217bc0388075002201340158c890b5a000c0278b5680eb01c401585ad009a00d403a807719fe000c0278b6a80ef17bc038407580e200ac039c5ef008501c62948ecb006a002e00584da809300d4024406f808e2d6a036cd49047a3512030c03517c1017e2488b9880bb07ec4b5834906862e12000c0011d15014600080b2809f00040db4041800201da01fc00104ed00f600082fc807300042e6402f8002129a016c0011bb9006600081b08007000400140078002001a00bc001002e006468d800d0b9a009200cc019091d005e6868017005e00b43188042805f00b40258d1a802f005c5bb402d807a346c00081231a66005c5bb81b104ae009200bc023002d009e0008152804700042a44021852e017a005c00b0081007e0158042803b0074259401b82d214942a6859f015100660008440802f346c00ac00d001f00140138024800b0054000c001007e030c05d8005001e005c6858023003e006400d8043053a343411f803900ba0dec5b4401b80e2000200bc019000202c4000804b000a003c05d80170002048c00d8d31004234e2002c00f0176005c011803f003e19d40198201018600b410280050b563432016c00f0176005c011803f003e19d401980010032012c097806c803702d4000401781760004025800f002e00fc04680c31a0a00041e581428003005c007804f000202ec6894005803e00fc21d802300320f441f6809e80030004011803f003e006c33a8201087601cc002804f00321a7c1e881d10c0a0fb40eb805100c236da000c01b00e60004002804f0046007c6dc805103ae157a00dc001001e013c00c801b1d96346a00dc005001e013c00c801b1d96345200dc00f009e006400d8ecb1a31006e011807300a2075c0e881ef0b1e16bc03785af001e013c00b803f0796006414e802f0086022c00d802c80df00fc03983cb00de14e40174073801e013c01f80c3003201967658cfe80c316ac2ec400181760002010c02301e60142000c00f00020084019405180320192000c03f009e003c0618cff000a3454011823f02ce010c1bd805116d600040124005801e013c05d80051a36013c007803f018633fc011816700860e4c1218b6a800b013c007803f018602ec67f8023003e006400284931e6600cc33a8d188043003c027803f004607e47c84017802e007c0088145001e00fc061802119fd008e01f83cb004600640078ecb00c1008e027800f00e6105c6798043025e048c5b38cfb02f6077c011407380323b2c0078cf300e3003c06d403f812200fa037c019061d00fe00f80bb007e003c038809700de340c0ef803880e302ec00780cb003d019609c813702ea054201fc0bb007d00be00c802e809f004400f403f99ee003e007801e805f109409f85fe803f007c015802f01763222017c03f018600bc31b403f818600fc01586ad028a3d5c31d403f80e2007c01f8cac803f0244015802f00e601d423d807d00ea01cc0178019003e010c6698145199a185c168808d19a23ccc7378ccf00ca163c65e81c5009e2f0a00fc07500e6021c64b82190126007c5e6802f00320014206800d0096174200fc14519ca006403f8ceb0156007c5b2407f8aa6)) (q (ReplayFast.packedGroup 5 0x3c00280090006001c153829f03020a4a003c0090016023c00381591d5a01ac2cd40098012002c047800702b23b340098ead1d9e07bc14082070b3606f40d282e500020034013803103ae074429a801905821542006c111074e141c113400b807600440068017008200540054019977a170c64f4017801a05640118625000209742f84011804e006406781da801b00340008011009600641728ead1d9e0eb40c18e7703de3b5c0eb800903a205e2008c00d00460002006c00d00120514001803b02590036004800d00762f92002c00f0022051401d8017000a35040238eeb16f2100c0558d491e92350a00bc009007634fa008c00f000a004400b80091e9d00460078005064200440258159011e001c7568ecf0002081c006803b0b3601ac5ef4011801e00140088437002f0ba40004011801e00141908011009600040028321011e0134016800d0039004600780050642004400a8cba8023003c45880059d9a00440a28d3d1936350400280a7004e163c5bc817b1e2e01b43058bde80230044657801580960012008c011024601e400080050be500460048145002200546bd8d7d1b06360433a8cae802b0044013804c802300440a28015005e00246bd8d7d1afe318c6c083fd03ba0b040638000802b011c01780cf170d00460a28caf196e32d40088cbb0226008400c8bbf0232172411b803e802313ac121806f1859003e0078015003e00ac0138b6902f605bc00c842d0ac6004200ac00f045200ac01b800f801e005400b8de50056016c02c8000802f0054015804706863834163803307da00d200ac0170056010c02580090056000400a8b6d068a091479e82ed013a006c6924015800200ac00a4017801200ac00c86888023048c000400f805e007a005cb5904ca329a002c011000300240028001007a003c6a68b7b1a76005c6f282650c1231540058d52802f003c0028b7b007a144c28a8024801f00f400080050056005c00785130a2a009401d8b6a804b05ec1a4811f06f63c0c2f6895d0ace0ca411b81831e1a0da4321858d08fa161c31f8db8802f00240028af115de2e546b783490c1237ac4e082c3023e129426683a908be38e2007c03d000200140078b851bca0d0c5a98e0d17363d84028400f8002005c015800f04ca3b2c0194017807a0d240bd80010b6e003c6f2811f036615a2007c02b00c9002e1f68050800300f400580010056105c01c8025081a3d2468a4001801214ac15a800500022d042068b990926021c5ce400b80120014005800f00aa002c027817b00aa14ac15a80050692005c00082b3087a302c1fb8db8802f002401580171a21001601480048083) (ReplayFast.packedGroup 0 0x5000202840014005800600ac20b80728007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30009 : (runProg 6 (evenMask 217) (s30009,get4 s30009 0) p30009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 24] [63] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6277 := (m.poolC false [10, 54] [15] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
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
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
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
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h75 h77 h82 h85 h89 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s30009 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z5262,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1376,Z6100,Z1376,Z1376⟩,⟨Z2154,Z7137,Z2154,Z2154⟩,(R Z3050 u115 115)⟩,⟨⟨(R Z378 u4 4),Z5478,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1603 96),Z6411,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2306,Z7280,Z2306,Z2306⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z697,Z5696,Z697,Z697⟩,⟨Z1846,Z6600,Z1846,Z1846⟩,⟨(R u112 Z2478 112),Z7589,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3826⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5812,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2007,(R Z6986 u89 89),Z2007,Z2007⟩,⟨Z2833,Z7745,Z2833,Z2833⟩,Z4893⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z5362,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u32 Z1432 32),Z6148,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2182,Z7162,Z2182,Z2182⟩,Z3103⟩,⟨⟨Z488,Z5513,Z488,Z488⟩,⟨(R u96 Z1649 96),Z6444,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u77 Z2341 77),(R (R Z7346 u75 75) u89 89),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3394⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5728,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1871,Z6660,Z1871,Z1871⟩,⟨(R u113 Z2550 113),Z7610,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3881⟩,⟨⟨(R Z1196 u85 85),Z5849,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2027,Z7010,Z2027,Z2027⟩,⟨(R Z2887 u118 118),Z7769,(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z4957⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5393,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R Z1489 u13 13),Z6212,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2214,Z7217,Z2214,Z2214⟩,Z3157⟩,⟨⟨Z531,Z5582,Z531,Z531⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z6520 u89 89),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2386 112),(R Z7364 u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3515⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5752,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u54 Z1927 54),Z6892,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2668,(R Z7691 u89 89),Z2668,Z2668⟩,Z4600⟩,⟨⟨(R u96 Z1238 96),Z5868,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2070 112),(R Z7059 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7802,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z5061⟩⟩,⟨⟨⟨Z308,Z5423,Z308,Z308⟩,⟨(R u96 Z1557 96),(R Z6258 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2254 48),Z7248,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3226⟩,⟨⟨(R u77 Z654 77),Z5636,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6558,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2432 112),(R Z7384 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3660⟩,⟨⟨(R u68 Z1025 68),Z5784,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R Z1973 u118 118),(R Z6926 u75 75),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u54 Z2754 54),(R Z7712 u89 89),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z4775⟩,⟨⟨(R Z1333 u18 18),(R Z6040 u75 75),(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2122,(R Z7119 u89 89),Z2122,Z2122⟩,Z3005,Z5163⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5299,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1404,Z6118,Z1404,Z1404⟩,⟨Z2164,Z7143,Z2164,Z2164⟩,Z3060⟩,⟨⟨(R u68 Z392 68),Z5487,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u96 Z1607 96),Z6415,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2319 u13 13),(R Z7322 u75 75),(R Z2319 u13 13),(R Z2319 u13 13)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z723,Z5702,Z723,Z723⟩,⟨(R u68 Z1851 68),Z6620,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u112 Z2482 112),Z7594,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3832⟩,⟨⟨(R u21 Z1160 21),Z5816,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2015,Z6994,Z2015,Z2015⟩,⟨(R Z2838 u115 115),Z7750,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z4901⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z5373,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨(R u96 Z1446 96),Z6160,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2186,(R Z7175 u75 75),Z2186,Z2186⟩,Z3109⟩,⟨⟨Z498,Z5538,Z498,Z498⟩,⟨(R u96 Z1653 96),(R Z6495 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2351 48),(R (R Z7351 u75 75) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3433⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5738,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6689,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 (R u82 Z2557 82) 113),Z7616,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,Z3886⟩,⟨⟨(R Z1200 u85 85),Z5855,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2035 48),Z7031,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2921 113),Z7776,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z5000⟩⟩,⟨⟨⟨Z282,Z5404,Z282,Z282⟩,⟨(R u32 Z1520 32),Z6232,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2227,Z7221,Z2227,Z2227⟩,(R u54 Z3167 54)⟩,⟨⟨Z569,Z5586,Z569,Z569⟩,⟨Z1749,Z6534,Z1749,Z1749⟩,⟨(R u112 Z2390 112),(R Z7369 u75 75),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3589⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5759,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u54 Z1934 54),Z6898,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R Z2675 u115 115),(R Z7696 u89 89),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z4716⟩,⟨⟨(R u96 Z1245 96),Z5872,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2076 112),(R Z7064 u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2978,Z7827,Z2978,Z2978⟩,Z5072⟩⟩,⟨⟨⟨Z320,Z5436,Z320,Z320⟩,⟨(R u96 Z1561 96),(R Z6266 u75 75),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2269 112),Z7253,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3234⟩,⟨⟨(R u77 Z664 77),Z5649,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6566,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2436 112),(R Z7392 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3716⟩,⟨⟨(R u82 (R u68 Z1031 68) 82),Z5788,(R u82 (R u68 Z1031 68) 82),(R u82 (R u68 Z1031 68) 82)⟩,⟨Z1977,Z6961,Z1977,Z1977⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R Z7727 u89 89),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,Z4805⟩,⟨⟨(R u82 Z1351 82),Z6064,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2134,(R Z7124 u89 89),Z2134,Z2134⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5183⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z5309,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R (R Z1410 u75 75) u89 89),Z6130,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2171,Z7150,Z2171,Z2171⟩,Z3074⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z5497,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u32 Z1629 32),Z6422,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u77 Z2331 77),(R Z7326 u75 75),(R u77 Z2331 77),(R u77 Z2331 77)⟩,Z3331⟩,⟨⟨(R Z747 u13 13),Z5706,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1856,Z6632,Z1856,Z1856⟩,⟨(R u112 Z2487 112),Z7598,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3861⟩,⟨⟨Z1167,Z5832,Z1167,Z1167⟩,⟨Z2019,Z7000,Z2019,Z2019⟩,⟨(R u54 Z2843 54),Z7756,(R u54 Z2843 54),(R u54 Z2843 54)⟩,Z4909⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z5377,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u96 Z1456 96),(R Z6170 u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2192,(R Z7180 u75 75),Z2192,Z2192⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨(R Z509 u66 66),Z5558,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1657 96),(R Z6502 u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2361 48),(R Z7355 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3451⟩,⟨⟨(R u82 Z927 82),Z5743,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1901,Z6700,Z1901,Z1901⟩,⟨Z2646,Z7628,Z2646,Z2646⟩,Z4232⟩,⟨⟨(R u32 Z1212 32),Z5859,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2047 48),Z7043,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2933 113),Z7781,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z5027⟩⟩,⟨⟨⟨Z289,Z5410,Z289,Z289⟩,⟨(R u32 Z1532 32),(R Z6244 u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2237 u75 75),Z7226,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3190⟩,⟨⟨(R Z614 u75 75),Z5608,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R Z1760 u66 66),Z6542,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u48 Z2405 48),(R Z7374 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3615⟩,⟨⟨(R Z1014 u4 4),Z5768,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1954,Z6907,Z1954,Z1954⟩,⟨(R Z2679 u115 115),(R Z7701 u89 89),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z4736⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5938,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z7097,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,Z2989,Z5120⟩⟩,⟨⟨⟨Z336,Z5462,Z336,Z336⟩,⟨(R u32 Z1576 32),(R Z6278 u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2279 112),Z7258,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3249⟩,⟨⟨(R u77 Z668 77),Z5668,(R u77 Z668 77),(R u77 Z668 77)⟩,⟨Z1820,Z6575,Z1820,Z1820⟩,⟨(R u48 Z2465 48),(R Z7578 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3739⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5799,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1989,Z6967,Z1989,Z1989⟩,⟨Z2797,Z7735,Z2797,Z2797⟩,Z4848⟩,⟨⟨Z1363,Z6074,Z1363,Z1363⟩,⟨Z2139,Z7128,Z2139,Z2139⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5189⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5345,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u32 Z1420 32),Z6138,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2178,Z7157,Z2178,Z2178⟩,Z3080⟩,⟨⟨Z475,Z5505,Z475,Z475⟩,⟨(R u96 Z1645 96),Z6428,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u77 Z2337 77),(R Z7331 u75 75),(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3339⟩,⟨⟨(R Z775 u75 75),Z5721,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u68 Z1860 68),Z6644,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2515 113),Z7603,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3874⟩,⟨⟨Z1192,Z5836,Z1192,Z1192⟩,⟨Z2023,Z7005,Z2023,Z2023⟩,⟨(R u54 Z2856 54),Z7764,(R u54 Z2856 54),(R u54 Z2856 54)⟩,Z4926⟩⟩,⟨⟨⟨Z263,Z5386,Z263,Z263⟩,⟨(R u21 Z1471 21),Z6196,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2204,(R Z7185 u75 75),Z2204,Z2204⟩,Z3153⟩,⟨⟨Z518,Z5569,Z518,Z518⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6507 u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2375 112),(R Z7360 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3456⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z5748,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨Z1920,(R Z6885 u75 75),Z1920,Z1920⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7632,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z4400⟩,⟨⟨(R u96 Z1229 96),Z5864,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2061 112),Z7050,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2958,Z7793,Z2958,Z2958⟩,Z5053⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5415,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1546 96),(R (R Z6252 u75 75) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2241 u75 75),(R Z7241 u89 89),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3211⟩,⟨⟨(R u77 Z650 77),Z5624,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨Z1765,Z6553,Z1765,Z1765⟩,⟨(R u48 Z2411 48),(R Z7379 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3619⟩,⟨⟨(R u82 (R u68 Z1018 68) 82),Z5775,(R u82 (R u68 Z1018 68) 82),(R u82 (R u68 Z1018 68) 82)⟩,⟨Z1963,(R (R Z6921 u75 75) u89 89),Z1963,Z1963⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7705 u89 89),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z4754⟩,⟨⟨Z1311,Z6030,Z1311,Z1311⟩,⟨Z2113,Z7101,Z2113,Z2113⟩,Z2996,Z5139⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5472,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1582 32),(R Z6288 u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2286 112),Z7265,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3260⟩,⟨⟨Z689,Z5681,Z689,Z689⟩,⟨(R Z1840 u4 4),Z6592,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u112 Z2474 112),(R Z7582 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3761⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z5807,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1996,(R Z6982 u89 89),Z1996,Z1996⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7740,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z4873⟩,⟨⟨Z1372,Z6090,Z1372,Z1372⟩,⟨Z2144,Z7133,Z2144,Z2144⟩,Z3044,Z5221⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z5277,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1378,Z6102,Z1378,Z1378⟩,⟨Z2155,Z7138,Z2155,Z2155⟩,(R Z3051 u115 115)⟩,⟨⟨(R Z379 u4 4),Z5479,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1604 96),Z6412,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2307,Z7287,Z2307,Z2307⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u77 Z702 77),Z5698,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨Z1847,Z6604,Z1847,Z1847⟩,⟨(R u112 Z2479 112),Z7590,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3829⟩,⟨⟨Z1148,Z5813,Z1148,Z1148⟩,⟨Z2009,(R Z6989 u89 89),Z2009,Z2009⟩,⟨(R Z2834 u115 115),Z7746,(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z4898⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z5368,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u96 Z1440 96),Z6154,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2183,Z7168,Z2183,Z2183⟩,Z3104⟩,⟨⟨Z489,Z5526,Z489,Z489⟩,⟨(R u96 Z1650 96),Z6448,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2342,(R (R Z7347 u75 75) u89 89),Z2342,Z2342⟩,Z3395⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5730,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1873,Z6664,Z1873,Z1873⟩,⟨(R u113 Z2551 113),Z7612,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3882⟩,⟨⟨(R Z1197 u85 85),Z5850,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2028,Z7012,Z2028,Z2028⟩,⟨(R Z2888 u118 118),Z7773,(R Z2888 u118 118),(R Z2888 u118 118)⟩,Z4965⟩⟩,⟨⟨⟨Z275,Z5394,Z275,Z275⟩,⟨(R u77 Z1502 77),Z6220,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2217,Z7218,Z2217,Z2217⟩,Z3158⟩,⟨⟨(R u3 Z532 3),Z5583,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z6524 u89 89),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2387 112),(R Z7366 u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3536⟩,⟨⟨Z967,Z5755,Z967,Z967⟩,⟨(R u54 Z1930 54),Z6893,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2669,(R Z7693 u89 89),Z2669,Z2669⟩,Z4620⟩,⟨⟨(R u96 Z1241 96),Z5869,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2071 112),(R Z7060 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7805,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z5064⟩⟩,⟨⟨⟨Z309,Z5427,Z309,Z309⟩,⟨(R u96 Z1558 96),(R Z6260 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2255 48),Z7249,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3229⟩,⟨⟨(R u77 Z656 77),Z5643,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨Z1796,Z6559,Z1796,Z1796⟩,⟨(R u112 Z2433 112),(R Z7385 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3680⟩,⟨⟨(R u82 (R u68 Z1027 68) 82),Z5785,(R u82 (R u68 Z1027 68) 82),(R u82 (R u68 Z1027 68) 82)⟩,⟨(R Z1974 u118 118),(R Z6929 u75 75),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z7714 u89 89),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,Z4783⟩,⟨⟨(R u82 Z1347 82),Z6050,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2130,(R Z7120 u89 89),Z2130,Z2130⟩,Z3006,Z5164⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5301,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R (R Z1407 u75 75) u89 89),Z6120,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2167,Z7144,Z2167,Z2167⟩,Z3061⟩,⟨⟨Z403,Z5493,Z403,Z403⟩,⟨(R u96 Z1608 96),Z6416,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2327,(R Z7323 u75 75),Z2327,Z2327⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z741,Z5703,Z741,Z741⟩,⟨Z1852,Z6624,Z1852,Z1852⟩,⟨(R u112 Z2483 112),Z7595,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3858⟩,⟨⟨(R u21 Z1161 21),Z5819,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2016,Z6995,Z2016,Z2016⟩,⟨(R Z2839 u115 115),Z7751,(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z4903⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5374,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1450 96),Z6164,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2187,(R (R Z7177 u75 75) u89 89),Z2187,Z2187⟩,Z3115⟩,⟨⟨Z501,Z5540,Z501,Z501⟩,⟨(R u96 Z1654 96),(R Z6496 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2352 48),(R (R Z7352 u75 75) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3434⟩,⟨⟨(R u82 Z920 82),Z5739,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6691,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 (R u82 Z2558 82) 113),Z7619,(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,Z4028⟩,⟨⟨(R u32 Z1206 32),Z5856,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2038 48),Z7035,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2924 113),Z7778,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z5001⟩⟩,⟨⟨⟨Z283,Z5405,Z283,Z283⟩,⟨(R u32 Z1521 32),(R Z6241 u75 75),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2229,Z7223,Z2229,Z2229⟩,(R u54 Z3175 54)⟩,⟨⟨Z588,Z5597,Z588,Z588⟩,⟨Z1750,Z6536,Z1750,Z1750⟩,⟨(R u48 Z2402 48),(R Z7370 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3591⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5760,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u54 Z1936 54),Z6899,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R Z2676 u115 115),(R Z7697 u89 89),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z4720⟩,⟨⟨(R u96 Z1247 96),Z5914,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2083,(R Z7065 u75 75),Z2083,Z2083⟩,⟨Z2982,Z7831,Z2982,Z2982⟩,Z5101⟩⟩,⟨⟨⟨Z329,Z5442,Z329,Z329⟩,⟨(R u32 Z1573 32),(R Z6268 u75 75),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2273 112),Z7255,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3235⟩,⟨⟨(R u77 Z665 77),Z5652,(R u77 Z665 77),(R u77 Z665 77)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6568,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2437 112),(R Z7393 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3733⟩,⟨⟨(R u21 Z1044 21),Z5792,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1978,Z6962,Z1978,Z1978⟩,⟨Z2787,(R Z7728 u89 89),Z2787,Z2787⟩,Z4812⟩,⟨⟨(R u82 Z1353 82),Z6066,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2135,(R Z7125 u89 89),Z2135,Z2135⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5185⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5310,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R Z1411 u75 75),Z6132,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2172,Z7152,Z2172,Z2172⟩,Z3075⟩,⟨⟨Z459,Z5498,Z459,Z459⟩,⟨(R u32 Z1642 32),Z6424,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2333,(R Z7328 u75 75),Z2333,Z2333⟩,Z3333⟩,⟨⟨(R Z748 u13 13),Z5707,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u68 Z1857 68),Z6638,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2507 113),Z7599,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3862⟩,⟨⟨Z1173,Z5833,Z1173,Z1173⟩,⟨Z2020,Z7001,Z2020,Z2020⟩,⟨(R u54 Z2844 54),Z7757,(R u54 Z2844 54),(R u54 Z2844 54)⟩,Z4912⟩⟩,⟨⟨⟨Z247,Z5380,Z247,Z247⟩,⟨(R u96 Z1457 96),(R Z6172 u75 75),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2193,(R Z7181 u75 75),Z2193,Z2193⟩,Z3140⟩,⟨⟨(R Z510 u66 66),Z5562,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1658 96),(R Z6504 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2362 48),(R Z7356 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3452⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5744,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1905,Z6704,Z1905,Z1905⟩,⟨Z2647,Z7629,Z2647,Z2647⟩,Z4288⟩,⟨⟨(R u32 Z1218 32),Z5860,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2048 48),Z7044,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2936 113),Z7783,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z5028⟩⟩,⟨⟨⟨Z293,Z5411,Z293,Z293⟩,⟨(R u32 Z1533 32),(R (R Z6249 u75 75) u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2238 u75 75),(R Z7238 u89 89),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3191⟩,⟨⟨(R u77 Z645 77),Z5618,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R Z1761 u66 66),Z6543,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u48 Z2406 48),(R Z7375 u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3616⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z5770,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨Z1955,Z6908,Z1955,Z1955⟩,⟨(R u113 Z2718 113),(R Z7702 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4742⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5942,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7098,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z2993,Z5125⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5463,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1577 32),(R Z6280 u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2280 112),Z7261,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3250⟩,⟨⟨(R u77 Z669 77),Z5669,(R u77 Z669 77),(R u77 Z669 77)⟩,⟨Z1821,Z6576,Z1821,Z1821⟩,⟨(R u48 Z2471 48),(R Z7579 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3758⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5800,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1990,Z6968,Z1990,Z1990⟩,⟨Z2807,Z7737,Z2807,Z2807⟩,Z4850⟩,⟨⟨Z1364,Z6076,Z1364,Z1364⟩,⟨Z2140,Z7129,Z2140,Z2140⟩,Z3035,Z5191⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5353,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u32 Z1426 32),Z6140,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2179,Z7159,Z2179,Z2179⟩,Z3081⟩,⟨⟨Z478,Z5506,Z478,Z478⟩,⟨(R u96 Z1646 96),Z6433,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2338,(R (R Z7343 u75 75) u89 89),Z2338,Z2338⟩,Z3341⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5722,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u68 Z1863 68),Z6648,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u113 Z2516 113),Z7604,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3875⟩,⟨⟨Z1193,Z5837,Z1193,Z1193⟩,⟨Z2024,Z7006,Z2024,Z2024⟩,⟨Z2865,Z7765,Z2865,Z2865⟩,Z4935⟩⟩,⟨⟨⟨Z267,Z5387,Z267,Z267⟩,⟨(R u21 Z1477 21),Z6200,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2205,(R Z7186 u75 75),Z2205,Z2205⟩,Z3154⟩,⟨⟨Z519,Z5574,Z519,Z519⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6508 u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2376 112),(R Z7361 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3460⟩,⟨⟨Z936,Z5749,Z936,Z936⟩,⟨Z1922,Z6888,Z1922,Z1922⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7688 u89 89),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z4492⟩,⟨⟨(R u96 Z1232 96),Z5865,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2064 112),(R Z7055 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2959,Z7794,Z2959,Z2959⟩,Z5054⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5416,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1547 96),(R Z6254 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2247 48),(R Z7242 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3222⟩,⟨⟨(R u77 Z651 77),Z5628,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1770,Z6555,Z1770,Z1770⟩,⟨(R u112 Z2428 112),(R Z7380 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3620⟩,⟨⟨(R u82 Z1019 82),Z5776,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1968,(R Z6922 u75 75),Z1968,Z1968⟩,⟨(R u54 Z2748 54),(R Z7706 u89 89),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z4760⟩,⟨⟨Z1314,Z6032,Z1314,Z1314⟩,⟨Z2115,Z7104,Z2115,Z2115⟩,Z2997,Z5146⟩⟩,⟨⟨⟨Z353,Z5473,Z353,Z353⟩,⟨(R u96 Z1599 96),(R Z6292 u75 75),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2287 112),Z7269,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3261⟩,⟨⟨Z690,Z5684,Z690,Z690⟩,⟨(R Z1843 u4 4),Z6593,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2475 112),(R Z7584 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3762⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z5808,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z2002,(R Z6983 u89 89),Z2002,Z2002⟩,⟨Z2823,Z7741,Z2823,Z2823⟩,Z4875⟩,⟨⟨Z1373,Z6092,Z1373,Z1373⟩,⟨Z2145,Z7134,Z2145,Z2145⟩,(R Z3046 u115 115),Z5247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z5281,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1380,(R Z6106 u75 75),Z1380,Z1380⟩,⟨Z2156,Z7141,Z2156,Z2156⟩,Z3052⟩,⟨⟨(R u68 Z380 68),Z5480,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1605 96),Z6413,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2312,Z7291,Z2312,Z2312⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u77 Z703 77),Z5699,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u68 Z1848 68),Z6608,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u112 Z2480 112),Z7591,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3830⟩,⟨⟨(R u21 Z1149 21),Z5814,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2010,Z6992,Z2010,Z2010⟩,⟨(R Z2835 u115 115),Z7747,(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z4899⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5371,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u96 Z1444 96),Z6156,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2184,Z7171,Z2184,Z2184⟩,Z3105⟩,⟨⟨Z492,Z5529,Z492,Z492⟩,⟨(R u96 Z1651 96),(R Z6493 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2349 48),(R (R Z7349 u75 75) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3397⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5731,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6668,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u113 (R u82 Z2552 82) 113),Z7614,(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,Z3884⟩,⟨⟨(R Z1198 u85 85),Z5852,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2029,Z7015,Z2029,Z2029⟩,⟨(R Z2890 u118 118),Z7774,(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z4982⟩⟩,⟨⟨⟨Z276,Z5395,Z276,Z276⟩,⟨(R u77 Z1508 77),Z6224,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2223,Z7219,Z2223,Z2223⟩,(R u54 Z3163 54)⟩,⟨⟨(R (R Z535 u9 9) u139 139),Z5584,(R (R Z535 u9 9) u139 139),(R (R Z535 u9 9) u139 139)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6528 u89 89),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2388 112),(R Z7367 u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3539⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5757,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1931,Z6895,Z1931,Z1931⟩,⟨Z2670,(R Z7694 u89 89),Z2670,Z2670⟩,Z4628⟩,⟨⟨(R u96 Z1242 96),Z5870,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2073 112),(R Z7061 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7816,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z5065⟩⟩,⟨⟨⟨Z310,Z5429,Z310,Z310⟩,⟨(R u96 Z1559 96),(R Z6262 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2259 48),Z7250,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3232⟩,⟨⟨(R u77 Z657 77),Z5645,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R Z1812 u115 115),Z6560,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2434 112),(R Z7386 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3686⟩,⟨⟨(R u82 (R u68 Z1029 68) 82),Z5786,(R u82 (R u68 Z1029 68) 82),(R u82 (R u68 Z1029 68) 82)⟩,⟨(R Z1975 u118 118),(R Z6930 u75 75),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R Z7715 u89 89),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,Z4799⟩,⟨⟨(R u82 Z1348 82),(R Z6058 u89 89),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2131,(R Z7121 u89 89),Z2131,Z2131⟩,Z3009,Z5177⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5307,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R Z1408 u89 89),(R Z6126 u89 89),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2169,Z7145,Z2169,Z2169⟩,Z3066⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z5495,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨Z1624,Z6418,Z1624,Z1624⟩,⟨Z2329,(R Z7324 u75 75),Z2329,Z2329⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z742,Z5704,Z742,Z742⟩,⟨(R u68 Z1853 68),Z6628,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u112 Z2484 112),Z7596,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3859⟩,⟨⟨(R u21 Z1163 21),Z5825,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2017,Z6997,Z2017,Z2017⟩,⟨Z2840,Z7753,Z2840,Z2840⟩,Z4904⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z5375,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u96 Z1451 96),Z6166,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2188,(R Z7178 u75 75),Z2188,Z2188⟩,Z3121⟩,⟨⟨Z504,Z5555,Z504,Z504⟩,⟨(R u96 Z1655 96),(R Z6497 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2359 48),(R Z7353 u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3436⟩,⟨⟨(R u82 Z922 82),Z5741,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1899,Z6692,Z1899,Z1899⟩,⟨Z2628,Z7620,Z2628,Z2628⟩,Z4096⟩,⟨⟨(R u32 Z1209 32),Z5857,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2041 48),Z7040,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2927 113),Z7779,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z5025⟩⟩,⟨⟨⟨Z287,Z5408,Z287,Z287⟩,⟨(R u32 Z1522 32),(R Z6242 u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2232,Z7224,Z2232,Z2232⟩,(R u54 Z3176 54)⟩,⟨⟨(R Z590 u4 4),Z5601,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1752,Z6540,Z1752,Z1752⟩,⟨(R u48 Z2403 48),(R Z7371 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3595⟩,⟨⟨Z989,Z5764,Z989,Z989⟩,⟨(R u54 Z1943 54),Z6904,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R Z2677 u115 115),(R Z7698 u89 89),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z4732⟩,⟨⟨Z1255,Z5922,Z1255,Z1255⟩,⟨Z2084,(R Z7066 u75 75),Z2084,Z2084⟩,⟨Z2983,Z7837,Z2983,Z2983⟩,Z5106⟩⟩,⟨⟨⟨Z330,Z5453,Z330,Z330⟩,⟨(R u32 Z1574 32),(R Z6272 u75 75),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2274 112),Z7256,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3236⟩,⟨⟨(R u77 Z666 77),Z5658,(R u77 Z666 77),(R u77 Z666 77)⟩,⟨Z1818,Z6572,Z1818,Z1818⟩,⟨(R u48 Z2460 48),(R Z7396 u75 75),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3735⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5794,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1980,Z6964,Z1980,Z1980⟩,⟨Z2795,Z7733,Z2795,Z2795⟩,Z4817⟩,⟨⟨(R Z1356 u89 89),Z6068,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2136,(R Z7126 u89 89),Z2136,Z2136⟩,(R (R Z3022 u57 57) u187 187),Z5186⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z5312,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R (R Z1412 u75 75) u89 89),Z6134,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2176,Z7154,Z2176,Z2176⟩,Z3077⟩,⟨⟨Z471,Z5499,Z471,Z471⟩,⟨(R u96 Z1643 96),Z6425,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2335,(R Z7329 u75 75),Z2335,Z2335⟩,Z3335⟩,⟨⟨(R u77 Z764 77),Z5715,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1858,Z6640,Z1858,Z1858⟩,⟨(R u113 Z2508 113),Z7601,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3863⟩,⟨⟨Z1181,Z5834,Z1181,Z1181⟩,⟨Z2021,Z7002,Z2021,Z2021⟩,⟨(R u54 Z2852 54),Z7758,(R u54 Z2852 54),(R u54 Z2852 54)⟩,Z4915⟩⟩,⟨⟨⟨Z261,Z5381,Z261,Z261⟩,⟨(R u96 Z1458 96),(R Z6190 u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2202,(R Z7182 u75 75),Z2202,Z2202⟩,Z3143⟩,⟨⟨(R Z511 u66 66),Z5563,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6505 u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2363 48),(R Z7358 u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3454⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z5746,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1911,Z6708,Z1911,Z1911⟩,⟨Z2648,Z7630,Z2648,Z2648⟩,Z4344⟩,⟨⟨(R u32 Z1219 32),Z5862,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2050 48),Z7046,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2942 u89 89),Z7784,(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z5045⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5413,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1534 32),(R (R Z6250 u75 75) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2239 u75 75),(R Z7239 u89 89),(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R Z3208 u118 118)⟩,⟨⟨(R u77 Z647 77),Z5621,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R Z1762 u66 66),Z6544,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u48 Z2407 48),(R Z7376 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3617⟩,⟨⟨(R u82 Z1016 82),Z5771,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1957,Z6914,Z1957,Z1957⟩,⟨(R u113 Z2719 113),(R Z7703 u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4750⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5946,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7099,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z2994,Z5132⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5464,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1579 32),(R Z6282 u75 75),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2281 112),Z7262,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3251⟩,⟨⟨(R u77 Z670 77),Z5671,(R u77 Z670 77),(R u77 Z670 77)⟩,⟨Z1824,Z6580,Z1824,Z1824⟩,⟨(R u112 Z2472 112),(R Z7580 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3759⟩,⟨⟨Z1095,Z5801,Z1095,Z1095⟩,⟨Z1991,Z6969,Z1991,Z1991⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7738,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z4858⟩,⟨⟨Z1369,Z6080,Z1369,Z1369⟩,⟨Z2141,Z7130,Z2141,Z2141⟩,Z3037,Z5192⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z5359,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u32 Z1430 32),Z6142,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2180,Z7160,Z2180,Z2180⟩,Z3086⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5507,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1647 96),Z6436,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u77 Z2339 77),(R (R Z7344 u75 75) u89 89),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3392⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5723,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u68 Z1864 68),Z6650,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u113 Z2518 113),Z7605,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3878⟩,⟨⟨Z1194,Z5847,Z1194,Z1194⟩,⟨Z2025,Z7007,Z2025,Z2025⟩,⟨Z2872,Z7767,Z2872,Z2872⟩,Z4936⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5388,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1479,Z6206,Z1479,Z1479⟩,⟨Z2208,(R Z7187 u75 75),Z2208,Z2208⟩,Z3155⟩,⟨⟨(R u3 Z520 3),Z5576,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨Z1712,(R Z6509 u89 89),Z1712,Z1712⟩,⟨(R u112 Z2377 112),(R Z7362 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3512⟩,⟨⟨Z941,Z5750,Z941,Z941⟩,⟨Z1923,(R Z6890 u89 89),Z1923,Z1923⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7689 u89 89),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z4512⟩,⟨⟨(R u96 Z1235 96),Z5866,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2065 112),(R (R Z7057 u75 75) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2962,Z7795,Z2962,Z2962⟩,Z5056⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5417,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1549 96),(R Z6256 u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2248 48),(R Z7244 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3223⟩,⟨⟨(R u77 Z652 77),Z5634,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u3 Z1772 3),Z6556,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2429 112),(R Z7381 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3656⟩,⟨⟨(R u68 Z1021 68),Z5779,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z1971 u118 118),(R Z6923 u75 75),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u54 Z2749 54),(R Z7709 u89 89),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z4767⟩,⟨⟨Z1317,Z6034,Z1317,Z1317⟩,⟨Z2116,Z7106,Z2116,Z2116⟩,Z2998,Z5147⟩⟩,⟨⟨⟨(R Z374 u4 4),Z5474,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u96 Z1600 96),(R Z6408 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2295,Z7272,Z2295,Z2295⟩,Z3262⟩,⟨⟨(R Z694 u13 13),Z5692,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R Z1844 u4 4),Z6595,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2476 112),(R Z7585 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3763⟩,⟨⟨(R u82 Z1133 82),Z5810,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z2004,(R Z6984 u89 89),Z2004,Z2004⟩,⟨Z2827,Z7742,Z2827,Z2827⟩,Z4885⟩,⟨⟨Z1374,Z6096,Z1374,Z1374⟩,⟨Z2146,Z7135,Z2146,Z2146⟩,(R Z3047 u115 115),Z5254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z5284,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z1395,(R Z6108 u75 75),Z1395,Z1395⟩,⟨Z2162,Z7142,Z2162,Z2162⟩,Z3054⟩,⟨⟨Z382,Z5484,Z382,Z382⟩,⟨(R u96 Z1606 96),Z6414,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2318 u13 13),(R (R Z7321 u75 75) u89 89),(R Z2318 u13 13),(R Z2318 u13 13)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u77 Z706 77),Z5700,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1850,Z6616,Z1850,Z1850⟩,⟨(R u112 Z2481 112),Z7593,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3831⟩,⟨⟨(R u21 Z1152 21),Z5815,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2014,Z6993,Z2014,Z2014⟩,⟨(R Z2836 u115 115),Z7748,(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z4900⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5372,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1445 96),Z6158,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2185,Z7172,Z2185,Z2185⟩,Z3108⟩,⟨⟨Z495,Z5530,Z495,Z495⟩,⟨(R u96 Z1652 96),(R Z6494 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2350 48),(R (R Z7350 u75 75) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3399⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5734,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6672,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2556 113),Z7615,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3885⟩,⟨⟨Z1199,Z5853,Z1199,Z1199⟩,⟨(R u48 Z2032 48),Z7023,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2892 u118 118),Z7775,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z4996⟩⟩,⟨⟨⟨Z277,Z5401,Z277,Z277⟩,⟨(R (R Z1514 u85 85) u89 89),Z6228,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2226,Z7220,Z2226,Z2226⟩,(R u54 Z3166 54)⟩,⟨⟨Z568,Z5585,Z568,Z568⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z6532 u89 89),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2389 112),(R Z7368 u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3564⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5758,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u54 Z1932 54),Z6897,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2673,(R Z7695 u89 89),Z2673,Z2673⟩,Z4664⟩,⟨⟨(R u96 Z1244 96),Z5871,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2074 112),(R Z7062 u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7819,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z5067⟩⟩,⟨⟨⟨(R u3 Z319 3),Z5430,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R u96 Z1560 96),(R Z6264 u75 75),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2261 48),Z7251,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3233⟩,⟨⟨(R u77 Z663 77),Z5648,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6564,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2435 112),(R Z7387 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3708⟩,⟨⟨(R u82 Z1030 82),Z5787,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R Z1976 u118 118),(R Z6960 u89 89),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R Z7719 u89 89),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,Z4804⟩,⟨⟨(R u82 Z1350 82),Z6062,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2133,(R Z7122 u89 89),Z2133,Z2133⟩,Z3018,Z5179⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5308,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z6128 u89 89),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2170,Z7149,Z2170,Z2170⟩,Z3068⟩,⟨⟨(R u65 Z441 65),Z5496,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1628 32),Z6420,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u77 Z2330 77),(R Z7325 u75 75),(R u77 Z2330 77),(R u77 Z2330 77)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z743,Z5705,Z743,Z743⟩,⟨(R u68 Z1854 68),Z6630,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u112 Z2485 112),Z7597,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3860⟩,⟨⟨(R u21 Z1164 21),Z5827,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2018,Z6998,Z2018,Z2018⟩,⟨(R u54 Z2841 54),Z7755,(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z4906⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5376,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1452 96),Z6168,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2189,(R Z7179 u75 75),Z2189,Z2189⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨(R Z506 u66 66),Z5557,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1656 96),(R Z6500 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2360 48),(R Z7354 u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3437⟩,⟨⟨(R u82 Z924 82),Z5742,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1900,Z6696,Z1900,Z1900⟩,⟨Z2645,Z7627,Z2645,Z2645⟩,Z4100⟩,⟨⟨(R u32 Z1210 32),Z5858,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2044 48),(R Z7042 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2930 113),Z7780,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z5026⟩⟩,⟨⟨⟨Z288,Z5409,Z288,Z288⟩,⟨(R u32 Z1523 32),(R Z6243 u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2236,Z7225,Z2236,Z2236⟩,Z3181⟩,⟨⟨(R Z591 u4 4),Z5606,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1759,Z6541,Z1759,Z1759⟩,⟨(R u48 Z2404 48),(R Z7373 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3614⟩,⟨⟨(R (R Z1010 u4 4) u18 18),Z5765,(R (R Z1010 u4 4) u18 18),(R (R Z1010 u4 4) u18 18)⟩,⟨Z1951,(R Z6906 u89 89),Z1951,Z1951⟩,⟨(R Z2678 u115 115),(R Z7699 u89 89),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z4733⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5930,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z7067 u75 75),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,Z2985,Z5107⟩⟩,⟨⟨⟨Z335,Z5455,Z335,Z335⟩,⟨(R u32 Z1575 32),(R Z6277 u75 75),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2275 112),Z7257,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3248⟩,⟨⟨(R u77 Z667 77),Z5661,(R u77 Z667 77),(R u77 Z667 77)⟩,⟨Z1819,Z6573,Z1819,Z1819⟩,⟨(R u48 Z2462 48),(R Z7397 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3738⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5798,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1988,Z6965,Z1988,Z1988⟩,⟨Z2796,Z7734,Z2796,Z2796⟩,Z4831⟩,⟨⟨Z1360,Z6072,Z1360,Z1360⟩,⟨Z2138,(R Z7127 u89 89),Z2138,Z2138⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5188⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z5332,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1413,Z6136,Z1413,Z1413⟩,⟨Z2177,Z7155,Z2177,Z2177⟩,Z3078⟩,⟨⟨Z472,Z5503,Z472,Z472⟩,⟨(R u96 Z1644 96),Z6427,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u77 Z2336 77),(R Z7330 u75 75),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3337⟩,⟨⟨(R u77 Z765 77),Z5716,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u68 Z1859 68),Z6642,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u113 Z2509 113),Z7602,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3873⟩,⟨⟨Z1184,Z5835,Z1184,Z1184⟩,⟨Z2022,Z7003,Z2022,Z2022⟩,⟨(R u54 Z2853 54),Z7763,(R u54 Z2853 54),(R u54 Z2853 54)⟩,Z4920⟩⟩,⟨⟨⟨Z262,Z5383,Z262,Z262⟩,⟨Z1466,Z6194,Z1466,Z1466⟩,⟨Z2203,(R Z7184 u75 75),Z2203,Z2203⟩,Z3152⟩,⟨⟨(R u3 Z517 3),Z5564,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6506 u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2364 48),(R Z7359 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3455⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z5747,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨Z1919,Z6712,Z1919,Z1919⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7631,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z4396⟩,⟨⟨(R u32 Z1221 32),Z5863,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2058 112),Z7047,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2946,Z7791,Z2946,Z2946⟩,Z5051⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5414,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1535 32),(R (R Z6251 u75 75) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2240 u75 75),(R Z7240 u89 89),(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R Z3210 u118 118)⟩,⟨⟨(R u77 Z648 77),Z5622,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R Z1763 u66 66),Z6548,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u48 Z2409 48),(R Z7377 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3618⟩,⟨⟨(R u82 Z1017 82),Z5772,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1959,(R Z6919 u75 75),Z1959,Z1959⟩,⟨(R u113 Z2724 113),(R Z7704 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4751⟩,⟨⟨Z1307,Z5950,Z1307,Z1307⟩,⟨Z2110,Z7100,Z2110,Z2110⟩,Z2995,Z5137⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5467,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1581 32),(R Z6284 u75 75),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2285 112),Z7263,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3252⟩,⟨⟨Z671,Z5679,Z671,Z671⟩,⟨Z1832,Z6588,Z1832,Z1832⟩,⟨(R u112 Z2473 112),(R Z7581 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3760⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z5803,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1993,Z6970,Z1993,Z1993⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7739,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z4868⟩,⟨⟨Z1370,Z6088,Z1370,Z1370⟩,⟨Z2142,Z7131,Z2142,Z2142⟩,Z3041,Z5213⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z5360,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u32 Z1431 32),Z6144,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2181,Z7161,Z2181,Z2181⟩,Z3101⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5508,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1648 96),Z6440,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u77 Z2340 77),(R (R Z7345 u75 75) u89 89),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3393⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5724,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1865,Z6652,Z1865,Z1865⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z7608,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3880⟩,⟨⟨(R Z1195 u85 85),Z5848,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2026,Z7008,Z2026,Z2026⟩,⟨Z2873,Z7768,Z2873,Z2873⟩,Z4943⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5389,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u21 Z1484 21),Z6208,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2209,(R Z7216 u89 89),Z2209,Z2209⟩,Z3156⟩,⟨⟨Z522,Z5581,Z522,Z522⟩,⟨Z1723,(R Z6512 u89 89),Z1723,Z1723⟩,⟨(R u112 Z2385 112),(R Z7363 u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3514⟩,⟨⟨(R u3 Z953 3),Z5751,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1924,Z6891,Z1924,Z1924⟩,⟨Z2666,(R Z7690 u89 89),Z2666,Z2666⟩,Z4528⟩,⟨⟨(R u96 Z1236 96),Z5867,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2067 112),(R Z7058 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2965,Z7800,Z2965,Z2965⟩,Z5058⟩⟩,⟨⟨⟨Z300,Z5422,Z300,Z300⟩,⟨(R u96 Z1556 96),(R Z6257 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2253 48),(R Z7245 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3225⟩,⟨⟨(R u77 Z653 77),Z5635,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u3 Z1774 3),Z6557,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2431 112),(R Z7382 u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3658⟩,⟨⟨(R u68 Z1023 68),Z5783,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1972,(R Z6925 u75 75),Z1972,Z1972⟩,⟨(R u54 Z2750 54),(R Z7711 u89 89),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z4769⟩,⟨⟨(R Z1329 u18 18),(R Z6038 u75 75),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2121,(R Z7118 u89 89),Z2121,Z2121⟩,Z2999,Z5156⟩⟩,⟨⟨⟨Z377,Z5475,Z377,Z377⟩,⟨(R u96 Z1601 96),Z6409,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2300,Z7279,Z2300,Z2300⟩,Z3264⟩,⟨⟨(R Z695 u13 13),Z5694,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1845,Z6596,Z1845,Z1845⟩,⟨(R u112 Z2477 112),Z7588,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3764⟩,⟨⟨(R u82 Z1138 82),Z5811,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2006,(R Z6985 u89 89),Z2006,Z2006⟩,⟨Z2829,Z7744,Z2829,Z2829⟩,Z4888⟩,⟨⟨Z1375,Z6098,Z1375,Z1375⟩,⟨Z2151,Z7136,Z2151,Z2151⟩,(R Z3049 u115 115),Z5256⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30009 ok30009)
