import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s38216 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408145) (lf 1125981278890573844) (lf 57349)) (node (lf 86441664369572614550765582) (lf 6641530511643681980440) (lf 9076680887656518287410) (lf 86441664369572614550765582)) (node (lf 1459212463857246212) (lf 918844283602698312) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1126021967399051474) (lf 141301337882706) (lf 1126021967399051474) (lf 1126021967399051474))) (node (node (lf 81000834017453136196747268) (lf 3424567) (lf 945838390623027222) (lf 81000834017453136196747268)) (node (lf 105015105872015) (lf 7895918118056491204636) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551710733) (lf 88519813693448) (lf 59928551710733) (lf 59928551710733)) (node (lf 1712289) (lf 74773770223624) (lf 1712289) (lf 1712289))) (node (node (lf 14161191059) (lf 3457393) (lf 1125991174495322138) (lf 14161191059)) (node (lf 65424633258007) (lf 6862963501421172195358) (lf 65424633258007) (lf 65424633258007)) (node (lf 16174948557) (lf 945837291111456788) (lf 16174948557) (lf 16174948557)) (node (lf 16443662547) (lf 76972793479180) (lf 16443662547) (lf 16443662547))) (node (node (lf 48929945346069) (lf 900827139937992756) (lf 909818391173873702) (lf 48929945346069)) (node (lf 8389107757) (lf 7527091336166825705524) (lf 8389107757) (lf 8389107757)) (node (lf 65427317907479) (lf 17248600134) (lf 65427317907479) (lf 65427317907479)) (node (lf 138005018534075) (lf 91268994875406) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 4764803079) (lf 3375385) (lf 115458653700116) (lf 4764803079)) (node (lf 12148121769) (lf 8043492068447412797464) (lf 909834883848290372) (lf 12148121769)) (node (lf 113263121064130) (lf 9150566957436944203852) (lf 113263121064130) (lf 113263121064130)) (node (lf 14832853197) (lf 1157562559697469558) (lf 14832853197) (lf 14832853197))) (node (node (lf 1171471) (lf 3342661) (lf 9224119716864478986262) (lf 1171471)) (node (lf 11879702701) (lf 7822203199355556839452) (lf 11879702701) (lf 11879702701)) (node (lf 130305886871693) (lf 9395511308) (lf 130305886871693) (lf 130305886871693)) (node (lf 66528037642313) (lf 134149546344456) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10182981059645284720644) (lf 3219847) (lf 891820483057057818) (lf 10182981059645284720644)) (node (lf 135802505322663) (lf 8043618172535514284062) (lf 135802505322663) (lf 135802505322663)) (node (lf 133605092909203) (lf 17248206870) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028083) (lf 134149814779916) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 32437539397643) (lf 109964250038344) (lf 9224471006431507546150) (lf 32437539397643)) (node (lf 4228309039) (lf 9298113875234985246772) (lf 4228309039) (lf 4228309039)) (node (lf 135804116066455) (lf 16510099574) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792886373586534460) (lf 134149948997646) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 79790579942186610048679940) (lf 3490077) (lf 7453367392674450538516) (lf 79790579942186610048679940)) (node (lf 57727649128457) (lf 837753102030815256) (lf 9224480031222948347974) (lf 57727649128457)) (node (lf 119310502125765) (lf 9150666044325327929434) (lf 119310502125765) (lf 119310502125765)) (node (lf 6375989279) (lf 7453124191697502322696) (lf 6375989279) (lf 6375989279))) (node (node (lf 113810124955787) (lf 3391821) (lf 9002812831175090257942) (lf 113810124955787)) (node (lf 100617462112403) (lf 7527109337371195686940) (lf 100617462112403) (lf 100617462112403)) (node (lf 12322848423588720623630) (lf 1157516373229092878) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1639371844329504812) (lf 945830695518486536) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 954862087519273109) (lf 3506559) (lf 134148204068890) (lf 954862087519273109)) (node (lf 8120639513) (lf 9298140884738121613342) (lf 8120639513) (lf 8120639513)) (node (lf 102762974726248130400632900) (lf 111061479538714) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147479) (lf 9002920912068589207564) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129237069845) (lf 131954482593904) (lf 135253084520516) (lf 51129237069845)) (node (lf 499769) (lf 9298113876334496874550) (lf 499769) (lf 499769)) (node (lf 5973286937) (lf 945863679390810145) (lf 5973286937) (lf 5973286937)) (node (lf 2105473) (lf 891790798524825614) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1812062219) (lf 3359023) (lf 9076743921558627172372) (lf 1812062219)) (node (lf 1351139265865949196) (lf 8043744270026546003992) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1486237360290619402) (lf 137449759055994) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1056849) (lf 82472499068936) (lf 1056849) (lf 1056849))) (node (node (lf 44533509398537) (lf 3359063) (lf 8707809041183276679190) (lf 44533509398537)) (node (lf 12685058227) (lf 918820094346887196) (lf 12685058227) (lf 12685058227)) (node (lf 8191291231262545068174) (lf 1157507577538592788) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16174932143) (lf 9002650696090946486284) (lf 16174932143) (lf 16174932143))) (node (node (lf 118207768879251) (lf 900827138327379996) (lf 7231925408891845099558) (lf 118207768879251)) (node (lf 67623924949019) (lf 819749698637578284) (lf 67623924949019) (lf 67623924949019)) (node (lf 121510330671253) (lf 1157533967026012198) (lf 121510330671253) (lf 121510330671253)) (node (lf 113643749955258445145505848) (lf 7231799294908138962958) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8117414157133615890572) (lf 6862900443329807499280) (lf 129756465823826) (lf 8117414157133615890572)) (node (lf 1515681) (lf 8043735281518988918842) (lf 1515681) (lf 1515681)) (node (lf 52232909905947) (lf 108862456528966) (lf 52232909905947) (lf 52232909905947)) (node (lf 3416479) (lf 7231799298206673846292) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597579) (lf 3522833) (lf 7305658332095684329492) (lf 1597579)) (node (lf 999903581619609750) (lf 7600761203478323494936) (lf 8707773027779420438578) (lf 999903581619609750)) (node (lf 116561655931074) (lf 963880279876485192) (lf 116561655931074) (lf 116561655931074)) (node (lf 1810525) (lf 1157559258746617938) (lf 1810525) (lf 1810525))) (node (node (lf 95118293049483) (lf 3350935) (lf 1107967979624284182) (lf 95118293049483)) (node (lf 855780697969049742) (lf 9297870667660967264284) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 100344827939109294114947140) (lf 1157559253780561928) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1990851) (lf 6567788562548890320904) (lf 1990851) (lf 1990851))) (node (node (lf 945853788350218387) (lf 3178869) (lf 13556596762) (lf 945853788350218387)) (node (lf 93696104730989123407757334) (lf 6862999530218191224862) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16174948497) (lf 141297177133076) (lf 16174948497) (lf 16174948497)) (node (lf 16577880243) (lf 7231871351402665394188) (lf 16577880243) (lf 16577880243))) (node (node (lf 84122774184073) (lf 107214464335924) (lf 9224281855247157641254) (lf 84122774184073)) (node (lf 12685107357) (lf 8043618184630142189620) (lf 12685107357) (lf 12685107357)) (node (lf 119311441748167) (lf 14093533217) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135045111048782010) (lf 747675610448707598) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 2617434119) (lf 3490073) (lf 135249863294996) (lf 2617434119)) (node (lf 1474728) (lf 7379508360984463310872) (lf 1126007667170279492) (lf 1474728)) (node (lf 44535120453701) (lf 1117004866230616140) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980353237) (lf 630578716367486984) (lf 16980353237) (lf 16980353237))) (node (node (lf 25840603766799) (lf 3408201) (lf 111060741341206) (lf 25840603766799)) (node (lf 11879686313) (lf 7379508363183486566428) (lf 11879686313) (lf 11879686313)) (node (lf 121509793800333) (lf 1157540562351046668) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941739) (lf 801715507442368520) (lf 1941739) (lf 1941739))) (node (node (lf 117108257235091) (lf 3375485) (lf 1062957271447273498) (lf 117108257235091)) (node (lf 9076653869361651925158) (lf 837756400565698590) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8929188018558074372242) (lf 1157559254720086038) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028021) (lf 801717706465624076) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 50029859659787) (lf 1135019269370642508) (lf 111062620389426) (lf 50029859659787)) (node (lf 8523341871) (lf 963869284760207412) (lf 8523341871) (lf 8523341871)) (node (lf 9076770979996205891734) (lf 17249026170) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105067180221) (lf 7305712371992677990414) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 92919001391241) (lf 3473695) (lf 9224254823753788719124) (lf 92919001391241)) (node (lf 11879653543) (lf 9298059816646293913624) (lf 1107996566927245386) (lf 11879653543)) (node (lf 119310502109321) (lf 1117012562812010586) (lf 119310502109321) (lf 119310502109321)) (node (lf 14967070879) (lf 5534689829625983565832) (lf 14967070879) (lf 14967070879))) (node (node (lf 927828394321764490) (lf 3359055) (lf 882787997316579350) (lf 927828394321764490)) (node (lf 1089973376620331187) (lf 9150422815860589019164) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027448519) (lf 801729253887852558) (lf 14027448519) (lf 14027448519)) (node (lf 132507057873069) (lf 1125974681821446152) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 47832447000599) (lf 900827137522073616) (lf 1126029657402867738) (lf 47832447000599)) (node (lf 16711622839) (lf 819747499614322728) (lf 16711622839) (lf 16711622839)) (node (lf 119311307530437) (lf 10805379098) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775538359) (lf 5534689832924518449166) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 85835946946058649289785356) (lf 7822104113566684741648) (lf 13288407110) (lf 85835946946058649289785356)) (node (lf 1056817) (lf 1080963974583681078) (lf 1056817) (lf 1056817)) (node (lf 16711885015) (lf 141300398358596) (lf 16711885015) (lf 16711885015)) (node (lf 1056881) (lf 909805197034340366) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13624254603) (lf 3326257) (lf 1107966880113295380) (lf 13624254603)) (node (lf 130304007577741) (lf 9150566928849641881624) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410282221707) (lf 725160912994074632) (lf 120410282221707) (lf 120410282221707)) (node (lf 1827033) (lf 7453160220494521352200) (lf 1827033) (lf 1827033))) (node (node (lf 82209907429036952849055752) (lf 3318163) (lf 1107967979624923158) (lf 82209907429036952849055752)) (node (lf 134702322573461) (lf 9298113862040845713436) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436465169) (lf 9932382228) (lf 5436465169) (lf 5436465169)) (node (lf 131957100495022) (lf 81373255860236) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 100615985488019) (lf 1135014318951071772) (lf 9224173768856100552742) (lf 100615985488019)) (node (lf 1126004373065261234) (lf 9298140892434703007788) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8117540287063797563540) (lf 1157554857747251238) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641107641) (lf 675618016410648590) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 52228882915351) (lf 756683910691487760) (lf 15838576744) (lf 52228882915351)) (node (lf 2105505) (lf 9298122885732774887482) (lf 2105505) (lf 2105505)) (node (lf 67626072694811) (lf 1157559257941311558) (lf 67626072694811) (lf 67626072694811)) (node (lf 3547567) (lf 8707538824106122330132) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1409359877) (lf 3293461) (lf 8707610881700160389140) (lf 1409359877)) (node (lf 270367) (lf 9150287705672744402968) (lf 9076743938051301589042) (lf 270367)) (node (lf 5839069255) (lf 1135017065716875336) (lf 5839069255) (lf 5839069255)) (node (lf 6241869853) (lf 141303082745960) (lf 6241869853) (lf 6241869853))) (node (node (lf 112710479126669) (lf 3473729) (lf 7231871356900223533078) (lf 112710479126669)) (node (lf 7583703087) (lf 756690507761254428) (lf 7583703087) (lf 7583703087)) (node (lf 114912724082885) (lf 639588121557712908) (lf 114912724082885) (lf 114912724082885)) (node (lf 860199) (lf 9224119709167897591816) (lf 860199) (lf 860199))) (node (node (lf 29138736029701) (lf 3375481) (lf 16375513114) (lf 29138736029701)) (node (lf 135802102669479) (lf 6863008537417445982238) (lf 135802102669479) (lf 135802102669479)) (node (lf 185823237144659) (lf 1107974028952256532) (lf 185823237144659) (lf 185823237144659)) (node (lf 9224480056519836713138) (lf 9076545758776975998988) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6789122479188201341064) (lf 107214598553654) (lf 9076743931454231822374) (lf 6789122479188201341064)) (node (lf 16980091061) (lf 9298059832039456702516) (lf 16980091061) (lf 16980091061)) (node (lf 122609976631495) (lf 1319016) (lf 122609976631495) (lf 122609976631495)) (node (lf 2072701) (lf 9224119712466432475150) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13745036271623) (lf 3244315) (lf 7453286327881157722132) (lf 13745036271623)) (node (lf 3691307015) (lf 8043591147639215128600) (lf 9224281872839343685702) (lf 3691307015)) (node (lf 48933166964745) (lf 9298122900026426048596) (lf 48933166964745) (lf 48933166964745)) (node (lf 16980353181) (lf 630578721601978376) (lf 16980353181) (lf 16980353181))) (node (node (lf 81605370651179753903570950) (lf 3539273) (lf 134150485868566) (lf 81605370651179753903570950)) (node (lf 16174686377) (lf 8043591149838238384156) (lf 16174686377) (lf 16174686377)) (node (lf 8117504253868195217548) (lf 1098966829160628236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1925323) (lf 7453367386077380771848) (lf 1925323) (lf 1925323))) (node (node (lf 99516339658901) (lf 3473789) (lf 945864778902454298) (lf 99516339658901)) (node (lf 9076653868811560468630) (lf 8043699237328807100446) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51132995625029) (lf 141298384551962) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863540) (lf 9224173754562449391628) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10404368998033204142090) (lf 981901280086278228) (lf 134152364916786) (lf 10404368998033204142090)) (node (lf 12819325087) (lf 1080962875072053300) (lf 12819325087) (lf 12819325087)) (node (lf 5973401685) (lf 1157540564901183538) (lf 5973401685) (lf 5973401685)) (node (lf 9445872513900345131196) (lf 9224173755661961019406) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 92369178460297) (lf 3408169) (lf 8707754996888236507156) (lf 92369178460297)) (node (lf 11879653513) (lf 8043699234030272217112) (lf 9076897073632771997770) (lf 11879653513)) (node (lf 972888033719779464) (lf 1135039055949430896) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 778333) (lf 7231790284410349322248) (lf 778333) (lf 778333))) (node (node (lf 1187857) (lf 3195219) (lf 9224254824853300346902) (lf 1187857)) (node (lf 1482805) (lf 7896107269240841109532) (lf 1482805) (lf 1482805)) (node (lf 113813078204559) (lf 945844441963970574) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091565) (lf 9224479997138087886856) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47832446984199) (lf 107212048416784) (lf 108862791794726) (lf 47832446984199)) (node (lf 12416524441) (lf 900812292907139112) (lf 12416524441) (lf 12416524441)) (node (lf 121510330785941) (lf 135250735710234) (lf 121510330785941) (lf 121510330785941)) (node (lf 136356019716278) (lf 7231790287708884205582) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 103914386137229) (lf 684626316653428752) (lf 137452242026566) (lf 103914386137229)) (node (lf 1564849) (lf 8043681238323460374586) (lf 1564849) (lf 1564849)) (node (lf 14564368537) (lf 1157559257807093828) (lf 14564368537) (lf 14564368537)) (node (lf 3162371) (lf 9076743918260092289038) (lf 3162371) (lf 3162371)))) (node (node (node (lf 15944059559947) (lf 3277107) (lf 9076897043945958047764) (lf 15944059559947)) (node (lf 130304812884109) (lf 1116976278928293912) (lf 130304812884109) (lf 130304812884109)) (node (lf 8043708269824413548682) (lf 10805641224) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1810649) (lf 9076473698983914684424) (lf 1810649) (lf 1810649))) (node (node (lf 114908697043081) (lf 3473761) (lf 801731996492808218) (lf 114908697043081)) (node (lf 16443220149) (lf 8855419025868775440412) (lf 16443220149) (lf 16443220149)) (node (lf 7583965257) (lf 882786895388745748) (lf 7583965257) (lf 7583965257)) (node (lf 13577380161132188794928) (lf 9076464693983683182604) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 819742003801809042) (lf 918841536971112478) (lf 9002893904764476096550) (lf 819742003801809042)) (node (lf 137451705688242) (lf 1135001672554086444) (lf 137451705688242) (lf 137451705688242)) (node (lf 9003002018649834291348) (lf 1157562554328760358) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1153058410180837560) (lf 801718802353176590) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 34636696838159) (lf 837748703984304144) (lf 134156257230956) (lf 34636696838159)) (node (lf 1663171) (lf 9298140900131284402234) (lf 1663171) (lf 1663171)) (node (lf 138003542139091) (lf 1157540566511796298) (lf 138003542139091) (lf 138003542139091)) (node (lf 3260681) (lf 9932324884) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 4630683653) (lf 3227927) (lf 97866467393556) (lf 4630683653)) (node (lf 1319071) (lf 6862900447727854010392) (lf 7748524331441874059332) (lf 1319071)) (node (lf 5839052807) (lf 9298113888429124780108) (lf 5839052807) (lf 5839052807)) (node (lf 8389369933) (lf 141304022384744) (lf 8389369933) (lf 8389369933))) (node (node (lf 918820095555379338) (lf 3178821) (lf 747680008495218710) (lf 918820095555379338)) (node (lf 3288670225) (lf 8043555121041219354652) (lf 3288670225) (lf 3288670225)) (node (lf 130305886871749) (lf 1157507577001721868) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121098345) (lf 111059801817096) (lf 8121098345) (lf 8121098345))) (node (node (lf 46732801187861) (lf 3473785) (lf 909824986230177818) (lf 46732801187861)) (node (lf 100617327796375) (lf 7527109338470707314718) (lf 100617327796375) (lf 100617327796375)) (node (lf 133605092925651) (lf 141297310711830) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528305913909) (lf 111060070252556) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7969822190145161560200) (lf 927851487487967304) (lf 1107976775717945382) (lf 7969822190145161560200)) (node (lf 1564735) (lf 8043699249423435006004) (lf 1564735) (lf 1564735)) (node (lf 118211661586583) (lf 16375513121) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658419804) (lf 111060204470286) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 22541666230281) (lf 3375389) (lf 9002812830075578630164) (lf 22541666230281)) (node (lf 11678318759) (lf 7379535382582227583000) (lf 1098987168515031110) (lf 11678318759)) (node (lf 99135164195684672269221896) (lf 1135023662786642004) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6376087583) (lf 78074452492296) (lf 6376087583) (lf 6376087583))) (node (node (lf 96217938927759) (lf 3260747) (lf 7453286328980669349910) (lf 96217938927759)) (node (lf 168228903354419) (lf 7822239228152575868956) (lf 168228903354419) (lf 168228903354419)) (node (lf 44535523139655) (lf 1157507577135939598) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930605) (lf 9002902895471056437256) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 810733705035423890) (lf 3383707) (lf 1098989367538040858) (lf 810733705035423890)) (node (lf 3825639449) (lf 9298113863140357341214) (lf 3825639449) (lf 3825639449)) (node (lf 48933972254741) (lf 97867339808794) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135043461982617780) (lf 882782499758440460) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10404369013426501148682) (lf 1135024766928781398) (lf 115461874925636) (lf 10404369013426501148682)) (node (lf 860289795624386718) (lf 900819989488533558) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 5973385289) (lf 1157562555134066738) (lf 5973385289) (lf 5973385289)) (node (lf 14093889002893577470014) (lf 9076680867865308987406) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 1138699) (lf 3391789) (lf 9002920916466635718676) (lf 1138699)) (node (lf 59927477723149) (lf 7896161310237346398232) (lf 1126029657402867816) (lf 59927477723149)) (node (lf 50033081294923) (lf 1319041) (lf 50033081294923) (lf 50033081294923)) (node (lf 761945) (lf 9002677715489687502856) (lf 761945) (lf 761945))) (node (node (lf 26939175854089) (lf 3342675) (lf 909809595080851478) (lf 26939175854089)) (node (lf 64324987412501) (lf 7822338307344378200092) (lf 64324987412501) (lf 64324987412501)) (node (lf 14966972615) (lf 1098966829294845966) (lf 14966972615) (lf 14966972615)) (node (lf 1135039063399415980) (lf 7231763265011608305676) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10256777044238889312262) (lf 107212585287704) (lf 129753513033766) (lf 10256777044238889312262)) (node (lf 33539064487963) (lf 981877086199955496) (lf 33539064487963) (lf 33539064487963)) (node (lf 134704738771141) (lf 11140382753) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440393833) (lf 9076464695083194810382) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 846764701413179532) (lf 7822122127965194256400) (lf 134153975529546) (lf 846764701413179532)) (node (lf 1548465) (lf 9298077849736501100602) (lf 1548465) (lf 1548465)) (node (lf 1794139) (lf 1126007669787672644) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 9224480000436622770190) (lf 3285391) (lf 3285391)))) (node (node (node (lf 42334217805837) (lf 3391797) (lf 10066542614) (lf 42334217805837)) (node (lf 11142112670088899641358) (lf 6862900449926877265948) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1679437) (lf 1157532865501102088) (lf 1679437) (lf 1679437)) (node (lf 1777873) (lf 882780298318921736) (lf 1777873) (lf 1777873))) (node (node (lf 7674638256168252850312) (lf 3178861) (lf 91266444738586) (lf 7674638256168252850312)) (node (lf 31339772796951) (lf 1080949680932519964) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027448521) (lf 891801246838079508) (lf 14027448521) (lf 14027448521)) (node (lf 16175177905) (lf 675616916899020812) (lf 16175177905) (lf 16175177905))) (node (node (lf 963870386419851410) (lf 1135014319085289502) (lf 891803992664358950) (lf 963870386419851410)) (node (lf 8389107771) (lf 981880384734838830) (lf 8389107771) (lf 8389107771)) (node (lf 52232641470487) (lf 13153894433) (lf 52232641470487) (lf 52232641470487)) (node (lf 68727731871803) (lf 78072305106958) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 86440483642843358226989070) (lf 1080943083862753296) (lf 137455329034356) (lf 86440483642843358226989070)) (node (lf 1459212463857270853) (lf 9298276008120105762874) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 138003676356811) (lf 1098989370558283850) (lf 138003676356811) (lf 138003676356811)) (node (lf 3326221) (lf 909808493555564564) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90117) (lf 3440913) (lf 91269397528596) (lf 90117)) (node (lf 122608365592719) (lf 6862891440528599253016) (lf 9224254840246463135794) (lf 122608365592719)) (node (lf 117111747322053) (lf 7896161336625625464904) (lf 117111747322053) (lf 117111747322053)) (node (lf 1126021967399051466) (lf 1062964971585765458) (lf 1126021967399051466) (lf 1126021967399051466))) (node (node (lf 86321394720907) (lf 3473719) (lf 82470351618070) (lf 86321394720907)) (node (lf 12819226791) (lf 8043492070646436053020) (lf 12819226791) (lf 12819226791)) (node (lf 44535388872717) (lf 141296371826696) (lf 44535388872717) (lf 44535388872717)) (node (lf 9445732885817342951584) (lf 1062924286098096136) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 12013723795) (lf 3482023) (lf 11945787418) (lf 12013723795)) (node (lf 65424633159703) (lf 8043555122140730982430) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027432081) (lf 945844442366623764) (lf 14027432081) (lf 14027432081)) (node (lf 16443662515) (lf 1107962482066145292) (lf 16443662515) (lf 16443662515))) (node (node (lf 84628054252200188107210772) (lf 918841538447507508) (lf 8707773021182350671910) (lf 84628054252200188107210772)) (node (lf 8389107741) (lf 819754096684089396) (lf 8389107741) (lf 8389107741)) (node (lf 65426780905495) (lf 13556596769) (lf 65426780905495) (lf 65426780905495)) (node (lf 138004481663163) (lf 6567788565847425204238) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 1543626759) (lf 3408153) (lf 9932963860) (lf 1543626759)) (node (lf 12081004712) (lf 9150296712871999160344) (lf 9224281871739832057924) (lf 12081004712)) (node (lf 117661167575234) (lf 9298140910026889052236) (lf 117661167575234) (lf 117661167575234)) (node (lf 16980353243) (lf 5239505895649074839560) (lf 16980353243) (lf 16980353243))) (node (node (lf 17043571204107) (lf 3211591) (lf 97866601611286) (lf 17043571204107)) (node (lf 11879702697) (lf 8043564128240474112028) (lf 11879702697) (lf 11879702697)) (node (lf 114912724033677) (lf 10805673996) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642281) (lf 135249057988616) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10182981059645553156100) (lf 3244411) (lf 909834881834975258) (lf 10182981059645553156100)) (node (lf 135802505322647) (lf 8855274911780210950174) (lf 135802505322647) (lf 135802505322647)) (node (lf 133605361344659) (lf 891801246972297238) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905641320661) (lf 135249326424076) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 50029725442059) (lf 954875284275494988) (lf 9224480013630762303526) (lf 50029725442059)) (node (lf 4228309023) (lf 954862085505450036) (lf 4228309023) (lf 4228309023)) (node (lf 9076798002144061571270) (lf 17248993398) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067245805) (lf 135249460641806) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 79791760533807327459983364) (lf 3522845) (lf 7748515297854340235284) (lf 79791760533807327459983364)) (node (lf 10920724719606218145800) (lf 7822320290746845429784) (lf 9076743951245441122378) (lf 10920724719606218145800)) (node (lf 110514274869385) (lf 9298239996915272777818) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523603999) (lf 7748272096877392019464) (lf 8523603999) (lf 8523603999))) (node (node (lf 113811198697611) (lf 3457357) (lf 9076599807470062682134) (lf 113811198697611)) (node (lf 133602945179827) (lf 7822257242551085383708) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912858300615) (lf 9529729038) (lf 114912858300615) (lf 114912858300615)) (node (lf 1639378441399271468) (lf 8707809033486695284744) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 1237015) (lf 3539327) (lf 135247849914394) (lf 1237015)) (node (lf 12416639157) (lf 981871588641816606) (lf 12416639157) (lf 12416639157)) (node (lf 102762089264516544363790356) (lf 141300800765978) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528440148023) (lf 945832894541742092) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 33537051025421) (lf 138551552360572) (lf 137452107808836) (lf 33537051025421)) (node (lf 499761) (lf 954863185017077814) (lf 499761) (lf 499761)) (node (lf 8120901657) (lf 945863682545041476) (lf 8120901657) (lf 8120901657)) (node (lf 1056895) (lf 9076689875064563744782) (lf 1056895) (lf 1056895)))) (node (node (node (lf 5033287691) (lf 3457327) (lf 9224317874148572020756) (lf 5033287691)) (node (lf 11068532865974057410572) (lf 9150548914451132366872) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 120410416455883) (lf 725156514947497992) (lf 120410416455883) (lf 120410416455883)) (node (lf 663585) (lf 6567716504954852261896) (lf 663585) (lf 663585))) (node (node (lf 82209907356971112272592904) (lf 3424599) (lf 9076743922658138800150) (lf 82209907356971112272592904)) (node (lf 134702859460787) (lf 8043708243428550230044) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436465229) (lf 88520618360852) (lf 5436465229) (lf 5436465229)) (node (lf 15772278959) (lf 9076437672385918910476) (lf 15772278959) (lf 15772278959))) (node (node (lf 100615985504407) (lf 918841536836894748) (lf 7748434242956652068902) (lf 100615985504407)) (node (lf 138001394393267) (lf 8043618180232095678508) (lf 138001394393267) (lf 138001394393267)) (node (lf 134705007206549) (lf 909818394999078950) (lf 134705007206549) (lf 134705007206549)) (node (lf 113643749955257345633878072) (lf 7305586271203111387150) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1302559) (lf 7822131135164449013776) (lf 134154512400466) (lf 1302559)) (node (lf 2105529) (lf 9298113878533520130106) (lf 2105529) (lf 2105529)) (node (lf 67626341195803) (lf 141300532576326) (lf 67626341195803) (lf 67626341195803)) (node (lf 3449251) (lf 7305586274501646270484) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597587) (lf 3178773) (lf 7453232284685629177876) (lf 1597587)) (node (lf 999903581619609742) (lf 7822122132363240767512) (lf 9076707909254282559538) (lf 999903581619609742)) (node (lf 116561924366530) (lf 9298140907827865796680) (lf 116561924366530) (lf 116561924366530)) (node (lf 6241869909) (lf 1108000967859552338) (lf 6241869909) (lf 6241869909))) (node (node (lf 112710479093899) (lf 3375425) (lf 1125982378402201622) (lf 112710479093899)) (node (lf 3288719405) (lf 711654511487467548) (lf 3288719405) (lf 3288719405)) (node (lf 100344237589254090412032012) (lf 1107974028146950152) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16242262210) (lf 7231871349203642138632) (lf 16242262210) (lf 16242262210))) (node (node (lf 1220629) (lf 3309941) (lf 14093533210) (lf 1220629)) (node (lf 101717107957927) (lf 7822230222052832739358) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728595) (lf 1157554856539291668) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 7748380185467472363532) (lf 16846315731) (lf 16846315731))) (node (node (lf 119307280507029) (lf 918841538581725238) (lf 945847188192903206) (lf 119307280507029)) (node (lf 16980091067) (lf 7822320306140008218676) (lf 16980091067) (lf 16980091067)) (node (lf 135804250415315) (lf 14094180434) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135045110511911098) (lf 8707610878401625505806) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 4764917767) (lf 3522841) (lf 137448886583316) (lf 4764917767)) (node (lf 1474732) (lf 7527082313574408159256) (lf 9076897070334237114436) (lf 1474732)) (node (lf 57729259987013) (lf 1135019264740130892) (lf 57729259987013) (lf 57729259987013)) (node (lf 14832803997) (lf 6124949611188743929864) (lf 14832803997) (lf 14832803997))) (node (node (lf 43432789811215) (lf 3424585) (lf 115458787917846) (lf 43432789811215)) (node (lf 11879686289) (lf 7527082315773431414812) (lf 11879686289) (lf 11879686289)) (node (lf 130305886822541) (lf 88520082128908) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846266603) (lf 9076599799773481287688) (lf 16846266603) (lf 16846266603))) (node (node (lf 99516339626131) (lf 3391869) (lf 1107993268392067098) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 7896107270340352737310) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8929206032956583854226) (lf 1107974029086474262) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641074869) (lf 8707664920497642422284) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50031738740763) (lf 112163273293900) (lf 115460666966066) (lf 50031738740763)) (node (lf 8523341855) (lf 9150566944242804670516) (lf 8523341855) (lf 8523341855)) (node (lf 9076798002144061472918) (lf 1157533967831318578) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664527037) (lf 7453286324582622838798) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 110511187435657) (lf 3490079) (lf 7453376399873705295892) (lf 110511187435657)) (node (lf 12416524455) (lf 900803496814116888) (lf 9003074068540780544074) (lf 12416524455)) (node (lf 972891882211819716) (lf 1135026961321525338) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 14967038159) (lf 666607513386516488) (lf 14967038159) (lf 14967038159))) (node (node (lf 927837190414786698) (lf 3440975) (lf 8707745990788493377558) (lf 927837190414786698)) (node (lf 1089971177462849682) (lf 9297996768450533867548) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 114912858267791) (lf 882794047180668942) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127639725) (lf 9003074032256896827400) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 30238650327047) (lf 918841536031588368) (lf 1126034055449444378) (lf 30238650327047)) (node (lf 12416622761) (lf 8043618178033072422952) (lf 12416622761) (lf 12416622761)) (node (lf 134704738771155) (lf 17247830042) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775308983) (lf 666610811921399822) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 85837127663781805736280084) (lf 7895891089861657165840) (lf 129755660517446) (lf 85837127663781805736280084)) (node (lf 96718788214909369626001440) (lf 1116992771602710582) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14564384921) (lf 1157554859760517188) (lf 14564384921) (lf 14564384921)) (node (lf 2105597) (lf 9076707889463073259534) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13624270987) (lf 3162419) (lf 1125981278891212820) (lf 13624270987)) (node (lf 12684992653) (lf 9298140881439586730008) (lf 12684992653) (lf 12684992653)) (node (lf 129206375243915) (lf 1157506477221642248) (lf 129206375243915) (lf 129206375243915)) (node (lf 1827025) (lf 7748308125674411048968) (lf 1827025) (lf 1827025))) (node (node (lf 79724190736521) (lf 3375457) (lf 9076861016248450646038) (lf 79724190736521)) (node (lf 12416622741) (lf 954848891365916700) (lf 12416622741) (lf 12416622741)) (node (lf 5436448841) (lf 10805739540) (lf 5436448841) (lf 5436448841)) (node (lf 16107815086) (lf 7231790286609372577804) (lf 16107815086) (lf 16107815086))) (node (node (lf 118208171532435) (lf 107212853723164) (lf 7453367402570055188518) (lf 118208171532435)) (node (lf 1126004373065261234) (lf 981879285223211052) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9003002018649834406036) (lf 1157559255793827878) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153058410315284664) (lf 9076473702282449567758) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 34636696870927) (lf 774698309201002512) (lf 16375513192) (lf 34636696870927)) (node (lf 9445588753034933305504) (lf 963872583295090746) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 67626072629275) (lf 1107994370789785670) (lf 67626072629275) (lf 67626072629275)) (node (lf 3383707) (lf 9002686729286012026900) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 4630585349) (lf 3326229) (lf 9002758786880050085908) (lf 4630585349)) (node (lf 270365) (lf 9297861658262689251352) (lf 1062947375842918450) (lf 270365)) (node (lf 4899528711) (lf 8043735291414593568844) (lf 4899528711) (lf 4899528711)) (node (lf 6241820749) (lf 141303619682408) (lf 6241820749) (lf 6241820749))) (node (node (lf 112711552868493) (lf 3506497) (lf 7305658333195195957270) (lf 112711552868493)) (node (lf 3288703017) (lf 6862963500321660567580) (lf 3288703017) (lf 3288703017)) (node (lf 130306155323595) (lf 1157503178955145228) (lf 130306155323595) (lf 130306155323595)) (node (lf 974919) (lf 97865662087176) (lf 974919) (lf 974919))) (node (node (lf 46732801155093) (lf 3408249) (lf 16509747226) (lf 46732801155093)) (node (lf 135802102669463) (lf 8043600158137004769310) (lf 135802102669463) (lf 135802102669463)) (node (lf 185823505580115) (lf 1157560354097512468) (lf 185823505580115) (lf 185823505580115)) (node (lf 2007157) (lf 97865930522636) (lf 2007157) (lf 2007157))) (node (node (lf 7969714099905612644488) (lf 918841538850160698) (lf 9224317884044176670758) (lf 7969714099905612644488)) (node (lf 12684992669) (lf 900818889976905780) (lf 12684992669) (lf 12684992669)) (node (lf 135804653068499) (lf 2105448) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727732084845) (lf 97866064740366) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 40133852209159) (lf 3277083) (lf 7748434233061047418900) (lf 40133852209159)) (node (lf 10846928735012546469894) (lf 9297969744653746339864) (lf 945864780378947654) (lf 10846928735012546469894)) (node (lf 57729259986953) (lf 963886876946251860) (lf 57729259986953) (lf 57729259986953)) (node (lf 1826911) (lf 9076428662987640897544) (lf 1826911) (lf 1826911))) (node (node (lf 81605370723245044522893318) (lf 3162443) (lf 135249997512726) (lf 81605370723245044522893318)) (node (lf 16174686353) (lf 9297969746852769595420) (lf 16174686353) (lf 16174686353)) (node (lf 8707854109071898132620) (lf 1157559254048997388) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846250187) (lf 882780300735184904) (lf 16846250187) (lf 16846250187))) (node (node (lf 117108525703317) (lf 3506557) (lf 1126008766681628698) (lf 117108525703317)) (node (lf 3825655861) (lf 918821193858514974) (lf 3825655861) (lf 3825655861)) (node (lf 64327135158341) (lf 270362) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040563618382004) (lf 7305793435686459179020) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10404369013426501156891) (lf 1135023667417153620) (lf 135251876560946) (lf 10404369013426501156891)) (node (lf 12819292335) (lf 1135006070600597556) (lf 12819292335) (lf 12819292335)) (node (lf 5973401673) (lf 141299190399026) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513900345000124) (lf 7305793436785970806798) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 109961364504713) (lf 3424553) (lf 9076689878363098628116) (lf 109961364504713)) (node (lf 12416524425) (lf 9298077831044803428376) (lf 1062964968028962898) (lf 12416524425)) (node (lf 972891882211819656) (lf 1135043453995942008) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 778329) (lf 7748299118475156291592) (lf 778329) (lf 778329))) (node (node (lf 9346855575561) (lf 3227987) (lf 891795196571336726) (lf 9346855575561)) (node (lf 31339638579221) (lf 8043681221830785957916) (lf 31339638579221) (lf 31339638579221)) (node (lf 14966972619) (lf 88520216346638) (lf 14966972619) (lf 14966972619)) (node (lf 132507057627309) (lf 6124958620587021942796) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10256632915856673923078) (lf 878287699444989976) (lf 111061815083046) (lf 10256632915856673923078)) (node (lf 16711622825) (lf 918826691416653864) (lf 16711622825) (lf 16711622825)) (node (lf 134704470319301) (lf 141303753916442) (lf 134704470319301) (lf 134704470319301)) (node (lf 1117028513516011702) (lf 7305577264003856629774) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 121506572181645) (lf 5829873768000938803216) (lf 115462277578826) (lf 121506572181645)) (node (lf 1564833) (lf 9298059835337991585850) (lf 1564833) (lf 1564833)) (node (lf 16711885001) (lf 1107993271278157892) (lf 16711885001) (lf 16711885001)) (node (lf 3195139) (lf 1062927584633618446) (lf 3195139) (lf 3195139)))) (node (node (node (lf 24740957921293) (lf 3309875) (lf 9224470996535902896148) (lf 24740957921293)) (node (lf 1062952877965025420) (lf 1134990677437808664) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8634004080183119200394) (lf 17248092168) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1810641) (lf 9224047651573859532808) (lf 1810641) (lf 1810641))) (node (node (lf 6493974569610265067656) (lf 3490145) (lf 882796790993436698) (lf 6493974569610265067656)) (node (lf 16443154581) (lf 9150566931048665137180) (lf 16443154581) (lf 16443154581)) (node (lf 5436416017) (lf 882794047583322132) (lf 5436416017) (lf 5436416017)) (node (lf 13577380161131920359472) (lf 82472767504396) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 963857191877664914) (lf 954870333990141982) (lf 9076680881059448520742) (lf 963857191877664914)) (node (lf 4094124085) (lf 7822257252446690033710) (lf 4094124085) (lf 4094124085)) (node (lf 1761367) (lf 11945787425) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 891790796242763790) (lf 2056315) (lf 2056315))) (node (node (lf 52228882882575) (lf 900799098767605776) (lf 135255768875116) (lf 52228882882575)) (node (lf 1728707) (lf 981886981804605498) (lf 1728707) (lf 1728707)) (node (lf 138003542139083) (lf 141300801011786) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326217) (lf 801722100888059924) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1006706695) (lf 3277079) (lf 107762072190996) (lf 1006706695)) (node (lf 1319069) (lf 7379409281792660979736) (lf 9002902928456405270596) (lf 1319069)) (node (lf 12027664488512367419398) (lf 954875279644983372) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 6241755165) (lf 1157559260491448428) (lf 6241755165) (lf 6241755165))) (node (node (lf 918828891648401546) (lf 3227973) (lf 8707610882799672016918) (lf 918828891648401546)) (node (lf 7583703081) (lf 9297933718055750565916) (lf 7583703081) (lf 7583703081)) (node (lf 112713566560397) (lf 88520081489932) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584161865) (lf 115457848393736) (lf 7584161865) (lf 7584161865))) (node (node (lf 10182836931263069331460) (lf 3506553) (lf 97863514603546) (lf 10182836931263069331460)) (node (lf 135801968418983) (lf 7600896314765679738910) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211795902611) (lf 747686058896179222) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727329169461) (lf 115458116829196) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 17044376608779) (lf 954873085252239432) (lf 1125991174495862822) (lf 17044376608779)) (node (lf 4228341815) (lf 9298077846437966217268) (lf 4228341815) (lf 4228341815)) (node (lf 135804116164759) (lf 16375881844) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792889672658419772) (lf 115458251046926) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 40133852274697) (lf 3391773) (lf 9076599806370551054356) (lf 40133852274697)) (node (lf 12215189671) (lf 7527109335172172431384) (lf 1126008766681907270) (lf 12215189671)) (node (lf 99135754527527676485877768) (lf 9298140915524447191126) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8523604055) (lf 6567680476157833232392) (lf 8523604055) (lf 8523604055))) (node (node (lf 113810124972175) (lf 3293515) (lf 7748434234160559046678) (lf 113810124972175)) (node (lf 168229171789875) (lf 8043600157037493141532) (lf 168229171789875) (lf 168229171789875)) (node (lf 52232104534087) (lf 88520215707662) (lf 52232104534087) (lf 52232104534087)) (node (lf 62129722466349) (lf 909801898499457032) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 954848893111279762) (lf 3408255) (lf 115455700910106) (lf 954848893111279762)) (node (lf 8120639541) (lf 8043744273325080887326) (lf 8120639541) (lf 8120639541)) (node (lf 64327672045637) (lf 141299189956634) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023543) (lf 9076680866765797359628) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 117660831432790) (lf 13154189380) (lf 1286173)) (node (lf 516157) (lf 9298077847537477845046) (lf 516157) (lf 516157)) (node (lf 8120901717) (lf 891820489163980868) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711704186634616894) (lf 9224254820455253835790) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1006739467) (lf 3457325) (lf 9076707892761608142868) (lf 1006739467)) (node (lf 1351112876781576204) (lf 9150539907251877609496) (lf 1108019656671527016) (lf 1351112876781576204)) (node (lf 1486237360290627659) (lf 17247830049) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 761937) (lf 9076464691784659927048) (lf 761937) (lf 761937))) (node (node (lf 44531361898505) (lf 3391829) (lf 8707773012386257649686) (lf 44531361898505)) (node (lf 11363716799950966136882) (lf 7896125283639350624284) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 122609439662223) (lf 1157559254183215118) (lf 122609439662223) (lf 122609439662223)) (node (lf 1080994218401956012) (lf 7305550241306580729868) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10256777044239291965446) (lf 878288799225069596) (lf 134151559610406) (lf 10256777044239291965446)) (node (lf 67624059232283) (lf 1080956278002286632) (lf 67624059232283) (lf 67624059232283)) (node (lf 119311307415701) (lf 11141390374) (lf 119311307415701) (lf 119311307415701)) (node (lf 113643749955258445950943320) (lf 6124994650483552600078) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 990879889489035404) (lf 8043483056850111528976) (lf 135253487173706) (lf 990879889489035404)) (node (lf 1548449) (lf 8043708259921224646714) (lf 1548449) (lf 1548449)) (node (lf 51133398278219) (lf 909835987185123398) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293443) (lf 675621309711040532) (lf 3293443) (lf 3293443)))) (node (node (node (lf 80999653353768227677749252) (lf 3424565) (lf 801723200399687702) (lf 80999653353768227677749252)) (node (lf 1360121175480778766) (lf 7379409283991684235292) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 51132458688581) (lf 891801246032773128) (lf 51132458688581) (lf 51132458688581)) (node (lf 2105561) (lf 891787497707880456) (lf 2105561) (lf 2105561))) (node (node (lf 7674638256168252833928) (lf 3285391) (lf 1062940778772611098) (lf 7674638256168252833928)) (node (lf 34638307680279) (lf 1116978477951549468) (lf 34638307680279) (lf 34638307680279)) (node (lf 16174948559) (lf 1157533965818052628) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011597390000) (lf 8707538819708075819020) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1253401) (lf 954870334661230632) (lf 9076689888258703278118) (lf 1253401)) (node (lf 4094074909) (lf 1080959576537169966) (lf 4094074909) (lf 4094074909)) (node (lf 65426781003847) (lf 13154656324) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243499579) (lf 1098956382188814350) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 86441664234464075638292494) (lf 1116971880881782800) (lf 137455463252086) (lf 86441664234464075638292494)) (node (lf 11953868503918762827780) (lf 1116994970625966138) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 138003407855819) (lf 1157559258209747018) (lf 138003407855819) (lf 138003407855819)) (node (lf 3211535) (lf 81370839990292) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 141837671120900) (lf 3457297) (lf 6567788569145960087572) (lf 141837671120900)) (node (lf 855771900802154638) (lf 7379400274593406222360) (lf 7748524321546269409330) (lf 855771900802154638)) (node (lf 954875284611965122) (lf 9298113886230101524552) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1126020867820241098) (lf 1157554860700041298) (lf 1126020867820241098) (lf 1126020867820241098))) (node (node (lf 95117487743115) (lf 3506487) (lf 1062931982679490582) (lf 95117487743115)) (node (lf 11745419407) (lf 8855148809891132719132) (lf 11745419407) (lf 11745419407)) (node (lf 51132458639373) (lf 1157554855733985288) (lf 51132458639373) (lf 51132458639373)) (node (lf 1990891) (lf 1098953083653931016) (lf 1990891) (lf 1990891))) (node (node (lf 14161207443) (lf 3506545) (lf 13153894426) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 774706005782396958) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16174948553) (lf 1157540562887917588) (lf 16174948553) (lf 16174948553)) (node (lf 16846348531) (lf 91268860657676) (lf 16846348531) (lf 16846348531))) (node (node (lf 84628054252200188107210760) (lf 981891933230809140) (lf 9002920926362240368678) (lf 84628054252200188107210760)) (node (lf 12685107381) (lf 7822257255745224917044) (lf 12685107381) (lf 12685107381)) (node (lf 103367511432038939215151126) (lf 13557309514) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135045111048913114) (lf 7231871352502177021966) (lf 1135045111048913114) (lf 1135045111048913114)))) (node (node (node (lf 2617368583) (lf 3424537) (lf 129752305074196) (lf 2617368583)) (node (lf 12081004712) (lf 9297870665461944008728) (lf 9076743947946906239044) (lf 12081004712)) (node (lf 117661570228418) (lf 9150666036628746534988) (lf 117661570228418) (lf 117661570228418)) (node (lf 14832853149) (lf 5460866824533992112136) (lf 14832853149) (lf 14832853149))) (node (node (lf 43431850270731) (lf 3342663) (lf 107762206408726) (lf 43431850270731)) (node (lf 11879702673) (lf 783712105525526556) (lf 11879702673) (lf 11879702673)) (node (lf 130306155323533) (lf 17248124940) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129453998121) (lf 137448081276936) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 86321931657363) (lf 3277179) (lf 945863679390810138) (lf 86321931657363)) (node (lf 135801968320663) (lf 9150422816960100646942) (lf 135801968320663) (lf 135801968320663)) (node (lf 8929206034056162730178) (lf 141297311350806) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 134706483601589) (lf 137448349712396) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 50031738724379) (lf 963882483530252364) (lf 107764085456946) (lf 50031738724379)) (node (lf 8523341879) (lf 8043744285419708792884) (lf 8523341879) (lf 8523341879)) (node (lf 8191327264458147414166) (lf 16778215457) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067245789) (lf 137448483930126) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 79791760605864921497911300) (lf 3359007) (lf 882786897804951572) (lf 79791760605864921497911300)) (node (lf 10920940896786378440712) (lf 7896107267041817853976) (lf 1062960569982451786) (lf 10920940896786378440712)) (node (lf 114912455614601) (lf 1080983765792981082) (lf 114912455614601) (lf 114912455614601)) (node (lf 14967070935) (lf 639585920856735752) (lf 14967070935) (lf 14967070935))) (node (node (lf 113811198828687) (lf 3490125) (lf 7305793441184017317910) (lf 113811198828687)) (node (lf 102816619585683) (lf 8043618171436002656284) (lf 102816619585683) (lf 102816619585683)) (node (lf 14027448523) (lf 10805690382) (lf 14027448523) (lf 14027448523)) (node (lf 139104396091627) (lf 1098953083654569992) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 30238650343447) (lf 878285499884830736) (lf 137447141605402) (lf 30238650343447)) (node (lf 12416639145) (lf 1080950780444147742) (lf 12416639145) (lf 12416639145)) (node (lf 102762974726248130400632852) (lf 115459526115354) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800631) (lf 1107962482066784268) (lf 8523800631) (lf 8523800631))) (node (node (lf 51129237069837) (lf 5756068777307456864272) (lf 111063962566726) (lf 51129237069837)) (node (lf 466993) (lf 963870384271835190) (lf 466993) (lf 466993)) (node (lf 14564384981) (lf 1157540566109143108) (lf 14564384981) (lf 14564384981)) (node (lf 1056893) (lf 9224263827654508593166) (lf 1056893) (lf 1056893)))) (node (node (node (lf 5033385995) (lf 3522863) (lf 1062930883168501780) (lf 5033385995)) (node (lf 11879686285) (lf 9298122867041077215256) (lf 11879686285) (lf 11879686285)) (node (lf 113813212455051) (lf 1157502079175065608) (lf 113813212455051) (lf 113813212455051)) (node (lf 106390194915959185433296928) (lf 7231799291609604079624) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 82209907429036952849072140) (lf 3490135) (lf 1062931982680129558) (lf 82209907429036952849072140)) (node (lf 12148170901) (lf 7896161312436369653788) (lf 12148170901) (lf 12148170901)) (node (lf 5436465225) (lf 141297176494100) (lf 5436465225) (lf 5436465225)) (node (lf 16108044494) (lf 5534689831825006821388) (lf 16108044494) (lf 16108044494))) (node (node (lf 118208171548823) (lf 963877533110681628) (lf 801732000116785190) (lf 118208171548823)) (node (lf 138001528610995) (lf 837764097147093036) (lf 138001528610995) (lf 138001528610995)) (node (lf 134704470204565) (lf 945847192018108454) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775554777) (lf 7453160223793056235534) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 17044242358287) (lf 7895918111459421437968) (lf 135254024044626) (lf 17044242358287)) (node (lf 1450145) (lf 954865384040333370) (lf 1450145) (lf 1450145)) (node (lf 67626072694859) (lf 1157554859894734918) (lf 67626072694859) (lf 67626072694859)) (node (lf 3482023) (lf 7453160227091591118868) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 13020315786) (lf 3227925) (lf 7748380189865518874644) (lf 13020315786)) (node (lf 8191210140627843072142) (lf 7895909108658213191704) (lf 9224281861844227407922) (lf 8191210140627843072142)) (node (lf 1630279) (lf 981894678385999944) (lf 1630279) (lf 1630279)) (node (lf 6241869901) (lf 1157560358258262098) (lf 6241869901) (lf 6241869901))) (node (node (lf 112711552835723) (lf 3408193) (lf 91269531746326) (lf 112711552835723)) (node (lf 3288719401) (lf 6862945485923151052828) (lf 3288719401) (lf 3288719401)) (node (lf 100344827939109294114947084) (lf 1157560353292206088) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 974953) (lf 747672311913824264) (lf 974953) (lf 974953))) (node (node (lf 29139004497941) (lf 3342709) (lf 851994) (lf 29139004497941)) (node (lf 101717107957911) (lf 7896017198347805163550) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033618231379) (lf 1098959680723755028) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 747674510937079820) (lf 16846315699) (lf 16846315699))) (node (node (lf 119307280507017) (lf 954870335600754742) (lf 8707809049979369701414) (lf 119307280507017)) (node (lf 12685058221) (lf 7896107282434980642868) (lf 12685058221) (lf 12685058221)) (node (lf 135804250415303) (lf 17248698450) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298289549712696230074) (lf 9002758783581515202574) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4765048839) (lf 3162395) (lf 7231925398996240449556) (lf 4765048839)) (node (lf 1368103) (lf 7822230218754297856024) (lf 9224480030123436720196) (lf 1368103)) (node (lf 40136939708425) (lf 1080977168723214414) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980353229) (lf 76974940848136) (lf 16980353229) (lf 16980353229))) (node (node (lf 43432789794827) (lf 3457353) (lf 10067181590) (lf 43432789794827)) (node (lf 16174686381) (lf 7822230220953321111580) (lf 16174686381) (lf 16174686381)) (node (lf 130306960629901) (lf 141296640262156) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726091) (lf 9224173752363426136072) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108525670547) (lf 3416479) (lf 1126007667169984538) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 8043681222930297585694) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8929206034056095482002) (lf 1157560354231730198) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664330421) (lf 9002812825677532119052) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 50031738707979) (lf 981897981551394894) (lf 11946229810) (lf 50031738707979)) (node (lf 12819325111) (lf 9298140896832749518900) (lf 12819325111) (lf 12819325111)) (node (lf 9076798001593970114710) (lf 1157536166854606898) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664395965) (lf 801718805977251854) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 110512261177481) (lf 3522847) (lf 7748524305053594992660) (lf 110512261177481)) (node (lf 11342766217) (lf 7822338305145354944536) (lf 9076861044835752968266) (lf 11342766217)) (node (lf 7969930299079227113608) (lf 9298276037806919712880) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 14967038111) (lf 6124985639985762959368) (lf 14967038111) (lf 14967038111))) (node (node (lf 927837191354318991) (lf 3539279) (lf 9002893895968383074326) (lf 927837191354318991)) (node (lf 1089973376486105234) (lf 837755301054070812) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 122609439695047) (lf 1157532865903755278) (lf 122609439695047) (lf 122609439695047)) (node (lf 130307900154029) (lf 9224434961141814099976) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47830836371463) (lf 963877532305375248) (lf 97867675353126) (lf 47830836371463)) (node (lf 12416622745) (lf 9297996775047603634216) (lf 12416622745) (lf 12416622745)) (node (lf 119311307530389) (lf 141303082745882) (lf 119311307530389) (lf 119311307530389)) (node (lf 135805995245751) (lf 6124985643284297842702) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 85837127663781805736280076) (lf 8043465042451602014224) (lf 134153707094086) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 1135007170112225334) (lf 1564861) (lf 1564861)) (node (lf 14564368585) (lf 1098986069003108385) (lf 14564368585) (lf 14564368585)) (node (lf 2105593) (lf 9224281842053018107918) (lf 2105593) (lf 2105593)))) (node (node (node (lf 111060205011083) (lf 3195187) (lf 9003074038853966594068) (lf 111060205011083)) (node (lf 15906349229) (lf 981868290106933272) (lf 15906349229) (lf 15906349229)) (node (lf 129207314800843) (lf 88519813054472) (lf 129207314800843) (lf 129207314800843)) (node (lf 2105567) (lf 675614717875765256) (lf 2105567) (lf 2105567))) (node (node (lf 97316511015049) (lf 3408225) (lf 9224434968838395494422) (lf 97316511015049)) (node (lf 16443187381) (lf 8043744272225569259548) (lf 16443187381) (lf 16443187381)) (node (lf 7583965261) (lf 17248190484) (lf 7583965261) (lf 7583965261)) (node (lf 15705161902) (lf 7748299120674179547148) (lf 15705161902) (lf 15705161902))) (node (node (lf 118209782145171) (lf 878304192522305566) (lf 7748515307749944885286) (lf 118209782145171)) (node (lf 137451705696443) (lf 1080958477025542188) (lf 137451705696443) (lf 137451705696443)) (node (lf 9002984002601856041108) (lf 1107976778603741222) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445854497302812229816) (lf 747675606019424270) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 52228882915343) (lf 819734305474789392) (lf 16509747304) (lf 52228882915343)) (node (lf 1614019) (lf 8855419042361449857082) (lf 1614019) (lf 1614019)) (node (lf 104576584825608357357895706) (lf 1157560357452955718) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178761) (lf 9076473705580984451092) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1409392645) (lf 3162391) (lf 9076545763175022510100) (lf 1409392645)) (node (lf 270361) (lf 702645113209454616) (lf 1125997771565629490) (lf 270361)) (node (lf 5839118407) (lf 8855392030659290234956) (lf 5839118407) (lf 5839118407)) (node (lf 8389369941) (lf 135250735710312) (lf 8389369941) (lf 8389369941))) (node (node (lf 112711552966797) (lf 3522881) (lf 7453232285785140805654) (lf 112711552966797)) (node (lf 3288702993) (lf 7527046286976412385308) (lf 3288702993) (lf 3288702993)) (node (lf 114912724082829) (lf 725160913262510092) (lf 114912724082829) (lf 114912724082829)) (node (lf 974887) (lf 107761266884616) (lf 974887) (lf 974887))) (node (node (lf 29139004465157) (lf 3424633) (lf 16778215450) (lf 29139004465157)) (node (lf 105015642841255) (lf 819742002056183838) (lf 105015642841255) (lf 105015642841255)) (node (lf 185823505596499) (lf 1125988427461771284) (lf 185823505596499) (lf 185823505596499)) (node (lf 68727597867093) (lf 107761535320076) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7969822190145161576596) (lf 981891933633462330) (lf 1062940778773151782) (lf 7969822190145161576596)) (node (lf 16980091053) (lf 7822338320538517733428) (lf 16980091053) (lf 16980091053)) (node (lf 122609976631447) (lf 15839010924) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727732084829) (lf 107761669537806) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 13745036271621) (lf 3293467) (lf 801722104512135188) (lf 13745036271621)) (node (lf 100617059377319) (lf 810731504266543128) (lf 9002956972751445442630) (lf 100617059377319)) (node (lf 57729259970569) (lf 1080980467258097748) (lf 57729259970569) (lf 57729259970569)) (node (lf 6376087639) (lf 5534662808028219293704) (lf 6376087639) (lf 6376087639))) (node (node (lf 87420906365067) (lf 3195211) (lf 137449020801046) (lf 87420906365067)) (node (lf 1466419) (lf 810733703289798684) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 725160913396727822) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 9076680864566774104072) (lf 1941613) (lf 1941613))) (node (node (lf 117110136316053) (lf 3539325) (lf 111057654333466) (lf 117110136316053)) (node (lf 3825655833) (lf 7896161313535881281566) (lf 3825655833) (lf 3825655833)) (node (lf 46734814781461) (lf 1318938) (lf 46734814781461) (lf 46734814781461)) (node (lf 1117027414004367540) (lf 7453367388276404027404) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 85232590957989897477251082) (lf 116561319805012) (lf 108864805060676) (lf 85232590957989897477251082)) (node (lf 12819292319) (lf 7822257256844736544822) (lf 12819292319) (lf 12819292319)) (node (lf 8120901719) (lf 1157554858552557618) (lf 8120901719) (lf 8120901719)) (node (lf 9445872513899808129212) (lf 7453367389375915655182) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 109962438246537) (lf 3457321) (lf 909808495569223700) (lf 109962438246537)) (node (lf 828759099802173576) (lf 918817895323631640) (lf 1108000964973756498) (lf 828759099802173576)) (node (lf 972891882211803272) (lf 88520082333708) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 778321) (lf 666607518621007880) (lf 778321) (lf 778321))) (node (node (lf 26939175854093) (lf 3277139) (lf 8707754997987748134934) (lf 26939175854093)) (node (lf 64325255864371) (lf 9298059818845317169180) (lf 64325255864371) (lf 64325255864371)) (node (lf 122609439694991) (lf 141296774479886) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104127393965) (lf 78074720927756) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10256777031044749778950) (lf 878288798956634136) (lf 115459861659686) (lf 10256777031044749778950)) (node (lf 16711622809) (lf 954855488435683368) (lf 16711622809) (lf 16711622809)) (node (lf 117112149942421) (lf 137449758998554) (lf 117112149942421) (lf 117112149942421)) (node (lf 136356019486902) (lf 666610817155891214) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 121508719730837) (lf 6641530507245635469328) (lf 13556842570) (lf 121508719730837)) (node (lf 2105535) (lf 7822338323837052616762) (lf 2105535) (lf 2105535)) (node (lf 14564270233) (lf 1157560357318737988) (lf 14564270233) (lf 14564270233)) (node (lf 3227907) (lf 1107963581578412046) (lf 3227907) (lf 3227907)))) (node (node (node (lf 42333143965709) (lf 3326259) (lf 9224480003735157653524) (lf 42333143965709)) (node (lf 1433647) (lf 6346391615862070296604) (lf 1433647) (lf 1433647)) (node (lf 8634058123378647646346) (lf 801729253485199368) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2105565) (lf 747672307484540936) (lf 2105565) (lf 2105565))) (node (node (lf 7674566190327676371080) (lf 3514795) (lf 891803990382395418) (lf 7674566190327676371080)) (node (lf 9002857885867424759956) (lf 9298140883638609985564) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7583965201) (lf 882786899482673172) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279994892218925104) (lf 7453160222693544607756) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 963870386017198226) (lf 963877533244899358) (lf 9224254833649393369126) (lf 963870386017198226)) (node (lf 4094124077) (lf 8043618181331607306286) (lf 4094124077) (lf 4094124077)) (node (lf 48934106587159) (lf 11946696754) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827377979483) (lf 909805195020681230) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 52231030431767) (lf 918813497277120528) (lf 137454792163436) (lf 52231030431767)) (node (lf 1613893) (lf 9298239979323086733370) (lf 1613893) (lf 1613893)) (node (lf 122610245066955) (lf 1062960573539254346) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 882786895388688404) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1543577607) (lf 3293463) (lf 108861583835156) (lf 1543577607)) (node (lf 1319065) (lf 7822131139562495524888) (lf 9076689904751377694788) (lf 1319065)) (node (lf 118211393167559) (lf 9298122895628379537484) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389369885) (lf 1108015261510713452) (lf 8389369885) (lf 8389369885))) (node (node (lf 918828892453707914) (lf 3260741) (lf 9002758787979561713686) (lf 918828892453707914)) (node (lf 7583703057) (lf 774704906270769180) (lf 7583703057) (lf 7583703057)) (node (lf 130306960629963) (lf 141296639623180) (lf 130306960629963) (lf 130306960629963)) (node (lf 8121032777) (lf 9127657480) (lf 8121032777) (lf 8121032777))) (node (node (lf 10182981046451145187332) (lf 3539321) (lf 1107983372787269658) (lf 10182981046451145187332)) (node (lf 135801968418967) (lf 7822257243650597011486) (lf 135801968418967) (lf 135801968418967)) (node (lf 120410819158163) (lf 10066599958) (lf 120410819158163) (lf 120410819158163)) (node (lf 1675405039931916340) (lf 9396092940) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 32437673631771) (lf 963880284506996808) (lf 9076861025044543668262) (lf 32437673631771)) (node (lf 4228341791) (lf 918833288486420532) (lf 4228341791) (lf 4228341791)) (node (lf 135804653068487) (lf 17248977012) (lf 135804653068487) (lf 135804653068487)) (node (lf 114852675792889672658288700) (lf 9530310670) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 40134926016521) (lf 3440925) (lf 9224173758960495902740) (lf 40134926016521)) (node (lf 12215238823) (lf 7822257240352062128152) (lf 9076861042636729712710) (lf 12215238823)) (node (lf 99135754527527676485861384) (lf 1080981566769725526) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6376054815) (lf 7231763262812585050120) (lf 6376054815) (lf 6376054815))) (node (node (lf 113811198713999) (lf 3342667) (lf 801723204023762966) (lf 113811198713999)) (node (lf 168229171806259) (lf 819740902544556060) (lf 168229171806259) (lf 168229171806259)) (node (lf 43435743043599) (lf 141296773840910) (lf 43435743043599) (lf 43435743043599)) (node (lf 68726792233005) (lf 8707773004689676255240) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 954862087250813074) (lf 3441023) (lf 1062964968028782618) (lf 954862087250813074)) (node (lf 3825541145) (lf 8855419026968287068190) (lf 3825541145) (lf 3825541145)) (node (lf 51132995510293) (lf 108862456250394) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523817079) (lf 7748524300655548481548) (lf 8523817079) (lf 8523817079))) (node (node (lf 15944730714125) (lf 1135026965952036954) (lf 129755526299716) (lf 15944730714125)) (node (lf 516153) (lf 918834387998048310) (lf 516153) (lf 516153)) (node (lf 5973385241) (lf 1157533969039278148) (lf 5973385241) (lf 5973385241)) (node (lf 14093889002893577273406) (lf 7453376396575170412558) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 1812045835) (lf 3506477) (lf 9224281845351552991252) (lf 1812045835)) (node (lf 1351139265865973805) (lf 9298113859841822457880) (lf 1126035154961088616) (lf 1351139265865973805)) (node (lf 1486230763086635018) (lf 141303082745889) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 729169) (lf 675614712641273864) (lf 729169) (lf 729169))) (node (node (lf 26939175837705) (lf 3424597) (lf 9076707893861119770646) (lf 26939175837705)) (node (lf 93091568025198314593337364) (lf 8043699236229295472668) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 13893165199) (lf 1157560353694859278) (lf 13893165199) (lf 13893165199)) (node (lf 1135037413930401964) (lf 639588119879991308) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 87421443301523) (lf 878300893853155356) (lf 135251071254566) (lf 87421443301523)) (node (lf 34638576115739) (lf 1116985075021316136) (lf 34638576115739) (lf 34638576115739)) (node (lf 134704738771093) (lf 17248337958) (lf 134704738771093) (lf 134704738771093)) (node (lf 113643749955258445950943288) (lf 82472901722126) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 990895282853224596) (lf 8855139796094808195088) (lf 137452510462026) (lf 990895282853224596)) (node (lf 2105533) (lf 927843786276061242) (lf 2105533) (lf 2105533)) (node (lf 67626206978075) (lf 945864784204152902) (lf 67626206978075) (lf 67626206978075)) (node (lf 3318163) (lf 6124994653782087483412) (lf 3318163) (lf 3318163)))) (node (node (node (lf 81000833945388945089052676) (lf 3506485) (lf 882787994900316182) (lf 81000833945388945089052676)) (node (lf 97318524477583) (lf 7526983236581629083676) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551710789) (lf 1157533965012746248) (lf 59928551710789) (lf 59928551710789)) (node (lf 1777825) (lf 909801896485797896) (lf 1777825) (lf 1777825))) (node (node (lf 10134659219) (lf 3408241) (lf 1098969576328445978) (lf 10134659219)) (node (lf 30239992635415) (lf 1134992876461064220) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027448465) (lf 909815645347594260) (lf 14027448465) (lf 14027448465)) (node (lf 16577896691) (lf 747674506507796492) (lf 16577896691) (lf 16577896691))) (node (node (lf 13745439023113) (lf 918841538044854318) (lf 9224263840848648126502) (lf 13745439023113)) (node (lf 8389107765) (lf 1135002772065714222) (lf 8389107765) (lf 8389107765)) (node (lf 47834326425623) (lf 13288128545) (lf 47834326425623) (lf 47834326425623)) (node (lf 1702428837122097210) (lf 1107963581577773070) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 86441664369572614550798358) (lf 1134986279391297552) (lf 7305793456577180106802) (lf 86441664369572614550798358)) (node (lf 1459208065542299652) (lf 1135009369135480890) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 9224371956933029675210) (lf 1157562556744679498) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244303) (lf 1062930883167862804) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 1204363) (lf 3490065) (lf 7231871355800711905300) (lf 1204363)) (node (lf 999887088878010510) (lf 7526974227183351070744) (lf 909824988243640370) (lf 999887088878010510)) (node (lf 112163609419970) (lf 9298122893429356281928) (lf 112163609419970) (lf 112163609419970)) (node (lf 1126021967331868874) (lf 1098993765584617505) (lf 1126021967331868874) (lf 1126021967331868874))) (node (node (lf 112709673787531) (lf 3522871) (lf 1098960780235325462) (lf 112709673787531)) (node (lf 12819226767) (lf 9150296715071022415900) (lf 12819226767) (lf 12819226767)) (node (lf 59928551661581) (lf 1098966828892192776) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925315) (lf 91268592222216) (lf 1925315) (lf 1925315))) (node (node (lf 14161436819) (lf 3539313) (lf 13288128538) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 6862972508620426952734) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027399313) (lf 88520618999828) (lf 14027399313) (lf 14027399313)) (node (lf 16577880275) (lf 6567788564747913576460) (lf 16577880275) (lf 16577880275))) (node (node (lf 84628054252200188107194376) (lf 1135014320561684532) (lf 9076707902657212792870) (lf 84628054252200188107194376)) (node (lf 12685107373) (lf 7896044232040197341236) (lf 12685107373) (lf 12685107373)) (node (lf 103367511432038939215052822) (lf 17248632906) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135045111048913082) (lf 7305658328797149446158) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 4764852231) (lf 3473689) (lf 134150351650836) (lf 4764852231)) (node (lf 1409192) (lf 756688308737998872) (lf 9224317900536851087428) (lf 1409192)) (node (lf 1646665) (lf 1080976069211586636) (lf 1646665) (lf 1646665)) (node (lf 14832804045) (lf 5534653800828964536328) (lf 14832804045) (lf 14832804045))) (node (node (lf 17043571204103) (lf 3375433) (lf 108861718052886) (lf 17043571204103)) (node (lf 16174686383) (lf 6862999529118679597084) (lf 16174686383) (lf 16174686383)) (node (lf 130306960629957) (lf 945844441829752844) (lf 130306960629957) (lf 130306960629957)) (node (lf 66527500509225) (lf 7231925392399170682888) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 99516071190675) (lf 3309947) (lf 107759119400986) (lf 99516071190675)) (node (lf 7010591510958326464662) (lf 9297996769550045495326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8043744303020015894674) (lf 1157554856673509398) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028053) (lf 7231925394598193938444) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 32437673615371) (lf 981896882039767116) (lf 108863597101106) (lf 32437673615371)) (node (lf 4228243487) (lf 9298122882434240004148) (lf 4228243487) (lf 4228243487)) (node (lf 9076798002144061571222) (lf 16778535034) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067180253) (lf 7231925395697705566222) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 79791760605869319544422404) (lf 3408159) (lf 9076680871163843870740) (lf 79791760605869319544422404)) (node (lf 10920940896786848227336) (lf 8043681219631762702360) (lf 1098989367538286666) (lf 10920940896786848227336)) (node (lf 119310502125705) (lf 9298276025712291807322) (lf 119310502125705) (lf 119310502125705)) (node (lf 14967070927) (lf 9076437670186895654920) (lf 14967070927) (lf 14967070927))) (node (node (lf 783713206245908618) (lf 3539277) (lf 7748515298953851863062) (lf 783713206245908618)) (node (lf 837769598330101906) (lf 8855274910680699322396) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 114912858300559) (lf 17248141326) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057873101) (lf 1107960283043528712) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 47830836387863) (lf 878304191582781456) (lf 1108015258624950298) (lf 47830836387863)) (node (lf 12416639129) (lf 1134993975972691998) (lf 12416639129) (lf 12416639129)) (node (lf 102762974726248130400518164) (lf 141301337702426) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69826975031351) (lf 1125976880844701708) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 51131384569877) (lf 5829855753602429288464) (lf 115462009143366) (lf 51131384569877)) (node (lf 1056825) (lf 981884782781349942) (lf 1056825) (lf 1056825)) (node (lf 14564384969) (lf 107762944901188) (lf 14564384969) (lf 14564384969)) (node (lf 1056889) (lf 7748542316153569624078) (lf 1056889) (lf 1056889)))) (node (node (node (lf 9597722763) (lf 3211569) (lf 1098959680724336660) (lf 9597722763)) (node (lf 15906250925) (lf 963853891597418520) (lf 15906250925) (lf 15906250925)) (node (lf 129207314784459) (lf 725157614459142152) (lf 129207314784459) (lf 129207314784459)) (node (lf 1827037) (lf 7305586267904576503816) (lf 1827037) (lf 1827037))) (node (node (lf 82209907429036952849072136) (lf 3359067) (lf 1098960780235964438) (lf 82209907429036952849072136)) (node (lf 16443154611) (lf 8043735265026314502172) (lf 16443154611) (lf 16443154611)) (node (lf 7583965263) (lf 747686058761961492) (lf 7583965263) (lf 7583965263)) (node (lf 16108044462) (lf 6124985642184786214924) (lf 16108044462) (lf 16108044462))) (node (node (lf 118209782161559) (lf 981891931620196380) (lf 9076599816266155704358) (lf 118209782161559)) (node (lf 104466222637234) (lf 918828890439909420) (lf 104466222637234) (lf 104466222637234)) (node (lf 9003002018649834406084) (lf 91270270484518) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775554745) (lf 7748308128972945932302) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 34636696870935) (lf 8043492064049366286352) (lf 137453047332946) (lf 34636696870935)) (node (lf 2105521) (lf 8043744288718243676218) (lf 2105521) (lf 2105521)) (node (lf 50033349713947) (lf 1098987171535028294) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 675621314945531924) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 872488965) (lf 3277077) (lf 747678908983590932) (lf 872488965)) (node (lf 1318945) (lf 8043483061248158040088) (lf 945853785262669874) (lf 1318945)) (node (lf 47834058006599) (lf 1080973870188331080) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389369947) (lf 1157562557281550418) (lf 8389369947) (lf 8389369947))) (node (node (lf 95118293082253) (lf 3440961) (lf 6567788570245471715350) (lf 95118293082253)) (node (lf 3288719377) (lf 8043537106642709839900) (lf 3288719377) (lf 3288719377)) (node (lf 100344827939109294114897932) (lf 725157614727577612) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 860231) (lf 9076545756577952743432) (lf 860231) (lf 860231))) (node (node (lf 46731190542357) (lf 3252619) (lf 15838576666) (lf 46731190542357)) (node (lf 101717107859607) (lf 8043591150937750011934) (lf 101717107859607) (lf 101717107859607)) (node (lf 1522266157846528083) (lf 1157559254585868308) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16309182643) (lf 9002758782482003574796) (lf 16309182643) (lf 16309182643))) (node (node (lf 101715094446217) (lf 1135014320695902262) (lf 9002956955159259398182) (lf 101715094446217)) (node (lf 12685058205) (lf 8043681235024925491252) (lf 12685058205) (lf 12685058205)) (node (lf 119311441649815) (lf 852001) (lf 119311441649815) (lf 119311441649815)) (node (lf 1130536563082215610) (lf 9076545759876487626766) (lf 1130536563082215610) (lf 1130536563082215610)))) (node (node (node (lf 1122313) (lf 3195163) (lf 7305712375291212873748) (lf 1122313)) (node (lf 30239724216359) (lf 7896017195049270280216) (lf 7748542346939895201862) (lf 30239724216359)) (node (lf 44535120453641) (lf 1135020364251758670) (lf 44535120453641) (lf 44535120453641)) (node (lf 14832738461) (lf 7231754255613330292744) (lf 14832738461) (lf 14832738461))) (node (node (lf 81604190059559036492267526) (lf 3490121) (lf 129752439291926) (lf 81604190059559036492267526)) (node (lf 11879653521) (lf 7896017197248293535772) (lf 11879653521) (lf 11879653521)) (node (lf 8707854109071898132676) (lf 1157554856002420748) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056427) (lf 7305793433487435923464) (lf 2056427) (lf 2056427))) (node (node (lf 117110136283283) (lf 3441021) (lf 909835981346619418) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 7896125284738862252062) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1744981) (lf 91270269943834) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863572) (lf 9076599801972504543244) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10404224882845128286218) (lf 963886881576763476) (lf 129754318340146) (lf 10404224882845128286218)) (node (lf 12819325103) (lf 981883683269722164) (lf 12819325103) (lf 12819325103)) (node (lf 1777753) (lf 945853789087875122) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345131228) (lf 9076599803072016171022) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 110512261243017) (lf 3211559) (lf 891794097059708948) (lf 110512261243017)) (node (lf 97318121824393) (lf 7896125281440327368728) (lf 9224434997425697816650) (lf 97318121824393)) (node (lf 936859236700815496) (lf 1117024657439916144) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 14966972575) (lf 81372987424776) (lf 14966972575) (lf 14966972575))) (node (node (lf 927837191354310794) (lf 3162451) (lf 9076680872263355498518) (lf 927837191354310794)) (node (lf 1089973376620322962) (lf 7822320292945868685340) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 13893198023) (lf 891801246435426318) (lf 13893198023) (lf 13893198023)) (node (lf 139104396091597) (lf 9076897037348888281096) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47832447049751) (lf 1135014318145765392) (lf 107763280150566) (lf 47832447049751)) (node (lf 16711622837) (lf 837761898123837480) (lf 16711622837) (lf 16711622837)) (node (lf 121510330785989) (lf 141303619682330) (lf 121510330785989) (lf 121510330785989)) (node (lf 136356019716310) (lf 81373390077966) (lf 136356019716310) (lf 136356019716310))) (node (node (lf 85837127663781805736230924) (lf 9150269686876188377104) (lf 135253218738246) (lf 85837127663781805736230924)) (node (lf 1564857) (lf 7822320309438543102010) (lf 1564857) (lf 1564857)) (node (lf 16711885013) (lf 1098986072023400516) (lf 16711885013) (lf 16711885013)) (node (lf 2105585) (lf 945833994053369870) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1155085) (lf 3227955) (lf 9224434967738883866644) (lf 1155085)) (node (lf 15906218125) (lf 1080947481909264408) (lf 15906218125) (lf 15906218125)) (node (lf 8634058124478226456770) (lf 141296371187720) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1826977) (lf 9002686722688942260232) (lf 1826977) (lf 1826977))) (node (node (lf 97316510998665) (lf 3440993) (lf 11140382746) (lf 97316510998665)) (node (lf 12685058197) (lf 9298122869240100470812) (lf 12685058197) (lf 12685058197)) (node (lf 5436448785) (lf 801729254290505748) (lf 5436448785) (lf 5436448785)) (node (lf 13577380161132188991568) (lf 666609717644263436) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 118209782210711) (lf 900827138461597726) (lf 882796793409601574) (lf 118209782210711)) (node (lf 137451571470514) (lf 1116987274044571692) (lf 137451571470514) (lf 137451571470514)) (node (lf 9003002017000365523092) (lf 1157560355305472038) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153058410315055288) (lf 9529671694) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 52231030431771) (lf 8043618164838932889616) (lf 16778215528) (lf 52231030431771)) (node (lf 1630403) (lf 9150566947541339553850) (lf 1630403) (lf 1630403)) (node (lf 121510733439179) (lf 1157562556476244038) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211529) (lf 747678904554307604) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 4630618117) (lf 3211543) (lf 9224119715764967358484) (lf 4630618117)) (node (lf 270353) (lf 6641539518842936737816) (lf 9076861031641613434930) (lf 270353)) (node (lf 5302181895) (lf 9150539935839179931724) (lf 5302181895) (lf 5302181895)) (node (lf 6241820701) (lf 141303753916520) (lf 6241820701) (lf 6241820701))) (node (node (lf 774704907479523466) (lf 3547567) (lf 7748380190965030502422) (lf 774704907479523466)) (node (lf 7583703085) (lf 7822194192156302082076) (lf 7583703085) (lf 7583703085)) (node (lf 121509793849541) (lf 1157506477490077708) (lf 121509793849541) (lf 121509793849541)) (node (lf 581671) (lf 108860778528776) (lf 581671) (lf 581671))) (node (node (lf 46731190509573) (lf 3449251) (lf 882803388063301658) (lf 46731190509573)) (node (lf 105015642841239) (lf 7379535385880762466334) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410953392339) (lf 1157562553120800788) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867061) (lf 108861046964236) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7969822190145161576584) (lf 918844288233209928) (lf 1098969576328986662) (lf 7969822190145161576584)) (node (lf 16980091037) (lf 7896125296833490157620) (lf 16980091037) (lf 16980091037)) (node (lf 135804116164807) (lf 17248911468) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366109) (lf 108861181181966) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 40133852209157) (lf 3326235) (lf 8707664924895688933396) (lf 40133852209157)) (node (lf 100067236446375) (lf 819738703521300504) (lf 9224317901636362715206) (lf 100067236446375)) (node (lf 99135754527527676485877828) (lf 1117009264277127252) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8523604059) (lf 6124958618387998687240) (lf 8523604059) (lf 8523604059))) (node (node (lf 113809185431691) (lf 3244363) (lf 7305712376390724501526) (lf 113809185431691)) (node (lf 32439284441139) (lf 6863008536317934354460) (lf 32439284441139) (lf 32439284441139)) (node (lf 1695823) (lf 1157506477624295438) (lf 1695823) (lf 1695823)) (node (lf 68727060930637) (lf 9224254817156718952456) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117110136348821) (lf 3359103) (lf 1062960569982205978) (lf 117110136348821)) (node (lf 8120639543) (lf 8043735266125826129950) (lf 8120639543) (lf 8120639543)) (node (lf 64327135158293) (lf 2105370) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135041812513849524) (lf 7748515293456293724172) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10404369013426366930954) (lf 981902379597906006) (lf 111063828348996) (lf 10404369013426366930954)) (node (lf 12819226783) (lf 8043618185729653817398) (lf 12819226783) (lf 12819226783)) (node (lf 5973401625) (lf 1157560356110778418) (lf 5973401625) (lf 5973401625)) (node (lf 9445872510601273245884) (lf 882783599270068238) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 109962438312073) (lf 3522857) (lf 8707773011286746021908) (lf 109962438312073)) (node (lf 1417261) (lf 7896134288639582126104) (lf 1108015258624950376) (lf 1417261)) (node (lf 1663051) (lf 88520216551438) (lf 1663051) (lf 1663051)) (node (lf 778273) (lf 8707529810309797806088) (lf 778273) (lf 778273))) (node (node (lf 44531361898509) (lf 3293523) (lf 9076689879462610255894) (lf 44531361898509)) (node (lf 33538661834773) (lf 900805695837372444) (lf 33538661834773) (lf 33538661834773)) (node (lf 13893197967) (lf 1157554856136638478) (lf 13893197967) (lf 13893197967)) (node (lf 1135039063399416012) (lf 6567680478356856487948) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 10256777044239291973655) (lf 963877532842246168) (lf 11140923430) (lf 10256777044239291973655)) (node (lf 1531963) (lf 9298140890235679752232) (lf 1531963) (lf 1531963)) (node (lf 134704470319253) (lf 141304022384666) (lf 134704470319253) (lf 134704470319253)) (node (lf 135805928128694) (lf 8707529813608332689422) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 121508719730829) (lf 6862891436130552741904) (lf 129755928952906) (lf 121508719730829)) (node (lf 1548473) (lf 8043699252721969889338) (lf 1548473) (lf 1548473)) (node (lf 16711884953) (lf 1126007667169984545) (lf 16711884953) (lf 16711884953)) (node (lf 3260675) (lf 1125977980356329486) (lf 3260675) (lf 3260675)))) (node (node (node (lf 42334217707533) (lf 3375413) (lf 747680004065935382) (lf 42334217707533)) (node (lf 1360121175547961358) (lf 6641539521041959993372) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 8634058124478159274122) (lf 882794046778015752) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1810593) (lf 9127018504) (lf 1810593) (lf 1810593))) (node (node (lf 7674638256168252850316) (lf 3539297) (lf 945847186716147738) (lf 7674638256168252850316)) (node (lf 1499191) (lf 981870489130188828) (lf 1499191) (lf 1499191)) (node (lf 14027448525) (lf 1157532866306408468) (lf 14027448525) (lf 14027448525)) (node (lf 16175177937) (lf 7748308127873434304524) (lf 16175177937) (lf 16175177937))) (node (node (lf 963870386419859607) (lf 981891931754414110) (lf 7453376409769309945894) (lf 963870386419859607)) (node (lf 4094124061) (lf 837765196658720814) (lf 4094124061) (lf 4094124061)) (node (lf 65427317907539) (lf 17248436274) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827377979451) (lf 945833992576516110) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52231030431759) (lf 9298113855443775946768) (lf 135256305746036) (lf 52231030431759)) (node (lf 46734412161093) (lf 1080966173606936634) (lf 46734412161093) (lf 46734412161093)) (node (lf 138003676356819) (lf 1157554860163170378) (lf 138003676356819) (lf 138003676356819)) (node (lf 3244301) (lf 891794094777647124) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 2617319431) (lf 3326231) (lf 111060607123476) (lf 2617319431)) (node (lf 1319057) (lf 7895918115857467949080) (lf 7748542345840383574084) (lf 1319057)) (node (lf 963883583378350274) (lf 8855419052257054507084) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14832853205) (lf 1157560360003092588) (lf 14832853205) (lf 14832853205))) (node (node (lf 918828892453732493) (lf 3293509) (lf 9076545764274534137878) (lf 918828892453732493)) (node (lf 91882494582086001678942224) (lf 6862972507520915324956) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121509793849485) (lf 747686058225090572) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121032745) (lf 129751499767816) (lf 8121032745) (lf 8121032745))) (node (node (lf 10182981059645553180693) (lf 3187075) (lf 1125997771565187098) (lf 10182981059645553180693)) (node (lf 105015642742935) (lf 7896044219945569435678) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410953375891) (lf 10805755926) (lf 120410953375891) (lf 120410953375891)) (node (lf 1675407238955171892) (lf 129751768203276) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 50029859676187) (lf 1135017070347386952) (lf 9076897053841562697766) (lf 50029859676187)) (node (lf 8523341883) (lf 7896161325630509187124) (lf 8523341883) (lf 8523341883)) (node (lf 122609976533143) (lf 16509747233) (lf 122609976533143) (lf 122609976533143)) (node (lf 114852675792889672121417788) (lf 129751902421006) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 40134926082057) (lf 3473693) (lf 7305793440084505690132) (lf 40134926082057)) (node (lf 1384489) (lf 8043618169236979400728) (lf 9076897071433748742214) (lf 1384489)) (node (lf 114912455614661) (lf 1135024762298269782) (lf 114912455614661) (lf 114912455614661)) (node (lf 8523604047) (lf 7305550239107557474312) (lf 8523604047) (lf 8523604047))) (node (node (lf 96217938911371) (lf 3375437) (lf 8707664925995200561174) (lf 96217938911371)) (node (lf 102816619602099) (lf 7379535384781250838556) (lf 102816619602099) (lf 102816619602099)) (node (lf 100948774286038799349235726) (lf 747686058359308302) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1639378441600868396) (lf 9224281838754483224584) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 954862087519248530) (lf 3473791) (lf 129749620686874) (lf 954862087519248530)) (node (lf 8120639529) (lf 9150566932148176764958) (lf 8120639529) (lf 8120639529)) (node (lf 64327135043605) (lf 141300532297754) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827109511255) (lf 909804097522712588) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 33537051025429) (lf 119859854688346) (lf 134153572876356) (lf 33537051025429)) (node (lf 516145) (lf 927841587252805686) (lf 516145) (lf 516145)) (node (lf 8120901705) (lf 909834887673495620) (lf 8120901705) (lf 8120901705)) (node (lf 14093889002893308837950) (lf 7748524301755060109326) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 5033271307) (lf 3522861) (lf 8707809040083765051412) (lf 5033271307)) (node (lf 11068532865974057410572) (lf 954846692342661144) (lf 9224471044914414518380) (lf 11068532865974057410572)) (node (lf 1486237360156401674) (lf 141303619682337) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1056857) (lf 6124994647185017716744) (lf 1056857) (lf 1056857))) (node (node (lf 44531361882121) (lf 3539285) (lf 945838392099880982) (lf 44531361882121)) (node (lf 11363716799950966136852) (lf 9298077833243826683932) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14966972559) (lf 1157562552718147598) (lf 14966972559) (lf 14966972559)) (node (lf 1135039063399170220) (lf 8707502790911056789516) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 100615582834835) (lf 878304192388087836) (lf 137450094542886) (lf 100615582834835)) (node (lf 67624193450035) (lf 1134999473530830888) (lf 67624193450035) (lf 67624193450035)) (node (lf 134705007206597) (lf 891803996489564198) (lf 134705007206597) (lf 134705007206597)) (node (lf 113643749955258445950812216) (lf 6567716508253387145230) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 990895282853224588) (lf 702640715162943504) (lf 14093713490) (lf 990895282853224588)) (node (lf 1515697) (lf 7896161328929044070458) (lf 1515697) (lf 1515697)) (node (lf 52232909905995) (lf 1157540566243360838) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326211) (lf 82473304375316) (lf 3326211) (lf 3326211)))) (node (node (node (lf 81000834017446539126980612) (lf 3359031) (lf 909809593067192342) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 7822131141761518780444) (lf 11879702695) (lf 11879702695)) (node (lf 42336231399437) (lf 1157540562082611208) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105553) (lf 945830694041632776) (lf 2105553) (lf 2105553))) (node (node (lf 12013707411) (lf 3441009) (lf 1107976775717404698) (lf 12013707411)) (node (lf 65424633258023) (lf 8043537107742221467678) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027432137) (lf 1157536164841340948) (lf 14027432137) (lf 14027432137)) (node (lf 16846332147) (lf 9395453964) (lf 16846332147) (lf 16846332147))) (node (node (lf 31337759301653) (lf 954870335063883822) (lf 7748542329347709157414) (lf 31337759301653)) (node (lf 4094009373) (lf 7379517383576880857140) (lf 4094009373) (lf 4094009373)) (node (lf 65426781003799) (lf 13288874054) (lf 65426781003799) (lf 65426781003799)) (node (lf 1702429936633724986) (lf 1125977980355690510) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 86441664369572614550798350) (lf 5829873772398985314328) (lf 882803390479368242) (lf 86441664369572614550798350)) (node (lf 1459212463588810756) (lf 9298077857433082495048) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 999920078253867210) (lf 115459526295634) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3375377) (lf 1107966880112656404) (lf 3375377) (lf 3375377)))))))
set_option maxRecDepth 524288 in
private def p38216 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aa43e587cd17962f344c883e307ba1c4c38b8b8327520bd228cc7cd17964e9c5a4833f0a161f3c3e586a90dae1b649ce8bcd0f8219ec1f483e327562f0c9d785190ec61c5c5c186631906214c4f68039146e04d40cc48538cfe0fa41f393ac8cc71f3c5e4829b0f9a2f2c19f939d0d6a1f04017824710a621543f187e511fe209c37a866309e213d40c38bb913da012c51b45198f821f2c5e687cd17964e7428593a716920cfc9d58bc30d5226442da8bc50a321a2a9d7c7cf17920a6c3e68bcb067e1f2c35486d70db24e7435a87c10cfe0fa41f3891512321f8c3f288ff10aa1bd412384f5005e27b49d6c09301f54eae38a85bb0c2a1d8c2a2931f1225227e474889ea7531c3c34553a78f9e1f2c35486d90f9a2f2c5e68991274a08845c187171b394e96380868aa747245c4974de98f962f343e68bcb17861c543e78bc90d422ee43518b49009e110c6f48221027a4e329d0c7e910554e7e0f08abca73b1f345e587cf0d322f229cdcdf31c3219d433685fd1c0217945e34d139a261d6468453998d0a4e5e3e687cb05e61cc29cac1a527271de46ab5391977e190458a538f8c3a073a9c6c3dd0cea0fa40f08abd1966343c0de8d4e9bd332cc9c58abd1a9e06f4687810101fa37a29c5c67507d20f740ef538983be2af29c3c0fd04114e16357878a9bd334a4704867b0cda37a42d2857d17894e0e66d867f07d20f9c64480f901a627b29c0c3dd07aa377c1b5537f80c6117293cc70324f14df63e787cb0d521b5a9bdc51511ab001446a88fb0fad4de60be9377800a011c3e887ed923e1fb29bac59911ad4dce2f28512a6e318940ef536f8762082a54dd36f06f20dd454d536f95260e04565536d8f8e16d431a8664a69f13fc9a7536ba656073a9b4c3d50cda082a9b3c62b26a94d9611a8288a64319949908546a6c319949b087baa6c7199495f9361a62a23aa9afc38f043604ac0ee535d826e07729adc87905bd4d66151823504a924de49b893912514d5e1c493558436077299ed33d0bfd4d4e37f868aa6a30a84139534f8806113299ac3ed09f2191c9a393350d06118c2e6840aa60b1f3c982534d8cda19bc1f5534b8e0a0caa9a4c4030c4e12c2683cd110d1a341a37dc7cf0df54d1e30f862108154d1638292c2a687118c2705341911a0f2a99fcfef0d223fea99ac4f9266a1a0a99ec5270a524cee3858602a6730fb42045317a62e0f2a99bc6fd0ea1081e10c8206a66b110427053338e120b32998d31510714cbe3f488f6a51708d41934817a516205a996c7e312294cae332883b125a23b2991c60b26454ca64968858a64718d49915327825a0032992c21b0c5e02540ef53238b6214343328543264323b498fc92d11b523ce3f388f30cc94c761c09318a63719a427053198c321af4131848f10ba231647a88c4a62f222c98ac939126d4c4e41793119242205a987c92d10f14c362e9876ea6170d8450c53098a264c1e0dc88d31063243c41853058a0a1bea981c6ab0db94c061b283150e1a0b3a512ca250e2e288a97fc6ab0db54bf610e92d70cf60faa97dc1cf05be20f497cc91710f54bde382868a832308740c842058432081297ac5cd09fe4bce2018454a5e31aac34552ef8fce224a976c2830dd94bae32485fea5d335dc6ba83ea9abb356c6ae83eaa5cf0eb41b352e587de0032971c2eb25c3092c11452df82724b7c09f52a38a2a4a8c40b52df8ba24b5a96ec2e5027133b66758ced07d54b6e386868aa5b308742ea8196a5af08740cb52d5875e0db2969c21907620812968c513259f117c966c8b711a5249e00181b90efa20d44748926a5970fb41f88f34a5930e0c95e47bf921e1ff22bcc7c30c761efa2bac5790aea1992963c10100194b1638692c38d5e1a2a20fc3ef083d4b0635786e4a57f1f0c3df52bd8f8a18741e581cf111a4aee496883aa5731f2437983cb1202240c44846bf8f8a1f2435f47d9800606e441987d91172118295bc8d31247243c49152b58d2246b2959c7090d154ac6004842491af0fbc21247dd8a26235c38f87dd121523e648f88f8a55f0bcc115481b91f6206a956c67f07d20f9c04980f6a5131c1c9444ddf845a1f3c3e586750cda0f9c1ea86af1bbe1c343c286e50dce0a2406184d70bfe4aae1f992a9820e003293ed27d08c11f563ea80048fb700143ee87da9bbf1abc11687cf0f9a1f2c33a866d25521c143c2878725121b943a787510bb20d5c2ff857305ee133c95592910d2e377a955c6971b554aa634a92a88ff724843fd52a98d22385a953c59902f14a96213842b080e3752951c92111a122de48788b69133226448f886aa5430fc424d840aa53f49cc467529d923e202a94dc05d037a06da94cc7170e2a4a5e15d928d0a254a5647488d6a52723ec46a52918a2a4a3e15e928d91ae23a4439528b924221b2944c7cd07c60f543a787510b360c9a943c1bd002a048a942c2fd1a594a0e08092828feb247c3fa52838aaa04fa940c7cd0f96155c397487191f621c293fc45f24fb001445b927b921e1f5293cc7cd0f960b9c3985275a4ea0ff245dc8e9117549de23e845ea4eb22cc939c91f113149c63e685970e9d49be03380eb019549b608382cea4d7040c006526980ce0032451c9211145499e3a7831d0b4949962cc852c909f2484427526389e20a6c35286f2a4c319fc33d841d0895) (ReplayFast.packedGroup 6 0x10dc3e58bcd0f9e2f2458a8bb9177e2ef425a806f0f9a2f2c3508e110d722d84049809513da2af49dc9382977f1adc1fb8dca962b264433f867b178a00bc6428b150816115258ac67f178a00bc33d84531a160fd421b87cf17921f2c5e68c85177a1adc62e84ed0c322f1401787cd17961f041f383e31c221a8c5a48255047a2efc0378b15091e4ea446087e111da23f43328d4d13da0a743784d4d8cfe0fa41f380f9017a02e49c84bbf990a2ef45e2802f0cfe0fa41f380fb271227b258ac7cf17921f2c5e68c85177a1adc5e2802f086e19fc1f483e7000e019c9b48d4d01f2335c58a89ed03ca02ac6938bbf083a05e2685cbc5005e19ec33f8454990b2f14017867f0cf64bcc3e78bc90f9a2f2c6428b490d460cfc5e2802f086e1f2c5e689910f8219fc33d867507d20f8c5e187150b7618543b189130fc2236c68586b916c2214c4f68039146e066496b810b01fa151c1fa84af276212d2685c7cd17961f3c5e48c8516921a8c9d94c85978a00bc21b87cd0f9619fc33d867507d20f8c1ee8c85276e386c22a840317861ce41798d0b033228dc087939ca777004c1fe53b7886e1f345e587cb179a264433f867b0cea1c4c38a871717862e0c2018571095e12d409793b180d20032642cbc5005e19fc33d8c8508a94eb6097800ca7532f1401787cd1796264433d83e907c6170c51b8199025200326f4c7cb179a0e0c30e87cf179213d414e82170f9a2f2c3e083e91bd14e0e3e58bcd070618743e78bc909ea0a7410b87cd17961f041f487150b7637a63b18913122a1f843f1883b100623bc0e680e50cca07b40509369162932163e58bcd08062f0c30a87cd179616ec38a87cf17922f1401786b916c2214c4f684f5042e10dc3e083e907ce0f8c1ee8255044208f45c1873906fa0a141398cdb2706025455e81191a9e4da49b581ed16292f1621b87cd17961f3c5e487cb179a19fc33d8bc50d462d246f48c8508aa1ae435b8b61177a08842018b830e721c5c6444de98f9e2f243e68bcb178a1a8c5a487cb179a1f049d6804f009a28dc4f6821509ea37a45de86b7271201bc07488070fce241437853898f9e2f243e58bcd0d6e10dc33a83e907ba32bc03a93889bd31f3c5e487cd17962f143518b49009a27b40278a3727624eb421b867f0cea0fa41ee93a9096a100c9db8de916c201cc9c44de98f9e2f243e68bcb0d462d243e58de904421ce29dbc7cb179a1f345e58bc30e2a10dc3e78bc9195e32cc35c873904422d829d4c7cf179213d43e68bcb0b86085433a83e907ba01bc0748803100a1f8c3f28825112223c40c38185021607d49cec1dd157907d60a187cb179a1f0433683e907aa18741c18665079607d41048b14978b10dc3e68bcb0f9e2f243e58bcd132219fc33d867527661ae435b8b61177a4eec9db93a9095e12d4034806f012602544f68abd042e0a7430e8383178e20043f0883b039a073c085939d0ad216d45e2851b00194eee3e78bc90f962f3435c8b610f9a2f2c9dcc33f06762d241108b82a76f320c3e68bcb178616ec3e58bcd0e2a1f043b189190fca21543e78bc927661ae45b093ad1c26091c39c93b584422d225e3c06f012627b410b8bc6a76710dc70853b1867e0d045a4804f146d4eb614d829d169201344f653a9886e1f3c5e487cb179a100c9d3cbbd0d6e38429cec4370f9a2f2c3e78bc90f962f343e0867f0cf619d41f483dd021615c40ee8713157a1d8c9cf81bd122a1ae435b87e316c22ef440184b5012627b414e8bc789ea03a228cc77306d910de9ce86a90d6a1f345e587cf17921f2c5e687c10cf619d433686d90dae146421b86590cba16d42dd85bf0b862f145e18bb9146e100c2b385690e2604cc09a8abd0e620e0c37e87a10b4e24ac0c487e110a623f44f6829d0de910de28c87cf0f961aa436b939d0d6a1f345e58bcd0f8219ec33a866d274e042c9d487130e2a1c5c5e18b830ace04d409b83f50932100c51b8abd1772085430e8383086e1f8441d892b03961e7c2ff8bc70bd217ac6f844378f9e2f2427887cd17960d0410a87c10cf619b441188a91226060c21b87610286160c39d85a717894ea69d3810b273a1ad43e68bcb0f9e2f243e58bcd0f8219fc1f483e727522af4109861d07064e7c3d083c5067e0d044958933169228dc3f087e711fa210437a81cf09e213d40378bb913da013c07d53a9a74e042c3e787cb0d521b5c36c939d0d6a1f345e58bc90f824ea43b18913122a246c3f087e30fce24ac47f8829275a28dc10a8187005e214c4f693af853a13d437a53ad8f962f343e0813302622f0c5c1861527570df43d053a986820cec51b813117054e9e28c87cf0f961aa436b86d90cea0fa41ee93a727522af404a81e0a7534e7435a87cd17961f3c5e487cb179a1f0433d83e907c618741c187a1273e24ac1e2833f06821f845a48a3711fa066437a804f09e22ee29d3c7cd17961f2c5e6867b0cea1c4c38a856b17854e7e1c1861d0ec61e844898663925a24aa28cc7cf0f961aa436b86d9273a1ad43e68bcb17922f343e0867507d20f749d38b49067e0a6c28c810b0cc64ea43b18913122a1f843f1892b11fe1bd432d84f50f4227b41c18093273d4ea628c810b0f9e1f2c35486d70f9a2f2c33f867b07d20f8c2da85bb0b7e170c5e28bc3177228dc20181950b32112a331c5190216)) (q (ReplayFast.packedGroup 6 0x4d6e14b867f0cf611549be935d26b51a9e3538b5aa6bb0f9c1ea83dd07c64bf494283ef0e26042c3e687cb0cea19b4179822b0e721cc421185570dfe059c0fa827300de18049ae861927061adc6cb53838f9e1f346278af917620cdc1c18c7ca6bb1f343e58c531766312c57e833706f6184463e535b8cfe19ec22a83ef0f9a1f2c33a866d07d20f74179822b0e721cc421185570dfa169c97dc0fd001a04e404481de96a31a8c5a852858f9a1f2c09981310e7100f601e8c82a4d71f2c3e68c530f9e314433f867b08aa3044350803b190537a66f486b7189e38463a18c3c9bd31f343e58c530e8630fa6b4c6bb16e130063e78c00990b10b46f14c2986824e7a613c7cf0f9a313c5378b5b181e1a9c01f8c82983736dc9428d6e98031adc35e8b6c97971f343e5812d02561ce25dcc56508152d9e0a287431a592d4e192875496671fa44044abd8072320a4fac1e519a910de08581dc852f1f3461487cf184e0a5c5a986a31b250a5e55e806f13561f3461487cb18561f3c61387c1086e30042df84f10d420a5c5b38221173a101c38b837d06761d8c48987e110f20b7c0858e1311fb1f343e5867b0cea1cc439c87010ad10a5e14b86b911f910de55e806f0f9630ac3e78c27166600bc02689f5042e0a7427a80e910021f8442c8bb9173a08845b386b9086d2ee6599804f14aa01344fa87cd18521f2c615871717712cce55e87cd18521f2c615867507d20f7459987170e2a2e7460d822126ba2f1e33f83e907ce027c04e806701f12cce55e806f0f9a30a43e58c2b0cfe19ec1f483e707c62ccc4fa80f900ce2f2c570809d0c3a0e0c1108b9d067631f4085810d178d31f610992fa97970fa455e937d0f9630ac3e78c270cea0f740478b670d72386c5e5822a96672af49be87cb18561f3c613867507d20f740688b3304422d9c04f86b91c362f2e17981dc96671f3c61384f5053a085c55e806f0f9a30a43e58c2b0f8219ec1f483e3173a0df419d8bb914aa066408582df10f221ec3f087e31002223441e80e507962ccc9c78ae0966702843e687cb07d204cc9b48739166607ac6a74bb98cea0fa41ee8bcb021604345dc4bcb8f9a30a42e1833b0f9630ac1be87cf184e13d414e8217157a01bc3e0866d07d20f5416f88790fc22004411888d01ca060c1e580a1028607c41068b32957b4df41f383dd04e62af25e2c5c3030d2af655e87cd18521f3c6138bc50d4230043518b53179227d49be87cb185619d41f483dd16ce1ae46578e1b00e62b8495781e0957b1f3461487cf184e2f143508c010d462d4c5e489f526fa1f2c615867507d20f7438b8715173a306c1108b67157a2b8409b81e0979319fc1f483e7009a03ea5e3c19914a90bfe6b4832905fe07d25e2c3dd26fa0f9c3e78c270f9630ac70886b904e62d9a5dfc5b50ec52ef63518e12977307745704b838f9e1f343e587310d0a1b5a5b0c83b125a208a5a4c7e512012c561f383dd001a088402a808504e52af60dd82570d7201cc04f8cae946f1f343a849ed98fa31e42158c82915b1d8c21e8919120622b247fc26f0db1214e089810f15691bd6384875083eb1f3c3e687cb0f8219ec33a8bcd17922f2c58a8bb909e216fc3508bbf190a2f1451b8215068207d45b082970d721bd447f87e3104a22ac4f6818710a610f24f6cabd00de2f1451b8b15177219fc1f483e7005e00ec07d89ec957b1f3c5e48b15177213c43e68bcb0d421f2c5e681f516c21ae43e0829711fb1bd447e87e110b210de1c0826283eb1f3c5e487cd17962c545dc86a1086e1f2c5e681f5274d214e1fa810b0ae107d63e68bcb178a28dc1a08215162a2ee42df87cf179213c44298b49012a024c55e89ed053a2f1c40188050fc61f94412889111e207d40c24b4990a61f345e587cb179a2ef438b8b83178a28dc1a087cf17922c545dc86a10b7e13c421b867f0cea12d41fa8221087a2d24458829b048e35363f48856977b1f345e58bc5146e0d0464287cf17922c545dc86a10b7e13c421b87cb179a1f0433f86751c361d8c35b8919177a1f944568853087a35341fa84b490a72f1451b8b15177200bc01d885313d92f165df87cf17921f345e58b1517721a842df87cb179a1f046f48bc5021604d45c1837d06761d8c48987e126b52f163e78bc90f962f3464284371bd2386c35b8bbd178a2efc4c8867b0cea0fa41f1856b032a0414006808d271937a65e28c85177e2c5421b87cd17961f2c5e689910cf619d41f383e307ba1c5c5c181350ae20bd46858407011a09ca5e2c7cf17921f345e58b1517721a8421b87cb178a2f326a6c06f0f9e2f243e68bcb162a2ee435085bf09e21f041a08763122a1f8c6a6821510062af404789ed053a03a26a6c06f0f9e2f243e68bcb162a2ee435085bf0f962f343e0939f1bd21adc4f680931779342e33d83e907c649ac0ca4c858e261f3c5e487cd17962c545dc86a10b7e10dc3e58bcd0cfe19d470886b90d6e2d845de8c85096a01bc049809513da2af49dc8de8990b1f3c5e487cb179a10dc3e68bcb162a2ee43508e110d6e2ef435c8b610e262efc2df85650aa63214037849b012602549cd89ed157a1bfc6f48731067e4ed2642c7cf17921f345e58b1517721a84684867507d20f7465681e1157a31760de8d4a977f2c544c88409177d2f165b086b91c212efe5e186750cfe) (q (ReplayFast.packedGroup 6 0x49e444383270e5e07d40a48c3d0a3628dc2d353c5a7821f3c3e687cb17624f144438730a78b1f2c3e78c510f9a313c38b867507d20f74687810d03ba2be2443c7cf0cf619b41f183d50dfa1c0419785a7110d4f0e16081f5041205145a253c18f9e19b41f483e307aa03fc1048327168a337e0a281f499831f2c3e78c510cea19b41ee83d500ce01a46608ddf06da180c66f93bf97ee1de462253bd9a421f3c33683e907aa02841068b4503ca34da9dcc10705e94ede30c8664a76b08540c380e91c1b209448b880298bf085448a891b0fc61f9c401888f105203941e581f10305221e61e814903e9214608587cd0f9e313c0928a6f0682170c10a806f0f96314469481830e2a1c5c4118c3517621f8409b883b271e2be2092c06f10a204940a187cf0f9631444e087cd189e1f0433f867507d200349da806700d2317c085936915f22d14109861d07064e3c41e88410fc61f9c46e893302ba386c69f87a103ea0bfc35a8167095e30f41fa85650b6a151c61a415d8f961f3c62887cd189e1c5438b8c35026a2ec2092c1430f9e1f2c62887cd189e1f040ae812502c2057c0818105168a2be461e81f50eaa16d43a183370746354c7068db7033e067494c8bf70ebe4e0448e83090fd2221a9dac851028601bc3e789c10cea19b41f483e707ba0f54006806700d2317c9b48af9168a34c470d81f502ce30f431e93b5033e06746228bf70c060d9c3c1831905121b9a9dac7cb0f9e31441c1861d04261f041ee83d5039a20e442087eb0fce211449981fd0f3a0e743b9836d17ed386e3e587cf18a20e0c30e82130f8219d433683a31c36073441c88410fd61f9c422893303fa1e7431c87730c06311270dc3a30f9a1f3c62783370f9631441c1861d0f8219d433683dd07aa067c0ce8c4517ee180c1b387731bbe0ad43ce8305125235ae49c887e9a7f1f2c3e78c51070618741f49369168a050c3e68c4f0f8219d433683dd07aa353c66d819f033a07ac6228bf70c060d9c3b98ddf056a1e746b5892906321fac0fa887f066e0c12698c7cf07d24da45a287cb18a227043e68c4f0cf619d433683e307ba1c4c38a8717186a2ec42b582f50e1e34fc0bc852d06320afc3018bf71bbe06746984d3f8f9e0fa49b48b450cfe19b428b8599188a13840cf8c2d197a350c25e8d3e90a30f9c1f183dd07aa214497e41258cea0fa41ee812503b9317e3e587cf18a21f34627867507d20f74045808903ba0a5c36f82ff16da04cc35e8c350e2a386a428c06f0f9e2704428800d07d20f8c33d819502161f2c3e78c510f9a313c3e086750cda0f540808129024e04941048c3517621ce457c8b450c2a1c541be8c5f271e353c420819f0fce311449992858c021dcc3ce485187d20f8c33d819502161f2c3e78c510f9a313c33683d500ce08345a2885115f204cc942808b011230d414b86df16da1c549d9c6bd1c3521461088067005e01bc3e587cf18a21f3462787c107ce0f5430e8383271e20ec3f08851111a4ecc5b693b516b60cfc14983cb074e2dec144822d04854ed63e687cf189e013c0248c0f13f20a540fb53b38f961f3c628861d042201bc9c7883b0fc22004033802f07ce0f54042808d13f20a5c27780e9051e0a645bd8b5b049a0a220fbc7cf0f96314430e84f30f8216fc10988ed0cca18f461e888d10020e0c33d83e301d20394017803b03ee29bc1e592d7066e059c0fa53ab8f961f3c62887c10cfe19d433683e9275201bc046808b00ce021c0348b6d15f24da44fc84af070218745a284f32656311430186ab0db14cae109819f0c724cac0e653a98f9e19fc33a83e907ce0f74258846900d6119462280f703be4da461689f915f22d14055819f19794e9e35a84b4a7470d043af818712364e7647a88288d4b01ac006403d8d4a00f29cdc7cf050a1b9a9cbc7cf0d521b929c8c3a307954e3e1c181cea71b1f3c27684e3185936f60808528990b1c5c9d549ed990a27b46de84331b912d463e787cd0f961cbc34286d88d4f1f3c5a886a10d4d2d463e78b51181d2af63518abca71319949adc825122e23ba97dc7e510094a9649c88449c3f19ec336810101fa1692702d3a311b937b635486e69bd30fb42054db58f9636d26f2c18716c2073a17fc7cb05fe36d63e68c7985e61ce217fc2970f9e1f2c33d866d0a5e155c17f83ef0d0e27044e193830dae1adc6f28e051b6a306c2d18e1f0af626ea17fd397177231e417f87251ad309341144c1b8f9a1f2c37e874f0ea21cc42b982f705a22e0e288928d05710bfe93c8b830aae2ee463c82970f9e1f2c33a83e907ba37a40fa93970d0a1bf439286d705fe300460d818925f5306e33d866d0b4e35a460d4de98f9a0f8c1ea832706521bf42d0874e97072ee433f867b08962e0a604c18901fa05d25c1c557177231e414b87cd0f9619ec33683e307aa2e0c179927904521cc412686fd0652168c60482ff03ea35a470b92a51bd935a63e787cd1bd12ee61f68bb898f30a5c9ad8c79190a2e0c33d867f089a1f343e582f30e721cc42ab86fd181132164f6843519093026336867b0b4635a46048de51c0a15ec70f4c79a6b619ec33f844d052e31e46de8dc9086635a46e58b8385e62e0a6b4c7cf0f96304435b8c0e98031f3c3e58c011ad231429c1c7cd0f961c0c174873085ff36d470f83e307aa0bfa9aec0fb13f1) (ReplayFast.packedGroup 6 0x22c5b686df25024ecc14b41f78376043409c8ce503ca32da05ec0bd24f207da160c19f27250a4e0ce8bf683ef07dc05e87cf10a62d140928a6f13820a4c1c0800d02060b0466f8d2887031f3c4298b450cea0fa41ee806700d2336c0ee8d4f03ca2be469f8d288527090405e824303ee1f3c4298b45024a29bc3e58c5113821f34627867b0cea0fa41ee8715186a15ac083800d24d201a40ee8af91a620a4c0ce819f17ee311415f851703ea2d9c61e42939a961d646a9428b9a26343a121c7cd06361bd20fbc2e5017b1f3c0fb8b5b10a62d140928a6f0f9a313c1f183dd017a0bd4145822707024eaa05ec2410f9e07dc33f87970cf60a4c2298239047620945ad8853168a1f34627812514de0d042e182150f9631443e083e307aa1c4c05e832b0e761bf43a7875f0e5e107448a8403185a1f8c14b864109c623bc9db40bd848208b43e687cf189e049453783410b8608544e08143017a27e401c8299030a090c447c82702db240c42a40bd8cfe0fa41f380f9017a49a40b688d6852720940fb8125005e014414980eb278607dc3e789c1044e023c9568af9052e102c39287cb0f9e31441c1861d10a62d1412087cd189e049453785c300de27043e086750cda08e434586b10d5e1b8c2fe938d26563112412c1f70f2e1f3c5ad82410f9a313c0928a6f0682170c03787cb18a2270433f867b0cea1154225802f00a208ec11c82930e2620941138085011e003457c861d070621440878c350e4a15a4345851b0dc6235a428c2151bc920963e687cf189e049453785c3042a1f041f183d502160a2c9d1873b06550a4e3e781f716b6214c5a28241045a1f34627812514de0d042e1821507c60f7417a810b0516061c9d5882707021f945b688550526090a3cbc12500ae309a1c0c2410f9e08ec39d810b16b6214c5a287cd189e049453785c3042a1f2c62889c10f8219fc33d826f0702051c61e874d0d161e5c61a87151c264e8c353802f007211544fc809308151e5e12087cf0472042c5ad87cd189e049453783410b8601bc4e0812f001a1b8c042808d185a27e414b84e300720a649da43818f961f3c6288d2910a21e5c693428b82161f3c4298b450f9a313c0928a6f0682170c10a87cb18a227043e083dd07aa050c07e8183001a20943f18367111e2fdc1bc839d07960a6414989f9010a2db20fbc7cf10a62d1412087cd189e049453783410b8608543e58c510f823844085822116da0e040fb814301fa060c0b88825046a1f8c5bd888f074e0a2c1e541f78f9e386c1108b6d048209347088853168a049453787cb18a24e440fb8c350c2a21449e08cde83ef1f2c3e78c5116da0e040858853168a0494537821500de27043e68c4f025e04dc0068af9178e021c30e81cf080627e441d8c0f052a24b40fb53ab87c60f5419581f5028a34a469287591a594e463e78b6d0f9631444e087cd189e19fc33d867507c60f5422a93ab181e1c544f68c35084610842b39391266f165c1954e1b85e638463e78853168a09040928a6f00de19d41f483e307ba0bd412682210e262db49d593c103ea05149e193371c2205c400381dd15f2027424d8e1aa66f1f3499b4e118f9a1f3c627867b0cda34b42d38e10a7871f343e585530e021cba9e0c7cb0f9e31441c08853168a09043e68c4f024a29bc1a0821500de1f0411a8b7b074e0a2c1e5888d0fc2216412d53ab8f961f3c6288b6d0702214c5a282410f9a313c0928a6f0682170c10a806f13821f0433f867b07c60f5422a8c0f13da10842119391046a2dec1d3828b0796223444787e10fc6216448a82630ebe300439d829706564eac0b6800ca7231f2c3e78c510702214c5a282410f9a313c0928a6f0682170c10a87c103ea08f40a283a3017a27e414a803b27030f2c0c2888f1b6f245c41240bd8cfe0fa41f380bd01f1214e48887cf1382214c006866d07d20f54081820890a724443e789c107c60f544298db7065605a40064db790a6090433683e907aa0c94104485383ea24443e789c110a600326b7caf90c3a04349c78b61030528de44783ca90a71f343e78c4f0cda0fa41ea88530e8630f40b5820892230fa4033936890a719b41f483d510a6082243fc67507d20f740ee48538286090411687cd0f9e313c0928a6f0682170c3e58c510f8219d41f483dd07aa03f442981dd0e262be43af861d0706244448987eb0fc221fc49583090f3a0e6c3b9888786d62fda120c7cf13821f346278887146e00340818241168a05a40b581f5187a1d543a18d531ade36dc6ef93811c420d845fb42418f961f3c62883dd110e270451b800d0cea0fa407e81dd15f20e0c0928a6f10a61c4c08181430f9a313c1a085c3042a1f041f383e307aa4f043f08823111a244c0c287630ebe00bc39d825506522d6c0fa824127214f063e587cf18a20f7444389c1146e003433a83e901fa077457c83830c3a049453788530e26041410a806f0f8219b441d892b039a1e740cf93bd8ee633063008c44946f1f3c3e583e907ce0f540338cc105124da45bd8b45015227e40438085052e1b7c6008d9690a71f2c3e78c510f9a313c33d867507d20f8c1ee80fd0206041417a856b03ba2ec461a88530e2e343a443c7cf024a29bc4e0866d07d20f8c1ee83d51a424ef4660800d27824f1444393c305e9221e3e787cd0f9619ec33683e307aa)))) (q (q (ReplayFast.packedGroup 6 0x1e743d086b502c2042c0cc8a6f021a2ec406d845508060a5c03a81f998023194110803916b5036e3e783e907c619ec085819914de04345d8867f07ce02f407d89f9181e309c06d81f7844201cc5b641618ee61f3c33f83e707d202f407d89f90f9631441c1861d042619d4336938f039601d414b84b50806303c09285650aaa180470485e9188904963e7867f07ce0fa405e80fb13f219ec1f1819918d600ec53740d78f9e19fc1f383e9017a03ec4fc892b11b620ec3e58c510706187410987cd189e1f0433a87150b761e8435a80d7271e151c03a83f5096a0a5a06bc7cf0cf60fa41f1810b021e035a06dc7cf0cfe0f9c1f480bd01f627e43e58c5107061874109867b07c6073c632810b0076035e0cc8a6e81ab1f2c3e78c510706084c05e87cd189e19fc33d83e907ce208c06a8bb101ae29bc2e18341030a060c017810f01f630d44fc803900762d6c607822116da01cc22a829507ea100c14b84ef2631035e3e780d5176219ec1f483e301ae06540ae82f31a51035e48980bd0f9a1f3c62787c10cfe0fa41f38125187a16d406b89f901f61bd40c4804916b60cfc6568d090ec206f40fd40d78f9a1f3c6278125187a16d406a8bb111da211c3e58c510c3a084c05e87c102c207e41de833f066e2d6c0fa81f702c606245a2863d0cca080406d80d718c907e648987cf01aa2ec43e68c4f024a30f42da8161111a1f2c628838304261f041ee83d5079607e40ae875f0e8607d40b18b45073a2fdc15f836683f3223410987cb0f9e31441c187c1122605841e588ed03ee0fa41f1867b033203443e687cf189e16d44e087c107ba01540fc800d1a160e0417a87130ebd07e63e687cf189e16d43e58c510c3a084c05e87c10cfe19b40fc8b450c7a0e9c3328b7b09de13a414b8c2d2752030c232844309c107e63e7866d07d2058c0fa839b07422fdc5bd80bf26dd07de1f483e30cf6066401787cd0f9e313c2da88ed10021f2c628861d04261f040278c0f09e61994073863d01424da45a241258f9e03545d8888d0f9631441c18213017a1f3462787c10cfe0fa41f3816502ce2d140fa833707460f2c0fb818901f604944fc41f78f9e03545d88847042602f43e68c4f0cfe19ec1f483e707c606640b089f901ee1bd40508d09195a06f40fc41618f9e049614c829516b608845b640d5911a211c41187cb0f9e31441c18213017a1f3462787c10cfe0fa41f387170676049453781f70ca616d42dd85bf187a30d46078161077e05940b38b4503ea0e8c1e58201014203dc4fc80d508710efe05e87cf138219ec1f483e3032a34a417f85650bc5058633d83e907c60584094819481ab1f3c33d83e3077e0a6406a8b5b0402013c5a2816525ad10e63e787cd189e07dc2df8c0f0b6a30f43298823024a29bc19d888d108e1f2c6288383042602f43e08c9902ca059c5a281f507460f2c100829901b22d6c0278c6483ef1f3c3e68c4f10460494537833b0f96314438b82d11226200410989c10f8219ec1f483e30ebe1d8c0fb810b023206640ca8c35005e0e0400684390dea27e4412879701d1209605e87cf09de13cc14b8c0f08064ea23cbc02f0f9e0f9c1ea8299051e2d6c5bd804f181e13cc6b480e301420a2237ac04900961a9a21cc3e907c61f3c3e68c4f10460494537867b03ee042c0ca833b0f96314438b87c112261d7c44688470706084c05e867f07ce06f40fd8c3d02ca059c5a281f5074607e41e580a101aa10e20fdc8ed108e1f2c3e78c510c3a084c05e87cd189e1f0433f83e907ce1d0c0fa8163168a18f433281fb0142035c21cc0f713f10e063e687cf0dea313a0fbc7cd0f9e313c19d87cb18a21c5c3e089130ebe1d8c411812514de0b4447681f7070210e468746f582c2057c61e874303e910e63e587cd0e720fa41f1867b033200bc39d88ed11521f3c628861d0426313c3e0866d11fa0fd42a98d050dea100c60786a7009227e42798665087215dc20685a318791bd63e789c1052e101c03a804b13f10e060fb87cb0f9e31443e68c4f0e2e0b4405e89c1070234a439c82ff0aca04a42f1d3a900190e063e687cf189e0cec3e58c510e2e0b441c1861d042606ec05e89c10f8219fc33a866d07d20f9c0c480fd01f627e403a82970482303c2798665027e003416f93a910f615543f1883d125e072c3ce85e32779090633f867b08aa100c09f41f78f9a1f3c627833b0f96314438b83830c3a31f2092c33b0426170c0868182817b1f2c3e78c510f9a313c037812514de08542e18341017a2ec40fb8d6f0cea0fa41ee81dd03ee1f2c3e78c510f9a313c05e8bb10e2e2704120800d01fa2f2c69441f78f961f3c62887cd189e02f45d8871710a62d140928a6f0682170c03787c107c60f540a1814503ea07dc195873b0ebe244c3f0883b09c60e0457c44e3842a1874086938e87031f343e78c4f024a29bc1a085c30f821f2c62880bd17621c5c0a18853168a05140fa83e307aa07dc195873b0ebe244c3f0892b10f20df44e0867507d20f740ee810b05ba09040068bcb025a353c61a86150f3a1dcc1b0888684831f2c3e78c510f9a313c05e8bb10e2e02240458b6d0dbe0a5c17f93b283ef1f3c0928a6f10a62d140a38c3d02861f2c62887cd189e02f45d887170482270433d86750cda0fa41ee82430b4e041c387800d00ce07dc57c808903ba) (ReplayFast.packedGroup 6 0x31441c1861d0f9a313c3e0867b0cea19b41f483e307aa1c542dd829304122d140cf8c450c0617fc3b9850b0f3a24bc3f188dd0a8a042c08780da85271f343e78c4f0b761f2c628871501ae03540a183830c3a084c05e87c10cfe19ec33a83e907c60a4c53781950216072c41e88410fc61f9c46e89330a8e1e841fa84b1052e0bfc2438cb2852716ec1098341021e096e0c38b61039507e60558cd682c30cdc1d083ca824b1c9434540db832a29ba06bc45701aa050c05e87cf0f9619b41f483e307aa08245a280d7188a067c31c8c9d01b629bc0a281f5024a04345d881611aae1acc3c58785057e4d2a0b0c7cb0f9e31441ee83d50ee61de45fb82bf06d504963e687cf189e0d042e187cb18a20e0c30e8213017a1f0433f83e907ce072c41d87e1104623b40c38665005e037c9ae40db8f9e0f5433680d502860fa41048b450c72067c3e58c5107061874109867b07c60f740ca810b02ba072c6a788390fd6239c2f687730ef22fdc9c1836a81af03540a187cb0f9e31441c1861d042602f43e0867f0cf619d41f483e301ae04945378195021605740e58d4f10820bfc3f389330f42036c9d3412581ae1f3c1ea866d01aa050c1f48209168a1f2c62887cd189e19ec33a8147028a30f40fa812502c230d428b86010b4e1acc3a6878682c30d042e183830c3a084c3e687cb0f820f8c1ea852f0e2a043c6a781cb19ca1ce4174883b03f20caa092c0d50f9e0f54336814307d208245a28145028e1f3462785c301ae17643e58c51070618741098357024a07ec61a8715021e353c0e58ce50e720ba441e8d3b0fc64a4446e854481af1f3c1ea866d01aa050c1f48209168a0f740f4819d17ee035c61a825b14de043c0b0425b8f9e035c61a83d50cda03540a183e904122d140ce8bf703d219ec1f183dd032a042c0b0c51902c1035e3e783d50cda03540a183e904122d140ce8bf7024a19ec1f181fb14de06543e783d50cda03540a183e904122d140ce8bf7024a07ec53781e502ba035c035846905fe336a06bc0d70f9e270400641fb8f9e0f5433680d502860fa41048b45138219ec0a38145187a07d428b85a70e9a1a2a06bc7cf07aa19b406a814307d208245a2819d17ee07a43e58c51070618743e68c4f0f8219ec1ee80d706d61dcc2fd81090216058461a812f02522ec453787170676170c0a3879d187a24ac2d381f98fc21cec489875e82c31f2c3e78c510706187410980bd0f9a313c3e0867f07d20f9c38a85bb0f3a24ac49789330fc21f8c3f3882311da237442086650a8e4e3c241829708c630b427484e513f2303c07d8bc9009600bc5ad8a6f067e061a06bc1430f9e19ec1f483e3058a03fc0fa819501ad04961ee83d50d660db206dc3830c3a1f0433a866d0e264f0c94240d7828a29ba06ac0d726fa1f3c3e58c510f9a313c1c180d50fc224ac30e87c101ae1ad43d08715186a1c4c6428bb101b602f44e0867b0cea100c9d493ad0ae1035e06d80d701aa1f8446d87cb0f9e314430e80bd0f9a313c33f867507ce0f7409284b507ea100c61a87150b76151c0878a6f009e09cc1134125852e02f41f383dd02c204946574161817a1f3c1f383dd00f209cc5b6412584e6300206dc0d50fc224ac46d87cb0f9e31441c1861d017a27043e68c4f0f8219fc33a8c0f0b7e036c61a87150f421ad420484b5052e0fdc6008dd10a8e1ce4110816081b703543f0892b10f21f2c3e78c51070618743e68c4f0f82036c0b0812517621c5c19d879d05b60ad43b987cf07ba0f541b58bf706c234da0b0c0bd0f9e1f3462786a718ba32b2092c0db021603543f0892b10b21f2c3e78c510706187405e87c10cfe19d41108b6d02c2049438992790f3a1e8435a8c01052e12d42a987730f961f3c62886750cda0f741ea836917ee1de466041258f9e270433d867507c60f742b882f50ad6101c0838125001905863e587cf18a20e0c05e867f07d20f9c07b89f900e60a5412d41258f961f3c62883830c3a02f43e0867f0cea19b41ee83d500d612cc35a86d90f3e1aac301836d277d036e06b80d50fc221e441d87cb0f9e31441c1861d042602f44e087cd189e19fc1f483e707ba0f549c781cb024a2ec406d89f901ee058438981f905ca04bc00680b506ce0a4c5a241f98f9a19ec33a83e307ba338417a856b0516166c18e875482c3035c33f83e707d202f43e787cb18a2187410980d50fc220ec9c787cd189e0e0c43c81251762036c4fc80f7125627043e087a10d6a05841108b150d4e04bc68441618f961f3c628838301aa1f84495861d0f821e8435a87cd189e21e40928bb1017a270433f867507ce0f8c1ee83d518020a5c259806b001a04bc67640db8f9e034403980db16d9049638b833b05bd036e110805481af03543f0883b0f961f3c628861d042602f43e68c4f0cfe0fa41f380fb13f2035c61a81610e261c5c5d880db271e01cc5b6822103f2303c6138135024907e605e87cf0cfe0f9c1f480fb13f21f2c628861d042603543f0883b02c21c4c3e68c4f0e2e2ec406d938f00ea0a5c06b8c350cf64bca06dc7cf01ae30d433f83e707d202f407d89f9118220ec3e58c510c3a19ec33a83e30216036c0cc857114de0fd4201829700ea13bc0fc848e82c31f3c06a87e101ae30d433f83e707d202f407d89f9125620ec3e58c51070618743e0867b07c6)) (q (ReplayFast.packedGroup 6 0x2bf2097d3870019049e17f810b0e261f2c3e68c53138602f41f4866d07aa01bc0468093012a27f457e829d09ea17b424d800d020203fc07e8209168e07d437e812f18721ccc2dd812714e60d04935802f276904be07e80ff020207d439d80bd09ea0a7408587cb0f9a314c3e0812f02522ecc539833b06f6170c62f875e8d4f1cc49d6872e8bdb17b417f41c9842e02ac32080e50ffe201449c8903108a20fc0ff83bb039117b63e687cb0cfe19d413782f3095e159439c403d96be00f460841f58f961f34629867b0cda0f8c1ea85a7065630fc0fa8743029e34b2149c61d271e0a4c3d045b58b3205ca0aec7cf0f96057414b43bf817a1f2c35c807315f90e061f78443080d0b0630e83830f42072c149c93303ef23d442041258dfa1a2a05bc0b707ba0f5493c836681ab035457b8acd03562a2a06ac3bf1652067c5f940bf995a352c0de8d08816f19d405b83ef0f9a1f2c33680bf024a180438080d50e5d049605f8675016e0fbc3e687cb0cda1bfc3c386b30e5e17fc06ac51d001902fe06a9279017d03563e586ff0f1102fe33a83dd07d2077c1f7867f07ce0f5405f816117e6035407b936913e22ca40cf8c9d197a01cc03a80d3015602a4160829718de2f7414982730d9a0a2435a8d69099e04940fb40d582c22fcc33a83dd07d2077c05f80b70cf619b41f183d50702355c2da80d51a8617946a382db032a082468c8a41165205140a381f5266e2faa2dac3ef0f9a1f2c33f867509a211c423b86850d5a108439784bf880612d21c0c0a10f962ff41c1861d17e61c4c20680bd0f8219b41f483d5033e2ca410482db0702383c3ce85e70bc224a46fe87eb09a223245ee84e7097d0e061f785eb0bd237c465484d1037a11dc9cc8d0485b70fbc082870124c9058669b8da906c235da05fc7cb15fa2bdc56687791b5102de389867507d20f9c1ee83d503be0b6c03580b704e649e41b385e301ae16d42f68293017e058457b8acd151606ac69b416187ba0f9c13983d524f20d9c2f180d704ba2fcc5948161033e4f0c6a58381087117b63e782750dd516d61ee83d506ce01ac2f180d701421f2c06080c3052616d457e8a8b15ee2b343bc81ab1aad035e3e580d68bc71f2c33a866d0c0617fc355870b0f0d16d61ee83d506ce1ad412e82130f961f045fe8bf3165218741c187a10c720e9c0cf8519926a07fc162c7e9109909761df8d3682c32fcc594819f1a86351c2f28d56816f0b6c03580d5014219d41ee83e903be1c4c1f787cf0f9a1f2c33f866d07aa0b14342872f08d61ad436f86ab2692180c1b68421084602dc06080c3052609741608ca5017a1f343e587c10cf60fa41f18161033201cc4fd89fd13e6274435085bf18510b063e58b71160a2dac1608b6482c3084c05e82910f9a1f2c3e0867b07d20f8c0178053032a059c0fa851909ea01cc0738b7116de201c1c192ef02c1146605e87cd0f961f044fd89fd13e60cdc35085bf273d11ae03583ef0cfe19d41f483e709660a5c12d8c0101f602dc6fb8caf084211fc2218dca858b01ac33a83dd07d2077c33f846b0966096c05b82c488d71f3c3e586d885b719d41ee83e903be19fc1f380f705b601b412d846508d60b1212dc7cf0f960a5c36f8c0104b5097605e87cb15fa277c54e8a9b053a1ae428c89310fca216c12e45198f962bf43e086750cda1e843cd860f0ee6180c57b44e58886015221cc0bd0f9a2fec3518b4e877f06940ce8b4287430d8494843818cfe19d425882ff044223f216dc7cf0f960f9c1ee806d04e61ab436b846505890a4e1498aa4858b1f3c37242938f962df45bc939516ed096e1f383dd195e09cc12d89df00f227aa12dc07500ee2a720fbc6750cfe12cc25893c307ba0fa406a81e10e260fbc3e687cb0cf619b41f183d50e722d44204872f0442110c37f8703033217f41b481f704b6314c61b89fb16ba29c430e83830b7a043c01c833d03f5096e1f483e30cf6066405e87cb0f820b142e1834104b627f414989e8858b02f43e587c114be289c53985bb067e0a4e351939e84b702f43e58abd16b22d545af8b4f0ef2043c68b41f7817a1f3457d8a9113be2af450a40d58f9a1f2c33f867505fe12c42b28c78817b1f3c33a83e907ba02f406a81df15f1036e221805281af1aac3c540d5817a1f2c3e78c510f9a313c33f83e907ce0f8c1ee83d501aa050c06d80fb25fa27e453780d7052e01d4632817d0072325c5ad82ff19661c5c5d8822102bb1b7c6008cae81af1f343e78c4f07ce0f541ee83e301aa050c06d92fd14de19fc1f480bd01f627e406b87cb18a2057438a8717186a2ec49a48c0f184e00ec0fb8c6482bb057433f80bd01ae1f3c1f383d507ba0f8c06a814301b64bf453783e901f627e40dd8c89196605f401d803900e6343c6078b5b16da4d24110814082bb19fc05e80d70cea12c425986b50f9a1f3c62783e707aa0f741f180d50286036c97e8a6f0682170c1f480fb13f21f2c62883830c3a084c3e0867b0cda1c4c9e187a112561f8447689130ebe1cec2d38c3d0afe16046548c7f01be199206dc7cf005e036c61a815d1a6d07ee109825a82bb035c06a8143017a1f3c33f867b0cea19b41f483e307aa08245a2819d033e2fdc62286030bfe1e0c3c081fb14de06540ae92810aaa32cc6e88dfb096211fc14b40db81ae03540a187cb0f9e) (q (ReplayFast.packedGroup 6 0x1a8460886a316be01344fe804f14e619fc33d844b053600bc1f4867507ba01bc1df810b03c22bf4039810d16e208845d943bf80de02f427a87cb0f9a314c53985c30682085401f87c1030e20a447a89050de24e2c57e83bf00ea2dc4615822108062ecc3a68c390e32343a3a6d38b02811cce0ef8afc8cbb2bf40868bb289cf043c30b885088f700bc01f87cb0f9a314c05e83e90cfe19ec33a83e70cba196c27a84ed13fa30ac07b804d0096024c048806f16be29cc5b88afd067e0dfc428810f0e990bfe23d829b017a1f2c3e083e90cfe19ec33683e708960bfc37984f509ce13b44fe8c2f185603dc24d84e085ff11ec14d802f0f961f346298901120e240c44b885705fe29cc0278b5f048f0cfc12342ff904e246462d8de30f961f3462987c10cf619b41a085c30ec2061439d858302860bfa14dc0bd0f960a6c14e8b5f009a27f223dc02f007e1f2c3e68c53017a1f0460884f10b7e1d6c23d8a730312384c684853b087a22bc47a89050de6498c14e8b5f009227f229dc03f0f9619ec33a83f50a7e1cca23dc7cb0f9a314c3e08341182216fc017875b028608540c280bd09e220ac44b88f707d219b41ea847b0cca14ec3aec20b168d14ee66a81ed1a9511ee05e87cb182213c401787cd18a616fc0a18215068206144158897116210f41fa87c1105223d448d876302f600fc4e183e90cfe19ec33a83e70a7630e42b880fd00a6003407b808700d230ac23d8df28eb71f2c33683d507d208345a38cd51a4a07946a5474d82161cce2b88c388deb1f3c37545e191ea201a245c29d09ea039219bc20d03e62d1a17fc5ab187d049e3e58a7313860fa433d867507ba077457e810f187215a40828599001a24440b9403f824e0fa433a83dd03ba00fa05bcabd16bd00fe3e581270f9a314c4e180bd07d219fc33d83e707c600fc19b819908aa29cc608926b0d4227b44fe8d0905fe320c05b80f902fa019c692810500190cde01f87cb0dea2ecc57e82130e261f3462989c3017a1f0433f867b07c60f5401783370682170c24586a10d4630445af844b009a02dc4fe806f053a13d407487ff100e201449c88f51206218448d88270ebe061439d81430bc200344888b47028e051461f8bcd24c20cbc11a8c2f045a2df405583a704f117860038221012d122e3e587cd18a60cdc2e18341005e00fc57e8213024e1c4c4e187c107d219b41ea8d0905fe1d8c087891b187223d441481850286122c2c0800d0a3a08246a58c4b033e2d1a2c0c7cb1222019c5a389f51a95122e3e58afd024e02fa19bc02f007e1f2c57e8213024e1c4c3e68c53017a1f041f4867f0cf60f8c5398195066e112c025804f016e27f45af806f053a13d4351833f01d20bfc403859911ea30fc48d8bbe866f0fa41f181270cf61f2c5398195005e00fc37a8afd0e261f3462980bd0f82304435085bf1a12372400c82ff0e020414397852f066e2d7c14d833f0ec624644818855048d0cde68487cb14e6270c024800d13fa01646a580bf00d2244403381211be62d1c66a880b033e02ac48f88b308c10bfe3e5867b0cea15a417f8c38807f1f2c37a8bb315fa084c09387130f9a314c05e87c107d219ec1f183f52786122c60884f10d4216fc6848e01007e00bc3a6843d077a0f1419b833f0682229c45788ab179a2d7c539893911ea245c0248195108a246c40189fd0286059c0b1875b01d230fc5a381bd0aee07f201fc0bd0f961f3462986a11c020fa433f867b0cea19b41f383e30332320c539803f00762d7c4fe822101f62f1c24d85759be617fc6a585e71895122e9e183f50f961bd45d98afd0426049c38987cd18a602f43e083e90cfe19ec33a866d07c615d40cc845314e602dc1a085c300de16046158bc709da186c1108b5f0d4638043b18913122a24b448b88c111de122c3328d4b08ae17842ff8c4a8b034f0c09387cd0f9619d43368403093630e4397810f0dfe341468b8cff0bfa179462545758f961f346298575067e0d045af804f14e515d6221802f2786049c38987cb0f9a314c05e87c10cf619b43ae8a730b8615d43518b5f009a27f414e84f50f021d7c39d85a3187e160461584031872043c682873319f51606109861b00ea03a44048805112e240c47b88270cca16040c24781817a13d414e87cb0f9a314c2e18213122a246c48b88f5100620a4074818700ea043c6158403187115d63e587cd18a61d7453985c3088600bc9e18213024e1c4c05e87c10cf619b46848e010ec6043c48a891b1872245c47a840311de20a4615818509da186c0a185750b4a30fa3aec443005e4f0c10987130f961f3462980bd0f82012c02789fd16be0a7427a86a31c02378c3998e170eba1bf448a872f122e100c4018c2b00ea03a2399c7cb0cf619b439d857b0b4630fa37ac7cb15fa049c38987cd18a602f43e083e90cf60f8c168833b11fa0fd437a8a73033200bc3a6873318211d3627886a10b7e22b2399c12707d20f8c33d8199009e08a237ac7cd0f96049c62980bd021a1a6468446a7821e077457e42ff9a12372429a8e0084bb3804692857d187d04be60886a11b25049e957812727060bfc3e589c30f9a0fa433f86750cda0f546da85570aca12c412e86a70dfa1bd40978b468deb1f2c4e181f50bdb03f4006425d8f960fa433a866d07ba0f54035846906ce082c0ef8bfd04ba) (ReplayFast.packedGroup 6 0x2f41f4867f0cea19b41f3803d016e03e44fe812703f203f400681c718221a8466a80d3195a02fc03485751c01071e0e382470f96270c01e81f901fa0034093867f07ce0fa405b80f913fa1f3462980bd0cf60f8c22a825516be08a411386a3026a335420580d3011a32b20e3c67f07d202dc0e3867b0cda0f5422a82ff083a082c12387cb138600f40fc80fd001a049c33f83e707d202dc07c89fd007e1f3462980bd168e05e4192828b01a602a45be823516be08a411386a3026a32b4046840a85ff071c12381f90f9619fc1f383e9016e03e44fe803f0f9a314c4e18c2f084a05942d08b4701560a2e66d8cd50eb23372123c7cb007a07e407e81270cfe0f9c1f480b701f227f40e3866d07aa29cc01d803918222d7c123828b083a1bd411a820b02e10a2e07e83e90cda0f54105817284b7100c110825a848f1f2c33f83e707d202dc07c89fd024e00e45af83e304a907e609387cb0cfe0f9c1f480b701f227f410b803d0216071c206867b0cda0f8c1ea8197041a29cc5a3803b007230445af81f3083a30bc37a80ab197205149b28bcc83e71f2c3e68c530b860d0401f8c3f028e18f46948183104224e447085870eb23492093c0b7038e1f2c3e68c5307d219ec1f181f3032e29cc2e18341024d07ce01f8c890f961f3462980bd07ce0f8c64186a30eb22d7c64682550b422d4a093c0bd0f9619fc1f383e9016e03e44fe84f5053a00f408587cd18a605ec9da81270d421a8c9358c11077e2d7a093cc83016f00f408587cb0f9a314c05e802f016e0a6c093804d00962d7c53986a3067e091c10a85c3111e061a093c0b7038e110c23d829b005e00f408587cb0f9a314c05e87c113fa085c09386a316be013c53983410b86061c9da882911ea2414378806f0f9619fc33a86b5271612d457e80751855049e3e589fd042e02dc0e3844308f60a6c017803d02161f3462980bd0f821bcc48089071206225c4138857048e2d7c0278a7306822f1205bc02f038e103401f87cb0f9a314c05e87c1182213c435085bf0876384c45788f5120a02dc4fe829d0de502de3e58c11007a270c1f4867f07ce03dc05f8127016d02fe0e387cb138602fc21141278812101c0438093275a08aa05bc0bd0f961f3462986a1007e19ec33a8dc90ace02dc61c40bf838e02f43e587cd18a63044350803d138604042cc800d0b02349205bc0bd0f961f3462986a113860fdc2998c2b1c02021c963403d838e00fc3e587cd18a6270c05e83e90cfe19ec33a83e707c60f7401e89fd01f203dc05b8c110d42384c0f98409080e15ac0438093001a4ee411540b7807e1f2c3e68c53017a110c02681f3177a2d7a01ec1c7007e1f2c3e68c53017a0fa433d867507ba00f405b81e115fa02fc221857103e630e47098d0f19660464351807317662d7c1108b70817f1f2c1ee867507d200f405b81e115fa02f43e68c5318221a8405f40b7805e02f427a829d042e071c20687cb0f9a314c03780e91012201444b890311ee22c441380b718221a842df843a816f00bc0e3803f0f961f3462980bd0f820fa433d86750cda0f542218571187216ec05b81f319b6384c6e886a30a7a2d7c332804f14e6049c1a08337030907ce3e587cd18a600fc33d86750ae230e405b83e307ba14dc29d87191b8a37245d9875905ea37543879270816f343c67b828b0a660724682403d838e1f2c1f4867b07c60664539803d016e31ac01c8b5f03e300fc68787cb0f9a314c33d867507ce0f8c1ee828b04aa090c17a8bb30e3230e42b581c98e0e49c205bc7cb00de072460883e907c619ec0cc8a7301a200fc3e68c53017a19d40f98afd021e30e42b881f1016d07263e583e907c619ec0cc8a73007e1f3462980bd007610dc644853b18d500f63e583e907c619ec0cc8a73007e02f433a83dd03c207e457e810f021a30e45d98571039201cc03a8b7118560884201803c83930fd43e587cd18a602f46328437007230445af8403044205720e3c67f038e19ec22981c90f9619fc1f383e9038e03e44fe87cd18a602f460886a119aa320c0698cac83f3325c63580d3196d07263e583e90cda0f543ae81f90cfe0f9c1f481c701f21f2c33d81c90d7611344f68c1083930bfc08587cb03f22bf403780bd0cfe0f9c1f481c701f227f427a829d0f9e19d433684e1185e07240cf819d18962ff430187830dc91aee24d843d80d2026217fc7cb03f22bf4037867f07ce0fa40e380f913fa1f3462980bd0cf60f8c0cc8a7305fe0fd421b8453182110de2e184f5053a085c350803b01d210f4404889711610bfe3e583e907c619ec0cc8a73007e19fc33a844d0ae2304461c803b021e31aa0fcc7cb13860bfc21b8b4703f2003221bc3e926d10bfe17f887f017a1f2c3e68c5318221a8407e875a83f31f2c33f83e707d2071c07c89fd017a1f3c33680690112022c2708b710dbe30ac61786bb03f10bfe33f81c70cf6114a0f9c3e90cea0f7421b41c78f961f3462980bd07d219fc33d867507ba00bc17f86a10d4630445af829b0896013c0268a7313fa08541a085c309ea1d3407493b5100e2024402810b11ea225c481889311ee209c0c281c703ba07c63e58afd021e043461c8bb30806088404f41c78f9619b41ea83e9028608345a3810b0f8219d41ee8c9303c207c40f98afd0796071c332474d8f9602f43e68c5305fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1eea3dec7c30f791ee63e187b881c7085c071475f8f8e1d7a3cdc7c50f3503a610b80e881cb085c07246ef8f921bba0c3c215030d060e10a8182830b08540c2479d8f8a1e723d0c7c50f411e663e287988f3f1f143cf46f18f921bc2412c89710c9207e44b885e903b225c421481391ea2392408c8f510951e5e44487968f1722243c5480f911221d2405c889106d2026444881e900f222440947f991121fe23f9c8890fe5201647488348ffb23a440e47f791d220423f7c90311851fae48188628fd3240c42d47e7922e238a3f2c91711b91f8e48b88808fc324b446047df91f620ca3ebc8fb101d1f4e48787f6853f248414f47d192421fba3e0c91f1211199647b86648f6f23c433247b591de19923d9c8ed0cc91ec647586648797224c1e547af91220f2a14fc867053d1e5e434829e800b1f44002478b8fbe00123c4c7d300091e0e1f6926883fb08440fe41ff842207fa073c21701cd080610882008537191c14d42478f96091a3c0c7cd26190cde10f833684b7087c12d407987e201e2093c37d024d122e10b848a8ee31f249d7476f87e636f23b6c3ed268d1dae2e6934e8ebb086c9b840fb843e03ea07ac21f01e903ce10f80f281f3087c07c440787da101a07bc21f01ed076e10d81da83b3086c0ec41df8436077a239c3f108e5083610c820c84130864104452987e614a2293c3f30a4d14961f98524880b0fb4202442387de108a210c3ef084114ae1f9852a8a5b0fcc296446f87e211ba23bc3f108ed066610e8198832708740c94195843a0652238c3f108e111d61f884748eb71f2c3db474d8f9a1dc2399c7cd0edd1c663e6876c8deb1f343b5420b8432082a379c7cb0f691b7e3e587b28d4f1f2c3d8467b8f961eba01fc21d007d1976312935e8b7f0e4c99245bb8796199499788948b03222c1e545758796225c44a453b89ba235a28ec06701d6026a1f4c06107d1146e49c886088f71f3433d866d08f514663eb800489e31a5c6f740bf8f9602fa276c357252111ee38492670ea111ae47d892488a31f3405e8c490d462d62227c7cf0f9602f4621877717d9113628a806511a910ee03285eb08c110de3bf92b70a2900f63bd8779007910963e5829717b21dd45eb440b96c61ddc5b443e983ca008c059800524f61ff21dfc213021e0cf40c3433f80760a5403993b4866f0aac07b42ff889e19e4228429b89ee4d0a145c4ff0c421a0a12ec7c90de5096e28380f6848f1cb431487b284831f2c1a787290ed9078610d81e083f30aac13941f587061e7a0b3c60f0f8a18e410883790ef206ac1ce85190f3d00fe0b38347007d07ce333866b096507c62e3864b09f21a0a0eec6a90dd9071e0d58779056e447a0cbc6d50815057610b80750c36073a097c21306fe01cc0e741278f8a185438d87a081af1c041f981010aae14aa05bc3410b8619949ad818280f301a4238403f8b96065201ec079007e00f403387cb13860fa433a866d07ba0f5400680ff01fa04041b3820917fa2d1c0b081f50e0a1e1c3c486b30bfd00fe3e5803d00ce270c43f8afd007e003203cc6750cfe02dc03c84b509621ab401e806b0f96270c1f4866d07ba0f54006938b15fa00fc07f80fd02020d9c1048bfd168e05840fa80bf8e0a1e1a01fc0b7007e1f2c4e1867b0cea0f8c1ee8571187202fc08c810f176629cc68582f4817f1f2c01f867b016e19d42b88c390f9a314c1f183dd1a1e33dc38c853317664ee468240798f960fa433a83e707ba30ac9be827316e2057403c8732816f00f405087cb0f9a314c05e83e90cfe19ec33a83dd017e02dc61c85bb01ae1a843518c1116be114c026804f005e0a6c4fe8a73042e13d40738341100a240c413818702161a9a06bc0d7017e1f2c4e18de3024e3424097800c824f1f2c05b8c390f9a314c01f8e130e322ecc06b89c307c60f74085853705ea4aa470040b781ae02fc3e589c3024e00346f187cb016e3424097c0fd0202387c12e40b7807e384c3e5867b0cea0f8c1ee810b0ad6041c05b412781ae02fc01e80a1007e1f2c3e68c53138602f433f867b0cea1a843518c1116be114c201804d005e0a6c0278c2b001a27f453984ed042e0d042e180e71012201444b890311ee209c0c3810b0ad6146c28e8c3f189618349b640d7817e00f405087cb0f9a314c05e83e90cfe19ec33a83dd00ce077c57e82131b261a843518c1116be114c026802f0536013c4fe8a7309ea0d042e180e7100a240c41381c7030d02fe05f80bd0f961f340978c52817f00f43e587cd18a6270c05e83e90cea0f9c1ee83d50886364c3518b5f024e02fc934800d00d6077c1b38bfd02c2035c139846a81af178c06b40bf800e0f8c3e583e90cf619b41ea81dd021603f41048197168e29cc10880bf1a41077601f87cb07d219ec33a83e307ba06640f881dd05ea197453941278f961f3462980bd1b261a8c5af8443007e270c1f4867b0cea0f740938007020e03fc685856b03e207745398c39021e2bf2093c44307c60f9c3e587cd18a602f46c986a316be095401e89c307d219fc33d867507ba49a407d81df15fa049c0cc81f114e6071e087810d1872096c5d941278f9e1f2c1f383e307ba0b9496f822b04820c6413986d70d0a0b2a05fc7cb168e00f420683e307aa05140f98bcd083a4a2c06740b785ea36cc16c8bb2807b1f2c3e68c531386) (ReplayFast.packedGroup 6 0x2c7c588814914311a763ba8b288bc7018448f44f180d2126c23943e3850a309a05ec7cf0cfe19b41f180bd0d5e1b94270939b0d1e1a446b040bd87c602f43478dee87c702f427885e303920f8a2f1c0bd09e2383c33a866d0bfa37f434e87cf0f9a1a6c62085e71aad13c621c870518c91396032888a88f71c2c21cc3ef25850f9e39d87ba84871c142d34235849a015a05ec7730d3602f411a87750d3a1f3c3e686750cda180c62042358d361f3c3e687cb0d3a313205fc5730a2901fe6288d871b260f9c629823509ba1aa405f87cf0f9a1f2c34e869b184a1b64663824300c601fa1f3c47926f90f8e3518e18848723fc62f4235924202fa0b0c24d044d02fe6c98c511b0e3194354824307c602fc15a847b17fa1f3c3e583e702c213946d4803d046a4a2421c86d889cb0f8c05f847b0f9e1f343e587510e0e1b646d4803d087308846ce8d8d0f9a1f2c2f2843917de1c5c5f844398f9a1f2c5d58bad18522eba0b0c243056a319435483e3017e05821f3c24307c631442f143e3856a0f741ea8366848731941ee83d508720db41f383e307ba0f5427282431bbe3572272c3e707c60f741ea92e88873319435480bf09e213946288bfd0f9a19d43369397169a10e40e48235048617f46d887551b5a179420e8c5a969b319435488ff18be0fb434587090d1e36aa278cdb9048635c421c84f089cb31442f1803c88f71aa437e845108f61f343e586fd0e5e14bc6c68c1b1aed11ee121843908f501fe1f384ab194a11e412b8c5117fa19fc33683d50512331c27092ad00fe31cc12684e48d471a34710445187e61a2a01ec6a3007910e65fe87cf07ce0f5414486a909ba1b9201ec439007a1142351c7cf0f9a1f2c5ab803d0eea2fd45fc86a316992d5e3e5844f18de1a8c5ab8777169531be3e687cb188e1ddc5f74c6b87ba0f541b64c658d1a368a47fc7cf0f9623fa62fcc510f9e1f2c33f867509621b5a62ec6a90d15316e3e58bd1181a1ddc605493f927e1bc2628cc5118a736043478d9298a31ab4627c7cf099e1b92624c5330a1d3116545850e987b041c2964c3782d2082261ac6630f6530be23c852f1bd130b602d807e98531ddc94c493f969224fa613c24d0471303e355935298031ab403484a108e52ff63e78dec97f71ab42394bf786921cca07ac0f701ea0abc02b4beb83b6077c1c7813c97bb18ac1c481de979b1c3407f82e505992f2e1c9827297930edc1054bc7809e0d440cc4bc5999633343414bbf819e03245dec2a501f5224e13a88929763115433585a696fb0ecc19547f98ff222f25bdc66326812de62bf851096ef3f9c0088e6c96e311f4200845f0a5e17642954b6f85ca27b25b6c24b061608ea5b4c64f04152d9e154827296cb14643ef81b096bf0d4c3c04b5d8412033a5adc38d05420faa5accca9194e0faa5aacd471a8a0faa5a9c6af05061b9a5a8cabd0562101c5a7c5010df52d1e2d18172953b14cc8094925953a226c45b845d096e249446b48dd8e1a0b8446e43038afe0c0a5a2c4fb0841238600f88e0962b4c5c3de4b05886a229a57dc8b708bd2be61a5825495ef0b9c1654acd8ae6235a55ed30505620ab41134aa5803223c442f4a6f8afe29ba54ec3f9084e108c492c57312492a462888a8b884e29ce2b9842294e311e46f44a6f8602239a520c013003a1f52513c47d080121e63ea891f116e21e244cc899057527f615e89fb90e214624fcc4c911f527d61c8875a93e70d2438c49f186020af24f6c1070599243e210890f08450cc62218422865b0cc41e7832c93d71764295852f13d323c420049df803a1e2a4e8c0190f1521e643c845c8bef14142e6844a8be317c42fb868293831a5449cc68d22dd24c62a98de8925b1c2c296492ba4e60ff2492c51111a6233c45b927308ba21e41fc4921884e108248fc8f107f9246600e80110a31245e2308915a59a144a488c6af10cd243e26c85a69213006c7b048898bce2222483d2cd08c1240e46a851086070c0c014815a9203235c21184b7084e49d422e48fd88864ce247dc43f084123de988815a91eb20441e548f1a4e60012477c2f7047e08ea476c24d044523ae3ac871c91d335a412682f1047208ec1d983ea91cf05f4008801d02b2206c28c48e58fb621cc15c48e38f221b0a470c0110f1523761b182cc91b70d1419548c985da4b82461c2d90571230628180f89163175c09e48af85de08aa456c27f1157092411c48a9895237a2453c47d2775225e29983f8912b13ec15886fa90bf11f429a885e91270bdc11e489188c2223e2b9888d896e235a445c5e70842108c25b857311131184966884c910f12dc45b846091030a1411c487f89ba108243dc53705b22e0a43cc42710eb12dc210485b8a6a216a03fc01b01a6003c3ea87d300fd21a6386810306320b3a433c3ed26a5219635783ef26a5218e0c4813a90c323cc4a0485f8032100242dc01910b3144442bd29f0801215638d82ba90a7120422e484d8bce1452425cb490f6d211631086009087084c9b5433f89e60cfa05bc215016d0a4e109829290830dec63e483b8c224caa41bc2132579139e2de84e68583084c160483584264b221dfc5bd077d065e1f6819683eb1f140fa48338f8e3212415c213271d20a61a2928a8ec71f1c3b147618f8e1d820e6c2130399072e10981ca839f084c0e747bb8f86)) (q (ReplayFast.packedGroup 6 0x85c10889d3009629ea970c6450b494b7610a82110afa0552969c34d026a17440cc4095812a0782964c34f0e561d32963c2ab01f54af6030878aa56f15642af83eaa55b126423a52a5864a33ea444c06511114a6621184f911ad4a2e00081e502a54a2638286ab0f1d4a166de85e9260d1e3635586ff0f461e32642c26f1b8a12ac36d8c850db94a061f993a4a4f715546f45279917a1182938c52f027d49ae1ff889d25264982696c621267213fc696526785ce1c0c39b5265893611c265cc3ad045632e4114526388824ce2930c5350a25447e2cb88d69c431ac423b4e1f8a264adc3be4e1b97f6191c23a4e159ada1a4470a4d678d0219dc2578d669c331a3c6554d67843e086c04c4bfd87c208641e9821d02e22ff40b94d5f9ace37843488d5e9acf1a3c34b8d669c2f0b9c1144c498a6636346244d238d26348a709c57f252138462b98172992f000c64b4e0f8f261f7243dc2fd10f538362be82fd2521382610f82190191380610f82191bfb13440644dfb899e11ca6f9cdfb198a37cc02c8d3500ba328c10f821b0432026423180c89bf7018469a45b58432087408285b49bef1a5c69e4df39b0a019469a4df19afe10b46384def9aca1a5c6ee4de5839607f441cd2a510712f1633e866f0d0219dc5e2853519a1354669e86931aa12d6e6db8a3687770eec1de8b5b039d378e1ed83d306d9377e1c1879c9bab135c0644c1b983621ca6e8c70d06c61e1a6e5c34b068608ea6e4c685071a0e4436e40338fee227c3ed812100660ffa6e2c26f045536f62f485149b73014402b8507066d36d61a1822884bb0a7427a825c8b5b0d042e181851c1a039a2d4c5ad0cd216a26d9c3ed07de36c6340867d089532de1a293588ebf0d043af4595820e1c3c65b82cf25a60ec410585951b6132de3878107076a32dc1058db18c9214b26d6c5e90a250b8e342823d04760b2c16783af05460d2c17183709b5717342e284229b53181430186471b47164446b4d9d8eae1d442c6874c9b2f09b4133837084cb099413583709b2714446c6d29f07fd361e26584db03e20fac2208422848f0e44123441d871e025a204c06b09a211ca0f8c3ef083a07c4203862708112d169828b450df5360621088d70b8e11526bbc7a30f0d35c635992f6832f065c39c4d6f8d62135c2394d61863e08f26aec57d0a21355e40388a09aa70c8411e4d4f868e08ea6a5c4550845351e31186f29a8b10ac1fe4c978a66325a6a1c101027534fe2e985cf081134ee9c2878f0dfe1d6a69bc6e50dda34c615386fa9a5b19141f585c70b8a10220f8c1f10c9610242e283ea9a5337a423a84070b9a191c30f84f907d5349e21088d7199b19146664d258c9a2f22690c7930e3d34662f289169a2f30d43ce41e18c5e0782689c8070245343e31581e09a1708ac1a582269a13094c1144d05901622f267fc24d19c933ee142823c99ef189c1f54b6b85de2daa672c227071a08a2670c5a102e9337e024819899bb1d443ab8cdb8b921d323f9c7f31141335e0be804699ab0ac411c4ccd8b8e0a2a665d2cd0a29331e5fb87490d15330644d88b726fd32f624b844107d532e61a28cae996f0ed40b7864d041932ce32786ec995f0aa41c38370995b201c46c4ca98a0a114a64ec21f043a3272652c1bd18d12eae10c821d1755327612680509933086c10e80ff25b9325e2008c93a53e144a646c21b043a03fc09d4a57843e086410e8a57139602ac50f4c898e1e14a2642c3910d9e091c6f44c838db21b6c1c8862d0dbd31fe08085551bd24ce4294852b089219141454c7d8c9a081a44ac6e70dda225411c4c798bf611d2639c3b10c920822637c2e7059131ae38682ca98cb0e4c9aa434986921d324f9c74b13e5317e2e4873298b70e341c383d7079a0cac4f685a698a70d4c3a64c51821a16dc0c1425fa652097a627c0cd189b19340b783b504112fee24c8bfa988f0e5436a86f29887175c1aa819898830acc07d4c298b8e17540ba4c258bae06525b5c1d102712d862d088d696b72d840c14b038bae1d32580c5fb0e1611d4003852a94eb12ac20348e9813a026415580f8911f19c40e9855110b304fc09d834d25ad02ce01187fb262202cc447815a807b00f45ad4683807a23a22f8c03d0be10a2e01e828a83e300f40f8467f807a4cd21f5c03d0d050dc601e83ea86df0dbc1e68370807b00f433f8685189e314a3e7cbf916811f361b08bf08f97067c565467f807a19d61f8866d8d621a2a227c89f121510e6126823a884b190c1d5936088170eac3de43dd9232206c0a943d58a66216214bd3150f79072656e8b31033a2f5a0bfca7516060694580403d98a619d4336803d02fe11ec2ff417f98a61f2c1ee83d5270a01fc1b3403d807a36a205ec17f0b7501fe3868438807b314c01e81c918ca364a01ecd9300fe365c05e86750ee619b42fe8d8700fe1f343e5867f1b1a1794635803d089e316c21287930d6e1ae46ce8297095e100c39c822108162daa212c7cf0f9a1f2c2124c1f802200749bc40bf88c212dc05f88d68a1f223c2874c1b913e0ffa5fec5a106512fe65f8819d15e92fd62cc852c884b311c34c8c42852f1f2c14b8c230eee10925d6c699183d2eae18c817096af179c2894b4d916e2ca60328460924314cc1ff43a18bd20e8247fc06b019d222e0f2802300c206e4989815a8d47) (q (ReplayFast.packedGroup 6 0x43419c83a5106d12fe10c821f13c2086c53c86810cee01bc03a84bf16314aee10c821f13c21a041f28d3b89ea345a57fc33d0432086c1de8a790c22083c34083e511e61ecc332893325764c7c59993a115fe345e37d8b2295ff0cf410c821b077a29e40d18611043e278498988610cfa0f8414e8aff0e261d3257fc219043e278410d8a7907b619dc6ef8b270eb61c9c3948b1d16120ce41bd931926490ef610f821b067a067c4eb8dd1158e13d410c80d50f860ef431c931310c219f41f0820f07b619dc3de894117f21bcc1b2860f11e6170c5648aff0e992fe61ed86770d5e34ea57fc7131276198c4a0820f0436183c3ce88f306fa16f4553872b15850ef610d821918590cf61de868107ca0cf4982454397b61b845ba440b8c86102a19ec21d077a28fc19e8bef0b860d042a1821b158a087c4f782191642083c14e84f515fe122c1bd837f037e070c5c48b63276a2cfe01c822116952bfe10e8a3f043e27bc10c8b2103d6079c1d383a30b5a2dd45db8af3805e00e465b8b4a89172bcc27a829d0b760f2c0e081c50bc24e7424581e503052bce14e8af2877f0a742e1834107060efc579c1ef03da07a41e585e1273a4c321dfc3830c3a13d414e85c3068216ec33281eb03ce2ccc24581bd016d0cf62a183bd043a28fc10d821f13de086459088610cfa2cfc1df833d06722d2c5c48dd117da035427a864318a6087451f821b158a0864590820f0e261cac3948be117f2185c2de8d168a870ef434083e50f924c121dfc3bd26562cfc2a1821d147e086c562821f13de086459088610cfa0f8410783cb26824e743318aff169600e41df8be115e61d3257fc3bd26562cfc2a1821f13de21846e88aff09ea2fb2995c2191642086c616c3ab01a92cfe10d83bd158a086459083db0cee0dec1c18b8926562fe257fc21d147e086c5628219164219f410783cb26824e743318c5315e62f8430b85bd021e16ec0f4818295eb4e742f085c126312bce389872717f218743ce4543843e27bc14e8dd117d90ef6430821f0432083c10d8a2115e606741bb89e7077a194c32f86590b7a170c59b8b3f0966035435c872d0a8615d2396c67d04320cf419c8aff161e1cac62946b98cfa0f8410c8943126a1eec39d87190e261c9c39644b38432086c35c43bd84322bcc0ce886104360ef457f80d514420cf410f8219033a279c14c803906ee083c3e1839f15ea15d41e581bd1286178407486550f790ef610c8af3033a087c4f38a2110c2083c10d83db0cee30b425983bd066a0d0419c8b13167e2c3c6e88b3d09ea0354994873b0e962cec31d87bb128223cc97e932b8e521d6a994c67d07c21cca259c219043612cc35cc39f01a912ce579819d043e08644f384b30a870a742a144b395e60674616821906ee218433e820f0aea24d42598b0f0d722cfc62987130e524bf4396c79d16811ae6579819d043212cc5878a21043e279c1078c2d06ee28dc6db83cb0bc24c646e88b3d03ee15d446f893503420f6c33b86b90eb61c4c3968b370c2e4c92259c20f15e606746168377146e36dc510810d0966061a992c10f030e05742a38031006a247a35ccaf306ee0674430821904364bf45a081f50f3a1c5c35c8b0f044205fa98cc03b09e637f60c381bd01d130b610c87c90a87374459e44b384322bcc0ce868107ca12cc3e486fb167912ce5798219033a288410f89e70062068401a878b11b200ec596802f021a0b441bb867d041e086c3408575146e0f2c46f8db703ee060c0ae81c909664bcc59b44b382ba087c10c821b0d0219dc10e852f0c2e050409781cf00de30b425a84b3196a0fd40358dfd0a8633e42be851496b74be416f4af580720a645ad818695e7086c5798af50cee0f6c379875b0dfe1abc3c752b98e7a1eea579c21904362a0c1ce8a2106f24c6457983410436087c4ed820f0d020f9437d8af1053a13d495c821b07ca1a0437d869915e14c661bc87c50432086c541839d043e276c51088610cfa0f84107868107ca035437d87330e9a2bc439d8713053a1ee449d89430cc615d43ce83390c2a2ac43f3c72b15cd16163f38584a62f087c10c89e1053a2c8a564c21904362c940cf8ac886cb086410d8364a627086410d821d1406067c50c530d891606f40c1530795e6067459f52fd833a18745a04a218432086c10e8a21033a283a430c67707b61dcc379821f0432086c34083e501aa21a43e589ef10c20a74982486184362b1433b83db0ee61bcc5f8861d07060864590864307561f0c107868107ca21842ba8943257e1cec97e93058df62fb297ec20f043a28fc10f89ef0cfa0f8427a85bb0b861ccc5f7486184322c8432183ab043a28fc10f89ef0f8619f41f0820f066a0d0419c8bb717de2e246e88bed09ea1ccc964873b0e962f8495f8be70b6221826e8c68107ca1bea47ac145066a23d410048698432086c3bd87770f9d1f2e10c821b0eea0d963e58b2686c70c6c38486af0ea20d8c165800b04760d4c9a98dd086c71c2418d86af06c61d443ab834f25fa21a43c283650c8a1a2c1f883f30bfe08f433b827f06e14bf618d87090ea21ca46e8c31b0e123372434c31b0e121d442e482c924da1e1c3c788690e523674970436386c637441c882c8a5df126c2788475081219fc20352e98842235c21385731b252d365a688d29a974a646a54a7b8426) (ReplayFast.packedGroup 6 0x19f41ed867704821ca494486de82bb087c10c8d35025e06744f38377144219f4107821b0d021ebc2ba934107961fa45a48935273a2bd4596815d037e16ec30d81c10c2e07240c384e3166d06fe69a812f033a08641bb825d0d6a19443788af1037e1f3c25f879e837f087c10c8d35025e06744f3837704ba1ad410d86d102fe01cc131415d843e086469a812f033a279c1bb825d0d6a086c27784f503922bc4369817f00e6097a097cd3504ba0f8410f8219041e086c1e9821d132a2c8451f89ef037e07bc1dd8b110f8e170c0ae80d50756190c2458bed0d5204bc5ed86e116ea0494345828f01521c0c3d788f50fd62adc13c822d065104be1078d3504322c8410f89ef043a28fc1dd8b110f8e170c0f781bf0436097406a83ab09162fb4321812f0d6a13a405581c5052a2d8c36887cf0c3a23cc49987a0838b1ebc2dd92fb038a03920aec21d147e0eec58885c30f8e07bc0df821f13de08645908d35041e05745f6829d09ea122c0f581e7074e0e8c2d68b7515e62ada0aec219164234d410d8c2d07762c443e381ef025e06fc10f89ef04ba1ad4107821b039e15d40ae893516c601cc658809f0d9e1f3c1dfc61d0f41073e10e8a3f07762c442e187c7025e06fc10f89ef04322c8469a825d0d6a083c10d829516c6073c36987cf17ae035430e87a109de190c61a43bb8cfa0f843a6825d132a37420f7c12f037e087c4f7821d147e08645908d3504ba1ad4107821b078e0d0419c8b111712035432181ef0e521cac3e78be10c3a16f408787a1052624cc039807511e62d8c0e484f50da62fb20f7c21d147e0d045888335156e19f41a4412f843a28fc33e8713025e0cd41a08ab706922c42097c25d07b619dc38981ef17e21b7c355821d147e265433e812f0216043c5f0856b067f1c2c345412f843e27bc1df8b63052a06fc69a820f067e197c32c812f03ee4cac1e5433f843e27bc1df8b6300e60a5410e8a3f1a6a19f410c821b0d020cfc5e883bb0cb6186c30b93b503922f84271c02f25e50eee10f89ef043a28fc1df8b6300e60a5438981bf04322c8469a867d041e04bc428883d03ee00e46db8b4b0306314c0f38b110f8e0f2a0f7c21f13de0efc5b18073052a087451f8219164234d430e84e31622170c1a081ef021620d40f383ba83df138c588871517c2087451f834103de087c4f783bf16c601cc14a8713037e34d412e86b50cfa19dc2b8840304c62f4457a885c89c71c4c33e83e10e9907be389867d07c22f5c59f821f13de13bc1df8b6300e60a5438981bf043a28fc10c8b211a6a19f433b87150b860d045f081ef021615c41fa931c83df18743e2883503de210a1dfc713043e27bc33e83e1039e1f3c0ae829916961d34588871704422e220aec1cf0f9e087c4f78219164209741df8bed0da62f5c277807502ba4bec07280a90156150a0aec21f13de09740e787cf077e2fb43698bd700ea1b240df821d147e19f41f083db0cee20fc0ae84e30216043c5c482f517c215ac3878450877f1f1410f89ef043a28fc10c8b211a6a19f41f0820f077e2cfe3a68b10839f06fc10f89ef043a28fc12e83db0cee1b4436586d50dbe2fb45eb80750c362cfc41f81cf02164c140868b88a60b26541f083db25b60bd259fc21f13de13d414e825d0d6a070e5a486f0837f34d412e83c107860dfc0e1837b037e0e0c5b18b8917e21b445f68b3f043e27bc27a821d147e19f49da85bd0b862f849648b10967f2d8c5c4821f13de087459f8a3ea5771f942a34e098f4213bc61a4d158436087c4ed8ac51a6a097414a829d15321b445784b1f8d9e1f2a425c4f510961dc206fcd351c124c4c12e878d0e261ad410f8219041e086c10e89d714f218e406a87c325761c9c394814115862a9c30585bd0672044c68a85eb0bd233f42a286ad163e237c98f8c9527421ecc06f8186a577086410d8a79075618e41b287cb0c1e4aec3cc4e0984ba1e343898d350d6a086410d81a5035603543bd8637073e382454483790f364aee14b89289c13086410e821b13fe1c9c394814114fe29dc6fec1131a292cf610c821b1a6a0354541839d14421c4c107835b10d20d84393872915ce2ac419c811326824c3c16e4af18432086c578819d167937469948d3b8d520492588cd3516222fba3e7cd350432086c3e74b858cfa0f841ed86770216043c08682f50ad62e1268bd287253a0012588c21904364c1a55bcd350432086c5db8b11033e2ada665c06908e92fe638385970a592d0e3568b1f80d2128423a425d84ba34d2430c6810cee0fc41f684ae906f31b421a8d488d3b332c22f44bf877a1de43bb8b42877b1a74590433d80ce382212ec67d07c2087c10c820f04360f6c33b821d10c20cf412e81ab034a27fc4e98dd1150a1f2427a83bd01aa2fe41cf86f30f7a2a2449d93150c1e0de433187b10f3a170c389874d150d0ef619e821904362c7a12ec21f04321a041f283bd13c234ec6e8833d262612fc56485c3041e086410d83bd14f2184441b80d50c6e23cc482821f13c22c8c12e8219077a0cf425f8ac90d322c8a57fd3a1166637f225fc83704320ef419e821b257612fc57f8b1f8c6e035241bc219077a1a041f287c91a2d12fe10c83bd043629e419e93130cfa0f842de85b70b822c7458f8b1701aa374498b84bf0e661d34964874b0e4e2c24588836506fa)))) (q (q (ReplayFast.packedGroup 6 0x1e7c1b241c981b234d405b819f0436087c4eb80df26260d043e3825d043213bc56086d315260a5406a83ab0392073a0f6c25d1a6a03640cf81ef043e086c4eb863901be4c4c1a085c30f8e086410781ed09de2b0436783650482098e3ba80d48483067c10d821f13ae083c989863903de07b42778ac10d9e0d943698a9b00720a6435a81cf0f3e079c4978db7030907be10d860f0c1a0d943678ac083db00e414c80dd81ba07ae3328b3301cd073e10f821b13ae1ad4107865b09de2b0436986cf15360d942ba89350f3d02de10c821f13c234d412e821b039e4c5c14a817f0da62c6427780b6839f036410c821b14f2184410f89e101be34d498983410f8e097435a820f01aa072405b84ef09ea13a458c8b2316361b4c36786e102fe0d94583837f0f3e0ea45bd40b79a6a036410c821b01aa072431b8a790c22037c98985c30f8e097435a867d0cde0f8410783db0cee0f4c10e88f3126607d41b286df0d564a243c7870d0e162e1405b81430656169c35141c987b619dc3b986df0f95071601d84f3025f2bfc33240df81b234d433e83e10432037c0cf81a5164a1d3406f8d3501b206940cf8219164a097410c896d1ba1037e06c8d350cfa0f8409780df0e9906fe2d08422825f086410d8ac903562a1a06cc25d0cfa0f8410d812f12ce0364588874d02bb34ec39940d984ba04bc0ae8d3504362b1410f89db053a2bc406c8d150f9e0a5454c86d315ba186427786c905322a3c1478aa3078a0f2410c8a83043a283c4b386b5041e0f4c2e181bf030a050c0a281e9157623cc414893310662ac4161868a837f04bc0ae8d150f9e086c10f89db052a2a6412e8d35158a0a7457886d315ba18641e186b51046198c0f5879e81bb07940f693890309036610d821f13b60a64547828f15460a5454c83e107ca00bc06e80d904aa09bc1428c8e82bb086410d812f15060874507821f13b62b1469a815d038a07940e483c106ea0dcc54c8ab1037e2c442e181cf030a00e41108a8e839f086c09781c504322a0c5628d3501aa07bc0f6839d052e20820e4c219043634d4097815d038a2a0c06a87c303de07b40f28ac5073a0874507867d07c2083c0e482411622073c2c08a37262a36dc3dd81850e7616f438c872715cd09062e18341270107260f7821b025e0864541821f13b6071469a81ed02ba2b141ce821d141e083c01c8a8f03922c443e383410b024c543de80d483df086c0978219150634d40ae8ac5073a0874507820f07b619dc0f741c582ba086c0978ac51a6a0864541839d043a283c10783db0cee07140f7c77306b61b7c38980d50f862cf458885c3068228dc99681ee838b086c0978ac5043a283c10f89db038a00e4547824106ea0dcc54c82211561090610e821b025e283c0ae821f13b6071401c8a8f03922c441a087c7158a0864541839d041e0f2c51b8811265a090412e86ab043604bc562821915060e7410e8a0f1a6a0f8410783d301aa4a243c786430e1a080447a814306562aea120c21d043604bc5078a8f03922c441a085c307b619dc36f871303df1d7c34687628393087410d812f141e097433e8c530f1a1ca43938ab115ce05046fe41c582ba071410d812f158a0864541839d043e276c12e867d07c2083c07385e1039207bc5888719039e09043c68ab118c20dcc1e541ef8436087c09789db038a039c2f0815d158a0864541839d043a283c12e867d0cde0f8410783d30f8e0d042d683cb028605140a3837506e62aec5768a9915620cac2d386cb058611420e4c21b043e04bc4ed81c501ce1ffc98a85e1158a0864541839d043a283c69a873b03922c442d681e90f7603520e4c15d043604bc562821915060e7410781cf03de0f2c1b981c883df086c69a82190f8603520e7c21d043604bc5078339039306fc558415d838a086c0978ac51a6a086454181a7073a087c4ed87cf02ba194430c861503922b9c0f580d5270a073c13180e70ffe07bc98a83e684c7087410d8a0f043e276c01d803500622b4c48f825f880637620f7c1eb043604bc56287cf06f21f1410c8a83073a0874507825d0d6a19f41f0820f1002178433183cb0f360d0438987191621073e097821b04322a0c10f89db01562b8c0548aa31a6a03540f581c5158a097435a86e1081624fc578415d843604bc56287cf043234d40ae81ce83d7086410d8d350f9e04bc0ae8ac4839f086c0978ac506f21f140e2821915060e7410e8a0f1a6a097435a867d07c2083c3cf8929126624d498a857506820ce45888ab101aa190c3dd88f30e7616f43f38718838b086c0978ac504322a0c1ce821d141e087c4ed89671a6a097435a867d041e198432d84ef09ea072457886d30d8e1b3c3e78a9b038a1e7c49a8575066a0d0455d8cc71621071669a8219043605763bb80d4825f34d409781c5039e12cc0ae41cf843e086469a812f033a279c12e821b0f921f145788b410d9e1b44598809f00ea31520e2c21f043234d4097819d13ce0a74578825d04360a540bf86d10f9e4e1425f8da682bb086469a812f033a0ddc510820f04360f6c33b815d0ca619642de85c3166e2c4439680d50aea1ae43b988690e4e1b7a0aec2191a6a04bc0ce8a2104ba1ad410d815d066a0d0419c8b1316222c3c06a81bf0f9e4bf443481f512524c540e2863b16761d2c99441c58f761cec99441bf84ba) (q (ReplayFast.packedGroup 6 0x11f448f483d8436087c04b4835837606da401c38f071a200c1ec838f071a03e404b465d8bca383a2d6c7930ef913ce27985ad1f0d12b632e809c83a712b40e9809c90672234594482b93f60aea414c42d123d208e1908811850608f2401c09d0a06025a24fc3ad06e1125624a849e900313346d147ff847a236c11c47e9875a1f2a223c44708451f9e60d82ba8f9f4b9c1b387cb875e08f23e4c649040d08361db820c8f8f132437b86ea8f6f087410d81388f633eb43468fae8f5f3e743cdc68d1f451e367d4877b8d1e3eb23bcc7791f861a347e047798d261a3c7ea427184e209a41b847718d1e10b472246f1820e1bc23b1c5e709ca144c3afc4271b191cf60e985668e5b324c1ff472b8bce117a393c89d25263572392c68f1f391c667a9868f1ea91c5607f86f186360b2a36ac7931c3d1b2e00c841191b22284288841107fd1b2608382ca8d8f187c31384748d731a8c46c884c8d4701943c546a18d421a543468f888d433e3c332c6911fa9131603484c5092a11ca330c6911f39197e21381be8cb7179c032927e8adf23546d6456d8ade19c42b644f38d2e13ca32cc2bd05ee1d5a329c7790e3d127e24f83ea8ca3180401c463986c217a494b45dd8bb21772303c4cf08e6181669384768bbb11e423a45bb88f2109c48f45ad8d223f022a1c4f31f0d13d646a851289e71a3c7c4442584221092277c06925dd139e1f68d2c89c710fc65e44bf9a5211ca149c383052505fe27b817e896700ac96e448f868a36d2245c4991c35114619c8c5085831f1416040dd8e52037206cc35301b1102e30e8dde88071ab495643e78aca4ce21e5c70f18790f260828bf4878f01a493243c58d6631e21e1c10317550eee3598b00874f1c143ab439d8e0a1d3a1bfc70318dd0dd63878b6e83eb18740fa43658c3a20aa1adc3b3105102561c98094866b173c964432b80d63802182c5d318a50a8e1aa8b02853b0fb469f42978b9227ca131c5091881097e0838c8884bb0d5461242418c5a311a0f7c5d5178d07b6387926c839f1c3c4f641c9802610d41ff41c5872a070e31486f283470fbc345417f89f2101a097c553267103a630386670c09039e13f823c81c30c9411e40df8e061cd206ec391069e1b7c338874c81b3173c3a640d5842a0ce49a040b784de089a039c2a307664d9201cc219043634d406a80df1a6a036401c81a50432087410d81ab13fe0d042e1821f13a61f1c12e86b5041e1dec31b839f00e62a2430783790f3e24cc49a88f30aea13bc27a829514fa2a14369817e80e700e41cf80d90c6e1dec06f8d35034a086410e821b035627fc1a0821f13a61f1c12e820f00e6183453e86cf0daa2a140bf829d06ea2c52039c25d1a6a036401c81a5035601cc1cf86370ef6037c10c821d043627fc2e187c7041e1ec498a92b880e7086c10f821913a613bc27a8a7d0d9e2a1201cc0df0f8e036469a825d0d6a087c10c820f04364c4c2e18341016e1c4c01c819f0c22278406a863700e600ec27981c501ce23cc1e1829512661e840bf86d106c901ce06c8219043634d405b8039033e035431b821f13c2184438980df2626170c3e3820f00e613bc479891b01c101ce06c8d350072067c10c821b04ba02dc4b680d50c6e087c4f081a30c221c4c06f93130682170c3e38b1901ba039c36986c702fe0dfc0398851021a2c24273868b0e4a2c72073c219043e27841078b23262e13d409740dd84322c6458b821f13c2170c33e8681005e00d4018891f01ce11544898403263e2c7408785468073097405b878d1a6a0364989821f0432086c4eb8a790352037401d803500622afc01c860d0c161774560891f04be2b0a01cc0d91a6a086410d8a79043e275c989825d016e03541d586390e26037c1a085c30f8e083c01c80e712362474479857509de13d45608ac70da61b3c54d40e78b86038639e875e8073086c10f89d71a6a036498980dd00722a3410c8a7904ba03541d5863901be170c3e386b5041e0a7414a828f01c22b1c5498a9f0f6223cc3688d6b12660d9441981c881bb086410d8d3504ba02dc06a80d914f218e410f89d70e26037c98983410b861f1c35a820f01ce03a456380dd07860a5454986d30da22b04704836481bb086c1079313043e275c10c8a790c7203a456383ab01ba13bc0e78b1f158103a614e84f501b9039e69a825d016e1e3406c85dd1b4d02de10d80d91a6a02dc0cf931303da18343058ac303de097469a80d903da02dc0cf821b0c1a2b043058ac3043e275c0748ac709ea0a7406f93130682170c35a80e703ca06140e1882683df086c0f78ac081cf087c10d89d709ea0a741a085c30cfa19dc07388030bc236dc48281870ee2042c350857108062afa0f7c21f0436275c33e8681005e00ec9798abe83db087c10d80d91a6a02dc0cf89d701d22b1c31c80df2626170c3e3825d0d6a083c34c884a8393086c06c8d35033e087c4eb81a901be4c4c1a083e107ca00bc01a803104aa32dc3ed822d156e21cc0a282bb060903a610d80d91a6a02dc0cf863901be4c4c2e187c704ba1ad410c820f03de07b454681c90cca1edc4798b330fde24cc14b8a9301d22b04367824104c60d9214bc1ef04361ad436883651066088455340e9843e086c4eb867d0d020a5403b80e9091e00bc01d83f508aa2afa120c1ef0d6a086c36986cf1536) (ReplayFast.packedGroup 6 0x165c23e890100c614ec47a536da21207069b681c0a6cb1a3485941c1820a1a3400c91db08fa01940e0936510f14dbe23e806512011f9e1b087e6a6db041c00587070d164d842cb842311ae0fd434891530dc6309c9b5c74f0ba6352a9b4c00b26894d8623e93609c871e44721531f8d660cfa721c2d10e6d10e623e931f0052008c8aa84391fd6390a9b2d0b31b4247dc98f80291d4645744649364a6c30064085806526c224029b2c161184e0a8434153618b42165c084535d81fa40727edc5e700ca11f44f34dd99bb2040c07f8fdaa50f2d849a580c501c1344e2d0853a9133006c85d909721c610e473548278d22368a3f7c0190a6a4ba425b92648b83479434691de83830b6429f801900ca11f444c8a2713ce22840d28d128067006429f82d9057621cc43587f7113e00cc3e092870242048c1ff84010e3a07042e084eb0682061424687ef104d4d6e61691dea6b34554082908ca6970c942d0934b037d4d3e94f83fca12b402c07e9094a69b1a4463c534b847607bc0bb4d1b800e346c3035349804a4af29a3c0190a6a23029a1c69121b14d0617e88e4a66f1a348d953358d22477a997c0ef06e14cb617e89fca657004c98f53298d1a4052992d1650d1a459a98fc435003a247a44cc0190a7e0b6444c8a26a63b17ac59053198d1a479298bc7a906e14c3e23c85e297db11fc5f6530d8d22483a983c5970a754c1629f9020a5fb018488352f380ca46a2977c69123914b76032885ca59f133c46b52c989b6132c1f552b98b3a136c46b52ad884e1392946c4dd1f0141de83b9140a4f3188c2ff4b1f963e0af24f3c9e7080149de34891e8969b2d345fa526d8bce49b2937c5e700ca1e2c936c8d9117a20ce4268573106549962f38b4d24c144f63c588c0a233167487ec4d911ad430606881bb013141b6299906ca17f43bc85cc691221931167f58f6e8a1f143c22d4aa580c62a9248dcc27115a093448d43f9988a0fe2847c0070811420e23e892481d714ec26e859d01d524ae23e892aa0ff03fc7f845e38046178a471c25711c541ee7f590fca0ef1a4487e506d89ba4ba282fc53b09ba0a1467d8881189e013421050558372053c15e50398fbe06e2495c72b09ca22cc213892a9fe73fcc8ea491b84760a0c1888265123540de00e8e44a0631a348e745dd913e4a542ee840088130cac2045011800e133c3038ff98d0232746c048c191b2228446045dd8bba144a7f9c69122a53fae003853b050a33ec26e8c4d019d3f9e01192bc9f870d848e84f8f835214527c3c58d084518162c684468813102426886049def32cc1044ee580ca179c93b472b80ca1caa6eccdd91fe539be34692249c3717fc3c74e0f8a6e144a704c47d1c03006429f89e89bfb11f460d4ddfa17203f48184dd981fa41ea1eac57d07a9374608391189b6b0b644154c259b6a04146124db5a15604047ef4da39b46041407e900c9b47425c0808fdc9abb407c07e90a89a7f1a3c87c4d2d8d1e4262694d0791a4f03f47f84d15a0ee03f47f74cc7a16204148f14cad995a46e265ec57d109932de7f7810121ed32b6080901a991f1d6c3c34c898426085408d4c79a0aa03f486c4c6f9ff203f483f4c6198c2040407e90e098c3417c0828fe898ab1a3c8f44c51a27a04148424c478fca1512620c68f187b408c08091de985b04148564c2581fa408260dc0650bce4b3c5fac53316ad2fb69438d5708012f6e347918097af1a5c8054bc78d1e47525d5c53308252e1634790ac96f72dec77b80fd1dd92dee08281011dc92dd6327820896df14d4209878b0d952d8e881810320f12d2e243805d13d12d2602e878a968340d40818fe6967f4a7443544138832104c6c9425b802e005480d405780a2096c02b4b258a6a2c9259ec5350a6641b259dc5350a66419a59bc2b502860422598c68f1e3924d69d08934965b14dc6ae4b29890e3512592c533204d2c8e02d891e963f06e44028872963b1a3c8d64b1b8d1e483a0d0c1a10f151f9e29f87e696331a5c8774b1784aa088a48dcb0711da0bbc1b847e785b21f9a409c81312352c56347902296271a3c8dd4b11a51a145247bc8f710d92c3e1b092849613009c95e4439863610e255bcb0901fe2ada584cfeb020640e2583c25305d6088a581d06701fa439a580c68f15ff408c07e90ac95f7042c0844af58d1e4432579c31104792b8e571908295e33ff407e908495db0bdc0ad4ae381fa3fea569d0bd01fa40d2564d08f01fa4012563d01101fa426a562d03701fa42fa560c0fd20452afe73780fd1cb12ade07e90c08e5b14cc3964aa382964a4254fc8d125224c440d3815a95370c9411d4a998d1e47fa549c68f224d2a46015857d0d711c9e21685330e4e0ffa547c68f23bd2a3629984f4950b1a3c86444f58bce019427a4a838a6e13d251bc0650bce1a8c93c4a21995a04824ebc57d11111fce4eb8050854b0a941b84047803a05f421a81c90fe6011a075c00701d527ee142926e93e7072400e88f081d703ac93780c913df0edc10449ed863633ea4f3cafb1135278629a8f5493af06440ca85d500a924fe33386710b4924761b8934d0cfa1692489cfd70d1a3f6247ac0651edd221e44388d691b73f3c3468fd091832a441ff46658d2a1992434c5990845217623e887890a311dc23986451089025e04b88c10139212e1a7874c907f))) (q (ReplayFast.packedGroup 6 0x3f484c4359800e197a1a0c6730cd613fc300847083830fd466b40d581aa07041ac889911c60fe41a08d288a1f397407e8e4a86832d7c23e86b5000e0fd429a885f1136227445b92930a1e177c7b3824910b615cc94c8423081a2d146a586710b5e36ac2e985d5095e305c60a8a4d0e821a641a0858710261d821fcc1c101aa22642f38ee5116649cc23e88b925260fe4297885f11f237f44718b5f06b2142c35a800707ea3d9c1248b4509ca21342138573114e4a646a58abf0ce219a42e98291095e17fc6108bad1ca9238e0e080d5113243bc23e85e71bfa3b9445988b924e623e4949885f07f214bc582900291330d648a991091aba00641fa80070d6a3d9c1248b4516be4d1c74c911d11323e62427c2d10c710d6642788e31cb22d7c62282b506b21b02622ce591a722d7c23e910d1cee4cac0318c449a732d7c23e81430a16179c6fe8ee51a72042445988b924e623e494983f90a5e13941488ea09cb311f47bb90ef08fa050c28585e71bfa3b9408488b3117249cc47c929307f214bc582c4e50522456a1acc0ff08fa179c6fe8ee5116622e493988f925260fe429783591cb22c1459d4f7781fe3fbc0328dfd1dca249480988b30a5e23e41ac4e7fa652403a6efd0f90d1a43fa471c84f22a6238c616c0ff203d238e88491a916be238c7f58b5f185a14cc74c8f9923b2004c03081e510ca14648ee87df0bd20d840dc49f3802627ca616ce9923aa3e64009806113e52d7e64e82a0909f1ad400383f5109e11f45af8f6704922d1423e853510be226c45b889d2526143c2f2800b223a249442d80630afe3e8c9a28fa496bf14d435f892509ba2b060318f80909f14d435a800707ea454c7b3823f049a213a471c023003a3fac72048b584ca08aa427d1d51d32011e00c80468d871abc9a940d581aa001c3614807800e344430346c3845a197a100c201058a250a35fc0190a6a4ba232fc4cf0d62181c1e983e50656090e14486ec8247133c358860711ae1a2c428866f0cfa090a06ac0d50246070435f835d8d222b8a091c0d50382048c32f847d00ca37f477284e5124a22cc34888f9158214bc1ae829121cd197e091934c8a63377c08180ff1fc9048e00c85351fb6048c298853500321a4434a90d90206482c90681bf0ebe36b2298c123003214d47ed8695001606840819345241506869a290dc8247006429a92e91fb6042c28582b5268e04249a48123046236b4467869524e6068432f83fe846313747e64123803214d47ed8122834313747e54123a68e203c40385350032002c34a853105b2230c15d81230462068206ac0d521711b0683f91028d7f1afc23e853510be226c44e88b72526143c2f28695222a4da488946bf8d2244d2298c6af0d164d4c382925081ab0704119847d185a01946fe8ee509ca249445a88b311721a44988884f11f221c406a435d8a5e142c0848b3b06b30b9c93388e304550356298852f0032408c07f829123620bf415e836101a90a4617992af0452095c36187910e6e1ce437e8b5e84ef3f9c7cc42338d22475206ac02905fa0af415c835906ba0b44114822b047e095c11986bf0d821b0c148879d1252198c28d80d5251609da690c69523b52d2e00b8b4a99cf17ac22f451f8d2a49520e0c51f0382477a61ec735038b071439847a58e6a1cc43d28568985b00a496e4bb78d664b6a150ccff184e09340b0823b04520a841d98dcb06e1148600f88788a3f147c0e08c3c8a3f14840e0910d020e04140e0851f217a2edc28f80190382041c9038d2108fa019443c8695004645947f58fac976f4df428fc1c1185a006408381c10d6a002c00383f519ce34841808e7f06de1a5428f8f671fd609348ea847d00ca21e401190368a3f0414083832d2302466c9b785eb06c2147c5db4e7f8e164b0a690d24908fa019443c802300523f547f5919899cf041c9b091d4996f0b6469047d98372052c15e403d9b9600f20e0c1c10fb232dc1fa8cd7196e1ad400383f51fd63d9c12691d3184a490c7e88e9a996f1a448aa47d983820fd43ec8cd70202001c3488ce70c0d1f6608081c10d6a001c1fa87d90d1a39fc7ff8f67049a32da73fc10502021ad400383f51ece093465b8e5b20b63fb469cc013003a4b7265bc7070b2e4dac21147d9820e040400586910d1a32dc802900b1b4640542cb934511ae4dbc29d9017096e3d342f5836103ca1f620e0cd390381335e0038607099e3fe221cc01d19ad070621c81c100321ad400383f50d2243dc7b38249049a2d148e9847d223a490c43c8f77003639fa921c0631f35447626e82850dd53f4623e932a9ecf08a41138ce5047608e46e582a104e60ecc6b382649ba31cdc397834f18bd10e621c8d398382001c1fa86910c0e1ac48088d649133006c95e44399a72070400c86910d1a474c23e806510f23744081911d1fd610e444c8f668873019421c80231fa1447608180650382006484b8439232137469b092109a73070415a810b02121a443468d3926c2479269cd17f248624069a580e1250e2d843278bc88383041c00c800703824dfc69c89010c0f1ac43034901820e3744480868d22394dfe29081c126fa1a3408391b2a6fb041c9b091a883830704290c6b10a414db600e817d086a4dda290c00b0d16148496741c1a6da07049b853798d1a42229b8c68d22254db600c936d1203) (q (ReplayFast.packedGroup 6 0x3712094c5330bce2fd49848be111b204a44078a3f028a0af2075c891088a000c00b800b0d1600cc0a1800702461bf4382814301aa47c48eb91f51e3e14cc2f3836101d64c240f28f9e888b224401780330286002c003812301aa11148eb489180161a2c37e87050066050c06a8007024622440098e9e912303544488ecb1d9a3af42998065122d246e48d86a900262c0c06a8b5f23d21a448ac4b0381aa3a7a48dc6b103a64da4354891a958f00a4996491b8066246c06a91d6923703542f38065083a01942f3926d1016203c3ec836123e9111603280d5088a3a7a448c0d505aa475a302c01d148214649bd850f906221c482a42d58bce019416a444581aa0d740148b5f22b10d762f3841c83a7224400980170006002c287803302860ad400381090246002c34586fd06ba2c1458181d3158d026e003826f016e013404d41d3a23218141ae800b0d161c14003891b088a12dc2648d191a820fac13781d2888b446430280070842111413781d3107a0faa48dcd55228a246c3489100958f3c045af8ac6960b14cc7428b5f20ed2c0e0038e7d1c5224941378dc5025711e4095809c958f1a4477e4abf8026005c0038e2504de3714685880305e92246005850f0066050c003812311222b1c005868b0dfa2afa448c00b0d161bf4382889100462c0c7bf8f75160a245a581c00b0d161c1437e8891005241b4005868b0dfa41ea563d10911eb018c47a4abf89ba4ba42999110912322443c588872295245e48b92e8912319443c59139110f14cc460482788fe2492328c5e5083b1e2c20e435d81aa0d74741450f8d520354887441da6f622f4448435d96be44fc34890fa85ab00749bd8a410ae6221a019c2b501aa002c0038033002e006400982d516f6318413780b71b8a342c1ae81250a1e03f40df8e5305ea013420e450f9cd62d7c41390de86bb00cc00c80d505aa1aa463042d58a1e2d84019865100161a2c38286fd0006005c00c801305aa0d7407e8abf099e0fd42b680e9056a0d842f486911676368a55fc00b0d161c14610450f86ba00cc00180170032004c00586510d161c1437e82d50a1e2b1c00c80170d223be45818dc50a66213a287c00b0d161c1485a435d8066000c00b80190026002c328868b0e0a1bf41ae82d58e76143c55f853305aa2cf407e8f7b202d0b561b085e90c7236b498482d511a62364418880f036e0af41d18309110a07dc1b28e1e957f31145af8abe8a1f143c5af8d148ca300cc00c80d50ca2309407e86910d524192612c6a9158f035434890e48ca300cc00c865101aa3f745b08f7b096e133c5634b3da1422d7c739465181aa1aa4578403381aa0fd4005865101fa2cf4693868b0e0a1bf42b6910b23ce0d846ae8457211e30946638f9b00c200ca6aec0e906c20ad41b78c2523a6331c2f5853f17c1349e06a8b3d0d52478259ec651037e109c5b084b700163fe434587050dfa133c07e83f50ada03540748b3d1a4e35741b085e91b1a14d4930863911a60b4416c8831116e4a6c21d8dc51e8136362f48361056a363482c85331b470dbc5f04d8d969a409a6aecd5d24ca47726aed05d169a41ca693d1151a4e368c8844b3d967a36348088dad0c72234c45b8d5d08760b649255011a49e2d3492f4d8da26e45246c68af09ff31ac43289369037e2d8407e8ff90d52035425b902524ca475a7fcc6a9084e03548a48af1226e368e29a8d8d8bca49aa6aed06f0876415a68dc00b18df1c1497847e7a55a2d32328c6510ebf1a4485646518ebe19443f38c6f26b22d842678d1a8e5b17a43964d1b896e346c93291809a3703f48074c6f8ca21d7c87c4b4d8a6636345fa46519ef61f9a1b5c3d30cee0f6c1b586508fcf42b43afd369001631bc3af8d1b01fa2d840df84b7084e357434586fd169a464c6d187e7231d2d3625b84cf169a14d49329189230a3e3e16c8638969b405c80590130bd22d326aec0d51aba1aa48c64d5d81aa1ac4563cac724ca1aa48c14ac78d522b1a68dc75f18de4da415a80d50016042484d90972142042c3548125188a14cc6d692e911a612dc45b843b1a3642523afc75f0e763e3a3afcc6f1ef63f7415a810902161d7c1fa90108ebf002c34586fd1ef635748588ff909ca14cc3af4fdd81aa3f727fcd0a917ea42c277dc47f1df53f7635490ae98df4da47ee90ef00161a2c37e8f7b056a0fd484081092116421c5af810b0a66143c0e4889d2526144c2f2901118dd3f9694f81c89fbb035400586851fba317487d4fdd81aa3dec342800b18ba42127edc5350d7e245e2f284b7122d3f56908810321c53f4624383fc9f1f42ac8aa91e51ef703f44804daf8016001c0918607099e040c35f8dae9eef45347b3c69523652d06889869521dd2b4e56980ff1681397672e810301fe3f7a72ed0a301fa4062616cc2d2351396688581011fe134e626888d69a533e3c181469980c2008c0f286990a31311680980fd2139308685a80fd2055201e0058007024603f44034c178bd230561b08bad80c2008c0f290390a312c162998f7a95932b2408180ff1fd92b2681d80fd218523a6564810301fe3f72471d3a11285229e84680fd2005226e0ef8140913343a407e906890b7416c07e90dc9027405407e909e8ec3422407e8ffe8d33206c0ad465f8c4e0d6631588e881ab03540e083588b0f1a348ae43f9a01e) (ReplayFast.packedGroup 6 0x22ec7728ac895c709dc9ae8277239a4544853853305fa4a3c6d64ad3a5de4542564c6b123892b162978a20957f1a548294a2190e211ac15d8e430ef927ee1808e12906717a413b853524c2233c939883303921a4474b8b5f22a127b61b091a68e8b1d1415e483384ee472231ec2b50c7a1b044f6863d01fe20cc34986970d1e27ec2be901f2052400c444831b097a33ec7a749fb856a2b4a4f6c63d01fe002c41986930cda40a2419c63d01fe09dc80e463d906618f457a466d8e1219b2419c63d0d9709dc883463d8a6a0064419863d0d261a5c3658413161213d47cc915313da476a31ec8330a6a006434986cb1612002c00386b10c7a1a2c26b87091f4520ce0818a2104ee20cc29a801924c2233c9398401252623648538fe713f52ade35486dc93f714d400c8277238a3e5c032926509ea11fc48c84b700523c5c74b89fb22a1288629a801901fe040c13b800b000e142c1fa86b10c7a1a2c26984d70e121c0c10385a90ada429c51092411f8a15fc0f28b34944336b446c8fe71f2d20ce2f485e724611ff62f4923084ef142c13b47ef80521ff43ed46bf9fce49b21aec06306b914c613792ae84ef20cc3f78531028600cc0058007024630b400c86bf268e137413b48338fde00cc3608daf22111fbe51087ef1066002c07f80d5204a1aa43458709148340a43469022944320cc01986c1003214d435f800b258a137488a8f6f00c6245a4efc533122d12b65a184a104de12b46e240f9855e03e2419c033000e20cc8d48d750c0d20ce2988033235a277c03288331d261a445af914c93bf1b0400c86bf268e13747c9802311d3018c3c548338bce004c00e8a410d4622dc46c88328f8f137429d828520be10842e387c708a914c600580070a62040c09190a9006623a472e4531806614c447486bf099e46a2474c6bf096e2882298c0330a6223a4019869115a514c601983f513be335c29849df8066277c55b80fd1ef640ec3468ad2956f2d7c6ec86a90016398c0098ad30fce1a3455b81251591277e01980d513be2afc34692130206439255fd217020643aa4efc0d513be002c35f84b7157e133c34587091442482255fc9df0d622884904810321b528869328b6293bf2b1408180ff1fd11d8603187da8e8b1d143bf409b8e6234243b040338066026c2e048998a7e23aa42dc68d2321215e34a91e48ffb15fc3fe92951a5120862bf83010a324dec40d887102b606ac4f844478b1e111a361c00b0d85052e0a58b0e90273afc82f8fcc8c7b14d400c847308ee11e42ec863c900f1e8c39b43fb8a6647da0e0cea31f46004c00d92bd1181026e0e086950382026c01988130d5a423c40380190d220fec8a193491f45201e403809a8383208434681c122ad0fee29a8019000e236445092610a2217642b98475084611e421383fa8383070404d4821813600cc00381c11ada181a409c0d5000e387430348078066201a3b0c5cf0e6518f642b92608b8740a407e90b28137026c01983f98d2a068634891ec8137026c01981a1230e1a348c041a18342026c01980d51bbe45648ae83010afe213494a88d310e622dc15c872b05a211fc6e28f0485ab1a4416a41a18342026c01986bf07f2476c34a915287f312dc9328b4085ab1a548a141a18066026c0d088990d2a0fe20d0c6910d1a204a04dc09b05aa47545af910d03423a7216ac09b00660b5419dc68d23b50b565af868d22263a8c0d0c01305a9060e2ff8038813700cc04d86bf096e060c346910d24ca47520c1d11324ca476a04dc03315fe026c07e868d2051026e5af80330136398400586a90d160ad40d08711119210d43b090b501d204241b783610bd22f4417992af00722e243c092d91b2e2fbc51f839905060cec2e1823d03060bdc1da882107422fcc59093150e7e18f495f41a181362d7c15a8865034203f47f58abf10b62b8c63c87e720cd216e3b0868d10b61f9c83847618d1a1d820d0ce61002606845718c790fce439a0d0ce610026002c9bc90b10fce1a340d0409b915a2d7c5a2911d13be035435f84b701361a3489f92652489277e06a8af1215e03f472b90571eae004c48dc01b24dd026e8a39265249900ce0198143056a2bec04d4915a66a4552448ca2124c1111659f82b886bb1e2c9a341d3967e048204dc0330286002c0038123013504ae33b86008137026c01981d306ba000c00b8013088a346c48a8143056a0424003889122aa0bf415e88731176474c8f38f1b0bd609bc6e2812b08bd24565af8e9a909f07940dc444586ba004c04d80d51d862d7c929869123190d7604d81d306ba346c019844522aa224448a8ac6888b346c0198b5f109e2244222891580ca474a448c36123cd213e00e8e9a888b1f6c43982bb05a237148e98f1b08fe21e21aec09b01aa47820e9c09b1cb104a62f389150e55026e01981430016001c091809a81d73b5471c805d13bd026e0e9891b01d6002c34587050066050c15a810901d2213c1ae8003002e2244299809b23ba111478c409b856a0dbc2728c1b025211e41b0809b1e492246005868b0dfa47ac3488b0286bb2244005868b0dfa4764032835d0052002c34586fd16072d7c8ad484f80161a2c37e8705109e000c0098ea11d320ad41b78ea506c204a2427c00b0d161bf442788918a664ba44608fe70fce13747cc484fa3b20b547504445909e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfd43b147c7925616b41f783f523ea1d8c35481251f4a47e40118a8c8ec7447444087c706770ac45a2414b829608c619d91d4829f1bfc35581a28297052c0a6c3ef2689052e0a58c1723b9052e7cc81ad056a0dbc28580e907de050c07192b905f208240a68877029505361fa8813046200bc2108d810a0a44720a5c5e906c2052c590814d029e27f20d6cff30ec606b4419d15d0d1a455a0d6cff3035a1d8e091836106ae20cc8af87050ec614cc8ad887d1fce22f477286af1aee456243ec7051ab63e0495c928d0d5e14ec21092c10b1a1e3c3c385050c460faa419c12306c2019401484ad0d4613d416888bd0a5e14cc772869123de47ac8f48705100d0b7e33485fe82a3181416f8fe7182e236445e815102462fd4772835723a247348e587050f461e5e35587868a1f1e8c3c242df95a60544091835706c247446bf8f9705f21c143578285115a2bcc44a93170f0d054607591c48247179c03281230d721f5428785188247179c0328123037220c443788d3057a05444264123829a2a8a075c0eb02460b7c7f383f1118214cc3cb86b326a60184011882123ed1e5e03080231042305c8fd42df87ea142c07181430f5e0fc416f806b09a234e435986ad0842171c1a085a70cce191493484b508e1048e30280eb82461e5c358883301d63f9c4608533182e0fc46b891f881d71ac441980ea90ef0164006483387e20492075c0e30812207c0348cc51f4214cc46082a101d5207e1f880e300191e5e3cb83f11f2e305c6b891d08fdf14d402347eb8fae04723cbc6b102460be40a186cb80d60a1426b8ef7019d048e09186cb0f2e0e848ae857f06021a6435043a186560e823cbc6cb024645e4346917a8d97048c0d6c1ad03411236348925c82471e5c56983f11ae2050c28581230d6204943658533091a23647f38f8082470fc403581228f2f2b4c1f886910d620b7c3cacd711f3a305c8f7477f8bb22eb21d0c06b0c0d052e2f483a102964dea396c69123dd1bbe01188208d97468460b8f8c8d8712f44eb46bd8d263a8a35bd1f7151a476a181d1fb0b5a476a0d6c57f00521fbc410887313e20c0c0d692a28d4b01a4303430380520c0c0d388208b5b179c032836124da202c40787d90d4512b60149340891b133c28985110bb215cc9588e2088130fc435242df80d61022071c5ad05be038c16942df81c61b2a13bc7a32605091600384ac81c70b7c2468e5d0a6a006413b86b701c61af4081824521511af616f848d1cba14d400c82770d6e09148d440e381c6002c5db82df091a09dc35b848d05be397429a801901c61acc00592f7236646b42bd842b1b251ade8d38103214d18e68ed86932389123607186af0919170e12680b6891b123400580e325ee18e435b85c3003214d412246b78d26476a31cc00b0c72038a246c0e300161acc24692f70c79195e349868f1e8918f6349868f23d918e697b82770c0b473c34691c8891b002c07186b325ee170c29a801904ee473c8e4848d121618e430291cc8c73038c359800b26a5181616c88988b87038c35786050d260b7c071800b25ee170a302c27705be17722f0d0d701fa414a2eed35d214d16b6005934501c50b7e07186af05bd1606015857d060220842c081ad035223dc4f84581805615f454f851485bf0b7c347800b01c64bdc34991ec886f03fc81144139afe0a8474b42df81c609dc16f85330d86473216fc277086e104c8a891cf0afe1444467927305bd146e346923e891b001c2ee443784ee104c214c695239d104e071800b25ed0d96109821502390c26349909e85f708a4115824b04c90be6190828104790b7e5af8e970392472216bc05f1e2d0a7e108821502a509ee2f2827a81c7038c57a829e85a71a4c889429f84ee038c883427b9926289a0fbc68f2335038e07181f704c31a3c8f74245882613d20fbc0e304ee4742071c0e30c0a18f458e41b38d620492071c1b3048a08b41b086050bd2038c0d98b010c0906ce302863d0a16050c084810b06c217a42be851511b2203c15d802b07aa234c491883107420bec17c89fb086e1df41be826105be21dc43e931503ee0d940d981e9257d09162d686050a360d842f488a701c7006429a92610c72234446988cf11b20b4c16b8831124649cc4078b0925361dfc07182bc82db198c3d040e3874a0d842f48e1f0f8a1a4c1ff840106121a3c209842d0852186444288831ad61f8c27a85e1118a05b43f5893d01c61234122827b257e1af435b8657053e16022d6c6970c0915d68f98dc51e45146e1b085e91c1a12ce347915687ab005c5a442618bd215f428a88d3124620c41d082fb06c227ec21b877d04c2000c00b8b0f036e07a41b29331257d09862f4857d0a2a234c49183610efa1e542d688d9101e0aec1be84370f8600ac34788d1262212cc1d082fb05f2383439683d526f61a8c58487270852017424688bf118e231428d8d4d1666207c2ba890504f6091407182610dde1e5a302c63d04ee469c13b863d13da20cc2f48abf15c609dc005901d01fa2d7c8538e9713f6004c30291cf00ca2b240924ae384ee47342998b5f1b5a47247f28e96957f09dc31e89ed10662b8c57880fd20122afc2f48277001634ec37e90510d161ac48258ee508fa22e4562812895e309dc4f685e904ee002c8a890a713f60bf48e782bd1a761bf443991cb0d16) (ReplayFast.packedGroup 6 0xb44078418fa5ca04d66be868f1b1d021e04380f19ad235643488d8e81db04e409e8215042e08444e3817301060a5c54883970e2d021e0768d7305ee0b440788ce9026a021c68e82150422000440b408787e608541098217020a111408f811b0a5e006400a8d79194237a499c800d011a022c043822702a7013c4e24135888a3222078c10105a203b46b983f30426084417b8d3301e204d409881530bb2063c57d81b0831f20c443782b882a734cc6b98213042214ac293870b189a0dbc6d2836114f103c60768d731a66040416883f3042a084c10882f701e227fc57d8c4d057221cc40281af03620d842ec892d1b4903c60768d731a66040408583f305ee04dc1c792e701e21764312875d02a60ed4626864904124cf403485ec82a7085410982170422271c57d9269010606c46618abf105e008c988815281e334cc10a82110a56149c3858c4d26163692076cae305ca34cc571870f020e0fcc17b81cf06ae03b429489fd027e04f42b985d907121d740c492691a3a222c66140ed95c616540e783ad1a66041c109820f042e084417b85550aa2155c6bc8d9901e20f2c2b982970e2e0e2c3ad81b50a9a2f7454889d3031e06241b88d1d01da1a64661454d8aaa35e40da810b020e0fcc10a8217042249a4661854d0266271c0418699157d1536109820f042e084409c89d3031e4cba0dac0171b8a3282078c5551af2073c1ab83f3020e34cc57d870f042a084c10885d9036a20bc41693110fea28946618a8901e204e4543818925163472078c54d042a083c10b8211071204cc1b689c701e217c2543c1cf06ae041c5434a89820e1c3c1f98d3315f615546bc82110426073c1ab81b5105a1fd45128cc319422f7400b8a87827206245d68d1c944b0fcc109821724d20034650806b002e01f45648d828b2b073c387810707e631342ca83cb0a5249a46398bdd031204e238bc213042228940998a7715121c5c5434a25842a08445128a1695c733a457182d115e62034418810707e6085410982111a662bec0d885d9079627f4626803f13fe0e3c9b34af38e1e041c10a8213041e322408f80190a5e35e429484e713f92b8e08383f3042608440e783571a662bec0d7882d253a2bcc9ab862515c52bee02e8061194249a46614af399d21c3c08383f315e631342ca852924d214bc650801506c92bce10a8213042e08444ff89d315e301241144ae38c5627f2564c20f08fe31fc6bc4abf99d217b468e4aa3800e04e41c98a90893f0d0c24f41d38a6e0b640e988c2915709f44554a9f8a6e3e3a54ec2831ac1205e15c881702a52a4609c813d0c56077a171c31b05c52a3638182cc909f01844274a2194422a342f385e924452a3691385eb243d288689691250bca448a441c883232643dc2f5917e93fb1c3c083852a93db1c2418d875693af15fc951815a9287250c8b691710a6e401a4a1c943153a40324a1c53f0a6a463a495c5a90b4e171c2104925818e2dd406546c98e1e1b22412c82512850ace15980f6924732e416649058e0214aa153c3b3054e0dc236dc4d90dc904860be8011024118a636d86d7072a18a436f47858d5e1e1247bc61f0b8a19141f548c786c2288243ec87d267123161cb9354917f22c439a489980be11fc22f488f8a0a1b5a3b4c7690bae05d40b983b506510d562eb83550e65221642692cd0e55220e8a985e522bd21f66f48ccd0a5521de1b0915e90434ce420385c519ed207e25991509027126c20347c78a664c123cac2f304511bc600a8bec868313e41a046ef802e2ca2212c7c308491a0e64e86828d7f0fc498f46b787e235c22c0c3f1176d10e6008843889cf139c6f444c58202223a149c7c50525122e38386f086071ab4245414b8d621312059c0b30d1e052c0a880b30606004c2c091d5197a234c45b8ee50b873a742e191e88b03005c78e430382a202cc54891d482a302cc34783f101c6054400b800d00d23c720e0c0611f3905460598581103e01ac1f8879523d9052e059868f016603ae34b91568167052c07580130032000c05986bf1c9e054474f8dfd1dca11f475088b309ca249447c852f052105460a5815101d6004c18183ef01c6003435b82a10d7e22b463880191c9e06b405b8dc504960bcc1778ea106e214cc34682831aa6070235fcb5f02a102ce07580130296054418183ef01c6003435b82a1035a000c74c8f991b0a093461381e5047609d417b83b301661a3443691db05720c44168826511d90a866c882a11d391ade1fa876300d90c0e0a583ef01d6038c0a8800d0026005c0348ca3054238b20d6c3ef24d105461818151035a052c1f780eb0006038c93492e51f0201a40f291530bce0fbc346926d22ba202c0dc83610b5b4d148af43038d2205468ab81ad02960fbc071800d00d2019c17e814b01d6006400180e323aa3e7481185e703ca054458f853306c247ac43291ee835b03ac00b8f1d0d223c120a8c1e50006144c46888d311b24c44418880f251606c415c817b03760b4409c414b81d6004c74b8b5f15a5048e00b8f1681d703ac0a8814b00ca24ac09181ad10260c0c0a791f30dde3e7a181c3030f36008c41086b6860747b43778f9c835b048c0d6814b0b5a0fd4181857f06021d8c34c8fa4824706b40a5892b02460d5c3e3881310ee1afc7cf48778e0a142c3559119251249e43c34813835a)) (q (ReplayFast.packedGroup 6 0x1d623c2c6911bfd17f633783db0cee0f4c1b485fd00711d6e33786770bfa17123acc70d25e11cfe97882728a1319bc33b85088e2f358c6b285e71a5d1a6633783db0cee0f4c08186988e2b087c10d8007013114262ff85088d9b19bc33b86030b891a661b381828be319f43378219043a0fbc00583f302e205cc19285a28bdb1c143c245d187ea0f6c340867707a6023425885ed08c617422f6c3e507b6023413986d30d9a1b922e8c03906da16041b34595802e247a224c21f043a014a222c019002e3252046c08d07ea09bc6b3844910c211142ca45c59bc600e22cac00d01c6362a2bdc67d043619dc10e87b702760bcc2b34445801a1114345455980260064634444987b60f4c23386b30891154610f8219050a031a2a6c5d906ae00e2291c02110511196232866f0cee142499d866f0cee17fa284c3db07a60f2a232c66f07b619dc1e9870d0e1e17f4224c36d007111161ed83d3020e148c1e5c367007102fe94a88bb017d0e5e1c488a924c60faa1c4c55b0ac20faa1b2c35306870aa412a4335853a0c144258228864f1c0c57b431788860952189c29d0e650c362e788b0856f039c11e83b706e10ace94e8120855f08a4657822a85570f2c4fe85c50c9616aa152c70f020e0a94245833505ce336c12f42a58e66317c2e78528853f172c2e88528852f1c243a889ed0b92212a145c7090e2909d615780fa84a3088439b42179a761bea104c0690c05076e1da8175040d074e1c886de836b0ccc15b82dc831f18ec3bb87bb126e1e720c6c62b07260224993935482df101c2b441638c36185c4d1415782ae44bc3fe922e82af055c91b85eb2261055e2f385e52265054e54881d8826b0ecc15240f187ee3702076c973001902be4b6800c811f023c19b409587ee2882048c239064d021e28482b28107020c6e08d010a7e381a041c08319e214dc6e640838a6614d4686407b810e36240788d1d00f614bc05780830312058c67485351af20fb499c8de9084e29ec317800d0116076a041c0871b1203c468e808300f614bc057809105e604f2048c0871b1203c468e807b0a5e02bc10a8213041e33a429a8d79267237a42248095076a05bc0488a0d0a1a283c324828a812318bc5f5809101d9025610a8213042e08444ff89c7012a013411340af842a084c10b821101fa038c0b4815f1af227fc4e38de90c5e02440ed407b81e2347410a8213042202bc03d80fd02d2057c50e89ff0c56076a03dc083042a084c10782f7023e35cc03d82d105e60ae40ab8ce880f702bc6508213042e35a41158d5904ae1a5c6be83ef001a016409a8ce9002a0d9403d87d3101904d605780f11a3a0624551411f8e060b9c49140ed842a085c10889c7128a003493480691a66082c6c186490bce2732057c0f11a3a083c057830f063e09341328226815f02bc6cf86951ab102be04180f11a3a083c17b831d064a0c4c1918d731ab202bc67480fd03120bcc95782290272365c13280b585522f2a057c2150426083c0578365023e005416888b5194102be10a8213041e085c3fb887305720b4434b8229045635f41288d9704ca06fc5e5804d02a5020e6cc80f11a3a021c6c4820f015e14bc29b853319d235e407e8189027a04ec1f68343071e363c0418d9f06460dc412880510556089a041c189042a085c108873b0dea1d6451189cf02de17b453180830eba143453440af9b3203c468e80af063a367c09a80ed05a202d41728ce8816b0854109811f0fee242c05a413581e234740438213042e08440c7818902c606344e9813513c5063e0788d1d015e0c746cf80871b12085410982170422014c4e289c7139217340b7862b0ace272c06d857b1af903b60788d1d015e0c740768d9e826b18ac2b540ed862e0c3418e820f026a0dc40da8af1042a084c10889ff02de283450a873f0dea2842057cd9901e2347410a821105ee35cc0c78ce901fa062405782d103a62554076800c83a703c468e82f71b3235cc0c78ce9031203f405782d10272123c10783b50412014412881d2841304e4107813503a70dc40dac393045504d615582af044502be0788d1d05ee36646b980871b12063c6748189026a356415c887310d64a543e085110a2615cc0578d9f016b23ac6c740af81fa05cc17b8d73057221b43fd82150426085c10881b512a604e409d89c5275a02d402c8cc3004a02bc0588275096e235c6be84bd1b061ac437641b5836a176469985e70bd2360c6d286b30e0a1e3a0dac38925cd063e10a8213031d04d60788d1d064a04d20c7c8c305b2055e43987f7023d04d66cf868d1b1d03c60438d89042a0bdc0ab8ce901e200040148d59026a36640e985371ae60d9418d929d1b3e233c5bc4135805635f41f780231986083c09a8d7901c6082400641358886101c21093390c4e156496440f1853e205494e80f106ca14bc29a81351af103c614f8815253a085410980191af203c4168811f0a5e04d699c84430269055e0438d8905ee06d40ab818e841301640048213042e00040118cc3081249a46c18ca11a6611fc2f3845f0ff201f20abc1571af203c41728d33016635ca0abc13500b20854108844314e6055c40c9311116e2344288852f080a11e421084b708ca11746c141b581fe038c6b98d79036a35f42218a73042a08440ab931111a214442979338836b0854108802b102e) (q (ReplayFast.packedGroup 6 0x60c651412b82561b3212fc5eb175904ae09581b180d635ba095cd351af6005c095855907b60f4c1b68cc50efe00e20d5cc99192904ae0d58357007204ac3378677041237cc2ec855907c20f6c1f283d30c0635ec0358d351946331400b85ab037a3264676412b835632646bd808d06ae06ac09581ed0362356c18d866f0cee00e4301844504be35443588dfa84bf0d5c09581ed063619bc33b80390c06073c1688df30bb215641f083db07ca0f4c6768ca3037a097c1958cc50b57008c0f28b6484bf1564018867d0cde16ac6bf825f005614bc68b41b1811a11141ab80390cde19dc3018357007237cc2ac80290faa20c41ab80391be617642ac83e107b60f941e986b108e6133c26b8df719da328c66281bd03ca06c2095c0390cde04aa2f8c0e316b10da610f821b087906ae10f821b0d9a06ac21e8ca283570f6c1e983691aea1b3401c85d90ab2087c10c8d7b1b4e34d400b8361175a06ac66245b5801220f203bc077152d168e2e8883c8b07109c99c45598062347a2a8c7050ea513b602f8852879700541e544638ffa01121e1c53513d100c6018810307861cfc3fd8d5a879714643ef929a86d7003c3ed4099801e1e2a046c21f043620f40468098806300c46ba40db87b60f4c2fd83ca80630dac01885b5020a086410e80db02e20c9440640db8062041415a83e104320f4c10e80db02e50dae0188105043208740b9859b100906ae0358dd48307058c04f41118932101a06dc1710b360ca2018c031056a029e1b586b70a1100c615a8031081a060c07e8111014e036c0d4cd8b01c635ea06dc6770cfa15ac20686812672327422940a781b60ad405340db856a0dac018840d01b6060c15a836b0d6e086410e82b506d6036c0b883250cde19dc2ff803906ae087410c81730ae605c417b80310b061a5c38b9290822319f433783e104320f4c10e85a3065205da06dc6770cfa03f42b480310dfe103433783e1043e0864340821d0896014c2a885a30e6605dc3d2872f05ee0b443d182b910e6227c06d80e30ab237fc7018d450dde11e438a8ca681b71a4c6e94031856a00c41b58865056a036c2f880e30062029c6dd40db81b60fc401882b502220daa0c1c67d0cde086410e8b4681b7060c17b80da8307086410e817081b7036c2f88219043a38446ed866f0cee34f42ff85e709da00e206dc03107de0ad41b580db03060446359935281b70ad4055c3db07a60d9a053c69906d500c62f8821b043a00c407e813b0f6e14bc1688219043a05c40b982f70ae62e0a018c5f1056a0f841ed82f5006233e405583e1043e0f9410e80e319e6036c11480a704a902ae5fe80a7902e341a018cd350cee19f42b585f1056a08641ed83d3043a00c416c8de7014e043408c8a1d033a0d9c51e40a785b219dc33e856b056a086c1ed83d3043a02ac5058111014e17641e540a78436086453f821f13b219bc33b8ae70a2637cc2ff88d906561e2c0538cd881570f6c1f082f50cee19f42b5866f043e086410d83e5043a14d40898dcf138a27fc6f4933904520c5c0d48a0f0bfe118c1958a09015633620d4c21d043608644ff83db03561f3c9894031856a0f6c1f082f50cee19f42b5821f0432086c10e87590a6a14dc6e78de701b6321c00886bb1402275453b80311bd21e140d581a910551e16337821b0cee2ac46f985ff08c62b349bd46bb8cde087c10c821b0cee087408781bd142e32c40cf86bb0bfe28c23acc21904362ab4585819f033a4a5a2f8cddd0be2205c40a469990ce1acc284436b8cde0daa2f8c7851ac9160e10c821d02e205cc19285a11bdd154635b8698830719bc33b8182867f0cfc0b183e1043e0f9410e86cd268a089c12a8db300a50cfe19f81630cde0f841ed868107ca0f4c2c186cd268a1abc1f783f30be2089c2a8891d09c20e9c1ad86ec8e7f086410e87f88bfb37e467e8e011b7d0cfe00493450d99058e3ac833f02c633ec2a8831b0bfa1eea0b1c73f0cde1a04270833f0eb21b3433e8c9d0d02114c39d83e1043e086410d83db0cee0f941e98773268a1abc96083ed00160fcc2f886ed1a6215ec2b487c1123a1b4c4cc894912c225bc4cd89a1133a058c27485b108491cfe1ed83d30e7e0d9c19f873f0bfa0fbc1ed867718ba1e7436645fd8e0e1c142fe4817843208747bd85a102e51d6e2cb888c8e7f1d6419f858386c61b3219fc6cd0e7e1c2c1f9833f07b60f942c187590aa20cfa39fc509067e1b343ac870d07b60f942a880090b07019c39f433f867e160c1f78817258a1d6a40bc58307de0cfc083870f102d160e3ac833f0786160c6918d2a8b070cfc64c87590786206433e866f0b561a042708c9d1052160c3498c8a8b0732642c186931a21160e2c1817d14ae33122c1c57d0b06382a414cc7b199e37ac67c8ddd02fa15fc52b4819867e1c3c08383f3102f1eec00647c18f8237c46dd433f8d9a1abc19f8508902b382c3468dfe901b37ac3468de088b311649bd47bb80121eea402c6931b411ff63e887888ff71a5470a47bb8f761a2a3acc7591abd1fe618e81708f8337c46e3843318ed1eee004866f07b619dc1f28c5d0d5e09cc10485c4867f0fcc19f4699820a1a623acc75900fe1b323acc3db0eb21b3433b83d306ce1424385879d8d5e2194647478f9b421a346c847598d9a0fbc3ac85090e164bc23acc6cd07de) (ReplayFast.packedGroup 6 0x17161fb90488b7716ec2e28ad90c162b722e2c60d0c262b9a2ddc6170c36184460945b78c4e16d627f81828127140c04945b1824e044c30a871b257624ba222c3390889160e29785828b570c1439986fd0e6d164e38385930a59168e3a6825505524aba2cac385075e06022bdc22b04520b1c2b8c7cb03cd15a63848c5c8ab321c4949846b0576144c38d877c8a9b1374627853a8a7b08e411d8229044e00f61d9803c8a73060c2c890fc8a132fec20181a902210f1e95082e9078d13f6358849b035513ce27e827489df183c10a81130e360f92273c5d309f2060a271c59d11ad132681f904d1fc640bc0598ff6897f192c37644af927245ca250c5cd0a51127e2648182892b14346e1932283b7076c1054485855a1ba2232d1a523860d84882445d8f8e46e429b901a88932c948df44458226061a21ed1af23ea0d8488743eb8d2e055a1f2c6350a1a16c462387b487c316dc3d943db87b20f7c17a434d869a06421eac1010aaa0cfa1e9c8d72532191c0c14153800e062409c80890726054a1e2c015037a16aa1ddc06b00d23b7a1cbc0fd031205ca1c4c63111890dc6325840709ee0cf21b4c7010aa60cfa1b1c3d706962a4219fc33f0a51047e4cb868a806300c408f433f806221f201ec031007904d60188134867b00c4410432b80620e22153c031054d0bee018839685d300c447b42e38062127a157c031055d0ade01882e2855700c415b429580620bea147c031092909c601886a484cb00c43034259806209c210fc031256d087601884ee843700c46c3421980620992107c0311b2d08260188ccc83e300c427341eb806232e20f4c03103e1079e0188cae835f00c427141ab806212fa0d4c0310cfd060e01883ea830300c41b840db992e14cc4f340bd992e14cc96840b180261c9a055c4991bd1029e2f2869c8127024c963408d84ce0ac4113407780d60c0a01cc44310d100c63c780310e1201da018c03107da029c383803880ef00c41f680398d161ac419f4031830602ac01881810942036c1958d7b007232ac669801700ee02342138448811b15646bd930f006101de03b8d7b0ab2060c05580db065600e46698023006206042508cab002e1f543df81e50cfa1a0422a8c8101a602c201cc559030602ac01881810942036c19580771af611e4995808d084e11246318c67002e00e465280ab01b60cac0468427089202f42ac8d7b006211e403b932b0156060425080db04360874631801713d214bc646813b18ea0404019408d811a15646bd803108f201dc99580ab0302128406d832b18c602f42ca408d8156036c19585590b8a02ac0188181094201dc6bd8479123e005c0464183843e08740c18c6d00a635ec05580310302128464d80170ab2036c1958cbb004601dc2dd40b190ea02c20c1cd7b0ab200c423c8077265635220c0cd7b015619dc3408031096a01a42d140db815600c46bd85d10d0219dc06d84b500d220f20a8c17d123204ae3eb811a81b735fc03b80ab006212846bd80db002e386206dc559005600c46bd84790f1622846a28d9080ef34d40308cc5015601dc02e8ca2817b08242ac40ab8d0219dc01884b11af611942e885b5095e4bc4366407789ae0cf201cc559004614643ef80bc806335ec0188017002600e403b8c63011b327435d4077843e086c0c140398062005c10f821b007210f40d540398256036c01880190072054467140398062005c1f083db07ca0f4c1b485f10af500c62ac83db07a601dc046803100b602ac0c081af06ce00e42ec85ab037a05440d4857a82a3156467781511a0506be03b85810255060635f812a815700c4046812b00ee02ac1dd852f00b61564011878b1142087c10e83ff084e014c41b40ab80ee15640188023011a016c03783e104360f6c1f283d3043a2d543c580e311b206bc0c085d9007202ac14a813b19c614d428841af8ab215cc2be92cf1a7906061e983db07c20f949bd8b54806334d4046806f025601dc2ac821f0432083c10d83e507a608740d7800700d6315c0f38cd102a2332412c8295027600c465a8289037a27645058a7f15b22a840c0817d03d2120c242828f03d50a5633e83db0cee08742b4856705d22a42018c559006219f433782190436087409d8cb5037a282c53f8145028e2ae4572831b0b4d096610d821d0a5e2f1409d8cb483cf1acc01880db0bf611bc0f385fb099e0d8c15541e7899e13ca0d7c12b00ee0f140d781b119a106be03b812b0d6611cc26780770ab206bc2be81b1199d06be03b812b0d6611d42ec808d00ba15646bf802b26f50236651807700d202320b1c2d1105501de03b8d34817b07940d7854d0b5501de34c84450256058c03b8277255e058c2ac805d000a1fd41ea88bd0432083c10d821d18b236146758d9508fe06f45a58a9514fa01f450385390a7a117414a825903d2079c27480bc80ef058c222805d0d32142403b847f1b36380467540778cfa19dc2b8805d043e086c67e8df90bfa06f429f807713b11426377821b043a32646a185088ddf1a64222805d025619f433b852f0ace2d2c1f9870b13d211fc9788df48d77327c3488caa8d3315640148d5b0ab200746388699043e087402987631b611a662ac85c5804600740148cbf193a319a104c01d0046319a0d5c019035504ae6bd812b0cde19dc65185c504120232222c21f0436)))) (q (q (ReplayFast.packedGroup 6 0x5be31b864312ed05964c4896b021a2562099c353041d047e1da820e81730ac437d822b06a6173c39980d90152158c33383f300161a241f786a90eae24fc08f8cdf02e204cc37683b70172096419b413387de0fc405d84e0823f0fcc05483ef06a6173c399868905621bec1158757127e050c00582cb01ba187c2f686090da60fb42fb808f07e2083c411825500a605941b783b90dc2047c1f58882823f0fcc1f689bd132a259c4df89ad12ee04cc3bb863f033a07f2024c3530e6617b439d871307e6002c1f683ef06a609bc018820f04ea03dc1cc8049046a0a1c0ee80bb06de0ee43a583230992047c4c289bd132a26fc4db816786fa063a08fc3f307e21a5c44140a986a60ac411586fb0da6173c1f783ed0bee1ccc04780d90e260fcc00580dd030605bc0858139015201246e2827481531b4c35486b506a6047c13680a8826726541cf89be815318cc39d86890d521ad41588181073202a415383b7075e1d5c3c386450266059c4c7894f130e25a419980750c3621020b3c61902ce251c4af80750525059e1bc87a1125224bc98a92f9257e26240da89908267002c34482cb130626a44b889a71326071c4c540a9873218cc39d86890d521ad465981dd0c96191c3ab83ad0642095403d81331352252c4be8971134e264c0548166826704cc4ae896712d225944b5895f06fa18340c7413389d6186c0998075052626e44e185b30be104ce4a78947129a25441c1818e823f1a2408f8961089201d44a4408f87e60e4c3158181030605bc0998203011e014c41182548407002426f8203050e033a224c9610526267a1d3c68919ba1bd206ec0dd0456085e15686d10df5037610b8391069e037439484490e9a19c42e489f50da2089c334867107e61a2434383f1056206041d383ad1c3517c63e193628b7b134c69b44458b7a111222ec4eb0c2617c2224c34f0e521bd2112c45d0892478a10bc217268a1b7a10bc6df01ba085c37e82250da208aa362c2131486297c5268a3d09d61f0c31d861b073e4d8a308c7c30c7613ac9b1457991c60e942bc4217842e0894362868a844b1bec1ec86a6842f037436f8765042e184415682248dbf254c39986f50ce21c8434586c50df60f6435786de92a70f7c1a783530df61b44112449589d60fdc08984948dbf1b7c379872118b9251633586790b4924e600a8e2c892312440c148078dfe201a496cbcd05ca07ac6354923804a38e2287c6ff0d56143a48ec46f05d2235a46ec6c903db039c0f647359cc2008c71c44c7898623ea03bc07700d6087c2638bfa86cb0bcc957879506ca1cd2073c3850fd2039c46e48f78b22153c0c148eb9d461a3474e486781fe0b9443346cb8d621b2a1e5c05d0795211e3c988468fb3125c24884cd035e3e1c0c1446186c201942f58461117222f43ef88710fb206dc15d81150d4523766e58180918b1a1439a48b5887e060a458c4f90a0e032242ac791252621c435787050bda1e1c2ec835710aa144a445c6911d39197e339865e841b131c23940c5818a083240dc81b02a921f635884f090eb4b8c07e831905ca15ea27ec06909f9127e26c849e8e2f0cc438b842090df0bcc0a992ae8acf18ac2b3486b85ca4cca410c5a1259d12862508821102e004c00b8e2d000e21ac74d8e771d2602cc730886d915a2a74416486b96da0b9414a83150af520661908cdc8943004c74e80130d1a3a8c410800700260fd4250881890cf07ac16544a18e0e165c21184a11a952186073818085170b94145485385023582416d2e31059211e0f28b26907b03fc01848378d0e20be1418894905b0a54177818090531a3c7224821902e004c410882925ca3a5a414c013104b1a3c74e48218202038c74d48198d1e3a5a40bc0130032393a40acb6d2602203646e8805915a0602400c68d1ca91ff604f83890db91fee1f893b08e171c2c1f992c28ff31fe400c8017002638923fcc7f91ca2003c77547f9802a004471747cf865e09240c047cb87a20c5412a47c78d1a47521e2c05b07891f0634991e48f7f002c96247bb8cf24c6a1e3c8d711f60f1a3dbc30113ad1ed63248bc88f67106c28684608f4b165c3cec52d0a5314a446b92990c8e187c6d581828f1f1a143ab43e1842a0f82171c38505c51e1632384f703051d0e325833c8e3b1d0c38e477f8d2e472a3becc5523951dbe15c876f10da14bc3e89339084e10e23b7c2b9167e04823accd3f21e91cfe786868d1e210a261e683d905111c9e06a81ac8b0708ac11382d1047e04842c184388e2f192c35d454d89ba153413186ea8e2b0c4419082188ddf108446b84410b3e060a374c35104a91b3627f84528d7f126486346bb880e4ce427b832a83d3108421184f703d11a962df862f07da0034115808b0d491ace6e4822a8d4b0e3c0ef45f38be61a760c186998a0a1b920c5c423072e05cc0c584548d030c940708bc902f113ce06384f3019d19fe23e8efa8cfb48ec34692408cef09d4063466f97d604ea31ac05d001e1462318c2b1068a06021bbc377033a051c6f246118562085c629440b8d5e1b9a0fec38303fa3794423810b0cc615b4389840a84f34afc41282788c1f153c6f44607899e23ec2a785491002060a2fec075021a3892018c031064d17ee38085570edd0efe1c183be83eb084c30e8c3503e917c62dc83f726411746109861111e5) (ReplayFast.packedGroup 6 0x23c20286b501520dcc0578c19180a30e45748c3109d61f0c1cf87470c7604344218bc106ee01bc03a8049167227dc0ee80bb01ed02be1b983390f4224a449793151b6e4be40578c3315ca300c3bb810d20d6412421a8186815f02bc575839f0eee18ec3de40af86e60ce4086845105820b742bf836120c502a60478ac317ca2f545ef8be3179e0dec3e1863b0f4213ac33183e0812b1b4c04a8a0b0d8a296204ac6d3011e101435a8215012a0434823907520d240ec05480af18722f941b082c0815f043410a80af0eee0d846028435026502be5ea8bdf0c222f3a054c18f06be01245f283a916e5025657581c7073e2b0a041c07b100e1cdc381836e80f71c8c62e403b82ce1c4c15886fb0da61ad41a980dd0a5e1cdc20288070dfa1c0c38083550e66317c33886690076014c1b7852f0282023c03d80a90106025451d8a53015e06943008a50812b02a42978141011e020c05c811906f60ce404a80d917b203b40d28601184503b65ff81fb086a10b4211904e8173293c04a8c1c810704641bd8083012a02e45f48c0707ee151c82480f1205902e608c837b042602e45e980ed0a8a418c81980f191be0d8440e81ca81db14343008c0a81b304642a3904311be15fc9d08450817313ac06c40838232084c05c80831492299406cc3f719ea4c842bb90428173046410987c5077e0a4c49786010fca151c1fb8483148a0f9452340a9842614bc04780a9145628cc5148a2f0f8a0efc27583f7125e24cc47987e50aee1502054c52f011e043c0548b9d176602e41608b87034a18045d240b997660efc49787e50c02151c2a283f70a1a3032054c10f042614bc04787c301522e6c5c88ba70c761172054c7c3021e14bc0a083bf052624bc33187e50c02151c2a280a90172120c31d83e081532e642868b9680f714bc047811f01da1f0c31d807b15562acc5548a01154e13ac1bc816d07c101ee3e1807b042a044c04a8adf08ba2b5204ac1130672049c1be8b5b125d01ee3e1852f011e281c5028a13140613ac1fb81270eee375c61a403b86a60ac437d803b0732083a01dc35302ce037415886fb0a5e1cdc37e87330ce200ec029c393030900ee06e82b10df6059c29787370dfa1c0c1a98c5f01b2201c39986690ce21c041aa86010da6101435486b5007609b40c0805304aa2a740b2809480a714bc0a0868300f60cb4823906101c61da2024c26d054d00ee2978141046a115c0d8846f08ea332c07a84cf000e014c07881db015203b401d92bf1276198c3f080490226049c50940499556012455440a9842605ba03dc52f011e00bc03d80a902df0464087816f145d02a6297808f01da047c31d80a9257e24f46db81b509d62aac0898a0681b30d4c0b380dd05621bec29787370dfa1ccc62f83550e02201c06c41859b8a077a04ac52f028206140f38113141e281c04a8a0483cf2aac55880951551059629781bb0282061408c810f02c90616823906120763fb40598ffe82cb28ac518809514510526300846e81b319a433882b10df61b4c29784050c020362078d0530d1e41a206cc6b502ca00bc11a818501b203c410181fd04b103c60a480f10c6e049c49b92be829309640f38ba902922e4a12cca671496052628683f72449036611a818504b205245368baf01b230320a4c0f1024e24a449793151b6e4afc222814884b308d41018c4a82cf0ac437d80090d520d4c15186f525663174382874902cd08d630586150c26308a0a4c63b14c103c60a48a2f146228a428680f102dd052610a82350caa13ac95f8b8d16fe2e3c49e850d0292161211ac7c301524d8c31b8ba48407080c95f893d1b6e08d410a84450be213ac5c8423594ca020c5358a490a1a03c405442038c6e18ec61d41fd9766304461f8215092906160c28b9d14aa079c6154185830a2e6c60e8a53177615e42224185830a2e6452881e7888a24d409341858c6e1dd495f893b127a198c6db879f024e0f045cb8a2b170205240c241c795b22b945758611159d06d650284451551063e0c7839b073e2f0a0c7cbe5074a2ed20b3c2b10df6059c6e28337041e0a1c0ee80bb06de0ee20b7ca2b1452184451a413386f604ca0b3c2b100a6059612a8811041d04ce19c81fa823f2abc56d8aef141a036456840ed95c2285456b8ab515fa03661fb85b0809313ac02440b997522e1c5578a2f171a1ddc08785c4815f1c6c08c82c0815318ec2f8408f811e02a430a861715bd02a60478ad90c3a3062047c6130c32186c574408394a613ac524403b8c76190c50f8b0d165e27945408b2b007617f2024c3f70911002615886fb06a603741f8868907e608ac36980490e6e0a8c37a874d060a19c433485af0b920e9c2ff800b027a319439d800b027a1a2439b83f307da1ad42dd811f011e020c00489bb1342270c4c489ab137e25643e284eb09dd0026005800902de02a495f85f11276198c0578127133e13ac4d440af930213ac4c140a987320e7c1d581e7015d023e00580091336268c4d989b5136203b427587750849012615886fb04561b4c1f683ef06a603742e785f701b21ccc04780a90c12158c30f80b900920c8c107404986a61ccc08f874b0e761c4c35a825d02660e6441183ad04aa014c02481650f8605bc95f893b1282198c0c7895d12d225940b3895e831f0efc4dc899f135226f427585b30ba1)) (q (ReplayFast.packedGroup 6 0x5540be80370286038c28580a32672101c08d852f08f20392052c0e311a215f4010931100e2078c0aa8093014621f401088d9006e1e2c2be88d1262201c40f1815b02aa05f45eb806520060bf436040a382fa0612049c8d1262200842be807103c605540be815b05ee1a3c0c78143014208f41db820480e3008446c80370f1615f446893110fa2228c04981a502fe01c40518427083605bc05680a502b623bc022416f83363d3a08ec00711622efa051c1a5012605fc038802111b200dc3c581b1012605fc0cd40718042236401b878b11a215f434788cf253a4c443e8800702fa05640aa82f702de109c99c81b50a5e047411d823f00820344051807101923b720b7c02102dd06d64689311004215f40be815905ee233c94e93390a5e048416881cb047905fe0d280930042236401b878b11a2228c2be8143119e4a7498887d1005e103425b817f08361a4c2138431085e4ce420387430a5e06d40be811d024205640aa82d106f60bdc11d823d047e025402080a300e2071c0e5c2830529071e67d829b192220ec53041b582fe06c40da8007050a19dc44041b5880e11e425b88d3116e002c4099029203e4d14032845b0bca44520d8cf4f00c6016c80f88131dd10696049802111b200dc3c5857d0d1e038c82288d100421a3c98887d102fa05640aa82f7047608fc02080a319f63eda0cdc007050a033a0c2c697200d024e049868f01c61a5c8b740938042236401b878b11a2228c2be868f0286233c94e87d10a16024c20d8693084e1a5c99c84070a5e11e4072811b02fa047409081852302002c35888130d163c4438486fd1e0e0b64787418585a201c4020823f0451046e005900b202a19b408440e591b21e2c46988b70016017c032806308b6176c2f285df01ca40549a2910081cb233c94e88d1262205f408e812102b205541bd83a303fe20e40e640938042236401b878b0afa234498887d1096e046c02f806500c612e425d8697200605f40ac8155074607fc42492fb0126109c21c804305320392049c007080e024c0648f6c8127233c94e88d10fa200bc049858282371a5c25b802111b200dc3c5857d2526142c08d900b0d6213c477386351fdd046e0a188d126221f44010817d02b2055432080ad0236130421784e90085046e1d188cf253a232c46687e3058a07fc0cd810902360ad41998693060d00de01b80eb8d1e03aa01bc8d1114600842be868f0022003c0c281a52622001c45681b1047a0bdc0ac815b006e078c0f2841b096e033c7ce41b1850620b478e41a58286142c21b8108831f33ec7aa41858d1e00447fd8b19001e1a3c4568f01105a1a4c1e68283228603dc11e416f82fa1f44988843911de05620b6c48100be179493f4167876e0ecc0b841658d2e10a20aec4fb0dd905462c6818282671a4478841178a06101a087c68d213102461d7828906cd023e37f86ab0d16201c04886ff0f461cbc1a786ab07e20fbc1f683f3021e1e5c0478573022e0ab413486d702de04cc2f68732826719c433c84b0822f0d3c37f82e30a1e1d5c399867105bd043e0b284ff111d023e37f87a3100e1cbc1a78091011e0ec4107408f8dfe1e8c403872f069e02441c686ab0d6a1c4c3b9816d04de08840c281d90dae023c156818105c616541cc87e9021e310c1aa825d00aa1cec0a180870142054408b816702ba270c4d081331355057632182010f7105464da898d12e625fc4bd8643045e0a3413c4117822e256c4b0896b12c616e42758424822f0fcc1f683ef022e05440ae81bd031e14d434b8f3c831f0fcc1f683ef25963cdc799802d0d7105760ae81878d22449a0aec535221505461f983ed02a206f487b853521e505461f983ed1e1214d4785410f80161bfc3d1872f0e2605c40ae8151135e25940878956830b09bc1f983ed07e2143c0b7c6210bfe19ac258416d85e6201a0b3c97312f225c44b781338b720fdc099415192ea26944dc89af133a26ec10886430f8a1172048c277181e0fc41f980910a1e188497540918dfe1e8c39782770d561b642808c0f02ce002c403834f02da05443c38385075a0afc1538631012105b635587a30dfe05e43c386f905c5059e2e4850f0c4219140c141518dfe1e8c3978c0f02a205761f983ef0b924b84287415182a205720b2c5d30895057660783f307e209dc28786210bfd05463d186ff0e5e201c1a786690eae1cca099c6150a8e38143cc41278b2e107a08fc48b063607b2089c3ef063a1c243c7868a821b1e2c45288bd0f66104207bc3210622060207ac499022217346f440f189322fec18180dc81db1c1c29640dd9bd2101c27c832a81b734b484940d980d2091400640cb88fa02f205dc47f01b502e6179813e815f087c6f440a98cd61ac42de409586a20642041c01102a10206010836a80f71334261832b0d7606bc6f44075819227bc065405387e61c1c62e4049800e0da201dc7f524e6020420081bb24e10026115800905621bec1a98049007616bc0ae8c5280930d4c3c08d3b060900ee15886fb0da6002435a835301ba059c389803b00f61cdc40386fd0e061c043998c5f0ce20d5402980830282023c0248ba1172a28b45c58b9f155a1f141c187a1042a13ac49988f30c762e8a024c2b10df61b4c35a80950092297c52e8a43141629645268a3d0f861ddc31d84eb03e9012615886fb0da6) (q (ReplayFast.packedGroup 6 0x77a0b3c5a702ce0772147c265099e01a4358819f0676089c672831083bf479c8558f9b221630548d541b5836a1a4442d41b58a3e462a0cfc4cf0d621b92056c0ad04ca133c95884210b120d640ef40ad851e133c35883a11c4211bc02c806908f2108421380ad1dfe3dbc00b8023123d02b61d080910d62133c14780ad13fa07f448293750a4e31f4710806908de11e42c48591069a10842138359030618b418e862f17f2067c00b83fd0bc62284407891306c227c47d1419f9c4201a41b781b51e4a067c710806906aa0eec3c98ee086ab07941de8b26863b0dbc18e81b51e563b5c79688471e610c7600b85e31f250a3e05684cf26ea1ac404881fd04ca01a495884210b221624213835903be060c23789fd120a18bc23c9079051e0ff4450880f214642d41b082bb05a204fc85882d91fbd0a3e00b8ef28413082418e80ad06aa02ac1474355899e0d542108359899e1ac434c435586aa133c9ba86b120fa024486881fd0742149c23789fd120a16442c48c7d06de11941a690cd0306432c3c9862f0c5a067e5938acb033e2fc20efc5f503bd0d5626785f50bde060c2c488d6863b024426786b1063a11bc96786450292187c1b58358863b0c74267835e863b082426786b5093a0d5446b858f06390826104836706e612648dc437384120d9c04884cf0d6211bc96786450292187c1b5c0ab23710d9e26786b108424b3c2e38591069a11bc2f7869c869b12742498182815b133c3588421259e164428b80ad08dd08261ac8209051f181c2678421035e37a2104c4cf0d620824239846f00d217bc21092cf0b8e1a641a64209a59e133c21085910b120a3c0a183a118fa02440fe84ff041202b425a89fd120a18b423291c3237a3e541b791bf108e44121acc4cf06b20d7e21091b9035f02a40d74359a372133c358846f01224b3c32281490c3e37a21aac6bf21c10d3e3468e8c869b060c25a864508dd0ce63468eee81931a348dd4091899e108496785c70d620e842c0833908de13fc1a6849d0932060c22a80c9097e1b3c9c28b5f01210d3626784210d620ce423784ff1a6d0ce62678421259e171c35885f90be50cce00b8c48840b08148ff432d80364dda18ec42111ae167c2da4311a6a212141394307800e0604401829486070924125818085c70924125829505e2060203bc06b093203d42018de90eda01dc2b542df97561e2c20842dd8d1a449a158c8ad0846235c88c86fd0eae03dc3a782f10eca139c6a587ad0abe1cda099c13305610b163468f3885831a4478341338d1a04ca105c3cf04150afe09e81391b56159a158cf0d0d2a3d12156c7d50f1622dc4508b7081cf039c165421d8b8e169203cc00709364a84409821d00f20e046d5843f09a213341ac8182843b087423683c6854f001c950881309e21b1c2e684d503050a962a5858b0a490a8e14480070842138c0d781830eda11c214dc4410b12108a14cc1e500c205f440d8918852f0a1c0c842938fee0482146c68d242d09e63468fd484d309e4014826884f309e47ad801f1c6909e6012802304f10a262208f86840f31f4103864f11ad0a1e1a88d4e84f3006c72f42698046007471b425d8952101212cd3712219091e85485e52169091607b823a846b016c00a8518845f1a3486742158d1a4702109c9071c1d084638a823a840b1a448b042038d1a4802100c9190fae04820ffc479025107f6003826483f71a448dd41f58b7e05020f6d2d3069a0bac96c933883cf038c62841df8bde060a0ecc4871645073639887370b9e2fda0c4c5a116c20e5c0c4864f03b5039e07382ce83970ed461b41c781822da20daceff1e260d8479241b3864a05e20d8c05f08fe4caa0d3c55d117d06961a287ce8337004c291418f86a6168a0c2c31b052d024e049822a82ff110c38b416f80ca339a0adc3cf0f9505561f881b282372db4152411781fe21aa06cc3f101b103961f8866c81931abc36d40c58c421e12056c5cd0b6d0136283804d01f1024e6f48247156d01c61f6800c806f234445188d90042038c2be80370f1601c404984b708361a4c2138697015a0314884910511ea137c35d40c591a2228c25b857d0836109c46c80e30d462c248db86bb09be3e62056c42700421e2c0a180e3015a2c2407184d309ae1aec7ca40ad818a016c8779113015a3dba062c4271dfe204c88240ad85f21b2a049c09300424a4c31a8af48147001c062409381c6028c049910510fa3bfa049c69711b200dc58480a30126038c05680c903363e52064c02f000e21f476a80c5819e032408e8117177902b68a7887d1e09028e049807101fe042c01088d9006e1e2c2be80a3015a0bdc17e80c50d462c248a98cfb1f31031688488f5033643ba056c8d9101e2344988815b057a069c88488f503362c62049c6930125028e97986c0812700842be88d12622078c0ad82f7028600dc34b8093047a0edc67d8204812715f4468931103c6056c17b88d90f16050c8ae840d0a16028c34287050126454c052c06521dd024e0038473012611da051c7570ea224fc4a2864d0b92060a049c649108901c601088d10afa4c44949807103c605540be80a3014a024c056850b0c6a2cdc36040ad8d2e3b9a051c0210afa2344988807103c6056c17b8143096e193c05180c50479028e46888a30d2e00842be841b084e1a4c988807103c6) (ReplayFast.packedGroup 6 0x42647c4825f233512e64848e64896b12d471d80231cc512d600d801d1ebd12c635786ec893b132c47d4495895a42b2020c17d0081124e34a90288923038c8dd448ba68a47b2244c05f1e39121e9348f28890b1a449348f1c89071a4485e444b8d22112a0c4c18925c911de8e38473806646e2238c6951d4511be02e8f1888db1e2c45e847f13d62262234c01f1d411176031805b1e69116e348902288a31a5c8e2440b8d2a391a0aec6af02ba102a227c69523d9112e34a90e888930f94214444587ca34820ffc38103fe23f221bc4f50a5e37a423c865a83ff14bc0ff44038d22100a218c427008910be240865a88531a4491044258d2e471a0d4c1a91025107e34891fe81f714bc28680fa88371a5479143e58d2e0f92202c6952381100e34a925a854f007c491416780ba018476a40f18936059c153407780d603c403b43eb803e3aba1f2c691000247221f0c565011d0f2602c878a851f0a3c04f43c780be3bfa1e0c4ab0a390efe00e841c877b00441d543bb87de31721dbc5e524f90ec63478f78875f006c031841c8677447419d8880875715fc00e937a87370fbc192839a8633166c18c40c987e603221d4c44f0e3d0e9e2558de8854b1c1c33886690c060a921d2c0c50b2e1c1c14d8348874723549b9437181aa093a16fc53305bd0ba693d83ed0b320ba49ba433187da31720d7c33108860dc421040c5835e03121d0c70318b90b362cc82cc82eb16641e481050a5105c60b88d2502e90e7e3548c84873708f47bd8b610b420ddc00680c30c9e1a021ccc7091b3907a60f48406872f0bcc95783e725b207d20cbc2f3255e15940cb42b38566233a15bc3ef056e4aca1c8c7090636039a027c2f3255e0f9c02781f4871b1bf42b2836487171c244338116870b110c1c1c42313f2167419e41138b42044a0fac56503ea37a2194c5a119c2352c2eb875286331c1c192875682a730241cb83b506520bac0a98b0685b723c40e4426585ca0732024c3f300924aa2062c2c712620a6c06288d6835f165c2c885890aa609940d781828243355c09042cd8e02041429482da83d7041c38785990a520f220e6c6c903d6073a0d2c2e70e060c9c0e6815b063206941c582cc849f1c1c3d241898b422d840c480c1072d076e6048397076a071c46b41d9802e0762077c0ef049e01420b9c1db02e50df68b4869124290d6603289d083270a7c0c943498e9e0d243ab43478332064c1a3835886f70e3c04f4379957a101a1bbc5a102f1070e1c581c286e70d8415d436b8d5a18a21b3c4071bd22d7c2e6845286bf1c3c083879c86b3041495343558e0e1d3a174c2e90aaa0404310864726790d3631086270a4d0cce12086f3072208aa18ed1a71f86441a188c3db071a09ca174c5550202149a163c5530e021492147c4ff089509c603c87fa84cb1c046e8862d126109760c184530485094e25184068487153c12e420d8a9e22a20fec6fb1a6233520d7c43f080a13dc47d41518b3a054207dc835027d01d603a80fb177a0f445ae419f892e12420b3c06b041903263808c5c81571c1c1ea405783ea08aa000c6b1099e10840cf85051a6e133c00088d70b1e167c2108821033e14140c186b1093a24740558057012303248e04057800207f426788d70b1e167c210819f0a0a060c358849d08de189448e80ab08aa218c1388057002e021e00c8ee880af07f4267800111ae163c2cf84211042067c28281830d6212742378625123a02ac22a88630c4617641d08271010e015c0488573084e312437c850b16be1b74121816705a20884028817b035e094c018902684a72c447f8901905760d8481541af8a6a22420b3c229009e059a000c2710001052e02d8f1c8003052c02b850b012207f426786b107420fc4967857310a201642108427035e0004237847904a609940118fa51ede4d3c6de4265899e07f4048805702964b3c2b986b10a1621442108427035e0fc41d08059000211bc23c891f04a7005c77f8f25016636f478988cf006249cc44b8f208003108421385730a16176432286011256189430f800126f6005c00c8eff1dd202cc09f82e51e2500060008023189204947d041af899e024435880570a16052c9678421084e15cc1f890791de642d42f48dbd002e0ccc46790b124e60ff423c848708de42bc3228d3b1255052e0a584c7035e4b3c0f8c2e903e1052e26786b1214a094c600814b1a6d094e88283a11f2a018401180570122470c0f285e903fa4b3c78a8573078a1454942901b11a20d5c232931105ca2bb416342359ea2004471e4209a45a1a3491441af899e1084358846f093206ba0efd2290d2245d2095cf850d223eda072c6951f7102b600b80131c45015e26780571c42108421386b108de11e40348209015a0e847cd8f1b2216005c07285e321550396267805708424b3c2e386b108de13fc2cf834d1a6d015e10480ad07ea02440fe84cf0d620e84132806908d2108496786450b8e180433986250c3e188c14784550dae2d7c37c81df0452015c168817b01ca169c43182531f363c6c8859155204200940de812b0469094e00b80191dd903960488265041202b403485d9074203920efc28f0d6202441328209015a4b3c32286010c4611a436e826d0dae1be433983f5099e10842e3845500d217640fe83a104a6013c0c0816701cb20840728f1b002e))))) (q (q (q (ReplayFast.packedGroup 6 0x8bc8644003800606645af8f768333000c02281991d5a0044009903d2406012c1be419980063d9c001804503320684146868d22ce3aac025801120750a368b28ea90096004481a41a1808a115c0d084a11d4e445c103801103ca17ac81684c506de11946d48b2083433a240099160833301140d08199051a012c14d868d04123aaa14dcea9001e3ca2146ce89001e3c1a0cccea7001e3c9a001c19904b20bf40228003018a0b5212cc6950919090e1218eb5002e38ca121c00f00263cea0f3ce2d002e3a520ccc199035e06640f3820d841a07a414d843f0a71079e02281e7009607ac1048e33002a396a104c00f00223bc2025c101009507ae0f58801002a1a3471841eb801e004419c41e7808a079c747800f1e21079e022873f001e0d3a0ccc19903ce2d7c8d1868d2335079e02282090026128474841a1802606820ccc045033207ac8ae8003049a08ec17b81e683d70114001830103cf031412c4199808a06640f38eb509423a3a0f3c04508ae003c0088013208e3cec2628207225636a41b7846503ca4c720ccc04500060c0406281991cf201142508e74839b1a3475941a1802e12847154199808a004c16e41758d1a39b20b9c44305361084121849e818b07941b085eb163d00e62cc90fd0071011602280c50cc1049e11483430455031638580c5020e093c062804503d6112c3488695045a049c387810700c605cc0d7833f20d207341468ec682e71c3c012869507de31740318172824f041c38782e506ea0b2c1d6832f07ae0db2062c199008a068438381750906068438381750332049c06281e72149049e0d0819903ce018c0228025024e1c1c0ba90a483cf1c1c0ba83ef18ba165c12783f501aa079c46b90ed059b12dc10a420b816a04fa0d0c199008a018c012878b117a1a54348844b26ea12dc92e843b2285066602281a104160664062841e833306640318045004a049c0d091a504170684022820b018a07ea105c199008a018c0128127008a018c0d08465158d02d611480b5045506861f781990e0e01140318c5d0342009426191ae83430fbc0cc870718ba01140318025098610f45634199808a1a540d0804482e7470426191f2807304142cc8039053605cc174834704160662150c05f00c63b52022c0450e1e0a8408380e7049e0c2c18a835f0b2216240f588ad03020b8462d822a854b018c7ca42a1808a041c1278832851b14bc1688200809706bc14d804a82770a0c181404ba5c6155493d92d70d4a04ea022c47b0096115c0998044842b10ec1b088b910e21962099c5972532108c5af8133018a0a9422a41338e0e0fbc34585970846447c371874f060a08e2022c0450f363e74022c0450036012c09982a1003608543468ea30072470210ac02326c904ce022804b042a0fd4011868d21661664082929910d22d7c0998454842b006c15041db8b3204144348d4b026719a42ea8172808b018c025878b000a22f43f6813303b64cdc90a91ff0a7a06bc14d81e9047e3aa4213843f008a034c794820d2236060c21d85911119076e099804b03b60854146868d23f50a3603180050fda115c14686b50d1a47dc8e087930a7a06bc0f4823f1d46109c02280d31e4608341b782cd22250a365af8063000a1fb43b088730d1a0cd48e0828d1d450856062821483b704cc02581db018a46ea0edd1ef03b61ad403180050fda115c8dd91eb16be14f40f487931d3a08fc213804501a63c74106836f221a0b366d4867b0bd61f320edcb5f23d247bc03180050fda1d8443991bb03b63a74146c53d03d2034c11f84308267012c14680630e02130c09980630e02130c06491e8851b018c166834d06aa2174146435596be0fbc43c847908fe1a347978c5d0d52371405b826f1a16372436e830305ea074c1418d6109890d368d682cd8ec2018c166885d10e621e423f868d23f60cd62ba82d105760d8488942cd80c61d8443982cd10ba47a2166c87908fe47bc0edcf1d1b8a0b441b9910c82671a3406491f280970fbc02581db0266165c6378f8b1eda0e949b78f8483b7012c7c18f9108c204ce350804b8e16012c38381750266008c846413380961c1c0998175059a03140ed9160859b012c0998063024e4584383817503b7130484841278e0e165c09385d90a4a36ac1a441278b2e49f425b8127066a0d52099c04b0e0e018c26183ef18ba4562025c70b264a12ec011801b059a006c025868d22e606bc747404b8036008c1f784df09aa1a3484f8e8f0d521664082886926ea111c87e800d084e12dc24f83fd069a11fc09981db02e609bc02587fc89bf11f4346909f26ea21a425b842707f90b361f790991d1a041400682cd007245bc2cc817510d24dd421384b707fa11e423e847f232a3c346e280b703b60d2c6e482f487fb33041fe44bb8b0e018c3c588bd21f2466c21d8361096e4dd425d4461849e1c1c0ba8f5b0b2e040446b8f4d217e12dc23044d58d1a4672260d1751f0a1304879439986360e620c5d29903150dae5b6857a80830074020436389320daa1a8c35106c5062607e818883eb07d4957438d809e0e3211ac8170469134e2a488f6866718b4199429980360a620f3c1e722510f1e03283c6809f013c3ca4497892e183a01dc0170075133e1a985aa831703f40c544cb879e2062264cf9d004642b2261c0d5055913061b0825e8977) (ReplayFast.packedGroup 6 0x102151c4c7054506a6015837281e303c40d441db80c2076a0d0c065034107d617981f488c7115c0624033800600ca230c5d3099d0ba629b82e888bf238446c8e0e88b3129c2b08de888ab07944938bac8897000c3bc416782ce3dba223c6e11b010d8e23f8f2284e31b0c13840f59bd2101c07a8ca906c505d60ba8e708887006c21b40ed820a03b221ec57d1b7910ee0318bc68863014c3bc4415a68a3b1a086c021085a04340cd841508b1108602f8ed8807700ec459441f80b63c62205c8f1124101c6034807088071c0433a43fd897a10ea1fbc5eb25350fa6144818282e30384192817087bb01343fe40fb80c21f5441885e9074a03ec9bd43a580c215ba1bac01b00b60dd21bec49f0ddd0b6e00d82da86ef1c1466e437581a6118a0d4c00709e2126c0d4847482f70004062407d8a5e04fc09e81bb02f601f41fb804286e7008c00e8e3e86e3018c0328f7286bf000c1aac63d0c09072e0e58408869b1ae415dc415146d085615d929710e614bc45d821483970a1467d84d70d6223fc65981ca868f01942374343951e471a19cc01d02fa0f7219ac68d21a509c63498270849f008412742718d1e43a2035c4d100d606bc1388074865f13440d7827101450c162f383ca85d30b6410042dd8bd62264682929a85ab17941df42cba672498c45492b9116906ce08c81b681db166c07080ed0f6a06ca162c01916dd03b62cd80ec849f0d8412742c1958a36b2148c537196d01de00380770a11093e2f483ca84633dec1928ce0845f38f401184b8842b29c422f420980c6006c10488e51206242c38e420b8bca006c20e420980361d82102d11905f506e6179820a83130fbc63741158a6a209a062c0c5221a1a445af8114814f017c2f2847f03be2a2c053412b81ee204205fc5e5017d045687780c5822a03141c28230822b045406291a8822b04540628232825313742584115818a04548a991b7016642a41cd8230822b031400191d2818b06bc062811510fe417c2138129040a038c0d685e707de077c16084868253031482f82c5022b031416a905f01aa000c01981ad0a7615cc42688d3116e417c2f383ef1132121478240c5818a2d7c95a914c818b000c1f78b5f05aa031408a8033001a0b2c09483ef18de0b44059926d101e0dcc396820882532d7c117411596be03560fd914e818b0b545af80d5018a02cc08a812b0d223f4c7b4847d03122784094412b81660194012869109ca49b40a689d1025637f423e8ee502522214459852f0ae623e446b84b70372439c0c4906683731bf4148821520d504ae872818920c9045616a8b5f01aa031405980030066179c032926d1016203c0a6820906c206e415e81e305ee0ddc84640c58256179c032824f24da0534405880f26921a449148361018a0dcc0db90c9022a0624822424f8bce0194936880b101e05348ba836106e6213c0db909116c2062425b90070232346206ac2d516be035435083ef000600cc00680b300ca093c01286950d22112c936925713a237f4834886f0805093e2f3926d101e0b74432915d0d1a093c8cd88b906c211ac3a242dd85ba1a348ce8dfd233d0b768ca8dfd232d0b565af82d500064cd216ac00322a90b2e6e2806c858b000c8b18003261908268508b61031212dc9329016818b019417e80c48177005c05d400380064c1c104429b80520074747428d80be3c12041c1bd0105099602f8f1484a700048db41df802e077a038c10100e1093e34689c121f2466c8c0919508fa05ba121c01708d90826104822f87f220ca106d0b30d1a42b2104c00303d7137419d828503b9077e23f92751131076e02d8efe82670a1c96b40038002000c09983a503d504ce0998003046504ce00183ef03b604cc8b591870e0e31740ef41338e1604cc00181eb83b6476a0efc3712305076e00187c6839b1c1c34541a180c23e62022c89307d100fe1f7806d0019000e001803f08ae01b4955403f8006041c387803f067e05cc269804482e710fc129404586be000a01fc03f008a06840a940e780223aca01fc173034201140018107049e00fc06a801920521a5400c868d201d00fe083870f06be039c5b6824d184e0c5401f82190446014417081348343099400141879dce003c72640038e16000a06ac405095d00e612182c5001e0732001c0030b2e1c1c01c88d7008a0e9425b8b5f01aa077c1028215030e43ca06acb5f0b2e235c25b824f0202006406a901902021c1c0d0805320dd068610a933e8073000c1d287070b2e011401c81a103b607ac3ad821483d7205c73c80111fe9076e40b8ea7002240b20d0c8171d6e00448244199902e39940088fe082a7205c74a80112035039640b8e8b0022401a01cc0030202093a001c0450006115c01c80e5033210145af83ef020a00342cc81530032124a0cccb5f095e2d7c1f78105001a166400c81531cfd03960ed80028097079c0078f14800703940d780030cca0394106804a821f1a347ac404b81ca000c022810f0096066402581eb008906661048e46821f38dc0078ed281cb000c0728b5f0d4103960018045021e06640728013081502b60568ed9001e38f2087c0450942043a0ccce3700263e12087cfb90d1a3eda001c003021e2d7c225908c821f000c2258003008a0664087909f1ce2012c0088fec821f043c025868d16ed0666022908d0942)) (q (ReplayFast.packedGroup 6 0x32e1f886ad0d15021e14e884a804b08cc0fd80250482038c018402583f6005c1208025204e40ac2f280cb204a1a5423a82a92051009604381fb0482038c00b838d01b2089405d91f90d2e47440d68fa500c6009205dc01901c611d49728059122d021e06c838d002e021c120822503f60c5c8fc8f250176179c88a43178bca4dcc13d88d3116e226478f86950d2e3c8c78b82a98e120eea12cce9b0d2e471c0d68f9b24860b6c8ef41fb81b207ea016c02d07d5009600c80e3035a0fbc4ef869104b23f5c3848025154a317492c40d9845a1a5c18b92ef1c2e0b9c11582a90e06036218bc23308ea06bc120801708b61cb42f2869123d63a74886806508bd07660ec82a711160ace008865084830e3499a40d985661cc4120838105ce0364093431391a622e41fc42b386a60c5c1c1831281b30f3c24780d906fd0a4e29b82b316590a262f2845e83c302d41c78d0f03c237a205ec0bd0b25096e0088e30811b02341cf40d986da0f5c1b682e101b1095e149890a84a30ea45134219a03a005478b408784b6021c78a4123824646d210bd10d086e47520fcc8550e3d079e57c822681eb126407a41cd894e157c6f441c58022003c77441bf86661dac39741b58cd2171c30182c683571ab424c81aa831f000480e403b885600ea040ce611de6020485440d987b20e1c58b40d78d62035a028c22719ca07e402840d787e6073200bc38d002d02e62ab92af0f2a035c2fd80b90e0209441c986450eba18946a380d90c0502f633486450691005e1f2801680d30004853403b885a3a7200bc017107a005c01d86910d2a1a5c957826f05e61e54034822d239247b406286fd024e0d941a981c48077005c3ca92af00761a5c348822d036a48cc37e80c507760532004c6a90dfa077437384fb042e0024398403b8466005c957825705e601a40a8869123763c748f780e300be179444c847f0075005e0c780bd071606fc42b801705ca371469085e50d2a47cc06591f6837f079c05ed335037e063c00b8233043209bc6e282d10d2247ac2f28533017a1f7423c8791156d08662f28697043247c48e6847d0e4e03147d082a71d42018c009927e8433038c29980cb0a26472c46c80c5035a3a7c1538f9f002623a20dfc0690e59062e177826b0455005e00b838b10ae06fc0c580170716106c172822b04ae03fc23f805f03ce179401d889883cf0e2c0348258837f005c1c58d208317005c1c581be802f063c34b8069002e473410c80c508d1005e0c58f1b23a6471c00b847f00be03142908e9a831701a40a880e305120c8c78b8f25018a062c0f389de864714cc03480bb00be179441391d08513038c78c91c5002e03140c58e990132221a10cd1f923c64764790847f00be179400b927e838f066c74e414d855209cc1eb825480d30e3403440b98202155c05c4069a66a01a40a68475256a038c01883ef0e1a4bc434891eb23d244346fe846e829b01a40a8869123fe03fc496406980d24cd2047c45708ba1082034c47500d2063c0e38033035a0ad4231822d054e053410c808f0d2a3e8c75191f7002614cc031913c8433053401981ad0432018c3324219829a0ad42318033035a0a9c23880130f16228434a91f310ca0fec51341d980c619820e3c475031e01a40e382b508c605440f3803303160ad423181d9003e11c20ecc8790d2a0d8a0e3c14d08e900fe019803e837f0544202418f82a207ea034c475000201a40a88429268602cc884418b80b24b9204dcf1500b63e52034c47507de0ad40a880fd001a026c03480c5088a03f43828b610b420ca40c58323038d030610c8226813711d40c7800107de03f40068151013611145b085a10182062a04dc2b5018a11141448189037e109c348809a831f0544224409ba48a3cfc0ec8fc880e701cc1bb4099803e0262047c6ff0f2a0bcc3d1808f0e62157404d818e82bb1c140ae86ed0f761384325834883cf004c0f344939f8e14cc7da448d8ab6498a1fcc72b185e2d5a0a8c15107f10236255826f016e342c97f808d04a905461f6934502a102761d384ab04de371409b809c88c304dc026809e87d308fc1b943c3a4f608ac2df928282a305441c6c00308e90d4625f87548513009400f8e4083eb0a2488c89f9030505460fa86b502a211d2134c49d25720fa20fac38d03e9065e2b292af07ce1e545dc82f3032e090423041f58efe054600083c324ee0e7c3968351045a03140fa826908b205421e3c347078e4422134d335018a08b41348691054212321a8c39f045a03fc17281af06a112360d791d51e3a3a7420fc00f0ca1054629d83bb13f2054438842a18542107c7cc43c3a4ee11641bec9f906fa36ac931438d87860e321a8c3510451121e02781f486a30d44093408180be02021c6c475266a121c39686910d2a11bc85691ed00520e32243c661090b1a543488d1323d9120e3268d3887870f0c1fc41f5a55e1e540fa82a90dd10f0e1e1847488f70a743a64379969e0de223ac69725dd0f0e1e1846f8d2211b600091d488d700048d443c38e5a4cd4012838d8d6a08b41c683850d223a740b683c31e3905b6007816c878705cc17d866909b216741a486851a6d0b6e00982da873300641e1406b898e01aa1bacb6d0731069612681a484bb000c12e41db8006243a0b3c1db02cd0dce0078374851b0a348a940418022) (q (ReplayFast.packedGroup 6 0xcc4971853d042e0a0c11e8ded0642056c37b871103ba15543dd8453267100fe0018f9b1f3a22b435481a3000601cc346803f03f206cc29e824b011e029c049c71103ea129c049826d041e03dc15587e905060ee2053c00107de01cc5af86a925660f1c7ec8e471f963b8c00782d51ed5023e1f7837d094e0a9a01fc68d00021aa40d183ef00e62d7c01f80ad1f42029c250808f1b8a02dc11e82c31c763eac1608f70814f3ee41ba8fa6811f023c1ba8fb11f56029c76b408f9fb2023c7e540ad8d5204941d087b0807f00041f780730d5202fc01f81251fb23f2c7dc808f814e3b8a01fcb5f056a1aa40d18001000601cc388839b011e000401f408f815a3eec71e8fb51ec2179404783be817f000400180730d52371416880b7047a0bdc15c8873101e03b408d8fa10a66124c7dd82a5017d046e1f7812505e63ee49a38f5881db37141688073016e08f417b82b910e64a5444f82b500022d7c5c185731a96144c33880ed05623f642f28fca81db371413788ad00021aa40d1800300e62d7c38881d306421b744168479046a100451040b7816e09bc6e286a903462d7c141830305c6372464184a5088d01ce5af870b00e6053c00081891f42236c0768f9d0d1a391c7dc8fcb094210d45a68f7c81db1c2c35480730312236c10e87b100022d7c0fc82cd03ce0a840768fa280e701cc3bc40ed8d1a39147aa8a6f1ed101ce35486b7104622b41658dcb041e060411382f100e6057206fc1070e020c9c173811b062a2a3439880df06da1eac0e140858e021c2c0018085000e03b40c8855312624ce427f84530ce20a740da81ab037d06460018f970762000c385801705fa02e4042810501da23240c88f9305fe0dbc7d283611e9e38e47ae819502fa28e20cac42d08663eda076c01716be0bf2042c70b0172005c17e83f301da0c8c6b48161049a0bb40068195010a1fca191c0ed06d21c2c05c87010006064c17f83291f663f147a98fa91f823d8c7b98e3f086a0c8a194c7010e1602e41b480ed00060bfc0c9868f0e321dec7db8f691fae3de47228771064705f41b0836f147103b600b82fd01da112a0fcc1f91b8a02dc53a84ab04de11841d3431183523d7217ec0030a85082629b82d904110b360f484410a7a092c22c82170506127c0ee42cb845208ac1368302834306849348346858310d45a642a784fe317413686b284ff22b454e8181061e2a74181823a84ab4554093c0e3229d036609380d905ea0954672427b805e00440c34259803a006c7b1425188660fa2119cf2306e63e8a039c24b00e508b646482e3018106563f98db9032a0cda10fc00101e908763df8814842f0c0c10788ae83cf2a7429e837d0496129c3d3820f0db904a6142812883b30c6c1bf823d070e4b5206dc8c904fe036a0d9c1cd11921aa40f489f9088222b40c190fd097e036e141820f03660602016c00101b50096348869721a5005e1f28016803f0d842f492930581005e00f801708b5007e23a846f08ea007c1f786910d2a00b469d91ec803f007c348821d03b2079c23a401f8d221a540ec802508ea0314001802d043e08b400f801111c2477c9a38217237508b61f78ec7082a3a0437e8b610b420b34764421f8d221a5474e91ed215a0044016822d05fa239c256857305a208a4093816506a60d142a841e780c600b47ce81e7237605cc22792b9043d087610e86910911087634a869123da1a4411988e1117a004400f8475043a000c0168b61096e4cd41db825109da219492c425190ca3d1a119c475004a0314445421d88ea009406281d90d2212243488e9d002208b411982d1043908ce3488494843f087c16541d9804a4ad20b2c6fd0456059409341b385e208aa0b2c767187902ee1b085e9074a018428c882b0fbe06ca04cc05f104d00b623a80010466005c34890230d2207640168025002e02ec6e280b701320d2c11282f5237600648d6847508c600cc0f38259054e200c1e488c081771a4434a81d9005a009400b838d044a46ec8d6816508c6079c153831104f602ec12891e8862347c47d08aa523c5094616c801910be2a94128889d1f4621547d2427ba3c2490c704416580321a5c0b291cd2396471c16c885f04f6094444e885523a1076634891d50d22005c81186950d220fb4245838d045a005c0168289004a1a448d683ed06220c8c23191df03b247ba191c6910a7612148ef91eb0ae621ec85643118d2e05948e591cd238e4d1416c85370cba4742144c08d03f302dc137839f095629d435583dc811b09bc1e0808c83cf00cc0d640d987be0f6c093402d8d22475400b81f9004a079c04c86950d2246b406c86ab005a06248f6402d8d2e059478b901d25ee017c1f6802c83f3009418840d9802e079c04c86911e3a017c8118e9d23be47bc14491ea8133000c0298164805b1fe434b802d08fe026491a8eb9003e0e6204cc47f05b214fc70086f1003e39ea016c69701b2486c757802d24320b6404c85190a6e24340fc41e78d2247540128017045a11d423181e68623031423a41e7843a0f6c18881e6862f3c5c02e910680ff205c03f8eb0838b07141208e4e8553444c02e8f228483004449c421d845608a409383d716cd01fe40b80112081009601286970d2201fc8e441958cf206520fdc945043a0cf2012c3e50049036634a8697243901ae0358483065d) (ReplayFast.packedGroup 6 0x4da431e4051849a058467f805126a2057c11b404380d600940148043018e47fc8fe839b0405031e03580250052041402180e3241e48141cd827880d700940148105008601ac0718b1a80d700a454c4043808601ac071807480d7010c0718025020a11da021c025162646d41cd8090804b009402190a7004a01ac01990a4804b0094001850b00ea429a012c75f004901ae01490a2804b08349b4908d018e009408190aa804b01ac29e823f03d2109c21f8b5f004a00a4734911906763d941b98ef505f60422081c0c70a7a08fc0f48427087e2d7c03590b50bca398488c833b1eba0dcc1d78ef300220bec7ef405780ae37a2078c64f0c9a235a05bc1e9087e11043b680b6810300a402483e1021101ae035870b01e21034040806b002e002c9a280250052042418480ff8d5202b41418b5325da06fc11e84e106ce0eb4323819081e301ac00b800b268a00a4846870b0212042c16683350bc101ae0358093018f2e1485340938016317429e824b115a00a400181b301250206012802901e21034063839f00d62d7c67d828505ee37b437b83670da608ac16880810572428a040c08110e5031e078801700164d14184809d80164d14014800716be2204142870b04961ffc084812f16a6027413180c681e3005c84690a701ab0a1467d8b5f02520e7c2a640698bca2a0a016c0070936204c1a08366804f009c1884025804a00b435880d501e2072c5af853d215a01a47798f5d04a23982012c00100490356014804301fe038c06a8033214d03fe02180012189035685d8003216d010e02180758d1e4d6a021c0e3150900a6021910d0d1a010c014811b2225010e014811b0392038c048804300ea035423691c881ab01d406a802902360d5403a8029023603fc5af853d03d208fc213868d20523a8c8ed801d002210e403c87d105521e2206ac10300d242a203ac0290236040c106802902362d7c0e485e700ca03fc03a868d06aa40a47518feb00220ebc05f4075a04647b45af83bd1d39010e014811b0c7900a600b881f0392038c00b914f217e010c0e4801701fe041c014807722a60f1c2f380d500ea053480a81ff01f60eac726414d870a03ec726801d086d01d606a81c9002e041c014807722a6179c02183c70206001c0a681d3070a4ae413489f900ea073425b821322b5074e07f80170392010c083802900ee454c1e380d503a600540ff8437003a0d3c14d41d38bce3c440ff80fb075638aa0a6c1c9002e041c03b91530bce002c7c083c50ad21cfa06ac10300d7005c8464029802e040c84680430392005c07f900322b23c1400a806b005210bc0e1406b81fe005c80180431e0a00548ac81c9020606bc743801d085e01ac8a94043802e040c8468043035e072407180d4808707240718017229e072400b80ff00f2454c85f90031d0e00740328007002205f43c4865b0fa211e42038de9084e14bc02190c10299072600b8107029f45548ef93190237046c0a741c38002454a050cd131f01009e05080270352006c733408d811a07e20dfc6f716a505d61248226807300241e6818916be08ac168827f050608f417b817511ca128401c41758036008c0ba41b59cde1a3475a904724560ba486741aba36a472485381b11e2d068e11d813b0479061e13b86ab1b8a1b7468587a905e903ee0c3827b01f506463679384825f0f341da82aa81f7005471540498006154c024812f126203ec00b93390b8e06aa07dc931080604bc0d187010aa6000c0da93390b8e4ce423c8017037e03ec0c88758836b24c4097855300064ce42e386cc832317ac0e4412f8aa60b1c6f481910aa637a4163862103461dcc0978003036a070c22881bf22a5070e09781a30ee6154c3808de9058e18840da84790bb2000c0e181c9002e06fc87741c982de231c45c41c3834601242a98de9002e0b1c3b98621025e06d400181ab837e45320d1c1a30aa6000c99c8931035606fe27f8b5f08a506ae2a993390806244433881b48347005c488800303ee45f20cac2f9045906462339280829b05f43f589188107017404141159066454c23f819100de0fbc37e811520063174957838b0f2a118c0a64115a2a601bc14681148323456c0009153183643ba0c2c001103d058e7c08d132119045e1ab811681f72f6c0d7917680c30d84030816301f505763c98bf0824304840e44029804600a47c0415b850e04cc96c8f8681eb093410888ec817f02fc07a814f96da1c2418d823b059215c411540bf817e1de408dc2e7030903d63bc80bf817e01cc3d740ed9a962ec40ed40e198be1e04211407380e60dd205fcb6d00121abc41787bf101902de0f883d280e70b9c0ec822a807f07e4150400996be00fc08d80b71c7e002412c80e10ef1002601f8431007e2d7c05b8e3f017e3d4c00880f51f8200247d0811b047e01cc7df853701da1de47d980e1008e3d8a076cfc503f2087c76d8fbd00be0e8a05bc0091f42046c05f8b5f01da014c41480e10d1e3d547e78f6905262cb416c803707223eb2004c0f5007e002417880b70605002608d80f5007e1de4004822a823703d41258283041e08ac01f8779017e03d4141830305e20b840298fa100e600fc3c687251f7e3f147a98a9f1ee503d667280ed044e099c12240ed807e1de205fc0ad007e02de4118778815b4b8c1078217044d029e5af819701ea)))) (q (q (ReplayFast.packedGroup 6 0x1c9af8097013600fc35780391129015e00481430066142c03540458066142c02b8009028600a402282ef0211015e29e813b0066142c01b853d049608ac5af8009028600a4135839300ae07a421f92d90212050419580f100ba00dc26d811c80bb00dc0f48427007a14f411f8b5f006a1a341198ea280af00cc285822b07260e5413580370a7a092c01e80e116be00d402180e30012050c07686791b5601446c08739028206d4132809b09a246da022c13b0a7901061d78f94807b00f401b800902862d7c0ad800b00024d143b1803f806e010c01980e30a1600240a1802901d22884232836f040e28fc5908145028e4a4201ec041006d00d601a91ed007a00dc01980e3008246ea01ac035007b005c8ab4035806a00f48ea403596be3a7401b853d0012010c18080330afe142c0a18029003a00fc0f480b7221a49b42f384371112221440489fb0f6e12dc23c815903c6067401a80451bd204b408440458012050c01480071576276c1ad80cf009900fe2488032807b000401bc037239200f401b8057115a104c01f91d1008a47341aa8009003a00cc01b8155238a05b478b88230459011601b91d10012007401980430d1a1e4c8e78045220e40747e185e90ab2115431a8f971e2e0be44164045808600cc00482d90a6e095c148403f806e002c9a29030807b00fc17b803c807f015c019850b0a7a092c5af88ad006e038c0048cfb047a06a41418307236a472c2098f1700ee011405380db007e003c8e291d1203a01a48e64057802e00dc8a84045805200cc28580090286042403b809d01fd00f60198017006e010c071800b236a472c8a886a90a7a104c11f8045239a1a3401e91cf203a4d1405382f90159011601b801722a214f412580330a16038c8da8077238a010c00481430016013c0408125203a0e7c8e782d714dd00de0758b5f0c7a1a3c74e868f0066002401b936923de10f48864043808600a48d64043805200cc02180e32349010e34780290d2245348d39337008300cc28580568067005c019804300ea020c04a80a30d1e00240158b5f0d263a748f68045050a0be429e823f002200240a18007047a249417b80d100821fc43e888710f12230c02e91eb032a3c72022c53d047e0044004817d1f3a070414c81e5065a103c0228338818f3a840248e94814700cc57a8042812b00cc6208042810700cc259804280eb00cc0818043800600a48d3810100064074021800322a246d45af80490006473416c8075010e472474b8083047e00941134083800601248e682d900121a343b791cf05ee1c1c3a84075800601248e49107001235a474b868d0106473c78b870709960a52021c101000600240a183f500860b4416c9151239a08a46b48701239208fc74b82ff012a05f421a80470a5e046439b83891409010e001915106aa000c8e4910707ea0404004814300522d7c209829705fe05f40418121086a3c5c29f8a29239a372c1168195025e02140f28a1a8067028c8aa807502a2042c656804300661092027c04f072d028e1a1804308e6170402bc53d04922d7c004814302b607d403a856100ae0bbc050c12b060501d6004814300d700a40844051a5b2172c2114043805246aa01ec00905b21dba016c427183d0096110823b007a08e2004c017004a00b4004810522a900b600b802d0012070c0148043002e0024012802d00a2459407e900521e2118c3468e8922ce004421b801b0141010e00b802500a2002407e806b00860a248ac4043802e0024016805100d601e48a98075005203140059157114e1a348ae934522ae1a348ae86b500ca179c43b915f042a010c168816522b501d600490be80d7005c00490ef005200b403580c5002e002403a9152811f20c43ef831280eb002400b802501fa03ec02885e7005a01d47c083af1d0d01d629d84dd02d6028a028c01700a101ae000802c80a30024093402d80a200248ab868f0059014634b802c808714dc36a402d95a60026012802d00a201ac00491cb04da09fa004c025005a01ac08291c7011e01d40048025020a010c03b8161005a014403580c701fa086488391c508863a5a063c1f92395023e021802501fa00a403a808f073e09bc2558186811f0094035802d011e2a6c302408f804a0934003828519f605a4279407580d6014401691ca80d7014402180250a7a0924125823f03d2109c0d78a9d1fd6023c1838e9f1f3e0dcc78f405180d600941cd8051020a4c649ad406b80a200b40128105238d0146012802d00d61ad403a804301fa0784028827f115a339411f8b51018e072c079814d0bba472474b8f171f2e06f41b980d30d3627720a6c06b005a441a063c06b005a441c35a806b00ea0094028802d008603f40e291c51d2e10dc1aa801b254a3e5a03ac02504fe2a7445683d719fe0c1c952835480d7010c01280fd000e06bc0f4853d13f211040f7824b049201d47f5806a80eb3fac012839b0f5e0094021853d047e07a4213839b000201d400d8373018e3c043468f02818f06bc07e81c5086e3c6203ac0250736010c0d788ea80d70c1c18f812f02ee167c0c1865f115100b657a868f004a0414021807500ee01ac206802d018e01440818e9d23be2bfc1278f1c820f0f7c1eb82731a15040e0148b1c818f01ac1304075978e01d45af8af50086009407e8825004210dc0088b1480d7) (q (ReplayFast.packedGroup 6 0x2c72001c00306bd00ae28d9238804f009c46e831506160abc0e7402791ba0c5418582e11009005606680cf00ce09d2001c003023e0c6400a402390a601b200ac023234d001603880850e0e0ad40028003002a019401583d50092128412680f5184e08ec6e5802505de0c8401381808093019403882b5000a021400a802b0e0e0f548dd402b8e0e012c0248b5f012a02f42a484cb04ba0a5425183db010e00aa025cb5f0942015a01dc303018100ae20385070ea21c541bd80f6804f04d40778055010604c4147401587e6008c00280790e4a00ac00a8071010a008c030803b0d1e46ec0138b5f015647ac74e807f204500ee21d8022805700f400240158076021438383f30046001403c806100561c94347803d23aa03b48f440058046005432b800500e20ad401180150096003c35e404b849a309c11d848f16f900560388b5f000a008c02580ab0d1e005412d8eee802b00540078e548097001403884a100950016002803b80a60212002c00500461a3c8ea80d70c7900160028061004600ac02f87d5116e0174038803b00922d7c3858c5509021a3c8f591ef1d3a18f403f816f01563fc201dcb1300450016002802300c200ac02f868f00ba1a4c8ea91ed0e0e02ba002c05f00ba01c45af80850e0e008c065806100561a3c002927300763f448f440858c7a008a02fc07100be072c0b3405f80ba017c5e3802280cb1a3c011405d9662008e00180231e2e00f4011807100c2000c032805d236a2d7c74b80030092473403f901d01560d5203fc00305b2080429783550e0e0252032c00307e63c5c8e2807906e1017600191c500ba008c0388061056a000c1f984a11e2e01e47cb870b00064744883831d04bd016e13e82810301008e385805b00de000c01191c505ae017474b800f0faa20c43ed887323a2018415a9107063a06ac1fb89f1203a02ac8e7405d96be01c202dc00300e2018400e84128047000c030805b004601d47cb405b800601c402e805b03963e5a02ec00300de019409187d510621f6c43991b500c20ad4883831d105627c416891cf0e0e032c8e58b4b0a5e01742ec81b7079606ec021901c80cb000c0378071056a01248e68317063a2d7c74b8065001e36d480e407181d6040a032c4970aaa0f0c03881ed013901865c28003214d015e0739044804f01241f98017004e041c02b915322120f8c44080e3047e01fc80f91b721523a649b691d480af015c0138017014612cc032810700921c4c1f980c919f60f8c440870b05ee01e40a9808500c2031c23280da80c30194030803b020a00ac41f40a3820e015c013870100920fcc83c91051fe203240158019221e01e41e380a680c319fc0cd8e631c9239cc0308e26810b047c0514057802e000c8a88057004e012400183f307c601e40d58e9680af000c8e240278006015c8e280570092000c47a80d101921c2c5af80df063a02e4013808502124744883815304bd042638080490006431486a8199014d03460818057802e015c25988f50092000c064870b16be037c05c802702a602143ea88b70d1e03441fe910c81a31c0402491c3014e47d202bc70100ae005c8a98f99221242a438581e516be037c1b780b923ba3a6406891a9203e0d840be8a18820f1c2c05c410580061df2081c38d0006454201fc315007d026e18a809a82030c3c18f818081ff092c6e5822281b7008428c88710d1e0af48ff4037806e000c06d40fd806e036a02bcc7d0f92015a07dc5e701f6222420b844c81f7106415d40f387da0032076c063014d01861b082dc800f001c03040e3800e0682070c0070371036e00382be817b001c05e40d9800e2162068c007032501f6003807c816f001c0b840af800e090a053c0070559029600382b68147001c0d2409d800e19ba04dc00706d5025e003830c8063001c0184095800e0cfa049c00716d5020e003829e8103001c96f407b800e069a03cc00724d101de00381ac80eb001c204406b800e30a2034c00702790176003852a80af001c2964051800e05e2022c0070271010e003813e801b001c006403f800e0b3a01ec0070ff500de02892d6806b0f3c097403387c2065a014c0130219002e003878280134b94003c0330a16005c0038255002e001c0149153007a002c00485ac805300fc01b803d070a001c01482a300f2131c03d8107006a0362004c017000e029401b8017000e00fc8ac803d070a3a1c0198009003a05b478281730ca200441029002807f00dc01e8385000e005c019850b0012346c0468077051a454c743915f1e0a007420f403d807e005c003915c806b00dc15187d9099a02ba003c0350d1a015c0038037007a024c021403d806e001c0f4843f005200240a1803d008a1ffc5a982cd03f9010e01b853d04922d145af803d00ae3a8c00381e9087e109c022823f1fd61bac26c82fb046500fe3468034800f00dc3b1800680733714462873926a61bca003c009028600dc019850b16be14f4125803d01da014401480450ffe09240008007168a2d4c01f4007806e00cc285800902862d7c01e80ed1b56001c01c80010a7a092c0288671005201143ff83cd006a010c0718dc50542226c0da4039845600dc01e80450a7a092c07088c50e72225436886e6800f00cc2858037004a0004004814316be14f4125803d01da01443388029008a1ffc124804301c6) (ReplayFast.packedGroup 6 0x1c8a880211066000c1f6934522be06bc8aa801f1d0d00860029002803f00048a9800f002200d2007c457051a01dc5604007800e008434b868f081a00140078023103e0d54811811b00220b148d6878b0a3246ec48683ed268a47bc00f91eb0a6e0b646da86531505007e9a291ef023646b437e801f2219008e00780070d2e1a3c206881f06aa008c8ea806309123e740ca800b254a47ac8dd80b12159008e0e581c12219003e0018a8e800f1a3c74e8b5f01d5001600280370076001c58e8036800f00dc347800f237600dc3478693007200ac00284a1000e008c22b807502ce0112011c003000e00ac01b868f1d82001c0158005094200dc347802901f63aea003c02b000a128401480370d1e008401e834d23aa00a401e8037004200ac00284a10d1e008c03a8f9d000e0d5435b91ee807b000c5478037800600f403a8029007200ac011800f0246471c74b8f97006e006c8d3800723a21adc1aa403d800600a401c802b0046003c01e8f17238e3a5c8da85e703be10d48e4403d80464712014c023220e000c347913b000a00ac01e84a10d261a3c01c803f00520114010804305be1f543c4878b0fa61f44208804b009218f2025cfc91e7e491c06982f300f90126002802b007a12843478039007e0b7c1f886b1024a4502022c0031d8e3b0475d82df0d620fc40928ec48053000c01c868f007e00f401591df00523a72021c0390d1e00fc01e802b0086011423f81c6808b000c01c868f007e00f40158e3100523d0a021c075221100fe244814b1f3a01d48ea403d8046003c890800f152500de01b800480770a2c31e40398072062c13f8004807300ac01c83d705de07440404039800a00e414a800505d6201201cc005007600e402483cf0056020401e822b0112003201ec005007600e434487e9007e011201cc671045a0bcc2ae83cd012e01ec3448038807700ac002803b0126010c1258303007a0bcc9578531010201a40028837031900f601d800f007a012617280458006008c0228049234e013402591c6809b008c883404b8166429a024c02b0d1e46b48568003009244ec74080b12281012600180b323bd01160078b130046003c8da4043800a08e4002800f00761e5401e82eb0126010c1d98804808700141418860807b000c034873d008900ee0158133000900ae5af800480470014011817b05ca35a2012c025045d009e25a839b1f5e006c755402380060014011803b0942009c78e91df1d3a01dc01e910d1f3a246c8ea40278076003c00280230d1a000c250800900b21d8c013839b153a3a8c79191e51f4608b421a801b081647da013c0030056009c8d990b323ca02cc8894027915a056c01983cd0126009a01dc023000a003c0488f150736056c0498033915a03dc0d1402b80062db441e887505ca03f2013c0ad004e01240c0402787ae09cc07f4025803a12e2011c001000a003c3b1806f002b01b400440139d9e21947684005802e000c00a8055021645540119153022a00142318f051d0e01dc00990ef12363e02011c00100a9005600b914f001f00540078b5f02a245440bf800e802b10340078b5f0075003e00a83550056003c01292e3004622ac17c80ad03020bbc05a92a5010100962b2803301c1008e0018023002a00ac1f68043004a012c03584530ce613fc27c9345004e1ac40a4404b8006009400792e308f6008c00a81fb0ea9009600792e300560c8419280ad004a01261778048804b003c19080f7060605d401282288087008c20393390ab6067c015802780da03ca011c00f002a19a4335845307ce101c01181110151008e971847b005607cc05683210ea21a141418350802b003c01580090002005403681e9087e123429e82f9257209a41cd83030656075406c4015801e14f412481e9087e12340048015004e136c10d80c30656037411e862f01b2010c1778100802b000c000800f03d210fc246853d001200ac46b80150b4e060c1958de90c5e010c17780230605005600788d703d210fc29e92e3005603c42cf8027002a016c14082ef015a012605a8080804f0004004802b00d9003e00780010075003e0a88833007605448a9802b051a009c1f68e871e0a003c9a2915f006b00d4328403b82a2207a01ac01b003a058a013c10b004d00ae1f68035268a00d41c581510056121c8ad808d0316457c35384fd00060dbc0748883229a43bc8ac836102b900d60a888330057000c0c5800b25c607e401a886d009e11ec01d83d1009216a43bc803709fa18e4025802b06f22d4a015c00300560dbc35380e902ae0c7433e8bef17e22f9c3c987412479012e00182d304e21f02024d2e310da2d7c0c580f3009200941138175014100d60c5853d02e60c0c17d80350096167c18f80508097002c29e81e9009a123400492e316be0124012804b01b24bd404f404b826e022c6f440498456022404040058092012c5b68053107a0a2c43a82e5000a0d52029d0230d1e1a3480e9029014a0dd2025c04b1fe6000c48a804900a6015623a881e80a7005c85f85e7229e20cc08a81131e0a423403b8f8124da202c08b884e809301240258151071620ca025c45b200501261f68037258a408c347868d203a01cc814403796be2db443a82e5045208ac040839301360c0a013c003204205448aa40059ad200da001c07100060d7c18c8005004e))) (q (ReplayFast.packedGroup 5 0xbe003800b000a046c05f821d00a63a8c00d82b323f5008e003800b006a001480c8e9323662404011402d802e453c048811b003a4692012c007001600048ea8025237606bc74e4025802e001c00583ef000a00948dd9157204647bc094891100224b149a28f9d23d646b410491ec804b00bc00b8007001600142f28025229e054c3b18040804b17948ab803520463e7400883ae8043001c005c00b002e454408d86048017002c8d3401d800a0024005890103d6000c010801d0016007c004802b004a42ac8dc92430a7a07a411f802c8057000412990a90a7a07a4079823f084e016460f4025803e0084008801d0012002c15a817b004600949379104804700441f7853d03d203cc9a2823f084e016460f90b504163d72010c003003a00240058033056a05ec00083ef003e001474c8e951d3638e429e81e903ea27e4031934501f207bc75282310bca1cd420e824104d612a40eb809e803b000c15a800b02f60004004801f00320e6c010801d1d323a6c71c873506b90086001801f0032002c8ea8f9d23be13241ae401d8006002400583f5073600cc1e68001003e001400e8535044a42ac8e9822d03623c6a00ec0030012002c1cd8001003a42ac8e98f9b00c627ca00ec003003e006421a83ff113a4a4c00482b5001605ec1fa839b02b6000400292610a2215cc21182b11a9615b42e9839d048e05f4023869f14b5002e00f8009056a001c00e8b5f06aa472474b800b25fa3e5a005c003238e2204952800b047e429c3f791b4803b0d54001801f00120ad400391c7239200840118e97005646d41f6934523a2002c7cb801b0176441a005c00307da4d148e381cb00164a948e28f17214e0c74883801d060900ae00191c70a6a0b6c4f98f97254a429a011cb5f0011008600f8009000e0044209401f8006002415a8005003e00840bd80232042407c72780370ec63d3c03183af0bce00aa01bc003000a40841f7853d03d203cc01a81ef0052016401b93450ca240aa01bc005003a006c7a48f550462043a01ac0d5067500ae0028ff51e96392c7fd8435075e006c346891f0bca3ffc23e900103123ff2011c2b5004205ec002815300420fbc011934500530014520402380060024010853d000a07a40f782b502f6007c810901f2056408c0e285e50d1a002c8148f4f1fe202dc1b0808f109e3f7a010c007000a407200fc007000a063a004c017003e453c001802322be207c010801922aa14d40c29153122e01640044023903e06148a98023005200ac04c801f000a0ad406280e51d0e3c1403b8f81003613d4877402b803e453a014c003003e001440f88651285008e0019154803f) (q (ReplayFast.packedGroup 3 0x3402c80170022444c8ed8fa30fce3f6c16d8b5f0025001e0028003001e1cec08d801d018a440c0039019004e0d64936400b8002003c1fa87630029001e003800b003e046c235401f800e002c00091da8007000c8ef8003003e000c011400f8006003c8ef8003001e009400fc01f23550096001800f0047005c0a7401f803a4c62008d15723da046c00e91ac801f005c003800b000a0004012868d005a06bc0078ff31d32407c8ed89010055003e003800b035e0fbc002801f0012400c00788331d0e453408993450022423416a915e803f001c00581af006a03cc02c802f0046007c00e8fa31d46006c00884372225) (ReplayFast.packedGroup 2 0x21000a000c0078017000e0024801914d003200c48ad800122a61f9c877400787de003402c8003001e0fd43b180010016001c014853500221a347ce91d5221a420c93683590036170a008c003001e0fd43b1800107de001c01485350032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38216 : (runProg 6 (evenMask 217) (s38216,get4 s38216 0) p38216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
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
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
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
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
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
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h57 h66 h67 h77 h82 h85 h114 h116 h119 h127
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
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
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s38216 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3393,(R Z7201 u77 77),(R u1 Z3 1)⟩,⟨Z749,Z4908,Z7695,Z749⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z5760 u127 127),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R Z2344 u77 77),(R Z6632 u116 116),(R Z2344 u77 77),(R Z2344 u77 77)⟩⟩,⟨⟨Z272,Z3575,(R Z7300 u77 77),Z272⟩,⟨Z1191,Z5067,Z1191,Z1191⟩,⟨Z1934,(R Z6006 u116 116),Z1934,Z1934⟩,⟨(R u112 Z2485 112),(R (R Z6787 u77 77) u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u65 Z441 65),Z3829,(R Z7422 u77 77),(R u65 Z441 65)⟩,⟨Z1376,Z5211,Z1376,Z1376⟩,⟨(R u112 Z2070 112),Z6205,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2927 113),(R (R Z6940 u77 77) u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z569,Z4432,(R Z7606 u116 116),Z569⟩,⟨(R u32 Z1534 32),Z5589,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2208,(R (R Z6460 u21 21) u85 85),Z2208,Z2208⟩,⟨Z3150,(R (R Z7095 u21 21) u85 85),Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3432,(R (R Z7231 u21 21) u85 85),(R u1 Z92 1)⟩,⟨(R u82 Z920 82),Z4932,(R Z7742 u116 116),(R u82 Z920 82)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5808,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2376 112),Z6712,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z300,Z3641,Z7331,Z300⟩,⟨(R u96 Z1229 96),Z5108,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1960,(R (R Z6053 u21 21) u85 85),Z1960,Z1960⟩,⟨Z2645,(R (R Z6826 u21 21) u85 85),Z2645,Z2645⟩⟩,⟨⟨(R Z483 u9 9),Z3868,(R Z7444 u77 77),(R Z483 u9 9)⟩,⟨Z1404,Z5263,Z1404,Z1404⟩,⟨Z2125,(R (R Z6248 u21 21) u85 85),Z2125,Z2125⟩,⟨Z2973,(R (R Z6979 u21 21) u85 85),Z2973,Z2973⟩⟩,⟨⟨Z626,(R Z4588 u127 127),Z7631,Z626⟩,⟨(R u32 Z1577 32),Z5636,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2235,(R (R Z6486 u21 21) u85 85),Z2235,Z2235⟩,⟨Z3184,(R (R Z7115 u21 21) u85 85),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z162,Z3456,Z7249,Z162⟩,⟨Z1008,(R Z5011 u127 127),Z7796,Z1008⟩,⟨Z1846,Z5863,Z1846,Z1846⟩,⟨(R u48 Z2410 48),Z6740,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z341,Z3672,Z7350,Z341⟩,⟨Z1283,Z5139,Z1283,Z1283⟩,⟨(R Z2001 u55 55),Z6120,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6863 u116 116),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z511 u66 66),Z3885,(R (R Z7476 u77 77) u116 116),(R Z511 u66 66)⟩,⟨(R u32 Z1432 32),Z5305,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2157,(R Z6318 u77 77),Z2157,Z2157⟩,⟨(R u51 Z3007 51),Z7013,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z678,(R Z4720 u127 127),(R (R Z7650 u21 21) u85 85),Z678⟩,⟨(R u32 Z1632 32),Z5691,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2260 48),Z6541,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3264,(R Z7139 u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3536,Z7276,(R u1 Z205 1)⟩,⟨(R (R Z1120 u18 18) u21 21),Z5042,(R (R Z1120 u18 18) u21 21),(R (R Z1120 u18 18) u21 21)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5951,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u48 Z2468 48),(R (R Z6767 u21 21) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z372,Z3716,Z7378,Z372⟩,⟨(R u82 Z1338 82),(R Z5164 u127 127),(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨Z2025,Z6172,Z2025,Z2025⟩,⟨(R u119 Z2823 119),Z6898,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z542,Z4152,Z7578,Z542⟩,⟨Z1485,(R Z5453 u127 127),Z1485,Z1485⟩,⟨Z2180,Z6416,Z2180,Z2180⟩,⟨Z3077,Z7058,Z3077,Z3077⟩⟩,⟨⟨Z723,Z4773,(R (R Z7668 u21 21) u85 85),Z723⟩,⟨(R u96 Z1653 96),Z5733,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2308,(R Z6578 u116 116),Z2308,Z2308⟩,⟨Z3331,Z7178,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3399,Z7218,(R u65 Z30 65)⟩,⟨(R Z773 u77 77),Z4913,Z7707,(R Z773 u77 77)⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z5778 u127 127),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨Z2348,Z6644,Z2348,Z2348⟩⟩,⟨⟨Z281,Z3613,(R Z7305 u77 77),Z281⟩,⟨(R Z1195 u85 85),Z5071,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1945,Z6020,Z1945,Z1945⟩,⟨(R u113 Z2518 113),Z6807,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3842,(R (R (R Z7426 u21 21) u77 77) u85 85),(R Z455 u77 77)⟩,⟨Z1385,Z5236,Z1385,Z1385⟩,⟨(R u112 Z2076 112),(R Z6212 u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2934 113),Z6961,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z593,(R Z4468 u127 127),Z7611,Z593⟩,⟨(R u96 Z1548 96),Z5603,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2217,(R (R Z6465 u21 21) u85 85),Z2217,Z2217⟩,⟨(R Z3154 u127 127),(R Z7101 u116 116),(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3437,(R (R Z7236 u21 21) u85 85),(R u1 Z102 1)⟩,⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z4981,(R Z7758 u116 116),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1819,(R Z5815 u127 127),Z1819,Z1819⟩,⟨(R u112 Z2386 112),(R Z6716 u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z308,Z3653,(R (R Z7335 u21 21) u85 85),Z308⟩,⟨(R u96 Z1238 96),Z5117,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1968,Z6076,Z1968,Z1968⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z6833 u116 116),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z489,Z3873,(R Z7448 u77 77),Z489⟩,⟨Z1408,(R Z5267 u127 127),Z1408,Z1408⟩,⟨Z2133,Z6284,Z2133,Z2133⟩,⟨Z2985,(R Z6986 u116 116),Z2985,Z2985⟩⟩,⟨⟨Z633,Z4616,(R (R Z7635 u21 21) u85 85),Z633⟩,⟨(R u32 Z1581 32),(R Z5642 u127 127),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2239,(R (R Z6492 u21 21) u85 85),Z2239,Z2239⟩,⟨Z3193,Z7119,Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z184,Z3464,Z7256,Z184⟩,⟨(R u82 Z1016 82),Z5019,(R Z7806 u116 116),(R u82 Z1016 82)⟩,⟨Z1859,(R Z5867 u127 127),Z1859,Z1859⟩,⟨(R u112 Z2431 112),Z6748,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3680,(R Z7356 u116 116),(R Z348 u67 67)⟩,⟨(R Z1302 u81 81),Z5145,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u119 Z2009 119),Z6126,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2764,(R Z6873 u116 116),Z2764,Z2764⟩⟩,⟨⟨Z522,Z4012,(R Z7482 u77 77),Z522⟩,⟨(R u96 Z1446 96),(R Z5362 u127 127),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2164,(R (R Z6326 u77 77) u116 116),Z2164,Z2164⟩,⟨Z3029,Z7037,Z3029,Z3029⟩⟩,⟨⟨Z692,Z4744,(R (R (R Z7654 u21 21) u85 85) u116 116),Z692⟩,⟨(R u32 Z1640 32),(R Z5704 u127 127),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2274 112),(R Z6548 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7146 u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3551,(R Z7281 u116 116),(R u65 Z227 65)⟩,⟨Z1137,Z5048,Z1137,Z1137⟩,⟨Z1906,Z5962,Z1906,Z1906⟩,⟨(R u112 Z2473 112),Z6771,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z379,Z3756,(R Z7386 u116 116),Z379⟩,⟨Z1343,Z5176,Z1343,Z1343⟩,⟨(R u48 Z2039 48),(R (R Z6185 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z6905 u21 21) u85 85),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z550,Z4184,Z7587,Z550⟩,⟨(R Z1514 u85 85),Z5501,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2184,Z6432,Z2184,Z2184⟩,⟨Z3094,(R Z7062 u116 116),Z3094,Z3094⟩⟩,⟨⟨Z737,(R Z4798 u127 127),(R (R (R Z7673 u21 21) u85 85) u116 116),Z737⟩,⟨(R u96 Z1657 96),Z5741,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2314,Z6592,Z2314,Z2314⟩,⟨Z3339,Z7183,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3418,Z7222,(R u1 Z37 1)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4918,Z7716,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u51 Z1773 51),(R Z5788 u127 127),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2352 48),(R Z6656 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z288,Z3617,Z7322,Z288⟩,⟨(R u32 Z1210 32),(R Z5087 u127 127),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1951,Z6031,Z1951,Z1951⟩,⟨(R u51 (R u49 Z2579 49) 51),Z6817,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨Z473,Z3858,(R (R (R Z7431 u21 21) u77 77) u85 85),Z473⟩,⟨Z1395,Z5247,Z1395,Z1395⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6226,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2942,Z6969,Z2942,Z2942⟩⟩,⟨⟨Z612,(R Z4512 u127 127),Z7616,Z612⟩,⟨(R u96 Z1558 96),Z5615,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2226,(R (R (R Z6470 u21 21) u85 85) u116 116),Z2226,Z2226⟩,⟨Z3158,Z7106,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z146,Z3445,Z7240,Z146⟩,⟨(R u51 Z956 51),Z4986,Z7775,(R u51 Z956 51)⟩,⟨Z1827,Z5841,Z1827,Z1827⟩,⟨(R u112 Z2390 112),(R Z6725 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z322,Z3660,(R (R Z7340 u21 21) u85 85),Z322⟩,⟨(R u96 Z1245 96),Z5122,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1972,Z6090,Z1972,Z1972⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6840,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z497,Z3877,(R Z7454 u77 77),Z497⟩,⟨Z1412,Z5280,Z1412,Z1412⟩,⟨Z2141,(R Z6300 u77 77),Z2141,Z2141⟩,⟨(R Z2994 u114 114),Z6991,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z640 u9 9),Z4656,(R (R Z7640 u21 21) u85 85),(R Z640 u9 9)⟩,⟨(R u96 Z1601 96),(R Z5649 u127 127),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2243 48),Z6508,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3206,Z7127,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3509,Z7260,(R (R Z188 u66 66) u67 67)⟩,⟨(R u82 Z1027 82),Z5024,Z7815,(R u82 Z1027 82)⟩,⟨(R Z1868 u116 116),(R Z5871 u127 127),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u48 Z2456 48),Z6754,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z353,Z3699,Z7361,Z353⟩,⟨Z1307,Z5151,Z1307,Z1307⟩,⟨Z2016,Z6142,Z2016,Z2016⟩,⟨Z2775,Z6883,Z2775,Z2775⟩⟩,⟨⟨Z532,(R Z4048 u127 127),(R (R Z7569 u21 21) u85 85),Z532⟩,⟨(R u96 Z1456 96),(R Z5381 u127 127),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2169,(R Z6342 u77 77),Z2169,Z2169⟩,⟨(R (R Z3047 u115 115) u127 127),Z7043,(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩⟩,⟨⟨Z714,(R Z4750 u127 127),(R (R Z7659 u21 21) u85 85),Z714⟩,⟨(R u96 Z1645 96),Z5712,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2281 112),Z6560,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3317,Z7156,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z249,Z3559,Z7290,Z249⟩,⟨Z1141,(R Z5055 u127 127),Z1141,Z1141⟩,⟨Z1919,(R (R Z5982 u21 21) u85 85),Z1919,Z1919⟩,⟨(R u112 Z2477 112),Z6777,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z392,Z3761,(R Z7412 u77 77),Z392⟩,⟨(R u82 Z1351 82),Z5183,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u48 Z2047 48),Z6193,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2864 u55 55),Z6915,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R Z559 u67 67),Z4220,Z7594,(R Z559 u67 67)⟩,⟨(R (R Z1518 u77 77) u85 85),(R Z5508 u127 127),(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨Z2188,Z6448,Z2188,Z2188⟩,⟨(R Z3104 u116 116),(R Z7071 u77 77),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z741,(R Z4858 u127 127),(R (R Z7679 u21 21) u85 85),Z741⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5745,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2327,Z6604,Z2327,Z2327⟩,⟨Z3355,(R (R (R Z7190 u21 21) u77 77) u85 85),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3425,(R (R Z7227 u21 21) u85 85),(R u1 Z44 1)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4926,Z7734,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u51 Z1785 51),Z5800,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2362 48),(R Z6672 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨(R Z295 u66 66),Z3632,(R Z7326 u116 116),(R Z295 u66 66)⟩,⟨(R u32 Z1218 32),Z5097,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1956,Z6040,Z1956,Z1956⟩,⟨(R u51 Z2633 51),(R (R Z6821 u21 21) u85 85),(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨Z478,Z3862,(R Z7436 u77 77),Z478⟩,⟨Z1400,Z5259,Z1400,Z1400⟩,⟨Z2112,(R Z6236 u77 77),Z2112,Z2112⟩,⟨Z2962,(R (R Z6974 u21 21) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z617,Z4560,(R Z7621 u116 116),Z617⟩,⟨Z1572,Z5620,Z1572,Z1572⟩,⟨Z2230,(R (R Z6481 u21 21) u85 85),Z2230,Z2230⟩,⟨Z3179,(R (R Z7110 u21 21) u85 85),Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z158,Z3451,Z7245,Z158⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5002,(R Z7784 u116 116),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1840,(R Z5852 u127 127),Z1840,Z1840⟩,⟨(R u48 Z2405 48),(R (R Z6736 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z334,Z3666,Z7345,Z334⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5131,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1978,Z6108,Z1978,Z1978⟩,⟨Z2749,Z6853,Z2749,Z2749⟩⟩,⟨⟨(R Z506 u66 66),Z3881,(R Z7465 u77 77),(R Z506 u66 66)⟩,⟨(R u32 Z1425 32),Z5296,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2151,(R Z6306 u77 77),Z2151,Z2151⟩,⟨(R Z2998 u114 114),(R Z6995 u116 116),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z644 u9 9),Z4688,(R (R Z7645 u21 21) u85 85),(R Z644 u9 9)⟩,⟨(R Z1624 u127 127),(R Z5671 u127 127),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u48 Z2253 48),Z6532,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3233 u55 55),Z7135,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨Z194,Z3528,Z7269,Z194⟩,⟨Z1115,Z5036,(R Z7836 u116 116),Z1115⟩,⟨Z1873,(R (R Z5907 u21 21) u85 85),Z1873,Z1873⟩,⟨(R u48 Z2461 48),Z6761,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z359,Z3706,(R Z7371 u116 116),Z359⟩,⟨Z1317,Z5158,Z1317,Z1317⟩,⟨(R u119 Z2020 119),Z6158,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z2782 u114 114),Z6891,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R Z536 u9 9),(R Z4120 u127 127),(R (R Z7573 u21 21) u85 85),(R Z536 u9 9)⟩,⟨Z1472,(R Z5411 u127 127),Z1472,Z1472⟩,⟨Z2176,(R (R Z6401 u21 21) u85 85),Z2176,Z2176⟩,⟨Z3054,Z7051,Z3054,Z3054⟩⟩,⟨⟨(R Z718 u77 77),Z4761,(R (R Z7664 u21 21) u85 85),(R Z718 u77 77)⟩,⟨(R u96 Z1649 96),Z5723,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2295,Z6566,Z2295,Z2295⟩,⟨Z3324,Z7172,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z267,Z3564,(R (R (R Z7295 u21 21) u77 77) u85 85),Z267⟩,⟨(R Z1173 u55 55),Z5062,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1924,Z5992,Z1924,Z1924⟩,⟨(R u112 Z2481 112),(R Z6783 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z404,Z3810,(R (R Z7417 u77 77) u116 116),Z404⟩,⟨Z1363,(R Z5189 u127 127),Z1363,Z1363⟩,⟨(R u112 Z2061 112),Z6198,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2870 119),(R Z6926 u116 116),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R Z564 u67 67),Z4248,(R Z7599 u116 116),(R Z564 u67 67)⟩,⟨(R u32 Z1523 32),(R Z5580 u127 127),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2202,(R (R Z6453 u21 21) u85 85),Z2202,Z2202⟩,⟨Z3115,(R (R Z7076 u77 77) u116 116),Z3115,Z3115⟩⟩,⟨⟨Z745,(R Z4900 u127 127),(R (R Z7686 u21 21) u85 85),Z745⟩,⟨(R (R Z1733 u33 33) u50 50),Z5750,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2335,Z6618,Z2335,Z2335⟩,⟨Z3380,(R Z7194 u77 77),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3394,(R (R Z7215 u21 21) u85 85),(R u1 Z4 1)⟩,⟨Z770,Z4910,Z7696,Z770⟩,⟨Z1749,Z5768,Z1749,Z1749⟩,⟨(R Z2345 u77 77),Z6634,(R Z2345 u77 77),(R Z2345 u77 77)⟩⟩,⟨⟨Z275,Z3577,(R (R Z7301 u77 77) u116 116),Z275⟩,⟨(R u119 Z1192 119),Z5068,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1937,(R Z6008 u116 116),Z1937,Z1937⟩,⟨(R u112 Z2487 112),(R Z6788 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u65 Z446 65),Z3830,(R (R (R Z7423 u21 21) u77 77) u85 85),(R u65 Z446 65)⟩,⟨Z1380,Z5217,Z1380,Z1380⟩,⟨(R u112 Z2071 112),Z6206,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2928 113),(R Z6944 u77 77),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z588,Z4436,Z7607,Z588⟩,⟨(R u32 Z1535 32),(R Z5597 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2209,(R (R Z6461 u21 21) u85 85),Z2209,Z2209⟩,⟨Z3151,Z7096,Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3433,(R (R (R Z7232 u21 21) u85 85) u116 116),(R u1 Z99 1)⟩,⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4934,Z7747,(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5809,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2377 112),Z6713,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z302,Z3644,(R (R Z7332 u21 21) u85 85),Z302⟩,⟨(R u96 Z1232 96),Z5110,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1963,(R (R Z6054 u21 21) u85 85),Z1963,Z1963⟩,⟨Z2646,(R (R Z6827 u21 21) u85 85),Z2646,Z2646⟩⟩,⟨⟨(R Z484 u9 9),Z3869,(R Z7445 u77 77),(R Z484 u9 9)⟩,⟨Z1405,Z5264,Z1405,Z1405⟩,⟨Z2128,Z6258,Z2128,Z2128⟩,⟨Z2975,(R (R Z6980 u21 21) u85 85),Z2975,Z2975⟩⟩,⟨⟨Z627,Z4596,Z7632,Z627⟩,⟨(R u32 Z1578 32),(R Z5637 u127 127),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2236,(R (R Z6488 u21 21) u85 85),Z2236,Z2236⟩,⟨Z3189,(R (R Z7116 u21 21) u85 85),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z163,Z3458,Z7250,Z163⟩,⟨(R Z1010 u18 18),Z5014,Z7801,(R Z1010 u18 18)⟩,⟨Z1848,Z5864,Z1848,Z1848⟩,⟨(R u48 Z2411 48),Z6741,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z342,Z3675,Z7351,Z342⟩,⟨Z1284,Z5141,Z1284,Z1284⟩,⟨Z2004,(R (R Z6121 u21 21) u85 85),Z2004,Z2004⟩,⟨(R (R Z2759 u50 50) u53 53),Z6864,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z512,Z3886,(R (R Z7477 u77 77) u116 116),Z512⟩,⟨(R u96 Z1440 96),(R Z5306 u127 127),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2158,(R Z6320 u77 77),Z2158,Z2158⟩,⟨Z3009,(R Z7016 u116 116),Z3009,Z3009⟩⟩,⟨⟨Z679,(R Z4732 u127 127),(R (R Z7651 u21 21) u85 85),Z679⟩,⟨(R u32 Z1633 32),(R Z5692 u127 127),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2261 48),Z6543,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7143,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3540,Z7277,(R u1 Z207 1)⟩,⟨(R Z1121 u18 18),Z5044,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1899,Z5954,Z1899,Z1899⟩,⟨(R u48 Z2469 48),Z6768,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z375,Z3719,Z7381,Z375⟩,⟨Z1340,Z5167,Z1340,Z1340⟩,⟨(R u48 Z2032 48),(R Z6174 u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2829 119),Z6899,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z544,Z4156,Z7581,Z544⟩,⟨Z1499,Z5459,Z1499,Z1499⟩,⟨Z2181,Z6418,Z2181,Z2181⟩,⟨Z3078,Z7059,Z3078,Z3078⟩⟩,⟨⟨Z724,Z4777,(R (R Z7670 u21 21) u85 85),Z724⟩,⟨(R u96 Z1654 96),Z5736,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2311,(R Z6580 u116 116),Z2311,Z2311⟩,⟨Z3333,Z7179,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3412,Z7219,(R u65 Z32 65)⟩,⟨(R Z774 u77 77),Z4914,Z7710,(R Z774 u77 77)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5781,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2349 48),Z6646,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z282,Z3614,(R Z7306 u77 77),Z282⟩,⟨(R u32 Z1203 32),(R Z5072 u127 127),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1946,Z6022,Z1946,Z1946⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z6808,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩⟩,⟨⟨Z459,Z3848,(R (R (R Z7427 u21 21) u77 77) u85 85),Z459⟩,⟨Z1388,Z5240,Z1388,Z1388⟩,⟨Z2083,Z6216,Z2083,Z2083⟩,⟨(R u113 Z2936 113),Z6964,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z595,Z4480,(R Z7612 u116 116),Z595⟩,⟨(R u96 Z1549 96),Z5610,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2218,(R (R Z6466 u21 21) u85 85),Z2218,Z2218⟩,⟨(R Z3155 u127 127),Z7102,(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3439,(R (R Z7237 u21 21) u85 85),(R u1 Z103 1)⟩,⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4982,Z7766,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1821,(R Z5816 u127 127),Z1821,Z1821⟩,⟨(R u112 Z2387 112),Z6718,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z309,Z3654,(R (R Z7336 u21 21) u85 85),Z309⟩,⟨(R u96 Z1241 96),Z5118,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1969,(R Z6078 u116 116),Z1969,Z1969⟩,⟨(R u113 Z2712 113),Z6837,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z491,Z3874,(R Z7451 u77 77),Z491⟩,⟨Z1409,Z5271,Z1409,Z1409⟩,⟨Z2134,Z6286,Z2134,Z2134⟩,⟨Z2988,Z6987,Z2988,Z2988⟩⟩,⟨⟨Z634,(R Z4620 u127 127),(R (R Z7636 u21 21) u85 85),Z634⟩,⟨(R u32 Z1582 32),Z5644,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2240,Z6500,Z2240,Z2240⟩,⟨Z3202,Z7120,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z185,Z3465,Z7257,Z185⟩,⟨(R u82 Z1017 82),(R Z5020 u127 127),Z7809,(R u82 Z1017 82)⟩,⟨(R Z1865 u116 116),(R Z5868 u127 127),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u112 Z2432 112),(R Z6749 u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3683,Z7357,(R Z349 u67 67)⟩,⟨(R Z1304 u81 81),Z5146,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2010,Z6130,Z2010,Z2010⟩,⟨Z2769,Z6875,Z2769,Z2769⟩⟩,⟨⟨Z529,Z4016,(R Z7487 u77 77),Z529⟩,⟨(R u96 Z1450 96),Z5368,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2165,(R (R Z6328 u77 77) u116 116),Z2165,Z2165⟩,⟨Z3035,(R Z7038 u77 77),Z3035,Z3035⟩⟩,⟨⟨Z694,Z4745,(R (R Z7655 u21 21) u85 85),Z694⟩,⟨(R u32 Z1642 32),(R Z5706 u127 127),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2275 112),Z6552,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7150,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3553,(R Z7282 u116 116),(R u65 Z233 65)⟩,⟨(R u82 Z1138 82),Z5049,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1907,Z5964,Z1907,Z1907⟩,⟨(R u112 Z2474 112),Z6772,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z380,Z3758,Z7390,Z380⟩,⟨(R u82 Z1347 82),(R Z5177 u127 127),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u48 Z2041 48),(R (R Z6186 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R u119 (R Z2838 u115 115) 119) u127 127),Z6907,(R (R u119 (R Z2838 u115 115) 119) u127 127),(R (R u119 (R Z2838 u115 115) 119) u127 127)⟩⟩,⟨⟨Z551,(R Z4188 u127 127),Z7589,Z551⟩,⟨(R Z1515 u77 77),(R Z5502 u127 127),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2185,Z6440,Z2185,Z2185⟩,⟨(R Z3100 u116 116),Z7066,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z738,(R Z4812 u127 127),(R (R (R Z7675 u21 21) u85 85) u116 116),Z738⟩,⟨(R u96 Z1658 96),(R Z5742 u127 127),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2315,Z6594,Z2315,Z2315⟩,⟨Z3341,Z7185,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3420,Z7224,(R u1 Z39 1)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4919,(R Z7718 u116 116),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u51 Z1775 51),Z5797,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2359 48),(R Z6664 u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z289,Z3618,Z7323,Z289⟩,⟨(R u32 Z1212 32),Z5091,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1953,Z6032,Z1953,Z1953⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R Z6818 u21 21) u85 85),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z475,Z3859,(R (R (R Z7432 u21 21) u77 77) u85 85),Z475⟩,⟨Z1396,Z5253,Z1396,Z1396⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6228,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2946,(R (R Z6971 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z613,Z4520,Z7617,Z613⟩,⟨(R u96 Z1559 96),(R Z5616 u127 127),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2227,(R (R (R Z6472 u21 21) u85 85) u116 116),Z2227,Z2227⟩,⟨Z3163,(R (R Z7107 u21 21) u85 85),Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z150,Z3446,Z7241,Z150⟩,⟨(R Z957 u17 17),Z4989,(R Z7776 u116 116),(R Z957 u17 17)⟩,⟨Z1828,(R Z5842 u127 127),Z1828,Z1828⟩,⟨Z2401,Z6729,Z2401,Z2401⟩⟩,⟨⟨Z326,Z3661,(R (R Z7341 u21 21) u85 85),Z326⟩,⟨(R u96 Z1247 96),Z5125,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1974,Z6092,Z1974,Z1974⟩,⟨(R u113 Z2724 113),(R Z6842 u116 116),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z498,Z3878,(R Z7460 u77 77),Z498⟩,⟨(R u32 Z1414 32),(R Z5284 u127 127),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2144,(R (R (R Z6301 u21 21) u77 77) u85 85),Z2144,Z2144⟩,⟨Z2995,Z6992,Z2995,Z2995⟩⟩,⟨⟨(R Z641 u9 9),Z4668,(R (R Z7641 u21 21) u85 85),(R Z641 u9 9)⟩,⟨(R u96 Z1603 96),(R Z5652 u127 127),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2247 48),(R Z6512 u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3207,Z7128,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3510,Z7263,(R (R Z189 u66 66) u67 67)⟩,⟨(R u82 Z1029 82),Z5027,(R Z7818 u116 116),(R u82 Z1029 82)⟩,⟨(R Z1869 u116 116),(R Z5872 u127 127),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u48 Z2457 48),Z6757,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z354,Z3701,(R Z7364 u116 116),Z354⟩,⟨Z1310,Z5152,Z1310,Z1310⟩,⟨(R u119 Z2017 119),(R Z6146 u116 116),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2776,Z6888,Z2776,Z2776⟩⟩,⟨⟨(R Z533 u9 9),Z4052,(R (R Z7570 u21 21) u85 85),(R Z533 u9 9)⟩,⟨(R u96 Z1457 96),(R Z5389 u127 127),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2170,(R Z6344 u77 77),Z2170,Z2170⟩,⟨(R Z3049 u115 115),Z7044,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z715,Z4751,(R (R Z7660 u21 21) u85 85),Z715⟩,⟨(R u96 Z1646 96),Z5715,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2285 112),Z6562,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3319,(R Z7158 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z261,Z3560,Z7291,Z261⟩,⟨(R Z1145 u85 85),(R Z5056 u127 127),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1920,(R (R Z5984 u21 21) u85 85),Z1920,Z1920⟩,⟨(R u112 Z2478 112),Z6778,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z400,Z3762,(R Z7413 u77 77),Z400⟩,⟨(R u82 Z1353 82),Z5184,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u48 Z2048 48),Z6194,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2865 u55 55),(R (R Z6920 u21 21) u85 85),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R Z560 u67 67),Z4228,Z7595,(R Z560 u67 67)⟩,⟨(R u32 Z1520 32),Z5535,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2189,(R (R Z6449 u21 21) u85 85),Z2189,Z2189⟩,⟨Z3105,(R Z7073 u77 77),Z3105,Z3105⟩⟩,⟨⟨Z742,(R Z4867 u127 127),(R (R Z7680 u21 21) u85 85),Z742⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5746 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2329,(R Z6608 u116 116),Z2329,Z2329⟩,⟨Z3359,(R Z7191 u77 77),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3427,(R (R Z7228 u21 21) u85 85),(R u1 Z89 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4927,Z7738,(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1787 u33 33),(R Z5801 u127 127),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2363 48),Z6680,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨(R Z296 u66 66),Z3635,Z7327,(R Z296 u66 66)⟩,⟨(R u32 Z1219 32),Z5100,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1957,(R Z6042 u77 77),Z1957,Z1957⟩,⟨(R u51 Z2634 51),(R (R Z6822 u21 21) u85 85),(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨(R Z480 u9 9),Z3863,(R (R Z7438 u77 77) u116 116),(R Z480 u9 9)⟩,⟨Z1401,Z5260,Z1401,Z1401⟩,⟨Z2113,Z6242,Z2113,Z2113⟩,⟨Z2965,(R (R Z6975 u21 21) u85 85),Z2965,Z2965⟩⟩,⟨⟨Z620,Z4564,(R Z7622 u116 116),Z620⟩,⟨(R u32 Z1573 32),Z5623,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2231,(R (R Z6482 u21 21) u85 85),Z2231,Z2231⟩,⟨Z3180,(R (R Z7111 u21 21) u85 85),Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z159,Z3452,Z7246,Z159⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5003,(R Z7786 u116 116),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1843,Z5855,Z1843,Z1843⟩,⟨(R u48 Z2407 48),Z6737,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z335,Z3668,Z7346,Z335⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5133,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1988,(R Z6110 u77 77),Z1988,Z1988⟩,⟨Z2750,(R Z6857 u116 116),Z2750,Z2750⟩⟩,⟨⟨(R Z507 u66 66),Z3882,(R (R Z7468 u77 77) u116 116),(R Z507 u66 66)⟩,⟨(R u32 Z1426 32),Z5298,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2153,(R Z6308 u77 77),Z2153,Z2153⟩,⟨Z2999,Z6999,Z2999,Z2999⟩⟩,⟨⟨Z671,(R Z4692 u127 127),(R (R (R Z7646 u21 21) u85 85) u116 116),Z671⟩,⟨(R u32 Z1627 32),Z5678,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2254 48),Z6534,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3234,Z7136,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3531,Z7270,(R u1 Z195 1)⟩,⟨(R (R Z1116 u18 18) u21 21),Z5039,(R Z7840 u116 116),(R (R Z1116 u18 18) u21 21)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z5930 u116 116),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u48 Z2462 48),Z6762,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z360,Z3708,Z7372,Z360⟩,⟨(R Z1329 u18 18),Z5159,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2021,Z6160,Z2021,Z2021⟩,⟨(R Z2783 u114 114),Z6892,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R Z538 u9 9),Z4124,(R (R Z7575 u21 21) u85 85),(R Z538 u9 9)⟩,⟨Z1476,(R Z5414 u127 127),Z1476,Z1476⟩,⟨Z2177,(R (R Z6402 u21 21) u85 85),Z2177,Z2177⟩,⟨Z3073,Z7055,Z3073,Z3073⟩⟩,⟨⟨(R Z719 u77 77),Z4763,(R (R Z7665 u21 21) u85 85),(R Z719 u77 77)⟩,⟨(R u96 Z1650 96),Z5727,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2300,Z6570,Z2300,Z2300⟩,⟨Z3325,(R Z7173 u77 77),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z268,Z3566,(R Z7296 u77 77),Z268⟩,⟨(R (R Z1174 u21 21) u55 55),Z5063,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨Z1929,Z5994,Z1929,Z1929⟩,⟨(R u112 Z2482 112),(R Z6784 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z405,Z3823,(R Z7418 u77 77),Z405⟩,⟨Z1372,(R Z5191 u127 127),Z1372,Z1372⟩,⟨(R u112 Z2064 112),Z6200,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2892 u116 116),Z6927,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z565,Z4288,Z7603,Z565⟩,⟨(R u32 Z1531 32),(R Z5583 u127 127),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2203,(R (R Z6454 u21 21) u85 85),Z2203,Z2203⟩,⟨Z3121,(R Z7079 u77 77),Z3121,Z3121⟩⟩,⟨⟨Z746,(R Z4902 u127 127),(R (R Z7687 u21 21) u85 85),Z746⟩,⟨(R Z1734 u33 33),(R Z5751 u127 127),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2338,Z6620,Z2338,Z2338⟩,⟨Z3384,(R (R Z7196 u77 77) u116 116),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3395,Z7216,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z771 u77 77),Z4911,Z7698,(R Z771 u77 77)⟩,⟨(R Z1759 u114 114),Z5772,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R Z2346 u77 77),Z6636,(R Z2346 u77 77),(R Z2346 u77 77)⟩⟩,⟨⟨Z276,Z3578,(R Z7302 u77 77),Z276⟩,⟨(R u119 Z1193 119),Z5069,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1942,Z6012,Z1942,Z1942⟩,⟨(R u113 Z2515 113),(R Z6790 u77 77),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3831,(R (R (R Z7424 u21 21) u77 77) u85 85),(R u65 Z447 65)⟩,⟨Z1381,(R Z5221 u127 127),Z1381,Z1381⟩,⟨(R u112 Z2073 112),Z6208,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2930 113),(R (R Z6959 u21 21) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z590,Z4452,Z7609,Z590⟩,⟨(R u96 Z1546 96),Z5601,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2212,(R (R Z6462 u21 21) u85 85),Z2212,Z2212⟩,⟨(R Z3152 u127 127),Z7097,(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3434,(R (R Z7233 u21 21) u85 85),(R u1 Z100 1)⟩,⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4935,Z7752,(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5811,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2378 112),Z6714,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z304,Z3651,(R (R Z7333 u21 21) u85 85),Z304⟩,⟨(R u96 Z1235 96),(R Z5114 u127 127),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1966,(R (R Z6056 u21 21) u85 85),Z1966,Z1966⟩,⟨Z2647,(R (R Z6828 u21 21) u85 85),Z2647,Z2647⟩⟩,⟨⟨Z486,Z3870,(R Z7446 u77 77),Z486⟩,⟨Z1406,Z5265,Z1406,Z1406⟩,⟨Z2130,(R Z6272 u116 116),Z2130,Z2130⟩,⟨Z2982,(R (R Z6981 u21 21) u85 85),Z2982,Z2982⟩⟩,⟨⟨Z628,Z4600,(R (R Z7633 u21 21) u85 85),Z628⟩,⟨(R u32 Z1579 32),Z5638,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2237,(R (R Z6489 u21 21) u85 85),Z2237,Z2237⟩,⟨Z3190,(R (R Z7117 u21 21) u85 85),Z3190,Z3190⟩⟩⟩,⟨⟨⟨Z164,Z3460,(R Z7251 u116 116),Z164⟩,⟨(R Z1013 u18 18),Z5015,(R Z7803 u116 116),(R Z1013 u18 18)⟩,⟨Z1851,(R Z5865 u127 127),Z1851,Z1851⟩,⟨(R u112 Z2428 112),(R Z6742 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z346,Z3677,Z7353,Z346⟩,⟨Z1292,Z5143,Z1292,Z1292⟩,⟨(R u119 Z2006 119),(R (R Z6122 u21 21) u85 85),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2762,(R Z6871 u116 116),Z2762,Z2762⟩⟩,⟨⟨Z518,Z3976,(R (R Z7478 u77 77) u116 116),Z518⟩,⟨(R u96 Z1444 96),(R Z5309 u127 127),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2159,(R Z6322 u77 77),Z2159,Z2159⟩,⟨(R u51 Z3017 51),(R Z7025 u116 116),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z680,Z4733,(R (R Z7652 u21 21) u85 85),Z680⟩,⟨(R u32 Z1636 32),(R Z5697 u127 127),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2269 112),Z6544,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7144,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3543,(R Z7278 u116 116),(R u1 Z212 1)⟩,⟨(R u82 Z1133 82),Z5045,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1901,Z5956,Z1901,Z1901⟩,⟨(R u48 Z2471 48),Z6769,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z377,Z3722,(R Z7383 u116 116),Z377⟩,⟨(R u82 Z1341 82),Z5172,(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨(R u48 Z2035 48),(R Z6176 u77 77),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R u119 (R Z2834 u115 115) 119) u127 127),Z6901,(R (R u119 (R Z2834 u115 115) 119) u127 127),(R (R u119 (R Z2834 u115 115) 119) u127 127)⟩⟩,⟨⟨Z545,Z4168,(R Z7582 u116 116),Z545⟩,⟨Z1505,(R Z5463 u127 127),Z1505,Z1505⟩,⟨Z2182,Z6422,Z2182,Z2182⟩,⟨Z3081,Z7060,Z3081,Z3081⟩⟩,⟨⟨Z735,Z4778,(R (R Z7671 u21 21) u85 85),Z735⟩,⟨(R u96 Z1655 96),(R Z5737 u127 127),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2312,Z6584,Z2312,Z2312⟩,⟨Z3335,Z7180,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3415,Z7220,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z775,Z4915,Z7711,Z775⟩,⟨Z1765,(R Z5782 u127 127),Z1765,Z1765⟩,⟨(R u48 Z2350 48),Z6648,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z283,Z3615,(R (R Z7320 u21 21) u85 85),Z283⟩,⟨(R u32 Z1206 32),Z5077,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1948,Z6024,Z1948,Z1948⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z6812 u116 116),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨Z471,Z3849,(R (R (R (R Z7428 u21 21) u77 77) u85 85) u116 116),Z471⟩,⟨Z1389,Z5241,Z1389,Z1389⟩,⟨Z2084,Z6221,Z2084,Z2084⟩,⟨(R u113 Z2937 113),(R Z6965 u116 116),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z600,Z4488,Z7613,Z600⟩,⟨(R u96 Z1556 96),Z5611,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2223,(R (R Z6468 u21 21) u85 85),Z2223,Z2223⟩,⟨Z3156,Z7104,Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3441,Z7238,(R u1 Z104 1)⟩,⟨Z936,Z4984,Z7768,Z936⟩,⟨Z1822,(R Z5834 u127 127),Z1822,Z1822⟩,⟨(R u112 Z2388 112),(R (R Z6719 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z315,Z3656,(R (R (R Z7337 u21 21) u85 85) u116 116),Z315⟩,⟨(R u96 Z1242 96),Z5120,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1970,(R Z6080 u116 116),Z1970,Z1970⟩,⟨(R u113 Z2713 113),Z6838,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z492,Z3875,(R Z7452 u77 77),Z492⟩,⟨Z1410,Z5272,Z1410,Z1410⟩,⟨Z2135,Z6288,Z2135,Z2135⟩,⟨Z2991,Z6989,Z2991,Z2991⟩⟩,⟨⟨Z638,Z4632,(R (R (R Z7637 u21 21) u85 85) u116 116),Z638⟩,⟨(R u96 Z1599 96),Z5645,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2241,Z6504,Z2241,Z2241⟩,⟨Z3203,(R Z7122 u116 116),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z186,Z3467,Z7258,Z186⟩,⟨(R u82 Z1018 82),Z5022,Z7810,(R u82 Z1018 82)⟩,⟨Z1866,Z5869,Z1866,Z1866⟩,⟨(R u112 Z2434 112),Z6751,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3688,Z7359,(R Z351 u67 67)⟩,⟨(R Z1305 u81 81),(R Z5147 u127 127),(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2014,Z6132,Z2014,Z2014⟩,⟨Z2770,Z6877,Z2770,Z2770⟩⟩,⟨⟨Z530,Z4028,(R (R Z7567 u21 21) u85 85),Z530⟩,⟨(R u96 Z1451 96),Z5371,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2166,(R Z6332 u77 77),Z2166,Z2166⟩,⟨Z3041,Z7040,Z3041,Z3041⟩⟩,⟨⟨Z695,Z4746,(R (R Z7657 u21 21) u85 85),Z695⟩,⟨(R u96 Z1643 96),(R Z5707 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2279 112),Z6557,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7151,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3555,Z7284,(R (R Z244 u77 77) u85 85)⟩,⟨(R u82 Z1139 82),(R Z5050 u127 127),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1911,(R Z5970 u77 77),Z1911,Z1911⟩,⟨(R u112 Z2475 112),(R Z6773 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z385,Z3759,Z7391,Z385⟩,⟨(R u82 Z1348 82),Z5178,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u48 Z2044 48),(R (R Z6188 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R u119 (R Z2839 u115 115) 119) u127 127),Z6910,(R (R u119 (R Z2839 u115 115) 119) u127 127),(R (R u119 (R Z2839 u115 115) 119) u127 127)⟩⟩,⟨⟨Z554,Z4212,Z7590,Z554⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z5505 u127 127),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2186,Z6442,Z2186,Z2186⟩,⟨Z3101,(R Z7069 u77 77),Z3101,Z3101⟩⟩,⟨⟨Z739,(R Z4848 u127 127),(R (R (R Z7676 u21 21) u85 85) u116 116),Z739⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5743,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2319,Z6596,Z2319,Z2319⟩,⟨Z3351,Z7186,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3422,Z7225,(R u1 Z40 1)⟩,⟨(R u48 (R u32 Z796 32) 48),(R Z4920 u127 127),(R Z7722 u116 116),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u51 Z1782 51),Z5798,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2360 48),(R Z6666 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z293,Z3619,Z7324,Z293⟩,⟨(R u32 Z1215 32),Z5093,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1954,Z6034,Z1954,Z1954⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z6819 u21 21) u85 85),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z476,Z3860,(R (R (R Z7433 u21 21) u77 77) u85 85),Z476⟩,⟨Z1397,(R Z5257 u127 127),Z1397,Z1397⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6230,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2958,(R (R Z6972 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨Z614,Z4536,(R Z7618 u116 116),Z614⟩,⟨(R u96 Z1560 96),Z5618,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2228,(R (R Z6474 u21 21) u85 85),Z2228,Z2228⟩,⟨Z3164,(R (R Z7108 u21 21) u85 85),Z3164,Z3164⟩⟩⟩,⟨⟨⟨Z152,Z3447,(R Z7242 u116 116),Z152⟩,⟨Z967,(R Z4990 u127 127),Z7779,Z967⟩,⟨Z1834,(R Z5849 u127 127),Z1834,Z1834⟩,⟨(R u48 Z2402 48),Z6732,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z328,Z3663,(R (R Z7342 u21 21) u85 85),Z328⟩,⟨Z1254,(R Z5126 u127 127),Z1254,Z1254⟩,⟨Z1976,Z6102,Z1976,Z1976⟩,⟨Z2734,Z6846,Z2734,Z2734⟩⟩,⟨⟨Z501,Z3879,(R (R Z7462 u77 77) u116 116),Z501⟩,⟨(R u32 Z1419 32),Z5292,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2145,(R (R (R Z6302 u21 21) u77 77) u85 85),Z2145,Z2145⟩,⟨(R Z2996 u114 114),Z6993,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z642,(R Z4672 u127 127),(R (R Z7643 u21 21) u85 85),Z642⟩,⟨(R u96 Z1604 96),Z5656,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2248 48),Z6516,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3208,Z7129,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3512,(R Z7266 u116 116),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1040 u116 116),(R Z5028 u127 127),(R Z7821 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1870 u116 116),Z5879,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u48 Z2458 48),(R Z6758 u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z356,Z3703,Z7365,Z356⟩,⟨Z1311,Z5155,Z1311,Z1311⟩,⟨Z2018,(R Z6148 u116 116),Z2018,Z2018⟩,⟨Z2780,(R (R Z6889 u21 21) u85 85),Z2780,Z2780⟩⟩,⟨⟨(R Z534 u9 9),Z4056,(R (R Z7571 u21 21) u85 85),(R Z534 u9 9)⟩,⟨(R u96 Z1458 96),(R Z5402 u127 127),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2171,(R Z6346 u77 77),Z2171,Z2171⟩,⟨(R (R Z3050 u115 115) u127 127),(R Z7047 u116 116),(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨Z716,Z4755,(R (R (R Z7661 u21 21) u85 85) u116 116),Z716⟩,⟨(R u96 Z1647 96),Z5718,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2286 112),Z6564,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3321,(R Z7161 u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z262,Z3561,Z7292,Z262⟩,⟨Z1148,Z5058,Z1148,Z1148⟩,⟨Z1922,Z5986,Z1922,Z1922⟩,⟨(R u112 Z2479 112),(R Z6780 u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z401,Z3763,(R Z7414 u77 77),Z401⟩,⟨Z1356,Z5185,Z1356,Z1356⟩,⟨(R u48 Z2050 48),Z6195,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2866,Z6924,Z2866,Z2866⟩⟩,⟨⟨(R Z562 u67 67),Z4232,Z7596,(R Z562 u67 67)⟩,⟨(R u32 Z1521 32),Z5537,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2193,(R (R Z6450 u21 21) u85 85),Z2193,Z2193⟩,⟨Z3108,(R Z7074 u77 77),Z3108,Z3108⟩⟩,⟨⟨Z743,(R Z4875 u127 127),(R (R Z7681 u21 21) u85 85),Z743⟩,⟨Z1712,Z5748,Z1712,Z1712⟩,⟨Z2332,Z6610,Z2332,Z2332⟩,⟨Z3372,(R Z7192 u77 77),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3428,(R (R Z7229 u21 21) u85 85),(R u1 Z90 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4930,Z7739,(R u112 (R u96 Z822 96) 112)⟩,⟨Z1796,Z5805,Z1796,Z1796⟩,⟨(R u48 Z2364 48),Z6682,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨(R Z298 u66 66),Z3637,Z7329,(R Z298 u66 66)⟩,⟨(R u32 Z1221 32),(R Z5101 u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1958,(R Z6044 u77 77),Z1958,Z1958⟩,⟨(R u51 Z2636 51),(R (R (R Z6823 u21 21) u85 85) u116 116),(R u51 Z2636 51),(R u51 Z2636 51)⟩⟩,⟨⟨(R Z481 u9 9),Z3864,(R Z7442 u77 77),(R Z481 u9 9)⟩,⟨Z1402,Z5261,Z1402,Z1402⟩,⟨Z2116,(R (R Z6245 u21 21) u85 85),Z2116,Z2116⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z6976 u21 21) u85 85) u116 116),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z621,Z4568,Z7625,Z621⟩,⟨(R u32 Z1575 32),(R Z5624 u127 127),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2232,(R (R Z6484 u21 21) u85 85),Z2232,Z2232⟩,⟨Z3181,(R (R (R Z7112 u21 21) u85 85) u116 116),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z160,Z3454,Z7247,Z160⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5005,Z7789,(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1844,(R Z5859 u127 127),Z1844,Z1844⟩,⟨(R u48 Z2408 48),Z6738,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z336,Z3670,(R Z7347 u116 116),Z336⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z5137 u127 127),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z1990,(R Z6112 u77 77),Z1990,Z1990⟩,⟨Z2754,Z6858,Z2754,Z2754⟩⟩,⟨⟨(R Z509 u66 66),Z3883,(R Z7469 u77 77),(R Z509 u66 66)⟩,⟨(R u32 Z1430 32),Z5303,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2154,(R Z6314 u77 77),Z2154,Z2154⟩,⟨(R u51 Z3004 51),Z7002,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z676,Z4704,(R (R Z7647 u21 21) u85 85),Z676⟩,⟨(R u32 Z1628 32),(R Z5679 u127 127),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2255 48),Z6536,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3235 u55 55),Z7137,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3533,Z7271,(R u1 Z199 1)⟩,⟨(R (R Z1117 u18 18) u21 21),Z5040,(R Z7842 u116 116),(R (R Z1117 u18 18) u21 21)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5934,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u48 Z2465 48),(R Z6764 u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z365,Z3710,Z7375,Z365⟩,⟨Z1330,Z5160,Z1330,Z1330⟩,⟨(R u119 Z2022 119),Z6164,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2785 u114 114),(R Z6895 u116 116),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z539,Z4140,(R (R Z7576 u21 21) u85 85),Z539⟩,⟨Z1478,(R Z5416 u127 127),Z1478,Z1478⟩,⟨Z2178,(R (R Z6404 u21 21) u85 85),Z2178,Z2178⟩,⟨Z3074,(R (R Z7056 u21 21) u85 85),Z3074,Z3074⟩⟩,⟨⟨(R Z720 u77 77),Z4764,(R (R Z7666 u21 21) u85 85),(R Z720 u77 77)⟩,⟨(R u96 Z1651 96),(R Z5731 u127 127),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2305,Z6574,Z2305,Z2305⟩,⟨Z3326,Z7175,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z269,Z3569,(R Z7297 u77 77),Z269⟩,⟨Z1180,Z5064,Z1180,Z1180⟩,⟨Z1930,Z5996,Z1930,Z1930⟩,⟨(R u112 Z2483 112),(R Z6785 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u65 Z434 65),Z3827,(R Z7420 u77 77),(R u65 Z434 65)⟩,⟨Z1374,(R Z5192 u127 127),Z1374,Z1374⟩,⟨(R u112 Z2065 112),Z6202,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2921 113),(R Z6933 u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z567,Z4388,Z7604,Z567⟩,⟨(R u32 Z1532 32),(R Z5586 u127 127),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2204,(R (R Z6457 u21 21) u85 85),Z2204,Z2204⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7080 u77 77),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z747,(R Z4903 u127 127),Z7688,Z747⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z5752 u127 127),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2342,Z6628,Z2342,Z2342⟩,⟨Z3385,(R Z7197 u77 77),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3397,Z7217,(R u65 Z28 65)⟩,⟨(R Z772 u77 77),Z4912,(R Z7706 u116 116),(R Z772 u77 77)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5777,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R Z2347 u77 77),Z6641,(R Z2347 u77 77),(R Z2347 u77 77)⟩⟩,⟨⟨Z277,Z3579,(R Z7304 u77 77),Z277⟩,⟨(R u119 Z1194 119),Z5070,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1943,Z6018,Z1943,Z1943⟩,⟨(R u113 Z2516 113),(R (R Z6806 u21 21) u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3832,(R (R (R Z7425 u21 21) u77 77) u85 85),(R u65 Z452 65)⟩,⟨Z1382,Z5224,Z1382,Z1382⟩,⟨(R u112 Z2074 112),(R Z6210 u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2933 113),Z6960,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z591,Z4464,Z7610,Z591⟩,⟨(R u96 Z1547 96),Z5602,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2214,(R (R Z6464 u21 21) u85 85),Z2214,Z2214⟩,⟨(R Z3153 u127 127),Z7098,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3436,(R (R Z7235 u21 21) u85 85),(R u1 Z101 1)⟩,⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R Z4951 u127 127),Z7753,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1818,(R Z5813 u127 127),Z1818,Z1818⟩,⟨(R u112 Z2385 112),Z6715,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z305,Z3652,(R (R Z7334 u21 21) u85 85),Z305⟩,⟨(R u96 Z1236 96),Z5116,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1967,Z6074,Z1967,Z1967⟩,⟨Z2648,Z6829,Z2648,Z2648⟩⟩,⟨⟨Z488,Z3871,(R (R Z7447 u77 77) u116 116),Z488⟩,⟨Z1407,Z5266,Z1407,Z1407⟩,⟨Z2131,Z6276,Z2131,Z2131⟩,⟨Z2984,Z6982,Z2984,Z2984⟩⟩,⟨⟨Z632,Z4604,(R (R Z7634 u21 21) u85 85),Z632⟩,⟨(R u32 Z1580 32),Z5641,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2238,(R (R Z6490 u21 21) u85 85),Z2238,Z2238⟩,⟨Z3192,Z7118,Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z165,Z3462,Z7255,Z165⟩,⟨(R Z1015 u18 18),Z5016,(R Z7805 u116 116),(R Z1015 u18 18)⟩,⟨Z1853,Z5866,Z1853,Z1853⟩,⟨(R u112 Z2429 112),Z6746,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3679,Z7355,(R Z347 u67 67)⟩,⟨(R Z1301 u81 81),Z5144,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2007,(R (R Z6124 u21 21) u85 85),Z2007,Z2007⟩,⟨Z2763,(R Z6872 u116 116),Z2763,Z2763⟩⟩,⟨⟨Z519,Z4008,(R Z7481 u77 77),Z519⟩,⟨(R u96 Z1445 96),(R Z5312 u127 127),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2162,(R Z6324 u77 77),Z2162,Z2162⟩,⟨Z3018,(R Z7026 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z690,Z4734,(R (R Z7653 u21 21) u85 85),Z690⟩,⟨(R u32 Z1638 32),(R Z5701 u127 127),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2273 112),(R Z6546 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7145,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3546,(R Z7280 u116 116),(R u65 Z221 65)⟩,⟨(R u82 Z1134 82),(R Z5046 u127 127),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1905,Z5958,Z1905,Z1905⟩,⟨(R u112 Z2472 112),Z6770,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z378,Z3733,(R Z7385 u116 116),Z378⟩,⟨(R u82 Z1342 82),Z5173,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨(R u48 Z2038 48),Z6182,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R u119 (R Z2835 u115 115) 119) u127 127),Z6904,(R (R u119 (R Z2835 u115 115) 119) u127 127),(R (R u119 (R Z2835 u115 115) 119) u127 127)⟩⟩,⟨⟨Z548,Z4172,Z7586,Z548⟩,⟨(R (R Z1513 u77 77) u85 85),(R Z5480 u127 127),(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨Z2183,(R Z6426 u116 116),Z2183,Z2183⟩,⟨Z3082,Z7061,Z3082,Z3082⟩⟩,⟨⟨Z736,Z4779,(R (R Z7672 u21 21) u85 85),Z736⟩,⟨(R u96 Z1656 96),Z5738,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2313,Z6590,Z2313,Z2313⟩,⟨Z3337,(R Z7182 u116 116),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3417,(R Z7221 u116 116),(R u1 Z36 1)⟩,⟨Z777,Z4916,(R Z7712 u116 116),Z777⟩,⟨Z1770,(R Z5785 u127 127),Z1770,Z1770⟩,⟨(R u48 Z2351 48),Z6652,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z287,Z3616,Z7321,Z287⟩,⟨(R u32 Z1209 32),Z5083,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1950,Z6030,Z1950,Z1950⟩,⟨(R u51 (R u49 Z2578 49) 51),Z6816,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨Z472,Z3854,(R (R (R Z7429 u21 21) u77 77) u85 85),Z472⟩,⟨Z1394,Z5242,Z1394,Z1394⟩,⟨(R (R Z2105 u9 9) u33 33),Z6224,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u113 Z2939 113),Z6968,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z605,Z4508,Z7615,Z605⟩,⟨(R u96 Z1557 96),Z5612,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2224,(R (R (R Z6469 u21 21) u85 85) u116 116),Z2224,Z2224⟩,⟨(R Z3157 u127 127),Z7105,(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩⟩,⟨⟨⟨Z141,Z3443,Z7239,Z141⟩,⟨Z941,Z4985,Z7769,Z941⟩,⟨Z1825,(R Z5837 u127 127),Z1825,Z1825⟩,⟨(R u112 Z2389 112),Z6721,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z321,Z3658,(R (R Z7338 u21 21) u85 85),Z321⟩,⟨(R u96 Z1244 96),Z5121,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1971,Z6084,Z1971,Z1971⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6839,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z495,Z3876,(R Z7453 u77 77),Z495⟩,⟨Z1411,Z5279,Z1411,Z1411⟩,⟨Z2136,(R Z6298 u77 77),Z2136,Z2136⟩,⟨(R Z2993 u114 114),Z6990,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z639 u9 9),Z4652,(R (R Z7638 u21 21) u85 85),(R Z639 u9 9)⟩,⟨(R u96 Z1600 96),(R Z5646 u127 127),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2242,Z6506,Z2242,Z2242⟩,⟨Z3205,Z7126,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z187,Z3500,(R Z7259 u116 116),Z187⟩,⟨Z1021,Z5023,Z7811,Z1021⟩,⟨(R Z1867 u116 116),(R Z5870 u127 127),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u112 Z2436 112),(R (R Z6752 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3697,Z7360,(R Z352 u67 67)⟩,⟨(R Z1306 u81 81),Z5150,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u119 Z2015 119),Z6134,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2774,Z6881,Z2774,Z2774⟩⟩,⟨⟨Z531,Z4044,(R (R Z7568 u21 21) u85 85),Z531⟩,⟨(R u96 Z1452 96),(R Z5372 u127 127),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2167,(R Z6340 u77 77),Z2167,Z2167⟩,⟨(R (R Z3046 u115 115) u127 127),(R (R Z7041 u21 21) u85 85),(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩⟩,⟨⟨Z697,Z4748,(R (R Z7658 u21 21) u85 85),Z697⟩,⟨(R u96 Z1644 96),Z5710,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2280 112),Z6558,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7152 u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z247,Z3557,Z7286,Z247⟩,⟨(R u82 Z1140 82),(R Z5053 u127 127),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1918,(R Z5972 u77 77),Z1918,Z1918⟩,⟨(R u112 Z2476 112),Z6776,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z391,Z3760,(R (R (R Z7411 u21 21) u77 77) u85 85),Z391⟩,⟨(R u82 Z1350 82),Z5181,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u48 Z2045 48),Z6190,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2861 u55 55),(R Z6911 u116 116),(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨Z557,Z4216,(R Z7591 u116 116),Z557⟩,⟨(R (R Z1517 u77 77) u85 85),(R Z5507 u127 127),(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨Z2187,Z6444,Z2187,Z2187⟩,⟨(R Z3103 u116 116),(R (R (R Z7070 u21 21) u77 77) u85 85),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z740,Z4854,(R (R (R Z7677 u21 21) u85 85) u116 116),Z740⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5744,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2326,Z6600,Z2326,Z2326⟩,⟨Z3352,(R Z7189 u77 77),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3424,Z7226,(R u1 Z42 1)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4924,Z7725,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u51 Z1784 51),Z5799,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u48 Z2361 48),(R Z6668 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨(R Z294 u66 66),Z3620,Z7325,(R Z294 u66 66)⟩,⟨(R u32 Z1216 32),Z5095,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1955,Z6036,Z1955,Z1955⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z6820 u21 21) u85 85),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z477,Z3861,(R Z7434 u77 77),Z477⟩,⟨Z1398,Z5258,Z1398,Z1398⟩,⟨Z2110,Z6232,Z2110,Z2110⟩,⟨Z2959,(R (R Z6973 u21 21) u85 85),Z2959,Z2959⟩⟩,⟨⟨Z616,Z4556,(R Z7620 u116 116),Z616⟩,⟨(R u96 Z1561 96),Z5619,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2229,(R (R Z6476 u21 21) u85 85),Z2229,Z2229⟩,⟨Z3175,(R (R Z7109 u21 21) u85 85),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z156,Z3449,Z7243,Z156⟩,⟨(R (R Z984 u81 81) u115 115),(R Z5001 u127 127),Z7781,(R (R Z984 u81 81) u115 115)⟩,⟨Z1839,(R Z5851 u127 127),Z1839,Z1839⟩,⟨(R u48 Z2404 48),Z6735,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z330,Z3665,Z7344,Z330⟩,⟨Z1255,Z5127,Z1255,Z1255⟩,⟨Z1977,Z6104,Z1977,Z1977⟩,⟨Z2748,Z6847,Z2748,Z2748⟩⟩,⟨⟨Z504,Z3880,(R Z7463 u77 77),Z504⟩,⟨(R u32 Z1420 32),Z5293,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2146,(R (R (R Z6304 u21 21) u77 77) u85 85),Z2146,Z2146⟩,⟨(R Z2997 u114 114),Z6994,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z643 u9 9),Z4676,(R (R Z7644 u21 21) u85 85),(R Z643 u9 9)⟩,⟨(R u96 Z1606 96),Z5658,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2249 48),Z6528,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3210,(R Z7131 u116 116),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3515,Z7267,(R (R Z191 u66 66) u67 67)⟩,⟨Z1095,Z5030,(R Z7835 u116 116),Z1095⟩,⟨Z1871,Z5883,Z1871,Z1871⟩,⟨(R u48 Z2460 48),Z6759,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z357,Z3704,Z7368,Z357⟩,⟨Z1313,(R Z5156 u127 127),Z1313,Z1313⟩,⟨(R u119 Z2019 119),Z6152,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R Z2781 u114 114),Z6890,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R Z535 u9 9),Z4100,(R (R (R Z7572 u21 21) u85 85) u116 116),(R Z535 u9 9)⟩,⟨Z1466,Z5410,Z1466,Z1466⟩,⟨Z2172,(R Z6348 u77 77),Z2172,Z2172⟩,⟨(R (R Z3051 u115 115) u127 127),Z7048,(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨Z717,Z4757,(R (R Z7662 u21 21) u85 85),Z717⟩,⟨(R u96 Z1648 96),Z5720,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2287 112),Z6565,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3323,(R Z7162 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z263,Z3563,(R Z7294 u77 77),Z263⟩,⟨(R (R Z1172 u21 21) u55 55),Z5060,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1923,Z5990,Z1923,Z1923⟩,⟨(R u112 Z2480 112),(R (R (R Z6781 u21 21) u77 77) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z403,Z3764,(R Z7416 u77 77),Z403⟩,⟨Z1360,(R Z5186 u127 127),Z1360,Z1360⟩,⟨(R u112 Z2058 112),Z6196,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2869 119),Z6925,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R Z563 u67 67),Z4236,Z7597,(R Z563 u67 67)⟩,⟨(R u32 Z1522 32),(R Z5541 u127 127),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2201,(R (R Z6452 u21 21) u85 85),Z2201,Z2201⟩,⟨Z3109,(R Z7075 u77 77),Z3109,Z3109⟩⟩,⟨⟨Z744,Z4887,(R (R Z7685 u21 21) u85 85),Z744⟩,⟨Z1723,(R Z5749 u127 127),Z1723,Z1723⟩,⟨Z2333,Z6612,Z2333,Z2333⟩,⟨Z3375,(R Z7193 u77 77),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3430,(R (R Z7230 u21 21) u85 85),(R u1 Z91 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4931,Z7741,(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1812 u115 115),Z5807,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2375 112),Z6684,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3639,Z7330,(R Z299 u66 66)⟩,⟨Z1224,Z5104,Z1224,Z1224⟩,⟨Z1959,Z6050,Z1959,Z1959⟩,⟨(R u51 Z2637 51),(R (R Z6824 u21 21) u85 85),(R u51 Z2637 51),(R u51 Z2637 51)⟩⟩,⟨⟨(R Z482 u9 9),Z3866,(R Z7443 u77 77),(R Z482 u9 9)⟩,⟨Z1403,Z5262,Z1403,Z1403⟩,⟨Z2122,(R (R Z6246 u21 21) u85 85),Z2122,Z2122⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6977 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z622,Z4584,Z7630,Z622⟩,⟨(R u32 Z1576 32),Z5632,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2233,(R (R Z6485 u21 21) u85 85),Z2233,Z2233⟩,⟨Z3182,(R (R Z7113 u21 21) u85 85),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z161,Z3455,Z7248,Z161⟩,⟨Z989,Z5007,Z7794,Z989⟩,⟨Z1845,(R Z5862 u127 127),Z1845,Z1845⟩,⟨(R u48 Z2409 48),Z6739,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z340,Z3671,Z7348,Z340⟩,⟨Z1281,Z5138,Z1281,Z1281⟩,⟨Z1999,Z6118,Z1999,Z1999⟩,⟨(R (R Z2756 u50 50) u53 53),Z6862,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z510 u66 66),Z3884,(R (R Z7474 u77 77) u116 116),(R Z510 u66 66)⟩,⟨(R u32 Z1431 32),Z5304,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2156,(R Z6316 u77 77),Z2156,Z2156⟩,⟨Z3005,(R Z7010 u116 116),Z3005,Z3005⟩⟩,⟨⟨Z677,(R Z4708 u127 127),(R (R Z7649 u21 21) u85 85),Z677⟩,⟨(R u32 Z1629 32),(R Z5686 u127 127),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2259 48),Z6538,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3236 u55 55),Z7138,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3534,Z7273,(R u1 Z201 1)⟩,⟨(R Z1119 u21 21),(R Z5041 u127 127),Z7847,(R Z1119 u21 21)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5942,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u48 Z2466 48),Z6766,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z366,Z3715,(R Z7377 u116 116),Z366⟩,⟨(R Z1333 u18 18),Z5163,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u119 Z2023 119),Z6168,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2786 u114 114),Z6896,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z541,Z4148,(R (R Z7577 u21 21) u85 85),Z541⟩,⟨Z1479,(R Z5417 u127 127),Z1479,Z1479⟩,⟨Z2179,Z6414,Z2179,Z2179⟩,⟨Z3075,Z7057,Z3075,Z3075⟩⟩,⟨⟨(R Z721 u77 77),(R Z4767 u127 127),(R (R (R Z7667 u21 21) u85 85) u116 116),(R Z721 u77 77)⟩,⟨(R u96 Z1652 96),Z5732,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2306,Z6576,Z2306,Z2306⟩,⟨Z3327,(R (R Z7176 u21 21) u85 85),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z270,Z3572,(R Z7299 u77 77),Z270⟩,⟨(R u119 Z1181 119),Z5066,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1931,Z6004,Z1931,Z1931⟩,⟨(R u112 Z2484 112),(R Z6786 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u65 Z440 65),Z3828,(R Z7421 u77 77),(R u65 Z440 65)⟩,⟨Z1375,Z5203,Z1375,Z1375⟩,⟨(R u112 Z2067 112),Z6204,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2924 113),(R (R (R Z6934 u21 21) u77 77) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z568,Z4396,Z7605,Z568⟩,⟨(R u32 Z1533 32),Z5588,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2205,(R (R Z6458 u21 21) u85 85),Z2205,Z2205⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7081 u77 77),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z748,Z4904,(R Z7691 u116 116),Z748⟩,⟨(R (R Z1736 u33 33) u50 50),Z5759,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R Z2343 u77 77),(R Z6630 u116 116),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3392,(R Z7200 u77 77),Z3392,Z3392⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38216 ok38216)
